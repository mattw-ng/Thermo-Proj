"""Ramjet / Scramjet Simulator  --  run:  python ramjet_scramjet_sim.py
Requires: numpy, matplotlib (tkinter ships with Python).

Model summary (quasi-1D, calorically perfect gas, cold gamma=1.4, hot gamma=1.33):
  0 freestream -> [oblique ramps (+ terminal normal shock for ramjet)] -> 1 (inlet entry, area A1)
  1 -> 2 isentropic area change A1->A2 (diffuser; subsonic branch ramjet, supersonic scramjet)
  2 -> 3 combustor: heat addition + area change A2->A3 (momentum balance, wall force = p2*(A3-A2));
        thermal choking is detected and flagged;  Tt3 capped by dissociation limit
  3 -> 4 isentropic nozzle A3->A4 (converging-diverging for subsonic entry)
Thrust = mdot_e*V4 - mdot_0*V0 + (p4-p0)*A4;  eta_th = delta KE rate / (mdot_f * LHV).
A1 is treated as the flow area at the inlet-entry station (after the shock system)."""
import math, json, os, random, time, io, base64, html, csv
try:
    import tkinter as tk
    from tkinter import ttk, filedialog
    import numpy as np
    from matplotlib.figure import Figure
    from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg
except ImportError as e:   # friendly message when something is missing on the recipient's machine
    print("A required package is missing (%s).\nInstall with:  pip install numpy matplotlib\nOn Linux you may also need:  sudo apt install python3-tk" % e); raise SystemExit(1)

R = 287.0; GC = 1.4; GH = 1.33; G0 = 9.80665; TMAX = 3200.0
S_REF = 3.0; CD0 = 0.012; K_IND = 0.15; WEIGHT = 15e3   # drag polar: D = q S CD0 + k W^2/(q S)
Q_MAX = 150e3; P_MAX = 2e6   # structural limits: dynamic pressure, combustor pressure (Pa)
CPC = GC * R / (GC - 1); CPH = GH * R / (GH - 1)
# fuel: (LHV J/kg, stoich f, optimal combustor pressure Pa for the mission window)
FUELS = {"Hydrogen": (120e6, 0.0292, 30e3), "Methane": (50e6, 0.058, 90e3),
         "Kerosene": (43e6, 0.068, 150e3), "Ethylene": (47e6, 0.0678, 60e3)}
SCORES = os.path.join(os.path.expanduser("~"), ".ramjet_scramjet_lab_scores.json"); APP = {}   # saved bests live in the user's home folder, so the app also works from read-only locations
UIS = 1.0
def S(n): return int(round(n * UIS))   # scale a pixel size with the display's DPI so text and boxes keep their proportions
BG = '#f4f6fb'; INK = '#1f2a44'; ACC = '#4f6df5'; LINE = '#e2e8f4'; MUTED = '#6b7a99'; SIDE = '#161b2e'

def style(root):
    import tkinter.font as tkf
    tkf.nametofont('TkDefaultFont').configure(size=10); tkf.nametofont('TkFixedFont').configure(size=10)
    root.configure(bg=BG); st = ttk.Style(root); st.theme_use('clam')
    st.configure('.', background=BG, foreground=INK, fieldbackground='#fff', bordercolor=LINE, lightcolor=BG, darkcolor=BG, focuscolor=BG)
    st.configure('TLabelframe', background=BG, bordercolor=LINE, padding=8); st.configure('TLabelframe.Label', background=BG, foreground=MUTED, font=('TkDefaultFont', 9, 'bold'))
    st.configure('TButton', padding=(14, 7), background=ACC, foreground='#fff', borderwidth=0, focusthickness=0); st.map('TButton', background=[('active', '#3451d1')])
    st.configure('Ghost.TButton', background='#e6ebfb', foreground=ACC); st.map('Ghost.TButton', background=[('active', '#d7defa')])
    st.configure('TCombobox', padding=5, arrowcolor=ACC); st.configure('TCheckbutton', background=BG)
    st.configure('TScale', background=BG, troughcolor='#d9e0f2'); st.configure('TScrollbar', background='#d9e0f2', troughcolor=BG, borderwidth=0, arrowsize=12)
    st.configure('Treeview', rowheight=24, background='#fff', fieldbackground='#fff', borderwidth=0, foreground=INK)
    st.configure('Treeview.Heading', background='#eef2fb', foreground=MUTED, font=('TkDefaultFont', 9, 'bold'), relief='flat', padding=5)
    st.map('Treeview', background=[('selected', '#e6ebfb')], foreground=[('selected', INK)])

class Btn(tk.Canvas):
    """Friendly pill button, a drop-in for ttk.Button (text, command, style='Ghost.TButton' for the soft look)."""
    def __init__(s, parent, text="", command=None, style=None, takefocus=None):
        import tkinter.font as tkf
        s.fnt = tkf.nametofont('TkDefaultFont').copy(); s.fnt.configure(weight='bold'); s.soft = bool(style and 'Ghost' in style); s.cmd = command; s.txt = text; s.hot = False; s.h = S(34)
        super().__init__(parent, height=s.h, highlightthickness=0, bg=BG, cursor='hand2')
        s.bind('<Enter>', lambda e: s.heat(True)); s.bind('<Leave>', lambda e: s.heat(False)); s.bind('<Button-1>', lambda e: s.cmd() if s.cmd else None); s.draw()
    def heat(s, on): s.hot = on; s.draw()
    def config(s, **kw):
        if 'text' in kw: s.txt = kw.pop('text'); s.draw()
        if kw: super().config(**kw)
    def draw(s):
        w = s.fnt.measure(s.txt) + S(36); super().config(width=w); s.delete('all')
        rrect(s, 1, 1, w - 1, s.h - 1, 17, fill=(('#d6defa' if s.hot else '#e6ebfb') if s.soft else ('#3b57d6' if s.hot else ACC)), outline='')
        s.create_text(w / 2, s.h / 2, text=s.txt, fill=ACC if s.soft else '#fff', font=s.fnt)

def atm(h):  # ISA, h in metres
    h = min(max(h, 0), 60000) / 1000
    if h <= 11: T = 288.15 - 6.5 * h; p = 101325 * (T / 288.15) ** 5.2559
    elif h <= 20: T = 216.65; p = 22632 * math.exp(-(h - 11) / 6.3416)
    elif h <= 32: T = 216.65 + (h - 20); p = 5474.9 * (T / 216.65) ** -34.163
    elif h <= 47: T = 228.65 + 2.8 * (h - 32); p = 868.02 * (T / 228.65) ** -12.201
    else: T = 270.65; p = 110.91 * math.exp(-(h - 47) / 7.922)
    return T, p

def Ar(M, g): return (1 / M) * ((2 / (g + 1)) * (1 + (g - 1) / 2 * M * M)) ** ((g + 1) / (2 * (g - 1)))
def M_from_Ar(a, g, sup):
    a = max(a, 1.0); lo, hi = (1.0, 60.0) if sup else (1e-4, 1.0)
    for _ in range(70):
        mid = (lo + hi) / 2
        if (Ar(mid, g) > a) == sup: hi = mid
        else: lo = mid
    return (lo + hi) / 2
def normal(M, g):
    M2 = math.sqrt(((g - 1) * M * M + 2) / (2 * g * M * M - (g - 1)))
    pr = 1 + 2 * g / (g + 1) * (M * M - 1)
    return M2, pr, pr * (2 + (g - 1) * M * M) / ((g + 1) * M * M)
def oblique(M, th, g):  # weak oblique shock; None if detached
    th = math.radians(th); mu = math.asin(1 / M)
    b = np.linspace(mu + 1e-4, math.pi / 2, 600)
    t = np.arctan(2 / np.tan(b) * (M * M * np.sin(b) ** 2 - 1) / (M * M * (g + np.cos(2 * b)) + 2))
    k = int(np.argmax(t))
    if th > t[k]: return None
    beta = float(np.interp(th, t[:k + 1], b[:k + 1]))
    M2n, pr, tr = normal(M * math.sin(beta), g)
    return M2n / math.sin(beta - th), pr, tr, beta

def solve_comb(M2, p2, Tt3, m3, A2, A3, sup):
    F0 = p2 * A2 * (1 + GC * M2 * M2) + p2 * (A3 - A2)
    def res(M):
        T = Tt3 / (1 + (GH - 1) / 2 * M * M)
        return m3 * math.sqrt(R * T / GH) / M * (1 + GH * M * M) - F0
    ms = np.linspace(1.002, max(M2 * 1.5, 3), 150) if sup else np.linspace(0.02, 0.998, 150)
    r = [res(m) for m in ms]
    for i in range(len(ms) - 1):
        if r[i] * r[i + 1] <= 0:
            lo, hi = ms[i], ms[i + 1]
            for _ in range(40):
                mid = (lo + hi) / 2
                if res(lo) * res(mid) <= 0: hi = mid
                else: lo = mid
            return (lo + hi) / 2, False
    return 1.0, True

def engine(P):
    LHV, fst, popt = FUELS[P['fuel']]; A1, A2, A3, A4 = P['A']; flags = []
    M0, T0, p0 = P['M0'], P['T0'], P['p0']; V0 = M0 * math.sqrt(GC * R * T0)
    Tt0 = T0 * (1 + .2 * M0 * M0); M, T, p = M0, T0, p0; betas = []; nshock = False
    n = max(1, int(P['nr'])); th = P['theta'] / n
    if M > 1.05 and th > 0:
        for _ in range(n):
            o = oblique(M, th, GC) if M > 1.02 else None
            if o is None:
                flags.append("Detached bow shock (ramp angle too large)")
                M2, pr, tr = normal(M, GC); M, p, T = M2, p * pr, T * tr; nshock = True; break
            M, pr, tr, b = o; p *= pr; T *= tr; betas.append(b)
    if P['mode'] == 'ram' and M > 1 and not nshock:
        M2, pr, tr = normal(M, GC); M, p, T = M2, p * pr, T * tr; nshock = True
    M1, T1, p1 = M, T, p; pt = p * (1 + .2 * M * M) ** 3.5; V1 = M1 * math.sqrt(GC * R * T1)
    if P['mode'] == 'scram' and M1 < 1: flags.append("INLET UNSTART: flow subsonic in scramjet")
    a = Ar(M1, GC) * A2 / A1
    if a < 1: flags.append("Inlet choked (A2 too small for this flow)"); a = 1.0
    M2 = M_from_Ar(a, GC, M1 > 1); g1 = 1 + .2 * M2 * M2
    T2 = Tt0 / g1; p2 = pt / g1 ** 3.5; V2 = M2 * math.sqrt(GC * R * T2)
    m = p1 / (R * T1) * V1 * A1
    f = P['phi'] * fst; etac = P['etac']
    if P.get('window'): etac = max(.03, .95 * math.exp(-.5 * (math.log(max(p2, 1) / popt) / .9) ** 2))
    Tt3 = (CPC * Tt0 + etac * f * LHV) / ((1 + f) * CPH)
    if Tt3 > TMAX: flags.append("Dissociation limit: Tt3 capped at %d K" % TMAX); Tt3 = TMAX
    m3 = m * (1 + f)
    M3, choke = solve_comb(M2, p2, Tt3, m3, A2, A3, M2 > 1)
    if choke: flags.append("THERMAL CHOKING in combustor (reduce fuel or widen A2/A3)")
    T3 = Tt3 / (1 + (GH - 1) / 2 * M3 * M3); p3 = m3 / (A3 * M3) * math.sqrt(R * T3 / GH)
    pt3 = p3 * (1 + (GH - 1) / 2 * M3 * M3) ** (GH / (GH - 1)); V3 = M3 * math.sqrt(GH * R * T3)
    ratio = A4 / (A3 / Ar(M3, GH)) if M3 < 1 else Ar(M3, GH) * A4 / A3
    if ratio < 1: flags.append("Nozzle exit too small (choked)"); ratio = 1.0
    M4 = M_from_Ar(ratio, GH, True); g4 = 1 + (GH - 1) / 2 * M4 * M4
    T4 = Tt3 / g4; p4 = pt3 / g4 ** (GH / (GH - 1)); V4 = M4 * math.sqrt(GH * R * T4)
    F = m3 * V4 - m * V0 + (p4 - p0) * A4; mf = m * f
    Veff = F / m + V0   # effective exhaust speed (includes pressure thrust); fuel mass neglected in the jet power, so propulsive efficiency <= 100 %
    dke = m * (Veff ** 2 - V0 ** 2) / 2
    eth = dke / (mf * LHV) if mf > 0 else 0; epr = F * V0 / dke if dke > 0 else 0
    F0 = p2 * A2 * (1 + GC * M2 * M2) + p2 * (A3 - A2); q = .5 * p0 / (R * T0) * V0 * V0
    err = dict(mass=abs(p4 / (R * T4) * V4 * A4 - m3) / m3, energy=abs(CPH * T4 + V4 ** 2 / 2 - CPH * Tt3) / (CPH * Tt3), mom=abs(p3 * A3 * (1 + GH * M3 * M3) - F0) / F0)
    if q > Q_MAX: flags.append("Dynamic pressure %.0f kPa exceeds the %.0f kPa structural limit" % (q / 1e3, Q_MAX / 1e3))
    if Tt0 > TMAX: flags.append("Inlet stagnation temperature %.0f K: ideal-gas model invalid (dissociation)" % Tt0)
    if p2 > P_MAX: flags.append("Combustor pressure %.1f MPa exceeds the structural limit" % (p2 / 1e6))
    if P['mode'] == 'ram' and M0 < 1.5: flags.append("Below ramjet operating range (Mach < 1.5): little ram compression")
    if P['mode'] == 'scram' and M0 < 4: flags.append("Below scramjet operating range (Mach < 4)")
    if F < 0: flags.append("Negative net engine thrust (the engine produces drag)")
    return dict(F=F, V0=V0, M0=M0, m=m, mf=mf, f=f, etac=etac, eth=eth, epr=epr, eov=eth * epr, M4=M4, V4=V4,
                Isp=F / (mf * G0) if mf > 0 else 0, flags=flags, beta=betas, nshock=nshock, Tt3=Tt3, err=err, q=q, M3=M3, Qfuel=mf * LHV, dke=dke,
                st=[("0 Freestream", M0, T0, p0, V0), ("1 Inlet entry", M1, T1, p1, V1), ("2 Comb. in", M2, T2, p2, V2),
                    ("3 Comb. out", M3, T3, p3, V3), ("4 Nozzle exit", M4, T4, p4, V4)])

def drag(P, V0):  # level flight (lift = weight), parabolic polar
    q = .5 * P['p0'] / (R * P['T0']) * V0 * V0
    return q * S_REF * CD0 + K_IND * WEIGHT ** 2 / (q * S_REF)

def net(P):
    r = engine(P); return r['F'] - drag(P, r['V0']), r

def eq_mach(P, h, mode):  # highest Mach where thrust >= drag (steady-flight balance)
    T0, p0 = atm(h); last = None
    for M in np.arange(1.5 if mode == 'ram' else 3.0, 10 if mode == 'ram' else 14, .25):
        if net(dict(P, M0=M, T0=T0, p0=p0, etac=.95, window=False))[0] > 0: last = M
    return last

def save_score(name, score, lower=False):
    try: d = json.load(open(SCORES))
    except Exception: d = {}
    d[name] = min(d.get(name, 1e18), score) if lower else max(d.get(name, 0), score); json.dump(d, open(SCORES, "w"), indent=1); return d[name]

def rate(x, lo, hi): return "good" if x >= hi else "fair" if x >= lo else "poor"

def report(r, P, target=""):
    e = r['err']; mx = max(e.values()); fl = r['flags']; bad = any(k in f for f in fl for k in ("CHOKING", "UNSTART", "Detached", "choked"))
    marg = abs(1 - r['M3']); stab = "UNSTABLE" if bad else "MARGINAL" if marg < .1 else "STABLE"
    tsfc = r['mf'] / r['F'] * 3600 if r['F'] > 0 else float('nan'); ok = not fl and mx < .01
    L = ["Status: " + ("all checks passed" if ok else "attention needed")]
    if target: L.append(target)
    L.append("Thermodynamic efficiency: thermal %.1f %% (%s), propulsive %.1f %%, overall %.1f %%." % (r['eth'] * 100, rate(r['eth'] * 100, 20, 35), r['epr'] * 100, r['eov'] * 100))
    L.append("Energy use: fuel power %.1f MW, TSFC %.3f kg/(N h); operating time (endurance) on 100 kg of fuel: %.0f s." % (r['Qfuel'] / 1e6, tsfc, 100 / r['mf'] if r['mf'] > 0 else 0))
    L.append("Stability: %s. Combustor Mach %.2f (margin from choking %.2f)." % (stab, r['M3'], marg))
    L.append("Conservation errors: mass %.2g %%, energy %.2g %%, momentum %.2g %%: %s." % (e['mass'] * 100, e['energy'] * 100, e['mom'] * 100, "PASS" if mx < .01 else "CHECK"))
    L.append("Operating limits: " + ("all within limits." if not fl else "%d warning(s) shown above." % len(fl)))
    return "\n\n".join(L)

PINFO = {
 'alt': ("Altitude (km)", "Climbing lowers ambient pressure and density, so air flow, thrust and fuel flow fall roughly in proportion to density while efficiencies change little. Drag falls too, and combustion gets harder at low pressure."),
 'M0': ("Flight Mach", "Higher Mach raises ram compression and stagnation temperature (Tt0 = T0 (1 + 0.2 M^2)). Thrust and thermal efficiency rise with the cycle pressure ratio until shock losses and the temperature limit dominate, and less heat can be added before Tt3 hits its limit.|Higher Mach raises ram compression and stagnation temperature. Scramjet thrust is a small difference between large momentum terms, so it needs high Mach and low shock losses to be positive; a hotter Tt0 leaves less room for heat addition."),
 'T0': ("Ambient temperature (K)", "Hotter air raises the speed of sound (the same speed is a lower Mach) and every temperature in the cycle. With less compression and less room for heat addition, thermal efficiency and thrust usually drop."),
 'p0': ("Ambient pressure (Pa)", "Air mass flow and every pressure scale with p0, so thrust and fuel flow scale about proportionally while efficiencies barely change."),
 'th': ("Total ramp angle (deg)", "More turning gives stronger oblique shocks: higher static pressure and temperature entering the engine, but lower total-pressure recovery and lower Mach. Too much turning detaches the shock."),
 'nr': ("Number of ramps", "Splitting the same turning over more ramps gives several weak shocks that lose less total pressure than one strong shock, so thrust and efficiency improve slightly."),
 'A1': ("Inlet area A1 (m^2)", "A1 sets the captured air mass flow. Thrust, fuel flow and fuel power scale with it, while efficiencies and Mach numbers stay about the same."),
 'A2': ("A2 inlet exit area (m^2)", "A2 sets the diffuser area ratio. A bigger A2 slows the flow more, giving a lower combustor Mach and higher pressure, which allows more heat before choking.|A smaller A2 compresses the supersonic flow: higher p2 and T2 but lower M2. Too small chokes the inlet or unstarts it."),
 'r2': ("A2/A1", None), 'A3': ("A3 combustor exit area (m^2)", "Widening the combustor relieves the flow as heat is added and delays thermal choking. A narrow or constant-area duct drives the Mach number toward 1 (choke) as fuel is added."),
 'r3': ("A3/A2", None), 'A4': ("A4 nozzle exit area (m^2)", "A larger exit expands the exhaust more: lower exit pressure and temperature, higher exit velocity and more thrust, until the jet is over-expanded (exit pressure below ambient), which wastes thrust."),
 'r4': ("A4/A3", None),
 'phi': ("Equivalence ratio phi", "More fuel adds heat: Tt3 and exit velocity rise, so thrust and fuel flow rise. Thermal efficiency tends to fall, the combustor moves toward thermal choking, and above the dissociation cap extra fuel is wasted."),
 'etac': ("Combustion efficiency", "A higher combustion efficiency releases more of the fuel's chemical energy for the same fuel flow: higher Tt3, exit velocity, thrust and thermal efficiency."),
 'fuel': ("Fuel", "Fuel sets the heating value and the stoichiometric fuel-air ratio. Hydrogen releases about 2.5 times more energy per kg than hydrocarbons, so it needs far less fuel mass for the same heat addition."),
 'ratio': ("Area input mode", "Switching between areas and ratios does not change the engine. With ratios, changing A1 scales the whole engine and keeps its shape.")}
PINFO['V0'] = ("Flight velocity (m/s)", PINFO['M0'][1]); PINFO['r2'] = ("A2/A1", PINFO['A2'][1]); PINFO['r3'] = ("A3/A2", PINFO['A3'][1]); PINFO['r4'] = ("A4/A3", PINFO['A4'][1])

DEF = {'ram': dict(alt=15, M0=3.0, A1=.25, A2=.625, A3=.625, A4=1.25, r2=2.5, r3=1.0, r4=2.0, th=12, nr=2, phi=.6),
       'scram': dict(alt=28, M0=7.0, A1=.25, A2=.175, A3=.315, A4=.79, r2=.7, r3=1.8, r4=2.5, th=14, nr=3, phi=.25)}

LTOT = 3.0; PASS_S = 6.0; UB = [0, .10, .38, .66, .92, 1.0]   # assumed engine length (m); seconds per animated pass; station positions (fraction of length)

def shock_states(P):
    M, T, p = P['M0'], P['T0'], P['p0']; out = [(M, T, p)]; n = max(1, int(P['nr'])); th = P['theta'] / n; done = False
    if M > 1.05 and th > 0:
        for _ in range(n):
            o = oblique(M, th, GC) if M > 1.02 else None
            if o is None: M, pr, tr = normal(M, GC); T *= tr; p *= pr; out.append((M, T, p)); done = True; break
            M, pr, tr, b = o; p *= pr; T *= tr; out.append((M, T, p))
    if P['mode'] == 'ram' and M > 1 and not done: M, pr, tr = normal(M, GC); T *= tr; p *= pr; out.append((M, T, p))
    return out

def profile(P, r):
    """State of a fluid parcel along the engine: arrays of position u, flow time t (ms), p, T, V, M."""
    st = r['st']; A1, A2, A3, A4 = P['A']; pts = []; sh = shock_states(P); a0 = lambda T: math.sqrt(GC * R * T)
    M, T, p = sh[0]; pts.append((0, T, p, M * a0(T)))
    for k in range(1, len(sh)):
        u = .02 + .016 * (k - 1); M_, T_, p_ = sh[k - 1]; M, T, p = sh[k]; pts.append((u, T_, p_, M_ * a0(T_))); pts.append((u, T, p, M * a0(T)))
    M1, T1, p1, V1 = st[1][1], st[1][2], st[1][3], st[1][4]; pts.append((.10, T1, p1, V1)); Tt0 = T1 * (1 + .2 * M1 * M1); pt1 = p1 * (1 + .2 * M1 * M1) ** 3.5
    for u in np.linspace(.10, .38, 60)[1:]:   # diffuser: isentropic, linear area change A1 -> A2
        A = A1 + (A2 - A1) * (u - .10) / .28; M = M_from_Ar(max(Ar(M1, GC) * A / A1, 1.0), GC, M1 > 1); g = 1 + .2 * M * M; T = Tt0 / g
        pts.append((u, T, pt1 / g ** 3.5, M * math.sqrt(GC * R * T)))
    T2, p2, V2, T3, p3, V3 = st[2][2], st[2][3], st[2][4], st[3][2], st[3][3], st[3][4]
    for u in np.linspace(.38, .66, 50)[1:]:   # combustor: smooth interpolation (heat release spread over the duct)
        w = (u - .38) / .28; w = w * w * (3 - 2 * w); pts.append((u, T2 * (T3 / T2) ** w, p2 * (p3 / p2) ** w, V2 * (V3 / V2) ** w))
    M3 = st[3][1]; Tt3 = r['Tt3']; pt3 = p3 * (1 + (GH - 1) / 2 * M3 * M3) ** (GH / (GH - 1)); As = A3 / Ar(M3, GH) if M3 < 1 else None
    for u in np.linspace(.66, .92, 60)[1:]:   # nozzle: isentropic (converging to a throat first when entry is subsonic)
        f = (u - .66) / .26
        if As is not None:
            Ast = min(As, max(A4, 1e-9)); A = A3 + (Ast - A3) * f / .4 if f < .4 else Ast + (A4 - Ast) * (f - .4) / .6; ratio = A / Ast; sup = f >= .4
        else: A = A3 + (A4 - A3) * f; ratio = Ar(M3, GH) * A / A3; sup = True
        M = M_from_Ar(max(ratio, 1.0), GH, sup); g = 1 + (GH - 1) / 2 * M * M; T = Tt3 / g; pts.append((u, T, pt3 / g ** (GH / (GH - 1)), M * math.sqrt(GH * R * T)))
    pts.append((1.0, st[4][2], st[4][3], st[4][4]))
    u, T, p, V = np.array(pts).T; t = np.zeros(len(u))
    for i in range(1, len(u)): t[i] = t[i - 1] + (u[i] - u[i - 1]) * LTOT / (.5 * (V[i] + V[i - 1])) * 1e3
    M = V / np.sqrt(np.where(u <= .38, GC, GH) * R * T)
    return dict(u=u, t=t, T=T, p=p, V=V, M=M, tot=float(t[-1]), ts=[float(np.interp(b, u, t)) for b in UB[:5]])

def card(parent):
    f = ttk.Frame(parent); t = tk.Text(f, wrap='word', height=9, width=22, bg='#fff', fg=INK, relief='flat', padx=8, pady=6, font=('TkDefaultFont', 9)); sb = ttk.Scrollbar(f, command=t.yview)
    t.configure(yscrollcommand=sb.set, state='disabled'); sb.pack(side='right', fill='y'); t.pack(side='left', fill='both', expand=True); return f, t

def put(t, text): t.config(state='normal'); t.delete('1.0', 'end'); t.insert('1.0', text); t.config(state='disabled')

def tcol(T):
    u = min(max((T - 200) / 2800, 0), 1)
    return '#%02x%02x%02x' % (int(255 * u), int(130 * (1 - abs(2 * u - 1))), int(255 * (1 - u)))

# ---------------------------------------------------------------- run log (feeds the Report tab)
def metrics_of(r):
    return dict(F=r['F'] / 1e3, eth=r['eth'] * 100, epr=r['epr'] * 100, eov=r['eov'] * 100, Isp=r['Isp'], mf=r['mf'], m=r['m'],
                tsfc=r['mf'] / r['F'] * 3600 if r['F'] > 0 else float('nan'), M3=r['M3'], Tt3=r['Tt3'], V4=r['V4'])

def differs(a, b):
    try: return abs(float(a) - float(b)) > 1e-6 * max(1.0, abs(float(a)))
    except (TypeError, ValueError): return a != b

def label_of(k): return PINFO[k][0] if k in PINFO else VARS[k][0] if k in VARS else {'kind': "Engine type"}.get(k, k)

def fmt_changes(prev, vals):
    ks = [k for k in vals if k != '_id' and k in prev and differs(prev[k], vals[k])]
    if 'alt' in ks: ks = [k for k in ks if k not in ('T0', 'p0')]
    ks = [k for k in ks if k != 'V0']; f = lambda x: "%.3g" % x if isinstance(x, float) else str(x)
    out = ["%s %s -> %s" % (label_of(k), f(prev[k]), f(vals[k])) for k in ks[:6]]
    return ("; ".join(out) + ("; +%d more" % (len(ks) - 6) if len(ks) > 6 else "")) if ks else ""

def run_text(e):
    P, r, m = e['P'], e['r'], e['m']
    return "\n".join(["RUN #%d   %s   %s" % (e['n'], e['t'], e['src']), "Changed: " + e['changes'], "", "INPUTS",
        "  Flight: Mach %.2f, altitude %.1f km (T %.0f K, p %.0f Pa)" % (P['M0'], e['alt'], P['T0'], P['p0']), "  Inlet: ramp angle %.1f deg over %d ramp(s)" % (P['theta'], P['nr']),
        "  Areas (m2): A1 %.3f, A2 %.3f, A3 %.3f, A4 %.3f" % tuple(P['A']), "  Fuel: %s, phi %.2f, combustion efficiency %.2f" % (P['fuel'], P['phi'], P['etac']), "", "OUTPUTS",
        "  Thrust %.2f kN   Isp %.0f s   TSFC %.3f kg/(N h)" % (m['F'], m['Isp'], m['tsfc']), "  Thermal %.1f %%   Propulsive %.1f %%   Overall %.1f %%" % (m['eth'], m['epr'], m['eov']),
        "  Air flow %.2f kg/s   Fuel flow %.3f kg/s   Exit velocity %.0f m/s   Tt3 %.0f K" % (m['m'], m['mf'], m['V4'], m['Tt3']), "", "PERFORMANCE FEEDBACK", report(r, P)])

class Reporter:
    """Logs a run whenever the user stops changing a page's variables for about a second."""
    def __init__(s): s.runs = []; s.last = {}; s.jobs = {}; s.fns = {}; s.auto = True; s.listeners = []
    def touch(s, key, fn):
        root = APP.get('root'); s.fns[key] = fn
        if root is None: return
        if key in s.jobs: root.after_cancel(s.jobs[key])
        s.jobs[key] = root.after(1100, lambda: s.fire(key))
    def fire(s, key, force=False):
        s.jobs.pop(key, None)
        if not s.auto and not force: return
        try: d = s.fns[key]()
        except Exception: return
        if not d or d.get('r') is None: return
        prev = s.last.get(key); vals = d['vals']
        if prev is None: txt = "baseline (starting design)"
        elif prev.get('_id') != vals.get('_id'): txt = "new challenge"
        else:
            txt = fmt_changes(prev, vals)
            if not txt and not force: return
            txt = "manual capture" + (": " + txt if txt else "") if force else txt
        s.last[key] = dict(vals); e = dict(n=len(s.runs) + 1, t=time.strftime('%H:%M:%S'), key=key, src=d['src'], changes=txt, P=d['P'], r=d['r'], alt=d.get('alt', 0), m=metrics_of(d['r']))
        e['text'] = run_text(e); s.runs.append(e)
        for cb in s.listeners: cb(e)
    def capture_now(s):
        for k in list(s.fns): s.fire(k, True)
    def clear(s):
        s.runs.clear(); s.last.clear()
        for k in list(s.fns): s.fire(k)

REPORT = Reporter()

# ---------------------------------------------------------------- engine panel
class EngineFrame(ttk.Frame):
    def __init__(s, master, mode):
        super().__init__(master); s.mode = mode; s.lock = False; s.job = None; s.res = None; s.msg = ""; s.rows = {}; s.lk = None; s.lt = 0; s.base = None; s.cur = None; s.target = ""; s.topic = mode; s.P = None; s.prof = None; s.tau = 0.0; s.pi = 0; s.pt = time.time(); s.nf = 0; s.lines = []
        s.v = {}; d = DEF[mode]
        for k, x in d.items(): s.v[k] = tk.DoubleVar(value=x)
        T0, p0 = atm(d['alt'] * 1000); s.v['T0'] = tk.DoubleVar(value=T0); s.v['p0'] = tk.DoubleVar(value=p0)
        s.v['V0'] = tk.DoubleVar(value=d['M0'] * math.sqrt(GC * R * T0)); s.v['etac'] = tk.DoubleVar(value=.95)
        s.isa = tk.BooleanVar(value=True); s.ratio = tk.BooleanVar(value=False); s.fuel = tk.StringVar(value="Hydrogen")
        s.top = ttk.Frame(s); s.top.grid(row=0, column=0, columnspan=2, sticky='ew', padx=6, pady=4)
        Btn(s.top, text="Modeling assumptions", style='Ghost.TButton', command=lambda: show_assump(s.topic)).pack(side='right')
        s.ttl = ttk.Label(s.top, text="Ramjet sandbox" if mode == 'ram' else "Scramjet sandbox", font=('TkDefaultFont', 16, 'bold')); s.ttl.pack(side='left', padx=(2, 16))
        box = ttk.Frame(s); box.grid(row=1, column=0, sticky='ns', padx=4); lc = tk.Canvas(box, width=S(335), highlightthickness=0, bg=BG)
        sb = ttk.Scrollbar(box, orient='vertical', command=lc.yview); lc.configure(yscrollcommand=sb.set); sb.pack(side='right', fill='y'); lc.pack(side='left', fill='both', expand=True)
        L = ttk.Frame(lc); lc.create_window((0, 0), window=L, anchor='nw'); L.bind('<Configure>', lambda e: lc.configure(scrollregion=lc.bbox('all'), width=max(L.winfo_reqwidth(), S(300))))
        wheel = lambda e: lc.yview_scroll(-1 if (e.delta > 0 or e.num == 4) else 1, 'units')   # the controls scroll when the window is short
        L.bind('<Enter>', lambda e: [lc.bind_all(ev, wheel) for ev in ('<MouseWheel>', '<Button-4>', '<Button-5>')]); L.bind('<Leave>', lambda e: [lc.unbind_all(ev) for ev in ('<MouseWheel>', '<Button-4>', '<Button-5>')])
        Rt = ttk.Frame(s); Rt.grid(row=1, column=1, sticky='nsew'); s.columnconfigure(1, weight=1); s.rowconfigure(1, weight=1)
        fs = ttk.LabelFrame(L, text="Freestream"); fs.pack(fill='x'); s.fs = fs
        ttk.Checkbutton(fs, text="Use standard atmosphere (altitude)", variable=s.isa).grid(sticky='w')
        s.sl(fs, "Altitude km", 'alt', 0, 60, "{:.1f}"); s.sl(fs, "Mach", 'M0', .3, 12, "{:.2f}")
        s.sl(fs, "Velocity m/s", 'V0', 100, 4000, "{:.0f}"); s.sl(fs, "Temp K", 'T0', 180, 320, "{:.0f}")
        s.sl(fs, "Pressure Pa", 'p0', 200, 101325, "{:.0f}")
        fi = ttk.LabelFrame(L, text="Inlet shocks"); fi.pack(fill='x')
        s.sl(fi, "Total ramp angle", 'th', 0, 25, "{:.1f}°"); s.sl(fi, "Number of ramps", 'nr', 1, 3, "{:.0f}")
        fa = ttk.LabelFrame(L, text="Areas (m²)"); fa.pack(fill='x'); s.fa = fa
        ttk.Checkbutton(fa, text="Use area RATIOS instead of areas", variable=s.ratio, command=s.tog).grid(sticky='w')
        s.sl(fa, "A1 inlet entry", 'A1', .05, 1, "{:.3f}")
        s.sl(fa, "A2 inlet exit/comb in", 'A2', .03, 2, "{:.3f}"); s.sl(fa, "A3 combustor exit", 'A3', .03, 2, "{:.3f}")
        s.sl(fa, "A4 nozzle exit", 'A4', .03, 4, "{:.3f}")
        s.sl(fa, "A2/A1", 'r2', .3, 3.5, "{:.2f}"); s.sl(fa, "A3/A2", 'r3', .5, 3, "{:.2f}"); s.sl(fa, "A4/A3", 'r4', .5, 6, "{:.2f}")
        for k in ('r2', 'r3', 'r4'): s.rows[k].grid_remove()
        fu = ttk.LabelFrame(L, text="Fuel / combustor"); fu.pack(fill='x'); s.fu = fu
        cb = ttk.Combobox(fu, textvariable=s.fuel, values=list(FUELS), state='readonly'); cb.grid(sticky='ew')
        cb.bind("<<ComboboxSelected>>", lambda e: (s.mark('fuel'), s.sched()))
        s.sl(fu, "Equiv. ratio φ", 'phi', .02, 1.2, "{:.2f}"); s.sl(fu, "Comb. efficiency", 'etac', .5, 1, "{:.2f}")
        k = ttk.Frame(Rt); k.pack(fill='x', pady=(0, 6)); s.kpi = {}
        for key, cap, col in (('F', 'Thrust', ACC), ('eth', 'Thermal efficiency', '#16a34a'), ('Isp', 'Specific impulse', '#9333ea'), ('mf', 'Fuel flow', '#f08c00')): s.kpi[key] = Stat(k, cap, col); s.kpi[key].pack(side='left', expand=True, fill='x', padx=3)
        s.cv = tk.Canvas(Rt, height=S(210), bg='#0f1b2d', highlightthickness=0); s.cv.pack(fill='x')
        s.fig = Figure(figsize=(7, 3), dpi=90, facecolor=BG); s.fc = FigureCanvasTkAgg(s.fig, Rt)
        s.warn = tk.Label(Rt, justify='left', anchor='w', bg=BG, fg='#c2410c', wraplength=900); s.warn.pack(fill='x', before=s.cv)
        bt = ttk.Frame(Rt); bt.pack(side='bottom', fill='x', pady=(6, 0))
        for i, w_ in enumerate((3, 3, 4)): bt.columnconfigure(i, weight=w_)   # the cards shrink gracefully instead of forcing the page wider
        c1 = ttk.LabelFrame(bt, text="Stations"); c1.grid(row=0, column=0, sticky='nsew', padx=3)
        s.tv = ttk.Treeview(c1, columns=('M', 'T', 'p', 'V'), height=5)
        for col, txt, w in (('#0', 'Station', 86), ('M', 'Mach', 40), ('T', 'T (K)', 44), ('p', 'p (Pa)', 58), ('V', 'V (m/s)', 48)): s.tv.heading(col, text=txt); s.tv.column(col, width=S(w), minwidth=S(30), anchor='w' if col == '#0' else 'e')
        s.tv.pack(fill='both', expand=True)
        c2 = ttk.LabelFrame(bt, text="What changed?"); c2.grid(row=0, column=1, sticky='nsew', padx=3)
        c3 = ttk.LabelFrame(bt, text="Performance feedback"); c3.grid(row=0, column=2, sticky='nsew', padx=3)
        f2, s.exp = card(c2); f2.pack(fill='both', expand=True); f3, s.perf = card(c3); f3.pack(fill='both', expand=True)
        put(s.exp, "Move any slider to see why the outputs change.")
        s.fc.get_tk_widget().pack(fill='both', expand=True)   # packed last so the cards above always stay visible
        Rt.bind('<Configure>', lambda e: s.warn.config(wraplength=max(e.width - 20, 200)))
        s.parts = [(random.random(), random.uniform(-.9, .9)) for _ in range(140)]; s.parts = [list(q) for q in s.parts]
        s.lk = None; s.base = None; s.update(); s.anim()
    def sl(s, parent, text, key, lo, hi, fmt):
        f = ttk.Frame(parent); f.grid(row=parent.grid_size()[1], column=0, sticky='ew'); parent.columnconfigure(0, weight=1)
        ttk.Label(f, text=text, width=19).pack(side='left'); lab = ttk.Label(f, width=8); lab.pack(side='right')
        ttk.Scale(f, from_=lo, to=hi, variable=s.v[key]).pack(side='left', fill='x', expand=True)
        s.v[key].trace_add('write', lambda *a: lab.config(text=fmt.format(s.v[key].get())))
        s.v[key].trace_add('write', lambda *a, k=key: s.chg(k)); s.v[key].set(s.v[key].get()); s.rows[key] = f
    def chg(s, k):
        if s.lock: return
        s.mark(k); s.lock = True; v = s.v
        try:
            if k == 'alt' and s.isa.get(): T, p = atm(v['alt'].get() * 1000); v['T0'].set(T); v['p0'].set(p)
            if k in ('T0', 'p0'): s.isa.set(False)
            a0 = math.sqrt(GC * R * v['T0'].get())
            if k == 'V0': v['M0'].set(v['V0'].get() / a0)
            else: v['V0'].set(v['M0'].get() * a0)
        finally: s.lock = False
        s.sched()
    def tog(s):
        s.mark('ratio'); v = s.v; s.lock = True
        if s.ratio.get():
            v['r2'].set(v['A2'].get() / v['A1'].get()); v['r3'].set(v['A3'].get() / v['A2'].get()); v['r4'].set(v['A4'].get() / v['A3'].get())
            for k in ('A2', 'A3', 'A4'): s.rows[k].grid_remove()
            for k in ('r2', 'r3', 'r4'): s.rows[k].grid()
        else:
            A2 = v['A1'].get() * v['r2'].get(); A3 = A2 * v['r3'].get(); v['A2'].set(A2); v['A3'].set(A3); v['A4'].set(A3 * v['r4'].get())
            for k in ('r2', 'r3', 'r4'): s.rows[k].grid_remove()
            for k in ('A2', 'A3', 'A4'): s.rows[k].grid()
        s.lock = False; s.sched()
    def sched(s):
        if s.job is None: s.job = s.after(70, s.update)
    def getP(s):
        g = lambda k: s.v[k].get(); A1 = g('A1')
        if s.ratio.get(): A2 = A1 * g('r2'); A3 = A2 * g('r3'); A4 = A3 * g('r4')
        else: A2, A3, A4 = g('A2'), g('A3'), g('A4')
        return dict(mode=s.mode, M0=g('M0'), T0=g('T0'), p0=g('p0'), A=(A1, A2, A3, A4), theta=g('th'),
                    nr=round(g('nr')), phi=g('phi'), fuel=s.fuel.get(), etac=g('etac'))
    def override(s, P): return P
    def snapshot(s): v = s.vals(); return dict(src=("Ramjet" if s.mode == 'ram' else "Scramjet") + " sandbox", vals=v, P=s.P, r=s.res, alt=v['alt'])
    def update(s):
        s.job = None; s.msg = ""
        try:
            P = s.override(s.getP()); r = engine(P); s.res = r; s.P = P; s.show(r); s.explain(r); s.plots(r); REPORT.touch('Ramjet' if s.mode == 'ram' else 'Scramjet', s.snapshot)
        except Exception as e: s.warn.config(text="Error: %s" % e)
    def mark(s, k):
        now = time.time()
        if k != s.lk or now - s.lt > 1.2: s.base = s.cur
        s.lk = k; s.lt = now
    def vals(s): d = {k: v.get() for k, v in s.v.items()}; d['fuel'] = s.fuel.get(); d['ratio'] = s.ratio.get(); return d
    def explain(s, r):
        now = s.vals(); cur = (r, now)
        if s.lk and s.base and s.lk in PINFO:
            r0, v0 = s.base; k = s.lk; lab, txt = PINFO[k]; a, b = v0[k], now[k]; txt = txt.split('|')[0 if s.mode == 'ram' else -1]
            if a == b: put(s.exp, "Move a slider to see how the outputs respond.")
            else:
                pc = lambda x, y: (" (%+.0f%%)" % ((y - x) / abs(x) * 100)) if abs(x) > 1e-9 else ""
                ch = "from %s to %s" % (a, b) if k in ('fuel', 'ratio') else "from %.3g to %.3g" % (a, b)
                put(s.exp, ("You changed %s %s.\n\n%s\n\nResult:\nThrust %.1f -> %.1f kN%s\nThermal eff. %.1f -> %.1f %%\nFuel flow %.3f -> %.3f kg/s\nIsp %.0f -> %.0f s\nCombustor Mach %.2f -> %.2f") % (
                    lab, ch, txt, r0['F'] / 1e3, r['F'] / 1e3, pc(r0['F'], r['F']), r0['eth'] * 100, r['eth'] * 100, r0['mf'], r['mf'], r0['Isp'], r['Isp'], r0['M3'], r['M3']))
        s.cur = cur
    def show(s, r):
        s.kpi['F'].set("%.2f" % (r['F'] / 1e3), "kN", "%.0f N s per kg of air" % (r['F'] / r['m'])); s.kpi['eth'].set("%.1f" % (r['eth'] * 100), "%", "propulsive %.0f %% | overall %.0f %%" % (r['epr'] * 100, r['eov'] * 100))
        s.kpi['Isp'].set("%.0f" % r['Isp'], "s", "TSFC %.3f kg/(N h)" % (r['mf'] / r['F'] * 3600 if r['F'] > 0 else float('nan'))); s.kpi['mf'].set("%.3f" % r['mf'], "kg/s", "%.1f MW fuel power" % (r['Qfuel'] / 1e6))
        s.tv.delete(*s.tv.get_children())
        for n, M, T, p, V in r['st']: s.tv.insert('', 'end', text=n, values=("%.2f" % M, "%.0f" % T, "%.0f" % p, "%.0f" % V))
        put(s.perf, report(r, s.P, s.target) + (("\n\n" + s.msg) if s.msg else ""))
        s.warn.config(text="\n".join("Heads up: " + f for f in r['flags']))
    def plots(s, r):   # animated time plots of a fluid parcel travelling through the engine
        pr = s.prof = profile(s.P, r); s.fig.clear(); s.lines = []; axs = s.fig.subplots(1, 3)
        for ax, (k, ttl, sc, lg, col) in zip(axs, (('p', "Pressure (kPa)", 1e-3, True, '#3d7be0'), ('T', "Temperature (K)", 1, False, '#e0533d'), ('V', "Velocity (m/s)", 1, False, '#16a34a'))):
            y = pr[k] * sc; ax.plot(pr['t'], y, color='#d5ddeb', lw=1.5); tr, = ax.plot([], [], color=col, lw=2.2); mk, = ax.plot([], [], 'o', color='#111', ms=6)
            for ts, n in zip(pr['ts'], '01234'): ax.axvline(ts, color='#9aa8c4', ls=':', lw=.8); ax.text(ts, .97, n, transform=ax.get_xaxis_transform(), fontsize=7, ha='center', va='top', color='#6b7a99')
            if lg: ax.set_yscale('log')
            ax.set_title(ttl, fontsize=9); ax.set_xlabel("flow time (ms), slow motion" if k == 'T' else "flow time (ms)", fontsize=8); ax.tick_params(labelsize=7); ax.grid(alpha=.3); ax.set_facecolor('#fff'); ax.set_xlim(0, pr['tot'])
            s.lines.append((tr, mk, y))
        s.fig.tight_layout(); s.fc.draw_idle()
    def pstep(s):
        pr = s.prof; now = time.time(); dt = min(now - s.pt, .1); s.pt = now; tot = pr['tot']; s.tau = (s.tau + dt / PASS_S * tot) % (tot * 1.15)
        i = min(int(np.searchsorted(pr['t'], min(s.tau, tot))), len(pr['t']) - 1); s.pi = i
        for tr, mk, y in s.lines: tr.set_data(pr['t'][:i + 1], y[:i + 1]); mk.set_data([pr['t'][i]], [y[i]])
        s.nf += 1
        if s.nf % 2 == 0: s.fc.draw_idle()
    def anim(s):
        r = s.res
        if r and s.winfo_viewable():
            mark = None
            if s.prof is not None:
                s.pstep(); pr = s.prof; i = s.pi; mark = (pr['u'][i], "parcel: M %.2f  T %.0f K  p %.1f kPa  V %.0f m/s" % (pr['M'][i], pr['T'][i], pr['p'][i] / 1e3, pr['V'][i]))
            draw_engine(s.cv, r, s.P, s.parts, mark, "RAMJET" if s.mode == 'ram' else "SCRAMJET")
        s.after(40, s.anim)

def draw_engine(c, r, P, parts, mark=None, title=""):
    """Draws the engine in a fixed-aspect box centred in the canvas, so resizing the window never stretches it."""
    c.delete('all'); W = c.winfo_width() or 700; H = c.winfo_height() or 210; LW, LH = 840.0, 190.0; k = max(min(W / LW, H / LH), .2); ox = (W - LW * k) / 2; cy = H / 2
    X = lambda u: ox + u * LW * k; A = P['A']; Am = max(A); xs = [0, .10, .38, .66, .92, 1.0]; rad = [(.4 * LH * math.sqrt(a / Am) + 4) * k for a in (A[0], A[0], A[1], A[2], A[3], A[3])]
    st = r['st']; Vs = [st[0][4], st[1][4], st[2][4], st[3][4], st[4][4], st[4][4]]; Ts = [st[0][2], st[1][2], st[2][2], st[3][2], st[4][2], st[4][2]]
    top = [(X(x), cy - q) for x, q in zip(xs[1:5], rad[1:5])]; bot = [(x, 2 * cy - y) for x, y in top]
    c.create_polygon(top + bot[::-1], fill='#162033', outline='#6af', width=2)
    c.create_line(X(0), cy - rad[0], X(.10), cy - rad[0], fill='#456', dash=(3, 3)); c.create_line(X(0), cy + rad[0], X(.10), cy + rad[0], fill='#456', dash=(3, 3))
    for j, b in enumerate(r['beta']):
        x0 = X(.02 + .016 * j); x1 = min(x0 + rad[0] / math.tan(b), X(.38)); c.create_line(x0, cy, x1, cy - (x1 - x0) * math.tan(b), fill='#ff0', width=2)
    if r['nshock']: xn = X(.02 + .016 * len(r['beta'])); c.create_line(xn, cy - rad[0], xn, cy + rad[0], fill='#f44', width=3, dash=(5, 3))
    ph = min(P['phi'], 1.2) / 1.2
    for i in range(6): c.create_oval(X(.42 + i * .035), cy - (8 + 18 * ph) * k, X(.46 + i * .035), cy + (8 + 18 * ph) * k, fill='#fa3' if i % 2 else '#f60', outline='', stipple='gray50')
    pr_ = max(1.6, 2 * k)
    for q in parts:
        V = np.interp(q[0], xs, Vs); q[0] += .00012 * V * (.6 + .4 * (V > 0)) * .6 + .002
        if q[0] > 1: q[0] = 0; q[1] = random.uniform(-.9, .9)
        x = X(q[0]); y = cy + q[1] * np.interp(q[0], xs, rad); c.create_oval(x - pr_, y - pr_, x + pr_, y + pr_, fill=tcol(np.interp(q[0], xs, Ts)), outline='')
    if mark:   # the tracked fluid parcel, synchronised with the time plots
        x = X(mark[0]); rr = max(5, 7 * k); c.create_oval(x - rr, cy - rr, x + rr, cy + rr, outline='#fff', width=2); c.create_oval(x - 2, cy - 2, x + 2, cy + 2, fill='#fff', outline='')
        c.create_text(W - 8, 8, anchor='ne', fill='#fff', font=('Consolas', 9), text=mark[1])
    for i, (n, M, T, p, V) in enumerate(st): c.create_text(X([.04, .23, .5, .78, .96][i]), H - 8, text="%s M=%.2f" % (n[0], M), fill='#8cf', font=('Consolas', 8))
    c.create_text(8, 8, anchor='nw', fill='#8cf', font=('Consolas', 9), text="%s  (yellow = oblique, red = normal shock)" % title)

# ---------------------------------------------------------------- Maximizing the Inlet: target challenges (one tab per mission)
class Stat(tk.Frame):
    """Sleek output tile: thin accent line, small caption, large value with a lighter unit and a one-line note."""
    def __init__(s, parent, caption, accent=ACC, big=18):
        super().__init__(parent, bg='#fff', highlightbackground=LINE, highlightcolor=LINE, highlightthickness=1); tk.Frame(s, bg=accent, height=3).pack(fill='x')
        s.cap = tk.Label(s, text=caption.upper(), bg='#fff', fg=MUTED, font=('TkDefaultFont', 8, 'bold'), anchor='w'); s.cap.pack(fill='x', padx=12, pady=(8, 0))
        row = tk.Frame(s, bg='#fff'); row.pack(fill='x', padx=12); s.val = tk.Label(row, text="-", bg='#fff', fg=INK, font=('TkDefaultFont', big, 'bold')); s.val.pack(side='left')
        s.unit = tk.Label(row, text="", bg='#fff', fg=MUTED, font=('TkDefaultFont', 10)); s.unit.pack(side='left', anchor='s', padx=(4, 0), pady=(0, 4))
        s.sub = tk.Label(s, text="", bg='#fff', fg=MUTED, font=('TkDefaultFont', 8), anchor='w'); s.sub.pack(fill='x', padx=12, pady=(0, 8))
    def set(s, v, u="", sub="", color=INK): s.val.config(text=v, fg=color); s.unit.config(text=u); s.sub.config(text=sub)
    def bind_click(s, fn):
        for w in [s] + list(s.winfo_children()) + [c for ch in s.winfo_children() for c in ch.winfo_children()]: w.bind('<Button-1>', lambda e: fn()); w.config(cursor='hand2')

VARS = {'alt': ("Altitude (km)", 0, 60, "{:.1f}"), 'th': ("Total ramp angle (deg)", 0, 25, "{:.1f}"), 'nr': ("Number of ramps", 1, 3, "{:.0f}"),
        'A1': ("Inlet area A1 (m²)", .05, 1, "{:.3f}"), 'r2': ("A2/A1 (diffuser)", .3, 3.5, "{:.2f}"), 'r3': ("A3/A2 (combustor)", .5, 3, "{:.2f}"),
        'r4': ("A4/A3 (nozzle)", .5, 6, "{:.2f}"), 'phi': ("Equivalence ratio φ", .02, 1.0, "{:.2f}"), 'etac': ("Combustion efficiency", .5, 1, "{:.2f}")}
BADK = ("CHOKING", "UNSTART", "Detached", "choked")
OUTS = {'F': ("Thrust", "kN", "{:.1f}"), 'eth': ("Thermal efficiency", "%", "{:.1f}"), 'Isp': ("Specific impulse", "s", "{:.0f}"), 'mf': ("Fuel flow", "kg/s", "{:.3f}"),
        'spec': ("Specific thrust", "N s/kg", "{:.0f}"), 'Fn': ("Net thrust (thrust - drag)", "kN", "{:.1f}"), 'mach': ("Top cruise Mach", "", "{:.2f}"), 'far': ("Fuel-air mass ratio", "kg/kg", "{:.4f}")}
MISSIONS = {   # free = what the player may change; everything else is fixed at random values
    "Combustion Function": dict(free=['fuel', 'phi', 'etac'], out='F', goal='ge', text="The engine geometry is fixed. Choose the fuel and combustor settings that reach the thrust target."),
    "Geometry Maxing": dict(free=['th', 'nr', 'A1', 'r2', 'r3', 'r4'], out='eth', goal='ge', text="Fuel and combustor settings are fixed. Reshape the inlet, combustor and nozzle to reach the efficiency target."),
    "The Perfect Thrust": dict(free=['fuel', 'phi'], out='F', goal='eq', text="Geometry is fixed. Land the thrust inside the tolerance band: not too little, not too much."),
    "Efficiency Tuner": dict(free=['phi', 'etac'], out='eth', goal='eq', text="Geometry and fuel are fixed. Tune the fuel ratio and combustion efficiency to land the thermal efficiency in the band."),
    "Optimizing Fuel Air Ratios": dict(free=['r2', 'r3', 'r4', 'phi'], out='far', goal='le', con='F', text="Reshape the diffuser, combustor and nozzle and set the equivalence ratio so the engine burns as little fuel per kg of air as possible (fuel-air mass ratio) while still making enough thrust."),
    "Inner Workings": dict(free=['r3', 'r4'], out='Isp', goal='ge', text="Inlet, fuel and combustor are fixed. Choose the combustor and nozzle area ratios that reach the specific-impulse target."),
    "How High?": dict(free=['th', 'nr', 'r2', 'r4', 'phi'], out='mach', goal='ge', text="Mach and altitude are not inputs. At every altitude from 0 to 35 km the vehicle cruises at the highest Mach where thrust still balances drag. Shape the inlet, nozzle and fuel ratio to lift your top cruising Mach above the target.")}

def mk_P(mode, v, M0=None):
    T0, p0 = atm(v['alt'] * 1000); A1 = v['A1']; A2 = A1 * v['r2']; A3 = A2 * v['r3']; A4 = A3 * v['r4']
    return dict(mode=mode, M0=M0 or (3.0 if mode == 'ram' else 6.0), T0=T0, p0=p0, A=(A1, A2, A3, A4), theta=v['th'], nr=round(v['nr']), phi=v['phi'], fuel=v['fuel'], etac=v['etac'])

def cruise_mach(mode, v, step=.25):   # highest valid Mach where thrust >= drag at v['alt'] (searched from the top down)
    for M in np.arange(12.0, 1.99, -step):
        try: Fn, r = net(mk_P(mode, v, float(M)))
        except Exception: continue
        if Fn > 0 and not any(k in f for f in r['flags'] for k in BADK): return float(M)
    return None

def alt_curve(mode, v, coarse=False):   # top cruise Mach at each altitude from 0 to 35 km
    alts = np.arange(0, 35.01, 5.0 if coarse else 2.5)
    return alts, np.array([cruise_mach(mode, dict(v, alt=a), .5 if coarse else .25) or np.nan for a in alts])

def ev(mode, v, mach=False, coarse=False):   # all outputs for one design (mach=True: evaluated at its top cruise point over 0-35 km)
    Mq = None; alt = v.get('alt', 15.0); curve = None
    if mach:
        curve = alt_curve(mode, v, coarse)
        if np.isfinite(curve[1]).any(): i = int(np.nanargmax(curve[1])); Mq = float(curve[1][i]); alt = float(curve[0][i])
    P = mk_P(mode, dict(v, alt=alt), Mq); Fn, r = net(P); bad = [f for f in r['flags'] if any(k in f for k in BADK)]
    return dict(F=r['F'] / 1e3, eth=r['eth'] * 100, Isp=r['Isp'], mf=r['mf'], far=r['f'], spec=r['F'] / r['m'], Fn=Fn / 1e3, mach=Mq or 0.0, alt=alt, curve=curve, ok=not bad and (not mach or Mq is not None), nosus=mach and Mq is None, flags=r['flags'], r=r, P=P)

def rnd(k, base, spread=None):   # spread: None = jitter near the default, 'wide' = broad, 'x' = anywhere in the allowed range
    if k == 'nr': return random.randint(1, 3)
    if k == 'etac': return random.uniform(.85, .98)
    lo, hi = VARS[k][1:3]
    if spread == 'x': return random.uniform(lo, hi)
    return min(max(base[k] * (random.uniform(.55, 1.6) if spread == 'wide' else random.uniform(.75, 1.3)), lo), hi)

def make_challenge(name):
    M = MISSIONS[name]; free = M['free']; o = M['out']; goal = M['goal']; mach = o == 'mach'; allv = [k for k in list(VARS) + ['fuel'] if not (mach and k == 'alt')]; tier = random.choice([3, 5, 7]) if mach else None
    mode = ('ram' if tier == 3 else 'scram' if tier == 7 else random.choice(['ram', 'scram'])) if mach else random.choice(['ram', 'scram']); base = dict(CMP_DEF[mode]); base['fuel'] = 'Hydrogen'; last = None
    for _ in range(60 if mach else 300):
        fixed = {k: (random.choice(list(FUELS)) if k == 'fuel' else rnd(k, base)) for k in allv if k not in free}
        sol = dict(fixed); sol.update({k: (random.choice(list(FUELS)) if k == 'fuel' else rnd(k, base, 'wide')) for k in free}); st = dict(base); st.update(fixed)
        try:
            ms = ev(mode, sol, mach, True); con = M.get('con'); contgt = 0; tol = 0
            if not (ms['ok'] and ms['F'] > 0): continue
            if mach and ms['mach'] < tier + .3: continue
            m0 = ev(mode, st, mach)
            contgt = .92 * ms['F'] if con else 0
            if mach:
                if ms['mach'] < tier + .3: continue
                tgt = float(tier); fr = lambda m: m['mach'] < tier
            elif goal == 'ge': tgt = .95 * ms[o]; fr = lambda m: m[o] < .9 * tgt
            elif goal == 'le': tgt = 1.05 * ms[o]; fr = lambda m: not (m[o] <= tgt and m['F'] >= contgt)
            else: tgt = ms[o]; tol = .04 * tgt if o == 'F' else 1.5; fr = lambda m: abs(m[o] - tgt) > 2.5 * tol
            fresh = fr(m0)
            if not fresh:   # the default start already meets the target: begin from a poorer random design instead
                for _ in range(25):
                    st2 = dict(base); st2.update(fixed); st2.update({k: (random.choice(list(FUELS)) if k == 'fuel' else rnd(k, base, 'x')) for k in free})
                    try: m2 = ev(mode, st2, mach)
                    except Exception: continue
                    if fr(m2): st = st2; fresh = True; break
        except Exception: continue
        cand = dict(name=name, mode=mode, M=3 if mode == 'ram' else 6, free=free, fixed=fixed, start=st, sol=sol, out=o, goal=goal, tgt=tgt, tol=tol, con=con, contgt=contgt, text=M['text'], tier=tier)
        if fresh: return cand
        last = cand
    if last is None: raise RuntimeError("no valid design found")
    return last

def goal_text(ch):
    o = ch['out']; nm, un, fm = OUTS[o]; t = fm.format(ch['tgt'])
    if o == 'mach': return "Reach a top cruise Mach above %d somewhere between 0 and 35 km (thrust must still balance drag)." % ch['tier']
    if ch['goal'] == 'ge': return "Reach %s of at least %s %s." % (nm.lower(), t, un)
    if ch['goal'] == 'le': return "Keep %s at or below %s %s while thrust stays at or above %s kN." % (nm.lower(), t, un, OUTS['F'][2].format(ch['contgt']))
    return "Land %s at %s %s (within +/- %s)." % (nm.lower(), t, un, fm.format(ch['tol']))

def status(ch, m):   # (target met?, progress 0..1, one-line summary)
    o = ch['out']; x = m[o]; t = ch['tgt']; nm, un, fm = OUTS[o]
    if ch['goal'] == 'ge': met = x > t if o == 'mach' else x >= t; prog = x / t if t else 0
    elif ch['goal'] == 'le': met = x <= t and m['F'] >= ch['contgt']; prog = min(t / x if x > 0 else 0, m['F'] / ch['contgt'])
    else: met = abs(x - t) <= ch['tol']; prog = 1 - abs(x - t) / max(5 * ch['tol'], 1e-9)
    met = met and m['ok']; prog = min(max(prog, 0), 1) if m['ok'] else 0
    return met, prog, "%s %s %s vs target %s: %s" % (nm, fm.format(x), un, fm.format(t), "reached" if met else ("thrust never balances drag" if m['nosus'] else "invalid flow" if not m['ok'] else "not yet"))

class MissionTab(ttk.Frame):
    RED, GREEN = ((253, 236, 236), (245, 194, 194), (154, 52, 18)), ((228, 247, 234), (143, 211, 168), (22, 101, 52))   # prompt box: background, border, text
    def __init__(s, master, name):
        super().__init__(master); s.name = name; s.cid = 0; s.job = None; s.gjob = None; s.ch = None; s.m = None; s.hl = 0; s.levers = []; s.hlog = []; s.pin = None; s.v = {}; s.fuel = tk.StringVar()
        s.mode = 'ram'; s.done = None; s.fv = 0.0; s.ft = 0; s.fbusy = False; s.gdata = None; s.adata = None; s.showg = False; s.hh = name == "How High?"; s.showa = False; s.pin_m = None; s.prog = 0.0; s.parts = [[random.random(), random.uniform(-.9, .9)] for _ in range(80)]
        top = ttk.Frame(s); top.pack(fill='x', pady=(0, 8)); ttk.Label(top, text=name, font=('TkDefaultFont', 16, 'bold')).pack(side='left', padx=(2, 16))
        Btn(top, text="New challenge", command=s.new).pack(side='left', padx=4); Btn(top, text="Hint", style='Ghost.TButton', command=s.hint).pack(side='left')
        s.gbtn = Btn(top, text="Show graph", style='Ghost.TButton', command=s.togg); s.gbtn.pack(side='left', padx=4); s.abtn = Btn(top, text="Show Mach-altitude plot", style='Ghost.TButton', command=s.togga); s.abtn.pack(side='left') if s.hh else None; Btn(top, text="Modeling assumptions", style='Ghost.TButton', command=lambda: show_assump('mis')).pack(side='right')
        body = ttk.Frame(s); body.pack(fill='both', expand=True); left = ttk.Frame(body); left.pack(side='left', fill='y', padx=(0, 10)); right = ttk.Frame(body); right.pack(side='left', fill='both', expand=True)
        sbox, host = scrolled(left, 310); sbox.pack(fill='both', expand=True)
        b = ttk.LabelFrame(host, text="1. Briefing"); b.pack(fill='x', pady=(0, 6)); s.brief = tk.Label(b, bg='#fff', fg=INK, justify='left', anchor='nw', wraplength=285, padx=8, pady=8); s.brief.pack(fill='x')
        f = ttk.LabelFrame(host, text="2. Fixed for this challenge"); f.pack(fill='x', pady=(0, 6)); s.fixlab = tk.Label(f, bg='#fff', fg=MUTED, justify='left', anchor='nw', wraplength=285, padx=8, pady=8); s.fixlab.pack(fill='x')
        s.ctl = ttk.LabelFrame(host, text="3. Your controls"); s.ctl.pack(fill='x')
        tk.Label(host, text="Tip: Hint nudges you one step at a time, and Show graph reveals how an output changes across a range.", bg=BG, fg=MUTED, justify='left', anchor='w', wraplength=S(285), font=('TkDefaultFont', 9)).pack(fill='x', pady=(8, 0))
        s.prompt = tk.Frame(right, highlightthickness=1); s.prompt.pack(fill='x', pady=(0, 8))   # red until the target is reached, then fades to green
        s.goal = tk.Label(s.prompt, fg=INK, font=('TkDefaultFont', 13, 'bold'), anchor='w', justify='left', wraplength=700); s.goal.pack(fill='x', padx=14, pady=(10, 2))
        s.stat = tk.Label(s.prompt, font=('TkDefaultFont', 10), anchor='w'); s.stat.pack(fill='x', padx=14); s.bar = tk.Canvas(s.prompt, height=10, highlightthickness=0); s.bar.pack(fill='x', padx=14, pady=(6, 12)); s.bar.bind('<Configure>', lambda e: s.drawbar())
        s.tiles = ttk.Frame(right); s.tiles.pack(fill='x'); s.t = {}
        for k, cap, col in (('tgt', "Target", ACC), ('now', "Now", '#16a34a'), ('F', "Thrust", '#9333ea'), ('eth', "Thermal efficiency", '#f08c00')): s.t[k] = Stat(s.tiles, cap, col); s.t[k].pack(side='left', expand=True, fill='x', padx=3)
        s.hintbox = tk.Frame(right, bg='#fff8e8', highlightbackground='#f3d9a4', highlightthickness=1); s.hint_l = tk.Label(s.hintbox, bg='#fff8e8', fg='#7a4b00', justify='left', anchor='w', wraplength=680, padx=14, pady=10); s.hint_l.pack(fill='x', side='left', expand=True)
        x = tk.Label(s.hintbox, text="Hide", bg='#fff8e8', fg='#7a4b00', cursor='hand2', padx=12); x.pack(side='right'); x.bind('<Button-1>', lambda e: s.hintbox.pack_forget())
        ff = ttk.LabelFrame(right, text="Feedback"); ff.pack(side='bottom', fill='x', pady=(6, 0)); fr, s.fb = card(ff); s.fb.config(height=6); fr.pack(fill='both', expand=True)
        s.cv = tk.Canvas(right, height=S(150), bg='#0f1b2d', highlightthickness=0); s.cv.pack(fill='both', expand=True, pady=(8, 0))
        right.bind('<Configure>', lambda e: (s.goal.config(wraplength=max(e.width - 60, 260)), s.hint_l.config(wraplength=max(e.width - 120, 260))))
        s.gf = ttk.LabelFrame(right, text="Graph an output across a range of one input"); bar = ttk.Frame(s.gf); bar.pack(fill='x')   # packed only when "Show graph" is pressed
        s.gy = tk.StringVar(); s.gx = tk.StringVar(); s.glo = tk.StringVar(); s.ghi = tk.StringVar(); s.YK = {OUTS[k][0]: k for k in (('mach',) if s.hh else ('F', 'eth', 'Isp', 'mf', 'far', 'spec', 'Fn'))}; s.XK = {v[0]: k for k, v in VARS.items() if not (s.hh and k == 'alt')}
        ttk.Label(bar, text="Output").pack(side='left'); c1 = ttk.Combobox(bar, textvariable=s.gy, values=list(s.YK), state='readonly', width=22); c1.pack(side='left', padx=4)
        ttk.Label(bar, text="Input").pack(side='left', padx=(8, 0)); c2 = ttk.Combobox(bar, textvariable=s.gx, values=list(s.XK), state='readonly', width=20); c2.pack(side='left', padx=4)
        ttk.Label(bar, text="from").pack(side='left'); ttk.Entry(bar, textvariable=s.glo, width=6).pack(side='left', padx=3); ttk.Label(bar, text="to").pack(side='left'); ttk.Entry(bar, textvariable=s.ghi, width=6).pack(side='left', padx=3)
        Btn(bar, text="Graph", style='Ghost.TButton', command=s.graph).pack(side='left', padx=4); Btn(bar, text="Pin current design as B", style='Ghost.TButton', command=s.pinb).pack(side='left'); Btn(bar, text="Export graph + data", style='Ghost.TButton', command=lambda: s.exp(s.fig, s.gdata, s.gmsg)).pack(side='left', padx=4); s.gmsg = ttk.Label(bar, text="", foreground=MUTED); s.gmsg.pack(side='left')
        c1.bind('<<ComboboxSelected>>', lambda e: s.graph()); c2.bind('<<ComboboxSelected>>', lambda e: (s.setrange(), s.graph()))
        s.fig = Figure(figsize=(6, 2.4), dpi=90, facecolor=BG); s.ax = s.fig.add_subplot(111); s.fc = FigureCanvasTkAgg(s.fig, s.gf); s.fc.get_tk_widget().pack(fill='both', expand=True)
        s.af = ttk.LabelFrame(right, text="Top cruise Mach vs altitude (thrust = drag), 0 to 35 km"); ab = ttk.Frame(s.af); ab.pack(fill='x')   # only for How High?
        Btn(ab, text="Pin current design as B", style='Ghost.TButton', command=s.pinb).pack(side='left'); Btn(ab, text="Export graph + data", style='Ghost.TButton', command=lambda: s.exp(s.afig, s.adata, s.amsg)).pack(side='left', padx=4); s.amsg = ttk.Label(ab, text="", foreground=MUTED); s.amsg.pack(side='left'); ttk.Label(ab, text="Dashed orange = pinned design B; green = target Mach", foreground=MUTED).pack(side='left', padx=8)
        s.afig = Figure(figsize=(6, 2.4), dpi=90, facecolor=BG); s.aax = s.afig.add_subplot(111); s.afc = FigureCanvasTkAgg(s.afig, s.af); s.afc.get_tk_widget().pack(fill='both', expand=True)
        s.paint(); s.new(); s.anim()
        if s.hh: s.togga()   # the Mach-altitude plot is the heart of this mission, so it starts visible
    def ev(s, v, coarse=False): return ev(s.mode, v, s.ch['out'] == 'mach', coarse)
    def new(s):
        try: s.ch = ch = make_challenge(s.name)
        except Exception as e: put(s.fb, "Could not build a challenge (%s). Press New challenge again." % e); return
        s.mode = ch['mode']; s.hl = 0; s.levers = []; s.hlog = []; s.done = None; s.cid += 1; s.hintbox.pack_forget()
        for w in s.ctl.winfo_children(): w.destroy()
        s.v = {}
        for k in ch['free']:
            if k == 'fuel':
                s.fuel.set(ch['start']['fuel']); ttk.Label(s.ctl, text="Fuel type").pack(anchor='w'); cb = ttk.Combobox(s.ctl, textvariable=s.fuel, values=list(FUELS), state='readonly'); cb.pack(fill='x', pady=(0, 4)); cb.bind('<<ComboboxSelected>>', lambda e: s.sched())
            else: s.v[k] = tk.DoubleVar(value=ch['start'][k]); s.slide(s.ctl, k)
        eng = "Ramjet" if s.mode == 'ram' else "Scramjet"
        s.brief.config(text="%s\n\nEngine: %s%s\n\n%s" % (ch['name'].upper(), eng, "" if ch['out'] == 'mach' else " at Mach %d (fixed)" % ch['M'], ch['text']))
        s.fixlab.config(text="\n".join("• " + ("Fuel: " + ch['fixed'][k] if k == 'fuel' else "%s: %s" % (VARS[k][0], VARS[k][3].format(ch['fixed'][k]))) for k in list(VARS) + ['fuel'] if k in ch['fixed']) or "Nothing is fixed.")
        s.goal.config(text=goal_text(ch)); s.pin = dict(ch['start']); s.pin_m = ev(s.mode, s.pin, True) if s.hh else None; s.gy.set(OUTS[ch['out']][0] if ch['out'] in ('F', 'eth', 'Isp', 'mf', 'far', 'mach') else OUTS['Fn'][0])
        nums = [k for k in ch['free'] if k != 'fuel'] or ['phi']; s.gx.set(VARS[nums[0]][0]); s.setrange(); s.update()
        if s.showg: s.graph()
    def slide(s, parent, k):
        lab, lo, hi, fmt = VARS[k]; f = ttk.Frame(parent); f.pack(fill='x', pady=3); ttk.Label(f, text=lab).pack(anchor='w'); r = ttk.Frame(f); r.pack(fill='x'); val = ttk.Label(r, width=7, anchor='e'); val.pack(side='right')
        ttk.Scale(r, from_=lo, to=hi, variable=s.v[k]).pack(side='left', fill='x', expand=True)
        s.v[k].trace_add('write', lambda *a: val.config(text=fmt.format(s.v[k].get()))); s.v[k].trace_add('write', lambda *a: s.sched()); s.v[k].set(s.v[k].get())
    def cur_vals(s):
        v = dict(s.ch['fixed'])
        for k in s.ch['free']: v[k] = s.fuel.get() if k == 'fuel' else s.v[k].get()
        return v
    def sched(s):
        if s.job is None: s.job = s.after(70, s.update)
    def update(s):
        s.job = None
        if not s.ch: return
        try: m = s.ev(s.cur_vals())
        except Exception as e: put(s.fb, "Error: %s" % e); return
        s.m = m; ch = s.ch; met, prog, line = status(ch, m); o = ch['out']; nm, un, fm = OUTS[o]; s.prog = prog; x = m[o]
        if met and s.done is None:   # completion is detected automatically and the margin over the target is saved
            t = ch['tgt']; s.done = 100 * x / t if ch['goal'] == 'ge' else 100 * t / x if ch['goal'] == 'le' else 100 - 100 * abs(x - t) / t; s.best = save_score("Inlet-%s-%s" % (ch['name'], s.mode), s.done)
        word = {'ge': "at least", 'le': "at most", 'eq': "within +/- " + fm.format(ch['tol'])}[ch['goal']] if ch['goal'] != 'ge' or o != 'mach' else "above"
        s.t['tgt'].set(fm.format(ch['tgt']), un, "target, " + word); s.t['now'].set(fm.format(x), un, "%d %% of the way" % (prog * 100), '#16a34a' if met else INK)
        if s.hh:
            alts, mc = m['curve']; band = alts[np.nan_to_num(mc, nan=0) > ch['tier']]; s.t['now'].sub.config(text=("reached at %.1f km altitude" % m['alt']) if m['mach'] else "no sustainable Mach")
            s.t['F'].cap.config(text="BEST ALTITUDE"); s.t['F'].set("%.1f" % m['alt'], "km", "within the 0 to 35 km range"); s.t['eth'].cap.config(text="BAND ABOVE TARGET")
            s.t['eth'].set(("%.0f-%.0f" % (band.min(), band.max())) if len(band) else "none", "km" if len(band) else "", "altitudes where cruise Mach beats the target")
        else: s.t['F'].set("%.1f" % m['F'], "kN", "engine thrust"); s.t['eth'].set("%.1f" % m['eth'], "%", "thermal efficiency")
        s.stat.config(text=("Nice work! Target reached with a %.0f %% margin and %d hint(s) used (your best: %.0f %%)." % (s.done, s.hl, s.best)) if met else ("Keep tuning: %s." % ("thrust never balances drag at any altitude, try more fuel or a different geometry" if m['nosus'] else "the flow is invalid" if not m['ok'] else ("Almost there, %d %% of the way" if prog >= .8 else "%d %% of the way there") % (prog * 100))))
        s.ft = 1 if met else 0; s.fade(); s.drawbar(); s.feedback(); s.gjob = s.gjob or (s.after(400, s.graph) if s.showg and not s.hh else None); REPORT.touch('Mission ' + s.name, s.snap)
        if s.showa: s.mplot()
    def fade(s):
        if not s.fbusy: s.fbusy = True; s.fstep()
    def fstep(s):
        if abs(s.fv - s.ft) < .01: s.fv = float(s.ft); s.paint(); s.fbusy = False; return
        s.fv = min(max(s.fv + (.1 if s.ft > s.fv else -.1), 0), 1); s.paint(); s.after(30, s.fstep)
    def paint(s):
        bg, ln, fg = (hexc(mix(a, b, s.fv)) for a, b in zip(s.RED, s.GREEN)); s.prompt.config(bg=bg, highlightbackground=ln, highlightcolor=ln); s.goal.config(bg=bg); s.stat.config(bg=bg, fg=fg); s.bar.config(bg=bg); s.drawbar()
    def drawbar(s):
        c = s.bar; W = max(c.winfo_width(), 60); bg = mix(s.RED[0], s.GREEN[0], s.fv); c.delete('all'); rrect(c, 0, 1, W, 9, 4, fill=hexc(mix(bg, (120, 120, 120), .2)), outline='')
        rrect(c, 0, 1, max(W * s.prog, 9), 9, 4, fill=hexc(mix((226, 86, 70), (34, 160, 90), s.prog)), outline='')
    def feedback(s):
        m = s.m; put(s.fb, "Mission: %s\nHints used: %d%s\n\n%s" % (status(s.ch, m)[2], s.hl, ("\nCompleted with a %.0f %% margin." % s.done) if s.done is not None else "", report(m['r'], m['P'])))
    def snap(s):
        if not s.ch or not s.m: return None
        v = s.cur_vals(); vals = {k: v[k] for k in s.ch['free']}; vals['_id'] = "%s-%d" % (s.ch['name'], s.cid)
        return dict(src="Mission: " + s.ch['name'], vals=vals, P=s.m['P'], r=s.m['r'], alt=s.m['alt'])
    def lev(s):   # free inputs ranked by how strongly they move the mission output right now
        base = s.cur_vals(); o = s.ch['out']; res = []
        for k in s.ch['free']:
            try:
                if k == 'fuel': ys = [s.ev(dict(base, fuel=f), True)[o] for f in FUELS]; eff = max(ys) - min(ys)
                else: lo, hi = VARS[k][1:3]; d = .1 * (hi - lo); ys = [s.ev(dict(base, **{k: min(max(base[k] + dd, lo), hi)}), True)[o] for dd in (-d, d)]; eff = abs(ys[1] - ys[0])
            except Exception: eff = 0
            res.append((eff / max(abs(s.m[o]), 1e-9), k))
        return [k for _, k in sorted(res, reverse=True)]
    def hint(s):   # hints are hidden until this button is pressed; each press reveals the next one
        if not s.ch: return
        bad = [f for f in s.m['flags'] if any(k in f for k in BADK)]; free = s.ch['free']
        if bad:
            tab = [("CHOKING", ['phi', 'r3', 'r2']), ("UNSTART", ['th', 'r2']), ("Detached", ['th']), ("Inlet choked", ['r2']), ("Nozzle", ['r4', 'r3'])]; msg = "Hint: the flow is invalid (%s)." % bad[0]
            for key, vs in tab:
                if key in bad[0]: opts = [VARS[v][0] for v in vs if v in free]; msg += (" Try adjusting " + " or ".join(opts) + ".") if opts else " None of your controls fixes this directly; move them back toward their start values."; break
        else:
            if not s.levers: s.levers = s.lev()
            s.hl += 1; k = s.levers[((s.hl - 1) // 3) % len(s.levers)]; lvl = (s.hl - 1) % 3 + 1; lab = "Fuel type" if k == 'fuel' else VARS[k][0]; cur = s.cur_vals()[k]; sol = s.ch['sol'][k]
            if lvl == 1: msg = "Hint %d: %s is one of your biggest levers on %s right now." % (s.hl, lab, OUTS[s.ch['out']][0].lower())
            elif lvl == 2: msg = ("Hint %d: the right fuel is %s or %s." % (s.hl, sol, random.choice([f for f in FUELS if f != sol]))) if k == 'fuel' else "Hint %d: %s should be %s than it is now." % (s.hl, lab, "higher" if sol > cur else "lower")
            else: msg = "Hint %d: aim for %s." % (s.hl, ("fuel " + sol) if k == 'fuel' else "%s of about %s" % (lab, VARS[k][3].format(sol)))
        s.hlog.append(msg); s.hint_l.config(text="\n".join(s.hlog[-4:])); s.hintbox.pack(fill='x', pady=(0, 8), after=s.tiles); s.feedback()
    def togg(s):
        s.showg = not s.showg
        if s.showg: s.gf.pack(fill='both', expand=True, pady=(8, 0)); s.gbtn.config(text="Hide graph"); s.graph()
        else: s.gf.pack_forget(); s.gbtn.config(text="Show graph")
    def exp(s, fig, data, lab):
        if not data: lab.config(text="Nothing to export yet."); return
        p = export_plot(fig, data, s.name.replace(' ', '_').replace('?', ''))
        if p: lab.config(text=p)
    def togga(s):
        s.showa = not s.showa
        if s.showa: s.af.pack(fill='both', expand=True, pady=(8, 0), after=s.cv); s.abtn.config(text="Hide Mach-altitude plot"); s.mplot()
        else: s.af.pack_forget(); s.abtn.config(text="Show Mach-altitude plot")
    def mplot(s):   # top cruise Mach at each altitude for the live design (A) and the pinned design (B)
        if not (s.hh and s.showa and s.m and s.m['curve'] is not None): return
        ax = s.aax; ax.clear(); alts, mc = s.m['curve']; ax.plot(alts, mc, color=ACC, lw=2.2, marker='o', ms=3, label="A: your current design")
        if s.pin_m: ax.plot(s.pin_m['curve'][0], s.pin_m['curve'][1], color=CB, lw=2, ls='--', marker='o', ms=3, label="B: pinned design")
        t = s.ch['tgt']; s.adata = dict(xlabel="Altitude (km)", x=alts, series=[("A: top cruise Mach (your design)", mc)] + ([("B: top cruise Mach (pinned design)", s.pin_m['curve'][1])] if s.pin_m else []) + [("target Mach", [t] * len(alts))]); ax.axhline(t, color='#16a34a', ls=':', lw=1.5, label="target Mach %d" % t); ax.axhspan(t, 12.5, color='#16a34a', alpha=.08)
        if s.m['mach']: ax.plot([s.m['alt']], [s.m['mach']], '*', color='#f59e0b', ms=16, mec='#111', zorder=5, label="your top Mach")
        ax.set_xlim(0, 35); ax.set_ylim(1.5, 12.5); ax.set_xlabel("Altitude (km, maximum 35)   (gaps = no sustainable Mach)", fontsize=8); ax.set_ylabel("Top cruise Mach (thrust = drag)", fontsize=8)
        ax.tick_params(labelsize=7); ax.grid(alpha=.3); ax.set_facecolor('#fff'); ax.legend(fontsize=7, loc='upper right'); s.afig.tight_layout(); s.afc.draw_idle()
    def setrange(s): k = s.XK[s.gx.get()]; s.glo.set(str(VARS[k][1])); s.ghi.set(str(VARS[k][2]))
    def pinb(s): s.pin = s.cur_vals(); s.pin_m = ev(s.mode, s.pin, True) if s.hh else None; s.graph(); s.mplot()
    def graph(s):   # output vs one input for two examples: A = live design, B = pinned design
        s.gjob = None
        if not s.ch or not s.showg: return
        try: lo, hi = float(s.glo.get()), float(s.ghi.get())
        except ValueError: return
        if hi <= lo: return
        k = s.XK[s.gx.get()]; o = s.YK[s.gy.get()]; xs = np.array([1., 2., 3.]) if k == 'nr' else np.linspace(lo, hi, 18 if o == 'mach' else 28); mach = o == 'mach'
        def curve(vals):
            ys = []
            for x in xs:
                try: m = ev(s.mode, dict(vals, **{k: x}), mach, mach); ys.append(m[o] if m['ok'] else np.nan)
                except Exception: ys.append(np.nan)
            return ys
        ya, yb = curve(s.cur_vals()), curve(s.pin); ax = s.ax; ax.clear(); nm, un, fm = OUTS[o]
        s.gdata = dict(xlabel=VARS[k][0], x=xs, series=[("A: your current design - %s" % nm, ya), ("B: pinned design - %s" % nm, yb)] + ([("target", [s.ch['tgt']] * len(xs))] if o == s.ch['out'] else []))
        ax.plot(xs, ya, color=ACC, lw=2.2, marker='o', ms=3, label="A: your current design"); ax.plot(xs, yb, color=CB, lw=2, ls='--', marker='o', ms=3, label="B: pinned design")
        if s.m and s.m['ok']: ax.plot([s.cur_vals()[k]], [s.m[o]], 'o', color='#111', ms=8, label="you are here")
        if o == s.ch['out']:
            ax.axhline(s.ch['tgt'], color='#16a34a', ls=':', lw=1.5, label="target")
            if s.ch['goal'] == 'eq': ax.axhspan(s.ch['tgt'] - s.ch['tol'], s.ch['tgt'] + s.ch['tol'], color='#16a34a', alpha=.12)
        ax.set_xlabel(VARS[k][0] + ("   (gaps = choked or invalid flow)" if np.isnan(ya).any() or np.isnan(yb).any() else ""), fontsize=8); ax.set_ylabel(("%s (%s)" % (nm, un)) if un else nm, fontsize=8)
        ax.tick_params(labelsize=7); ax.grid(alpha=.3); ax.set_facecolor('#fff'); ax.legend(fontsize=7, loc='best'); s.fig.tight_layout(); s.fc.draw_idle()
    def anim(s):
        if s.m and s.winfo_viewable(): draw_engine(s.cv, s.m['r'], s.m['P'], s.parts, None, "%s M%.1f" % ("RAMJET" if s.mode == 'ram' else "SCRAMJET", s.m['P']['M0']))
        s.after(40, s.anim)

def clean(o):   # make numpy / nan values JSON-safe
    if isinstance(o, dict): return {k: clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple, np.ndarray)): return [clean(v) for v in o]
    if isinstance(o, (float, np.floating)): return float(o) if np.isfinite(o) else None
    if isinstance(o, np.integer): return int(o)
    return o

def cl(x): return "" if isinstance(x, float) and not np.isfinite(x) else x

def export_plot(fig, data, name="graph"):
    """Save a graph and its data together: the image (PNG, PDF or SVG) plus a CSV with the same name (x column, one column per curve)."""
    path = filedialog.asksaveasfilename(title="Export graph and data", defaultextension='.png', initialfile=name, filetypes=[("PNG image + CSV data", "*.png"), ("PDF + CSV data", "*.pdf"), ("SVG + CSV data", "*.svg"), ("CSV data only", "*.csv")])
    if not path: return None
    stem, ext = os.path.splitext(path); out = []
    if ext.lower() != '.csv': fig.savefig(path, dpi=200, facecolor='white'); out.append(os.path.basename(path))
    with open(stem + '.csv', 'w', newline='', encoding='utf-8') as f:
        w = csv.writer(f); w.writerow([data['xlabel']] + [n for n, _ in data['series']])
        for i, x in enumerate(data['x']): w.writerow([cl(float(x))] + [cl(float(ys[i])) for _, ys in data['series']])
    out.append(os.path.basename(stem + '.csv')); return "Saved " + " and ".join(out)

# ---------------------------------------------------------------- engine comparison
CMP_DEF = {'ram': dict(alt=15, M0=3.0, A1=.25, r2=2.5, r3=1.0, r4=2.0, th=12, nr=2, phi=.6, etac=.95),
           'scram': dict(alt=28, M0=7.0, A1=.25, r2=.7, r3=1.8, r4=2.5, th=14, nr=3, phi=.25, etac=.95)}
CMP_VAR = {'ram': dict(r2=2.0, th=9, nr=3), 'scram': dict(r3=2.2, th=12, r4=3.5)}   # engine B starts as a variant of A
MATCH = {"Ramjet vs Ramjet": ('ramjet', 'ramjet', 3.0, 15), "Scramjet vs Scramjet": ('scramjet', 'scramjet', 7.0, 28), "Ramjet vs Scramjet": ('ramjet', 'scramjet', 5.0, 22)}
CB = '#f08c00'   # colour of engine B
NAN = float('nan')
METRICS = [("Thrust (kN)", lambda r, P: r['F'] / 1e3, "%.2f", 1), ("Thrust per inlet area (kN/m²)", lambda r, P: r['F'] / 1e3 / P['A'][0], "%.1f", 1),
           ("Specific thrust (N s/kg of air)", lambda r, P: r['F'] / r['m'], "%.0f", 1), ("Thermal efficiency (%)", lambda r, P: r['eth'] * 100, "%.1f", 1),
           ("Propulsive efficiency (%)", lambda r, P: r['epr'] * 100, "%.1f", 1), ("Overall efficiency (%)", lambda r, P: r['eov'] * 100, "%.1f", 1),
           ("Specific impulse (s)", lambda r, P: r['Isp'], "%.0f", 1), ("TSFC (kg/(N h))", lambda r, P: r['mf'] / r['F'] * 3600 if r['F'] > 0 else NAN, "%.3f", -1),
           ("Fuel flow (kg/s)", lambda r, P: r['mf'], "%.3f", 0), ("Air flow (kg/s)", lambda r, P: r['m'], "%.2f", 0), ("Exhaust velocity (m/s)", lambda r, P: r['V4'], "%.0f", 0),
           ("Combustor Mach", lambda r, P: r['M3'], "%.2f", 0), ("Total temperature Tt3 (K)", lambda r, P: r['Tt3'], "%.0f", 0), ("Warnings", lambda r, P: len(r['flags']), "%d", -1)]

def scrolled(parent, width=320):
    width = S(width); box = ttk.Frame(parent); cv = tk.Canvas(box, width=width, highlightthickness=0, bg=BG); sb = ttk.Scrollbar(box, orient='vertical', command=cv.yview)
    cv.configure(yscrollcommand=sb.set); sb.pack(side='right', fill='y'); cv.pack(side='left', fill='both', expand=True)
    inner = ttk.Frame(cv); win = cv.create_window((0, 0), window=inner, anchor='nw'); cv.bind('<Configure>', lambda e: cv.itemconfigure(win, width=e.width)); inner.bind('<Configure>', lambda e: cv.configure(scrollregion=cv.bbox('all'), width=max(inner.winfo_reqwidth(), width)))
    wheel = lambda e: cv.yview_scroll(-1 if (e.delta > 0 or e.num == 4) else 1, 'units')
    inner.bind('<Enter>', lambda e: [cv.bind_all(ev, wheel) for ev in ('<MouseWheel>', '<Button-4>', '<Button-5>')]); inner.bind('<Leave>', lambda e: [cv.unbind_all(ev) for ev in ('<MouseWheel>', '<Button-4>', '<Button-5>')])
    return box, inner

class Compare(ttk.Frame):
    def __init__(s, master):
        super().__init__(master); s.job = None; s.lock = False; s.res = {}; s.P = {}; s.prof = {}; s.lines = {}; s.pi = {}; s.wins = {'A': 0, 'B': 0}; s.nf = 0; s.tau = 0.0; s.pt = time.time()
        s.parts = {k: [[random.random(), random.uniform(-.9, .9)] for _ in range(90)] for k in 'AB'}; s.v = {}; s.rows = {'A': {}, 'B': {}}
        s.kind = {k: tk.StringVar() for k in 'AB'}; s.fuel = {k: tk.StringVar(value='Hydrogen') for k in 'AB'}; s.match = tk.StringVar(); s.link = tk.BooleanVar(value=True)
        top = ttk.Frame(s); top.pack(fill='x', pady=(0, 8)); ttk.Label(top, text="Compare engines", font=('TkDefaultFont', 16, 'bold')).pack(side='left', padx=(2, 16))
        ttk.Label(top, text="Matchup:").pack(side='left'); mc = ttk.Combobox(top, textvariable=s.match, values=list(MATCH), state='readonly', width=20); mc.pack(side='left', padx=6)
        mc.bind('<<ComboboxSelected>>', lambda e: s.apply_match()); ttk.Checkbutton(top, text="Same flight conditions", variable=s.link, command=s.relink).pack(side='left', padx=12)
        Btn(top, text="Modeling assumptions", style='Ghost.TButton', command=lambda: show_assump('cmp')).pack(side='right'); Btn(top, text="Export data", command=s.export).pack(side='right', padx=6); s.xmsg = ttk.Label(top, text="", foreground=MUTED); s.xmsg.pack(side='right', padx=6)
        body = ttk.Frame(s); body.pack(fill='both', expand=True); left = ttk.Frame(body); left.pack(side='left', fill='y', padx=(0, 10)); right = ttk.Frame(body); right.pack(side='left', fill='both', expand=True)
        seg = ttk.Frame(left); seg.pack(fill='x', pady=(0, 6)); s.tabs = {}
        for k, col in (('A', ACC), ('B', CB)):
            b = tk.Label(seg, text="Engine " + k, fg='#fff', font=('TkDefaultFont', 10, 'bold'), pady=7, cursor='hand2'); b.pack(side='left', fill='x', expand=True, padx=1); b.bind('<Button-1>', lambda e, k=k: s.show(k)); s.tabs[k] = b
        sbox, host = scrolled(left); sbox.pack(fill='both', expand=True); s.pan = {k: s.panel(host, k) for k in 'AB'}
        s.tbl = tk.Frame(right, bg='#fff', highlightbackground=LINE, highlightthickness=1); s.tbl.pack(fill='x'); s.tbl.columnconfigure(0, weight=1); s.cells = []
        tk.Label(s.tbl, text="Metric", bg='#eef2fb', fg=MUTED, anchor='w', font=('TkDefaultFont', 9, 'bold'), padx=10, pady=5).grid(row=0, column=0, sticky='ew')
        s.hdr = {k: tk.Label(s.tbl, bg='#eef2fb', fg=col, width=16, font=('TkDefaultFont', 9, 'bold'), pady=5) for k, col in (('A', ACC), ('B', CB))}; s.hdr['A'].grid(row=0, column=1, sticky='ew'); s.hdr['B'].grid(row=0, column=2, sticky='ew')
        for i, (name, fn, fmt, dr) in enumerate(METRICS, 1):
            tk.Label(s.tbl, text=name, bg='#fff', fg=INK, anchor='w', padx=10, pady=3).grid(row=i, column=0, sticky='ew')
            s.cells.append(tuple(tk.Label(s.tbl, bg='#fff', fg=INK, width=16, pady=3) for _ in 'AB'))
            for j, w in enumerate(s.cells[-1]): w.grid(row=i, column=j + 1, sticky='ew', padx=1, pady=1)
        cf = ttk.Frame(right); cf.pack(fill='x', pady=6); s.cv = {k: tk.Canvas(cf, height=S(120), bg='#0f1b2d', highlightthickness=0) for k in 'AB'}
        for k in 'AB': s.cv[k].pack(fill='x', pady=2)
        ft = ttk.LabelFrame(right, text="Verdict and warnings"); ft.pack(side='bottom', fill='x'); fr, s.txt = card(ft); s.txt.config(height=6); fr.pack(fill='both', expand=True)
        s.fig = Figure(figsize=(7, 2.6), dpi=90, facecolor=BG); s.fc = FigureCanvasTkAgg(s.fig, right); s.fc.get_tk_widget().pack(fill='both', expand=True)
        s.kind['A'].set('ramjet'); s.kind['B'].set('scramjet'); s.apply_match(); s.relink(); s.show('A'); s.anim()
    def slide(s, parent, text, var, lo, hi, fmt, cb):
        f = ttk.Frame(parent); f.grid(row=parent.grid_size()[1], column=0, sticky='ew', pady=1); ttk.Label(f, text=text, width=16).pack(side='left'); lab = ttk.Label(f, width=7, anchor='e'); lab.pack(side='right')
        ttk.Scale(f, from_=lo, to=hi, variable=var).pack(side='left', fill='x', expand=True)
        var.trace_add('write', lambda *a: lab.config(text=fmt.format(var.get()))); var.trace_add('write', lambda *a: cb()); var.set(var.get()); return f
    def panel(s, host, k):
        f = ttk.Frame(host); f.grid(row=0, column=0, sticky='nsew'); f.columnconfigure(0, weight=1); s.v[k] = {n: tk.DoubleVar(value=x) for n, x in CMP_DEF['ram'].items()}
        cb = ttk.Combobox(f, textvariable=s.kind[k], values=['ramjet', 'scramjet'], state='readonly'); cb.grid(sticky='ew', pady=(0, 6)); cb.bind('<<ComboboxSelected>>', lambda e, k=k: s.load(k))
        for n, t, lo, hi, fm in (('alt', "Altitude km", 0, 60, "{:.1f}"), ('M0', "Mach", .5, 12, "{:.2f}"), ('th', "Ramp angle", 0, 25, "{:.1f}°"), ('nr', "Ramps", 1, 3, "{:.0f}"),
                                 ('A1', "A1 inlet (m²)", .05, 1, "{:.3f}"), ('r2', "A2/A1", .3, 3.5, "{:.2f}"), ('r3', "A3/A2", .5, 3, "{:.2f}"), ('r4', "A4/A3", .5, 6, "{:.2f}"),
                                 ('phi', "Equiv. ratio φ", .02, 1.2, "{:.2f}"), ('etac', "Comb. efficiency", .5, 1, "{:.2f}")):
            s.rows[k][n] = s.slide(f, t, s.v[k][n], lo, hi, fm, lambda k=k, n=n: s.chg(k, n))
        fc = ttk.Combobox(f, textvariable=s.fuel[k], values=list(FUELS), state='readonly'); fc.grid(sticky='ew', pady=(6, 0)); fc.bind('<<ComboboxSelected>>', lambda e: s.sched()); return f
    def show(s, k):
        for o in 'AB': s.tabs[o].config(bg=(ACC if o == 'A' else CB) if o == k else ('#a9b8f5' if o == 'A' else '#f7c987'))
        s.pan['B' if k == 'A' else 'A'].grid_remove(); s.pan[k].grid()
    def chg(s, k, n):
        if s.lock: return
        if s.link.get() and k == 'A' and n in ('alt', 'M0'): s.lock = True; s.v['B'][n].set(s.v['A'][n].get()); s.lock = False
        s.sched()
    def load(s, k, flight=None):   # default parameters for the engine type chosen in slot k
        m = 'ram' if s.kind[k].get() == 'ramjet' else 'scram'; d = dict(CMP_DEF[m])
        if k == 'B': d.update(CMP_VAR[m])
        if flight: d['alt'], d['M0'] = flight
        elif s.link.get() and k == 'B': d['alt'], d['M0'] = s.v['A']['alt'].get(), s.v['A']['M0'].get()
        s.lock = True
        for n, x in d.items(): s.v[k][n].set(x)
        if s.link.get() and k == 'A':
            for n in ('alt', 'M0'): s.v['B'][n].set(s.v['A'][n].get())
        s.lock = False; names = {v[:2]: n for n, v in MATCH.items()}; s.match.set(names.get((s.kind['A'].get(), s.kind['B'].get()), "Custom")); s.sched()
    def apply_match(s):
        ka, kb, M, h = MATCH[s.match.get()] if s.match.get() in MATCH else MATCH["Ramjet vs Scramjet"]; s.kind['A'].set(ka); s.kind['B'].set(kb); fl = (h, M) if s.link.get() else None
        s.load('A', fl); s.load('B', fl)
    def relink(s):
        on = s.link.get()
        if on:
            s.lock = True
            for n in ('alt', 'M0'): s.v['B'][n].set(s.v['A'][n].get())
            s.lock = False
        for n in ('alt', 'M0'): s.rows['B'][n].grid_remove() if on else s.rows['B'][n].grid()
        s.sched()
    def sched(s):
        if s.job is None: s.job = s.after(80, s.update)
    def getP(s, k):
        v = {n: x.get() for n, x in s.v[k].items()}; T0, p0 = atm(v['alt'] * 1000); A1 = v['A1']; A2 = A1 * v['r2']; A3 = A2 * v['r3']; A4 = A3 * v['r4']
        return dict(mode='ram' if s.kind[k].get() == 'ramjet' else 'scram', M0=v['M0'], T0=T0, p0=p0, A=(A1, A2, A3, A4), theta=v['th'], nr=round(v['nr']), phi=v['phi'], fuel=s.fuel[k].get(), etac=v['etac'])
    def update(s):
        s.job = None; res, P, prof = {}, {}, {}
        try:
            for k in 'AB': P[k] = s.getP(k); res[k] = engine(P[k]); prof[k] = profile(P[k], res[k])
        except Exception as e: put(s.txt, "Error: %s" % e); return
        s.res, s.P, s.prof = res, P, prof; s.table(); s.verdict(); s.plots()
        for k in 'AB': REPORT.touch('Compare ' + k, lambda k=k: s.snap(k))
    def data(s):   # everything shown for both engines, as plain numbers
        D = {}
        for k in 'AB':
            P, r, pr = s.P[k], s.res[k], s.prof[k]; A = P['A']
            D[k] = dict(type=s.kind[k].get(), fuel=P['fuel'], inputs={"altitude_km": s.v[k]['alt'].get(), "mach": P['M0'], "ambient_temperature_K": P['T0'], "ambient_pressure_Pa": P['p0'], "ramp_angle_deg": P['theta'], "number_of_ramps": P['nr'],
                "A1_m2": A[0], "A2_m2": A[1], "A3_m2": A[2], "A4_m2": A[3], "equivalence_ratio": P['phi'], "combustion_efficiency": P['etac']},
                outputs={n: fn(r, P) for n, fn, fm, dr in METRICS}, warnings=list(r['flags']), stations=[dict(station=n, mach=M, T_K=T, p_Pa=p, V_ms=V) for n, M, T, p, V in r['st']],
                profile=dict(position_m=pr['u'] * LTOT, flow_time_ms=pr['t'], pressure_Pa=pr['p'], temperature_K=pr['T'], velocity_ms=pr['V'], mach=pr['M']))
        return D
    def export(s):   # CSV (sections in one file), JSON, or a PNG of the overlay plots
        if len(s.res) < 2: s.xmsg.config(text="Nothing to export yet."); return
        path = filedialog.asksaveasfilename(defaultextension='.csv', initialfile="engine_comparison", filetypes=[("CSV data", "*.csv"), ("JSON data", "*.json"), ("PNG image of the plots", "*.png")])
        if not path: return
        ext = os.path.splitext(path)[1].lower(); D = s.data(); a, b = D['A'], D['B']
        if ext == '.png': s.fig.savefig(path, dpi=200, facecolor='white')
        elif ext == '.json':
            with open(path, 'w', encoding='utf-8') as f: json.dump(clean(D), f, indent=1)
        else:
            with open(path, 'w', newline='', encoding='utf-8') as f:
                w = csv.writer(f); w.writerow(["ENGINE COMPARISON", time.strftime('%Y-%m-%d %H:%M:%S')]); w.writerow(["", "A: " + a['type'], "B: " + b['type']]); w.writerow(["fuel", a['fuel'], b['fuel']]); w.writerow([])
                w.writerow(["INPUTS", "A", "B"])
                for n in a['inputs']: w.writerow([n, a['inputs'][n], b['inputs'][n]])
                w.writerow([]); w.writerow(["OUTPUTS", "A", "B"])
                for n in a['outputs']: w.writerow([n, cl(a['outputs'][n]), cl(b['outputs'][n])])
                w.writerow([]); w.writerow(["STATIONS", "engine", "station", "mach", "T_K", "p_Pa", "V_ms"])
                for k in 'AB':
                    for st in D[k]['stations']: w.writerow(["", k, st['station'], st['mach'], st['T_K'], st['p_Pa'], st['V_ms']])
                w.writerow([]); w.writerow(["PROFILE ALONG THE ENGINE", "engine", "position_m", "flow_time_ms", "pressure_Pa", "temperature_K", "velocity_ms", "mach"])
                for k in 'AB':
                    pr = D[k]['profile']
                    for i in range(len(pr['position_m'])): w.writerow(["", k, pr['position_m'][i], pr['flow_time_ms'][i], pr['pressure_Pa'][i], pr['temperature_K'][i], pr['velocity_ms'][i], pr['mach'][i]])
                w.writerow([]); w.writerow(["WARNINGS", "engine", "message"])
                for k in 'AB':
                    for m_ in D[k]['warnings']: w.writerow(["", k, m_])
        s.xmsg.config(text="Saved " + os.path.basename(path))
    def snap(s, k):
        if k not in s.res: return None
        v = {n: x.get() for n, x in s.v[k].items()}; v['kind'] = s.kind[k].get(); v['fuel'] = s.fuel[k].get()
        return dict(src="Compare %s: %s" % (k, v['kind'].title()), vals=v, P=s.P[k], r=s.res[k], alt=v['alt'])
    def table(s):   # better value = green, worse = red; ties and informational rows stay neutral
        a, b = s.res['A'], s.res['B']; s.wins = {'A': 0, 'B': 0}
        for k in 'AB': s.hdr[k].config(text="%s: %s" % (k, s.kind[k].get().title()))
        for (name, fn, fmt, dr), (la, lb) in zip(METRICS, s.cells):
            x, y = fn(a, s.P['A']), fn(b, s.P['B']); w = ''; ca = cb = ('#fff', INK)
            if dr and np.isfinite(x) and np.isfinite(y) and abs(x - y) > 1e-3 * max(abs(x), abs(y), 1e-9):
                w = 'A' if (x > y) == (dr > 0) else 'B'; s.wins[w] += 1; good, bad = ('#dcfce7', '#166534'), ('#fee2e2', '#991b1b'); ca, cb = (good, bad) if w == 'A' else (bad, good)
            la.config(text=fmt % x, bg=ca[0], fg=ca[1]); lb.config(text=fmt % y, bg=cb[0], fg=cb[1])
    def verdict(s):
        a, b = s.res['A'], s.res['B']; pc = lambda x, y: (y - x) / abs(x) * 100 if abs(x) > 1e-9 else 0
        L = ["Engine A wins %d metrics and Engine B wins %d (ties and informational rows not counted)." % (s.wins['A'], s.wins['B']),
             "B vs A: thrust %+.0f %%, thermal efficiency %+.1f points, specific impulse %+.0f %%, fuel flow %+.0f %%." % (pc(a['F'], b['F']), (b['eth'] - a['eth']) * 100, pc(a['Isp'], b['Isp']), pc(a['mf'], b['mf']))]
        if not s.link.get() and (abs(s.P['A']['M0'] - s.P['B']['M0']) > .01 or abs(s.P['A']['p0'] - s.P['B']['p0']) > 1): L.append("Flight conditions differ: this compares design points, not like for like.")
        for k, r in (('A', a), ('B', b)):
            if r['flags']: L.append("Engine %s warnings: %s" % (k, "; ".join(r['flags'])))
        put(s.txt, "\n\n".join(L))
    def plots(s):
        s.fig.clear(); s.lines = {}; axs = s.fig.subplots(1, 3); cols = {'A': ACC, 'B': CB}
        for ax, (key, ttl, sc, lg) in zip(axs, (('p', "Pressure (kPa)", 1e-3, True), ('T', "Temperature (K)", 1, False), ('V', "Velocity (m/s)", 1, False))):
            for k in 'AB':
                pr = s.prof[k]; x = pr['u'] * LTOT; y = pr[key] * sc; ax.plot(x, y, color=cols[k], alpha=.25, lw=1.5)
                tr, = ax.plot([], [], color=cols[k], lw=2.2, label="%s: %s" % (k, s.kind[k].get())); mk, = ax.plot([], [], 'o', color=cols[k], ms=7, mec='#111'); s.lines.setdefault(k, []).append((tr, mk, x, y))
            for ub, n in zip(UB[:5], '01234'): ax.axvline(ub * LTOT, color='#9aa8c4', ls=':', lw=.8); ax.text(ub * LTOT, .97, n, transform=ax.get_xaxis_transform(), fontsize=7, ha='center', va='top', color=MUTED)
            if lg: ax.set_yscale('log')
            ax.set_title(ttl, fontsize=9); ax.set_xlabel("position along engine (m)", fontsize=8); ax.tick_params(labelsize=7); ax.grid(alpha=.3); ax.set_facecolor('#fff'); ax.set_xlim(0, LTOT)
        axs[0].legend(fontsize=7, loc='best'); s.fig.tight_layout(); s.fc.draw_idle()
    def pstep(s):   # one shared clock: each engine's parcel advances in real flow time, so the faster flow gets through first
        now = time.time(); dt = min(now - s.pt, .1); s.pt = now; tot = max(p['tot'] for p in s.prof.values()); s.tau = (s.tau + dt / PASS_S * tot) % (tot * 1.15)
        for k, pr in s.prof.items():
            i = min(int(np.searchsorted(pr['t'], min(s.tau, pr['tot']))), len(pr['t']) - 1); s.pi[k] = i
            for tr, mk, x, y in s.lines.get(k, []): tr.set_data(x[:i + 1], y[:i + 1]); mk.set_data([x[i]], [y[i]])
        s.nf += 1
        if s.nf % 2 == 0: s.fc.draw_idle()
    def anim(s):
        if len(s.prof) == 2 and s.winfo_viewable():
            s.pstep()
            for k in 'AB':
                pr = s.prof[k]; i = s.pi[k]
                draw_engine(s.cv[k], s.res[k], s.P[k], s.parts[k], (pr['u'][i], "t %.2f ms  M %.2f  T %.0f K  p %.1f kPa" % (pr['t'][i], pr['M'][i], pr['T'][i], pr['p'][i] / 1e3)), "%s: %s" % (k, s.kind[k].get().upper()))
        s.after(40, s.anim)

# ---------------------------------------------------------------- Report tab
YKEYS = {"Thrust (kN)": 'F', "Thermal efficiency (%)": 'eth', "Specific impulse (s)": 'Isp', "Fuel flow (kg/s)": 'mf', "TSFC (kg/(N h))": 'tsfc'}
SWEEP = [("Altitude (km)", 'alt', 0, 60), ("Flight Mach", 'M0', .5, 12), ("Total ramp angle (deg)", 'th', 0, 25), ("Number of ramps", 'nr', 1, 3), ("Inlet area A1 (m²)", 'A1', .05, 1),
         ("A2/A1", 'r2', .3, 3.5), ("A3/A2", 'r3', .5, 3), ("A4/A3", 'r4', .5, 6), ("Equivalence ratio φ", 'phi', .02, 1.2), ("Combustion efficiency", 'etac', .5, 1)]
PALETTE = ['#4361ee', '#f08c00', '#16a34a', '#9333ea', '#e11d48', '#0891b2']

def set_var(P, k, x):
    P = dict(P); A1, A2, A3, A4 = P['A']; r2, r3, r4 = A2 / A1, A3 / A2, A4 / A3
    if k == 'alt': P['T0'], P['p0'] = atm(x * 1000)
    elif k == 'M0': P['M0'] = x
    elif k == 'th': P['theta'] = x
    elif k == 'nr': P['nr'] = round(x)
    elif k in ('phi', 'etac'): P[k] = x
    else:
        if k == 'A1': A1 = x
        elif k == 'r2': r2 = x
        elif k == 'r3': r3 = x
        else: r4 = x
        A2 = A1 * r2; A3 = A2 * r3; A4 = A3 * r4; P['A'] = (A1, A2, A3, A4)
    return P

def get_var(e, k):
    P = e['P']; A1, A2, A3, A4 = P['A']
    return {'alt': e['alt'], 'M0': P['M0'], 'th': P['theta'], 'nr': P['nr'], 'A1': A1, 'r2': A2 / A1, 'r3': A3 / A2, 'r4': A4 / A3, 'phi': P['phi'], 'etac': P['etac']}[k]

def peak_of(runs, key):
    c = [e for e in runs if np.isfinite(e['m'][key])]
    return (min if key == 'tsfc' else max)(c, key=lambda e: e['m'][key]) if c else None

def draw_history(ax, runs, key, label):
    srcs = list(dict.fromkeys(e['src'] for e in runs))
    for i, sn in enumerate(srcs):
        pts = [(e['n'], e['m'][key]) for e in runs if e['src'] == sn and np.isfinite(e['m'][key])]
        if pts: ax.plot(*zip(*pts), marker='o', ms=4, lw=1.6, color=PALETTE[i % len(PALETTE)], label=sn)
    pk = peak_of(runs, key)
    if pk: ax.plot([pk['n']], [pk['m'][key]], '*', color='#f59e0b', ms=16, mec='#111', zorder=5); ax.annotate("%s %.3g (run %d)" % ("best" if key == 'tsfc' else "peak", pk['m'][key], pk['n']), (pk['n'], pk['m'][key]), textcoords='offset points', xytext=(8, 8), fontsize=8)
    ax.set_xlabel("run number", fontsize=8); ax.set_ylabel(label, fontsize=8); ax.tick_params(labelsize=7); ax.grid(alpha=.3); ax.set_facecolor('#fff')
    if srcs: ax.legend(fontsize=7, loc='best')

class Collapsible(ttk.Frame):
    def __init__(s, master, title, open_=False, on_open=None):
        super().__init__(master); s.title = title; s.on_open = on_open; s.open = False
        s.hd = tk.Label(s, anchor='w', bg='#fff', fg=INK, font=('TkDefaultFont', 10, 'bold'), padx=12, pady=8, cursor='hand2', highlightbackground=LINE, highlightthickness=1); s.hd.pack(fill='x')
        s.hd.bind('<Button-1>', lambda e: s.toggle()); s.body = ttk.Frame(s); s.mark()
        if open_: s.toggle()
    def mark(s): s.hd.config(text=("▼  " if s.open else "▶  ") + s.title)
    def toggle(s):
        s.open = not s.open
        if s.open: s.body.pack(fill='x', pady=(4, 8))
        else: s.body.pack_forget()
        s.mark()
        if s.open and s.on_open: s.after(10, s.on_open)

class ReportTab(ttk.Frame):
    def __init__(s, master):
        super().__init__(master); s.sel = None; s.sdata = None; s.peak = {}; s.auto = tk.BooleanVar(value=True); s.flt = tk.StringVar(value="All sources"); s.hy = tk.StringVar(value="Thrust (kN)")
        s.sy = tk.StringVar(value="Thrust (kN)"); s.sx = tk.StringVar(value="Equivalence ratio φ"); REPORT.listeners.append(s.on_run)
        top = ttk.Frame(s); top.pack(fill='x', pady=(0, 8)); ttk.Label(top, text="Report", font=('TkDefaultFont', 16, 'bold')).pack(side='left', padx=(2, 16))
        ttk.Checkbutton(top, text="Auto-report when variables change", variable=s.auto, command=lambda: setattr(REPORT, 'auto', s.auto.get())).pack(side='left')
        s.fb = ttk.Combobox(top, textvariable=s.flt, values=["All sources"], state='readonly', width=22); s.fb.pack(side='left', padx=10); s.fb.bind('<<ComboboxSelected>>', lambda e: s.refill())
        Btn(top, text="Capture now", style='Ghost.TButton', command=REPORT.capture_now).pack(side='left'); Btn(top, text="Export report", command=s.export).pack(side='left', padx=6)
        Btn(top, text="Clear history", style='Ghost.TButton', command=s.clear).pack(side='left'); Btn(top, text="Modeling assumptions", style='Ghost.TButton', command=lambda: show_assump('rep')).pack(side='right')
        s.msg = ttk.Label(top, text="", foreground=MUTED); s.msg.pack(side='right', padx=10)
        body = ttk.Frame(s); body.pack(fill='both', expand=True); left = ttk.Frame(body); left.pack(side='left', fill='y', padx=(0, 10))
        cg = ttk.Frame(left); cg.pack(fill='x'); s.cards = {}
        for i, (key, cap, col) in enumerate((('F', "Peak thrust", ACC), ('eth', "Peak thermal efficiency", '#16a34a'), ('Isp', "Peak specific impulse", '#9333ea'), ('tsfc', "Lowest fuel use (TSFC)", '#f08c00'))):
            st = Stat(cg, cap, col, 16); st.grid(row=i // 2, column=i % 2, sticky='nsew', padx=3, pady=3); cg.columnconfigure(i % 2, weight=1); st.bind_click(lambda k=key: s.goto(k)); st.set("-", "", "no runs yet"); s.cards[key] = st
        tf = ttk.Frame(left); tf.pack(fill='both', expand=True, pady=(6, 0)); s.tv = ttk.Treeview(tf, columns=('t', 'src', 'chg', 'F', 'eth', 'st'), height=16)
        for c, t, w in (('#0', 'No.', 38), ('t', 'Time', 62), ('src', 'Source', 110), ('chg', 'What changed', 190), ('F', 'kN', 55), ('eth', 'η %', 48), ('st', 'Status', 62)): s.tv.heading(c, text=t); s.tv.column(c, width=S(w), anchor='w' if c in ('src', 'chg', '#0') else 'e')
        sb = ttk.Scrollbar(tf, command=s.tv.yview); s.tv.configure(yscrollcommand=sb.set); sb.pack(side='right', fill='y'); s.tv.pack(side='left', fill='both', expand=True)
        s.tv.tag_configure('warn', foreground='#c2410c'); s.tv.bind('<<TreeviewSelect>>', s.pick)
        rbox, inner = scrolled(body, 560); rbox.pack(side='left', fill='both', expand=True)
        df = ttk.LabelFrame(inner, text="Selected run report"); df.pack(fill='x', pady=(0, 8)); fr, s.det = card(df); s.det.config(height=15, font=('Consolas', 9)); fr.pack(fill='both', expand=True)
        put(s.det, "Nothing here yet. Change a slider on the Ramjet, Scramjet, Compare or a mission page and a run appears here about a second later.")
        s.c1 = Collapsible(inner, "Output across runs (peak marked)", True, s.g1); s.c1.pack(fill='x'); b1 = ttk.Frame(s.c1.body); b1.pack(fill='x')
        ttk.Label(b1, text="Output").pack(side='left'); c = ttk.Combobox(b1, textvariable=s.hy, values=list(YKEYS), state='readonly', width=24); c.pack(side='left', padx=6); c.bind('<<ComboboxSelected>>', s.g1); s.f1, s.k1 = s.mkfig(s.c1.body)
        s.c2 = Collapsible(inner, "Peak finder: sweep one input of the selected run", False, s.g2); s.c2.pack(fill='x'); b2 = ttk.Frame(s.c2.body); b2.pack(fill='x')
        ttk.Label(b2, text="Output").pack(side='left'); c = ttk.Combobox(b2, textvariable=s.sy, values=list(YKEYS), state='readonly', width=20); c.pack(side='left', padx=4); c.bind('<<ComboboxSelected>>', s.g2)
        ttk.Label(b2, text="Input").pack(side='left', padx=(8, 0)); c = ttk.Combobox(b2, textvariable=s.sx, values=[v[0] for v in SWEEP], state='readonly', width=22); c.pack(side='left', padx=4); c.bind('<<ComboboxSelected>>', s.g2); Btn(b2, text="Export graph + data", style='Ghost.TButton', command=s.exps).pack(side='left', padx=4)
        s.pk = ttk.Label(s.c2.body, text="", foreground=INK, wraplength=520); s.pk.pack(fill='x', pady=2); s.f2, s.k2 = s.mkfig(s.c2.body)
        s.c3 = Collapsible(inner, "Efficiency vs thrust trade-off (all runs)", False, s.g3); s.c3.pack(fill='x'); s.f3, s.k3 = s.mkfig(s.c3.body)
    def mkfig(s, parent):
        fig = Figure(figsize=(5.8, 2.6), dpi=90, facecolor=BG); cv = FigureCanvasTkAgg(fig, parent); cv.get_tk_widget().pack(fill='x'); return fig, cv
    def runs_f(s): return [e for e in REPORT.runs if s.flt.get() in ("All sources", e['src'])]
    def status(s, e): return "OK" if not e['r']['flags'] else "%d warn" % len(e['r']['flags'])
    def add_row(s, e):
        s.tv.insert('', 'end', iid=str(e['n']), text=str(e['n']), values=(e['t'], e['src'], e['changes'], "%.2f" % e['m']['F'], "%.1f" % e['m']['eth'], s.status(e)), tags=('warn',) if e['r']['flags'] else ())
    def on_run(s, e):
        srcs = list(dict.fromkeys(x['src'] for x in REPORT.runs)); s.fb['values'] = ["All sources"] + srcs
        if s.flt.get() in ("All sources", e['src']): s.add_row(e); s.tv.see(str(e['n'])); s.tv.selection_set(str(e['n']))
        s.peaks(); s.g1(); s.g3()
    def refill(s):
        s.tv.delete(*s.tv.get_children())
        for e in s.runs_f(): s.add_row(e)
        s.peaks(); s.g1(); s.g3()
    def clear(s): s.tv.delete(*s.tv.get_children()); s.sel = None; s.peak = {}; REPORT.clear(); s.refill()
    def pick(s, ev=None):
        sel = s.tv.selection()
        if sel: s.show(REPORT.runs[int(sel[0]) - 1])
    def show(s, e): s.sel = e; put(s.det, e['text']); s.g2()
    def goto(s, key):
        pk = s.peak.get(key)
        if pk and s.tv.exists(str(pk['n'])): s.tv.selection_set(str(pk['n'])); s.tv.see(str(pk['n']))
    def peaks(s):
        runs = s.runs_f()
        for key, fm, un in (('F', "%.2f", "kN"), ('eth', "%.1f", "%"), ('Isp', "%.0f", "s"), ('tsfc', "%.3f", "kg/(N h)")):
            pk = peak_of(runs, key); s.peak[key] = pk; st = s.cards[key]
            if pk: st.set(fm % pk['m'][key], un, "run %d: %s" % (pk['n'], pk['src']))
            else: st.set("-", "", "no runs yet")
    def g1(s, *_):
        if not s.c1.open: return
        s.f1.clear(); ax = s.f1.add_subplot(111); runs = s.runs_f(); draw_history(ax, runs, YKEYS[s.hy.get()], s.hy.get())
        if not runs: ax.text(.5, .5, "No runs yet", ha='center', transform=ax.transAxes)
        s.f1.tight_layout(); s.k1.draw_idle()
    def g2(s, *_):   # sweep one input of the selected run with everything else held; mark the peak
        if not s.c2.open: return
        e = s.sel or (REPORT.runs[-1] if REPORT.runs else None); s.f2.clear(); ax = s.f2.add_subplot(111)
        if e is None: ax.text(.5, .5, "No runs yet", ha='center', transform=ax.transAxes); s.k2.draw_idle(); return
        key = YKEYS[s.sy.get()]; nm, k, lo, hi = next(v for v in SWEEP if v[0] == s.sx.get()); xs = np.array([1., 2., 3.]) if k == 'nr' else np.linspace(lo, hi, 40); ys = []
        for x in xs:
            try: r = engine(set_var(e['P'], k, x)); ys.append(metrics_of(r)[key] if not any(b in f for f in r['flags'] for b in BADK) else np.nan)
            except Exception: ys.append(np.nan)
        ys = np.array(ys); s.sdata = dict(xlabel=nm, x=xs, series=[("%s (run %d, %s)" % (s.sy.get(), e['n'], e['src']), ys)]); ax.plot(xs, ys, color=ACC, lw=2, marker='o' if k == 'nr' else None); x0 = get_var(e, k); cur = e['m'][key]; ax.axvline(x0, color=MUTED, ls='--', lw=1)
        if np.isfinite(ys).any():
            i = int((np.nanargmin if key == 'tsfc' else np.nanargmax)(ys)); ax.plot([xs[i]], [ys[i]], '*', color='#f59e0b', ms=16, mec='#111', zorder=5)
            gap = abs(ys[i] - cur) / max(abs(ys[i]), 1e-9) * 100; s.pk.config(text="%s %.3g at %s = %.3g. Run #%d sits at %.3g, %.0f %% %s the %s." % ("Best" if key == 'tsfc' else "Peak", ys[i], nm, xs[i], e['n'], x0, gap, "above" if key == 'tsfc' else "below", "best" if key == 'tsfc' else "peak"))
        else: s.pk.config(text="No valid (unchoked) flow anywhere in this range.")
        ax.plot([x0], [cur], 'o', color='#111', ms=7); ax.set_xlabel(nm + "   (dashed line = this run; gaps = invalid flow)", fontsize=8); ax.set_ylabel(s.sy.get(), fontsize=8); ax.tick_params(labelsize=7); ax.grid(alpha=.3); ax.set_facecolor('#fff')
        s.f2.tight_layout(); s.k2.draw_idle()
    def g3(s, *_):
        if not s.c3.open: return
        s.f3.clear(); ax = s.f3.add_subplot(111); runs = [e for e in s.runs_f() if np.isfinite(e['m']['F'] + e['m']['eth'])]
        if runs:
            xs = [e['m']['F'] for e in runs]; ys = [e['m']['eth'] for e in runs]; sc = ax.scatter(xs, ys, c=[e['n'] for e in runs], cmap='viridis', s=40, edgecolors='#111', linewidths=.5, zorder=3); s.f3.colorbar(sc, ax=ax, label="run #")
            front = []; best = -1e9
            for e in sorted(runs, key=lambda e: -e['m']['F']):
                if e['m']['eth'] > best: front.append(e); best = e['m']['eth']
            front.sort(key=lambda e: e['m']['F']); ax.plot([e['m']['F'] for e in front], [e['m']['eth'] for e in front], color='#f59e0b', lw=1.5, zorder=2, label="best trade-offs")
            ax.scatter([e['m']['F'] for e in front], [e['m']['eth'] for e in front], s=150, facecolors='none', edgecolors='#f59e0b', linewidths=2, zorder=4); ax.legend(fontsize=7, loc='best')
        else: ax.text(.5, .5, "No runs yet", ha='center', transform=ax.transAxes)
        ax.set_xlabel("Thrust (kN)", fontsize=8); ax.set_ylabel("Thermal efficiency (%)", fontsize=8); ax.tick_params(labelsize=7); ax.grid(alpha=.3); ax.set_facecolor('#fff'); s.f3.tight_layout(); s.k3.draw_idle()
    def exps(s):
        if not s.sdata: s.msg.config(text="Open the peak finder first."); return
        p = export_plot(s.f2, s.sdata, "peak_finder")
        if p: s.msg.config(text=p)
    def summary(s, runs):
        L = []
        for key, nm, fm, un in (('F', "Peak thrust", "%.2f", "kN"), ('eth', "Peak thermal efficiency", "%.1f", "%"), ('Isp', "Peak specific impulse", "%.0f", "s"), ('tsfc', "Lowest TSFC", "%.3f", "kg/(N h)")):
            pk = peak_of(runs, key)
            if pk: L.append("%s: %s %s (run %d, %s)" % (nm, fm % pk['m'][key], un, pk['n'], pk['src']))
        return L
    def export(s):
        runs = s.runs_f()
        if not runs: s.msg.config(text="Nothing to export yet."); return
        path = filedialog.asksaveasfilename(defaultextension='.html', initialfile="engine_report", filetypes=[("HTML report", "*.html"), ("Text report", "*.txt"), ("CSV table", "*.csv")])
        if not path: return
        ext = os.path.splitext(path)[1].lower()
        if ext == '.csv':
            with open(path, 'w', newline='', encoding='utf-8') as f:
                w = csv.writer(f); w.writerow(["run", "time", "source", "changes", "thrust_kN", "thermal_eff_pct", "propulsive_eff_pct", "overall_eff_pct", "isp_s", "fuel_flow_kg_s", "tsfc_kg_N_h", "warnings"])
                for e in runs: m = e['m']; w.writerow([e['n'], e['t'], e['src'], e['changes'], round(m['F'], 3), round(m['eth'], 2), round(m['epr'], 2), round(m['eov'], 2), round(m['Isp'], 1), round(m['mf'], 4), round(m['tsfc'], 4) if np.isfinite(m['tsfc']) else '', len(e['r']['flags'])])
        elif ext == '.txt':
            with open(path, 'w', encoding='utf-8') as f: f.write("ENGINE REPORT\n\n" + "\n".join(s.summary(runs)) + "\n\n" + ("\n" + "-" * 70 + "\n").join(e['text'] for e in runs))
        else:
            imgs = ""
            for key, lab in (('F', "Thrust (kN)"), ('eth', "Thermal efficiency (%)")):
                fig = Figure(figsize=(7, 2.8), facecolor='#fff'); ax = fig.add_subplot(111); draw_history(ax, runs, key, lab); fig.tight_layout(); buf = io.BytesIO(); fig.savefig(buf, format='png', dpi=110)
                imgs += "<img style='max-width:100%%' src='data:image/png;base64,%s'>" % base64.b64encode(buf.getvalue()).decode()
            rows = "".join("<tr><td>%d</td><td>%s</td><td>%s</td><td>%s</td><td>%.2f</td><td>%.1f</td><td>%.0f</td><td>%s</td></tr>" % (e['n'], e['t'], html.escape(e['src']), html.escape(e['changes']), e['m']['F'], e['m']['eth'], e['m']['Isp'], s.status(e)) for e in runs)
            det = "".join("<h3>Run %d: %s</h3><pre>%s</pre>" % (e['n'], html.escape(e['src']), html.escape(e['text'])) for e in runs)
            doc = ("<html><head><meta charset='utf-8'><title>Engine report</title><style>body{font-family:sans-serif;max-width:980px;margin:2em auto;color:#1f2a44}table{border-collapse:collapse;width:100%%}td,th{border:1px solid #e2e8f4;padding:4px 8px;font-size:13px}"
                   "th{background:#eef2fb}pre{background:#f7f9fd;padding:12px;border-radius:8px;white-space:pre-wrap;font-size:12px}</style></head><body><h1>Engine report</h1><h2>Peaks</h2><ul>%s</ul>%s"
                   "<h2>Run history</h2><table><tr><th>#</th><th>Time</th><th>Source</th><th>What changed</th><th>Thrust kN</th><th>Thermal %%</th><th>Isp s</th><th>Status</th></tr>%s</table><h2>Run details</h2>%s</body></html>") % (
                "".join("<li>%s</li>" % html.escape(x) for x in s.summary(runs)), imgs, rows, det)
            with open(path, 'w', encoding='utf-8') as f: f.write(doc)
        s.msg.config(text="Saved " + os.path.basename(path))

# ---------------------------------------------------------------- Lows and Highs game
SKY = [(0, (150, 210, 255)), (12, (70, 130, 215)), (25, (20, 40, 110)), (40, (5, 8, 30))]
def sky(a):
    a = min(max(a, 0), 40)
    for (a0, c0), (a1, c1) in zip(SKY, SKY[1:]):
        if a <= a1: u = (a - a0) / (a1 - a0); return tuple(x + (y - x) * u for x, y in zip(c0, c1))
def hexc(c): return '#%02x%02x%02x' % tuple(int(x) for x in c)
def mix(c1, c2, u): return tuple(x + (y - x) * u for x, y in zip(c1, c2))

class Switch(tk.Canvas):
    def __init__(s, master, command):
        super().__init__(master, width=60, height=28, bg=BG, highlightthickness=0, cursor='hand2'); s.on = False; s.cmd = command
        s.bind('<Button-1>', lambda e: s.toggle()); s.draw()
    def toggle(s): s.on = not s.on; s.draw(); s.cmd(s.on)
    def draw(s):
        s.delete('all'); col = '#e0533d' if s.on else ACC
        s.create_oval(2, 2, 28, 26, fill=col, outline=''); s.create_oval(32, 2, 58, 26, fill=col, outline=''); s.create_rectangle(15, 2, 45, 27, fill=col, outline='')
        x = 46 if s.on else 14; s.create_oval(x - 10, 6, x + 10, 22, fill='#fff', outline='')

class Game(ttk.Frame):
    AMAX = 40   # altitude range (km); about 10 km is visible at once, scaled to the window
    MODES = {False: dict(name="SUPERSONIC", M=3.0, mode='ram', A=(.25, .625, .625, 1.25), th=12, nr=2, phi=.6, g=10, gl="1.0x"),
             True: dict(name="HYPERSONIC", M=7.0, mode='scram', A=(.25, .175, .315, .79), th=14, nr=3, phi=.25, g=18, gl="1.8x")}
    def __init__(s, master):
        super().__init__(master); s.cfg = s.MODES[False]; s.fuel = "-"; s.thr = 0; s.drag = 0; s.ratio = 0; s.t = 20.0; s.state = 'idle'; s.hold = False; s.wtxt = ""
        s.gen = 0; s.alt = 4.0; s.vy = 0.0; s.scroll = 0.0; s.trail = []
        bar = ttk.Frame(s); bar.pack(fill='x', pady=8)
        ttk.Label(bar, text="Supersonic (Mach 3 ramjet)", font=('TkDefaultFont', 11, 'bold')).pack(side='left', padx=(12, 8))
        s.sw = Switch(bar, s.setmode); s.sw.pack(side='left')
        ttk.Label(bar, text="Hypersonic (Mach 7 scramjet, heavier gravity)", font=('TkDefaultFont', 11, 'bold')).pack(side='left', padx=8)
        Btn(bar, text="Start", command=s.start, takefocus=False).pack(side='right', padx=12)
        Btn(bar, text="Modeling assumptions", style='Ghost.TButton', command=lambda: show_assump('game'), takefocus=False).pack(side='right')
        s.cv = tk.Canvas(s, width=700, height=420, highlightthickness=0, bg='#9fd3ff')
        ttk.Label(s, text="Hold SPACE, the up arrow or the left mouse button to climb. Release to descend. Net thrust = engine thrust - aerodynamic drag.").pack(side='bottom', pady=4)
        s.rl = tk.Label(s, text="Mission report appears here after each run.", bg='#fff', fg=INK, justify='left', anchor='w', padx=12, pady=8, wraplength=880, font=('TkDefaultFont', 9)); s.rl.pack(side='bottom', fill='x', padx=12); s.cv.pack(fill='both', expand=True)
        s.bind('<Configure>', lambda e: s.rl.config(wraplength=max(e.width - 40, 300)))
        s.clouds = [(random.random(), random.uniform(.5, 14), random.uniform(.6, 1.6)) for _ in range(45)]
        s.stars = [(random.random(), random.uniform(24, 40)) for _ in range(90)]
        s.cv.bind('<ButtonPress-1>', lambda e: setattr(s, 'hold', True)); s.cv.bind('<ButtonRelease-1>', lambda e: setattr(s, 'hold', False))
        top = s.winfo_toplevel()
        for k in ('space', 'Up'):
            top.bind('<KeyPress-%s>' % k, lambda e: setattr(s, 'hold', True), add='+'); top.bind('<KeyRelease-%s>' % k, lambda e: setattr(s, 'hold', False), add='+')
        s.draw()
    def setmode(s, hyper): s.gen += 1; s.state = 'idle'; s.cfg = s.MODES[hyper]; s.alt = 4.0; s.vy = 0; s.trail = []; s.draw()
    def start(s):
        cfg = s.cfg; s.fuel = random.choice(list(FUELS)); s.lhv = FUELS[s.fuel][0]; n = s.AMAX + 1
        s.Fn, s.D, s.mf, s.dke, s.q = (np.zeros(n) for _ in range(5)); s.err = 0.0
        for h in range(n):
            T0, p0 = atm(h * 1000)
            P = dict(mode=cfg['mode'], M0=cfg['M'], T0=T0, p0=p0, A=cfg['A'], theta=cfg['th'], nr=cfg['nr'], phi=cfg['phi'], fuel=s.fuel, etac=.95, window=True)
            try:
                r = engine(P); d = drag(P, r['V0']); s.Fn[h] = r['F'] - d; s.D[h] = d; s.mf[h] = r['mf']; s.dke[h] = r['dke']; s.q[h] = r['q']; s.err = max(s.err, *r['err'].values())
            except Exception: s.Fn[h] = -1e5
        s.fmax = max(s.Fn.max(), 1.0); s.best = int(np.argmax(s.Fn)); s.A = dict(T=0, r=0, fuel=0, Q=0, dke=0, imp=0, t90=0, tpos=0, e2=0, tq=0)
        s.t = 20.0; s.alt = 4.0; s.vy = 0.0; s.trail = []; s.hold = False; s.state = 'run'
        s.last = time.time(); s.gen += 1; s.cv.focus_set(); s.loop(s.gen)
    def loop(s, g):
        if g != s.gen or s.state != 'run': return
        now = time.time(); dt = min(now - s.last, .05); s.last = now; s.t -= dt; s.scroll += dt; n = s.AMAX + 1
        s.vy = max(-5, min(5, s.vy + ((24 if s.hold else 0) - s.cfg['g']) * dt)); s.alt += s.vy * dt   # lift 24 while held, gravity always
        if s.alt < 0 or s.alt > s.AMAX: s.alt = min(max(s.alt, 0), s.AMAX); s.vy = 0
        ia = lambda arr: float(np.interp(s.alt, range(n), arr)); F = ia(s.Fn); s.thr = F; s.drag = ia(s.D); q = ia(s.q)
        s.ratio = min(max(F / s.fmax, 0), 1); A = s.A; A['T'] += dt; A['r'] += s.ratio * dt; A['fuel'] += ia(s.mf) * dt; A['Q'] += ia(s.mf) * s.lhv * dt
        A['dke'] += ia(s.dke) * dt; A['imp'] += F * dt; A['t90'] += dt * (s.ratio >= .9); A['tpos'] += dt * (F > 0); A['e2'] += (s.alt - s.best) ** 2 * dt; A['tq'] += dt * (q > Q_MAX)
        s.wtxt = "WARN: drag exceeds thrust" if F < 0 else "WARN: dynamic pressure limit" if q > Q_MAX else ""
        if s.t <= 0: s.finish()
        s.draw(); s.after(33, s.loop, g)
    def finish(s):
        s.state = 'over'; A = s.A; T = max(A['T'], 1e-6); s.score = round(100 * A['r'] / T, 1); s.saved = save_score("LowsHighs-" + s.cfg['name'], s.score)
        eth = 100 * A['dke'] / A['Q'] if A['Q'] > 0 else 0; isp = A['imp'] / (A['fuel'] * G0) if A['fuel'] > 0 else 0
        s.rl.config(text=("Mission report: %s, %s fuel, Mach %.0f\nPerformance index (mean net thrust / best achievable at this Mach and fuel): %.1f %%\n"
            "Thermodynamic efficiency (time-averaged thermal): %.1f %%\nEnergy consumption: %.1f kg fuel (%.2f GJ); effective Isp from net thrust %.0f s\n"
            "Operating time: %.1f s at >= 90 %% of peak net thrust; %.1f s with positive net thrust (of %.0f s)\n"
            "Stability: altitude-hold RMS error %.1f km from the thrust-optimal %d km; dynamic pressure above the %d kPa limit for %.1f s\n"
            "Model conservation check: worst mass/energy/momentum closure error %.2g %% (%s)") % (
            s.cfg['name'].title(), s.fuel, s.cfg['M'], s.score, eth, A['fuel'], A['Q'] / 1e9, isp, A['t90'], A['tpos'], T, math.sqrt(A['e2'] / T), s.best, Q_MAX / 1e3, A['tq'],
            s.err * 100, "PASS" if s.err < .01 else "CHECK: choked or invalid flow at some altitudes"))
    def draw(s):
        c = s.cv; c.delete('all'); W = max(s.cv.winfo_width(), 400); H = max(s.cv.winfo_height(), 300); P = H / 10; z = UIS; cy = H * .45; jx = W * .74; now = time.time(); A = s.alt
        for y in range(0, H, 9): c.create_rectangle(0, y, W, y + 10, fill=hexc(sky(A + (cy - y) / P)), outline='')
        for xf, a in s.stars:
            y = cy - (a - A) * P
            if 0 < y < H: x = (xf * W + s.scroll * 8) % W; c.create_oval(x, y, x + 2, y + 2, fill='#fff', outline='')
        for xf, a, z in s.clouds:
            y = cy - (a - A) * P
            if -50 < y < H + 50:
                x = (xf * W + s.scroll * 60 * z) % (W + 300) - 150
                c.create_oval(x - 40 * z, y - 12 * z, x + 40 * z, y + 12 * z, fill='#f6faff', outline=''); c.create_oval(x - 18 * z, y - 24 * z, x + 28 * z, y + 4 * z, fill='#f6faff', outline='')
        gy = cy + A * P
        if gy < H: c.create_rectangle(0, gy, W, H, fill='#5a9a52', outline=''); c.create_rectangle(0, gy, W, gy + 6, fill='#3f7a3c', outline='')
        for k in range(max(0, int(A - (H - cy) / P)), min(s.AMAX, int(A + cy / P) + 1) + 1):   # altitude axis moves with the jet
            y = cy - (k - A) * P; col = '#12305a' if k < 14 else '#e8f0ff'
            c.create_line(0, y, 22 if k % 5 == 0 else 10, y, fill=col)
            if k % 5 == 0: c.create_line(0, y, W, y, fill=col, stipple='gray12'); c.create_text(28, y, text="%d km" % k, anchor='w', fill=col, font=('TkDefaultFont', 10, 'bold'))
        for a, b in zip(s.trail, s.trail[1:]):
            c.create_line(jx + (now - a[0]) * 220, cy - (a[1] - A) * P, jx + (now - b[0]) * 220, cy - (b[1] - A) * P, fill=hexc(mix((190, 215, 255), (255, 110, 40), b[2])), width=4)
        tl = -s.vy * 3; fl = 10 + 50 * s.ratio
        c.create_polygon(jx + 10, cy - 8, jx + 26, cy - 24, jx + 30, cy - 8, fill='#dfe6f2', outline='#33415c')
        c.create_polygon(jx - 42, cy + tl, jx - 5, cy - 10, jx + 26, cy - 8, jx + 30, cy + 8, jx - 5, cy + 10, fill='#f2f5fa', outline='#33415c')
        c.create_polygon(jx + 30, cy - 6, jx + 30 + fl, cy, jx + 30, cy + 6, fill='#ffb020', outline='')
        if s.state == 'run': s.trail.append((now, s.alt, s.ratio)); s.trail = [q for q in s.trail if now - q[0] < 3.5]
        pc = mix(sky(A + (cy - (H - 100)) / P), (6, 16, 30), .68)   # "translucent" panel: dark tint of the sky behind it
        c.create_rectangle(14 * z, H - 226 * z, 380 * z, H - 14 * z, fill=hexc(pc), outline='#35e08a')
        c.create_text(28 * z, H - 218 * z, anchor='nw', text="> engine monitor", fill='#35e08a', font=('Consolas', 11, 'bold'))
        rows = [("MODE", "%s  M%.0f" % (s.cfg['name'], s.cfg['M'])), ("FUEL", s.fuel.upper()), ("GRAVITY", s.cfg['gl']), ("ALTITUDE", "%s m" % format(int(A * 1000), ',')),
                ("NET THRUST", "%.2f kN" % (s.thr / 1e3)), ("DRAG", "%.2f kN" % (s.drag / 1e3)), ("EFFICIENCY", "%3d%%  %s" % (s.ratio * 100, '#' * int(s.ratio * 12))), ("TIMER", "%4.1f s" % max(s.t, 0))]
        for i, (k, v) in enumerate(rows):
            y = H + (i * 19 - 196) * z; c.create_text(28 * z, y, anchor='nw', text=k, fill='#9fc2d6', font=('Consolas', 11)); c.create_text(150 * z, y, anchor='nw', text=v, fill='#f2fff8', font=('Consolas', 12, 'bold'))
        if s.wtxt: c.create_text(28 * z, H - 40 * z, anchor='nw', text=s.wtxt, fill='#ff9b8a', font=('Consolas', 11, 'bold'))
        if s.state != 'run':
            c.create_rectangle(W / 2 - 290, 30, W / 2 + 290, 170, fill='#0d1b2e', outline='#35e08a')
            msg = ("LOWS AND HIGHS  -  %s\nFind the altitude of peak NET thrust (engine thrust minus drag) for 20 s.\n%s\nPress Start" % (s.cfg['name'], "Gravity is 1.8x: it is harder to hold altitude." if s.cfg['g'] > 10 else "Too low: drag wins. Too high: thin air starves the engine.")
                   if s.state == 'idle' else "MISSION COMPLETE\nPerformance index %.1f %%  (best saved %.1f)\nPeak net thrust was at about %d km - full report below" % (s.score, s.saved, s.best))
            c.create_text(W / 2, 100, text=msg, fill='#f2fff8', font=('TkDefaultFont', 13, 'bold'), justify='center')

TUTORIAL = """# Welcome
Every tab is interactive: move a slider and the engine, the diagrams and the numbers update straight away. Each tab has a 'Modeling assumptions' button that explains what the model includes and neglects.

# Sandboxes (Ramjet and Scramjet)
Freestream: tick 'standard atmosphere' and move Altitude, or untick it and set temperature and pressure yourself. Mach and velocity are linked.
Inlet shocks: the total ramp angle is split over the ramps (oblique shocks). A ramjet adds a final normal shock, so the flow becomes subsonic; a scramjet stays supersonic all the way through.
Areas: A1 inlet entry, A2 inlet exit / combustor entry, A3 combustor exit, A4 nozzle exit. Tick the ratio box to type A2/A1, A3/A2 and A4/A3 instead.
Fuel: choose a fuel and an equivalence ratio. Too much heat causes thermal choking, which shows up as a warning.
Plots: a fluid parcel is followed through the engine in slow motion. Pressure, temperature and velocity are plotted against flow time, and a ring moves along the engine picture at the same moment.\nFeedback: the 'What changed?' card explains the physics of the slider you just moved and shows old and new outputs. The 'Performance feedback' card reports thermodynamic efficiency, energy consumption, operating time, stability, conservation-balance errors and any operating limits exceeded.

# Report
The Report page logs a run automatically about a second after you stop changing a variable on the Ramjet, Scramjet, Compare or Maximizing the Inlet pages. Each run records what changed, the inputs, the outputs and the performance feedback. Click a row to read its report; click a peak card to jump to the best run. Use Capture now for a manual snapshot, the source filter to focus on one page, and Export report to save HTML, text or CSV.
The three collapsible graphs show the output across runs with the peak starred, a peak finder that sweeps one input of the selected run to locate the peak output, and an efficiency vs thrust trade-off with the best trade-offs highlighted.

# Compare engines
Pick a matchup (ramjet vs ramjet, scramjet vs scramjet or ramjet vs scramjet) and switch between Engine A and Engine B to edit each one. Keep 'Same flight conditions' ticked for a fair test. The table shows thrust, efficiencies, Isp, fuel use and limits for both engines with the better value in green and the worse in red. The plots overlay pressure, temperature and velocity along the engine while a fluid parcel from each engine races through in slow motion, so the faster flow arrives first. Export data saves both engines' inputs, outputs, station values, warnings and the full pressure, temperature and velocity profiles as CSV or JSON, or the overlay plots as a PNG.

# Mission: Lows and Highs
Use the switch to pick Supersonic (Mach 3 ramjet) or Hypersonic (Mach 7 scramjet with 1.8x gravity, much harder to control).
A random fuel is chosen. Hold SPACE, the up arrow or the left mouse button to climb and release to descend.
Net thrust is engine thrust minus aerodynamic drag, so flying too low wastes thrust on drag and flying too high starves the engine. Hold the altitude of peak net thrust for 20 seconds.
The score is an engineering performance index (mean net thrust divided by the best achievable), and a report gives efficiency, fuel energy, operating time, stability and limit violations.

# Missions: Maximizing the Inlet
Each mission has its own page under Missions in the sidebar: Combustion Function, Geometry Maxing, The Perfect Thrust, Efficiency Tuner, Optimizing Fuel Air Ratios, Inner Workings and How High?. Press New challenge on any page for a fresh random engine (ramjet or scramjet) with a random set of fixed design variables. You only control the free variables, and the target is always reachable.
The prompt box at the top shows the goal. It is slightly red until the target is reached, then fades to green; the result is saved automatically with its margin over the target.
Hints stay hidden until you press Hint. Each press reveals the next one: which input matters most, which direction to move it, then an approximate value. If the flow is choked or unstarted, the hint tells you which control to change instead.
The graph is also hidden until you press Show graph. Pick an output and one input with a from/to range; it shows two examples, A (your current design) and B (a design you pin) so you can compare how each responds. Gaps mean the flow chokes or unstarts there. Export graph + data saves the picture (PNG, PDF or SVG) and a CSV of the plotted values with the same file name; the Mach vs altitude plot and the Report peak finder have the same button. Exports are static, with no animation.
How High? is about Mach: at every altitude from 0 to 35 km the vehicle cruises at the highest Mach where thrust still balances drag, and the goal is to lift your top cruising Mach above Mach 3, 5 or 7. Altitude is not an input. The Mach vs altitude plot shows the whole range, and you can pin a design (B) to compare against it. Your inputs are the ramp angle and number of ramps, the diffuser and nozzle area ratios, and the fuel ratio.
Optimizing Fuel Air Ratios reports the fuel-air mass ratio (fuel flow divided by air flow): use the geometry to get the required thrust from as little fuel per kg of air as possible.
"""

ASSUME = """# Shared engine model (all tabs)|shared
- Ideal gas, p = rho R T with R = 287 J/kg/K for air and combustion products.
- Constant specific heats: gamma = 1.4 (cp 1005 J/kg/K) before combustion, gamma = 1.33 (cp 1157 J/kg/K) after.
- Steady-state, steady-flow, quasi-1D: uniform pressure, temperature and velocity across each station; no transient mass or energy storage.
- Inlet diffuser and nozzle are adiabatic and frictionless (isentropic); no boundary layers, no heat loss to the walls.
- Shocks are adiabatic: weak-solution oblique shocks (equal turning per ramp) and a normal shock, with total-pressure loss from the standard relations.
- No leakage, bleed or spillage: all captured air passes through the engine. A1 is the flow area at the inlet entry (after the shock system).
- Fuel is perfectly mixed and burned between stations 2 and 3. Heat release = combustion efficiency x fuel flow x lower heating value. Fuel mass is added to the exhaust; its own momentum and enthalpy are neglected.
- Combustor: one control volume with a momentum balance, wall pressure on the area change taken as the entry pressure. Thermal choking is reported when no valid solution exists.
- Real-gas dissociation losses are lumped into a cap Tt3 <= 3200 K; extra fuel energy above it is lost and lowers thermal efficiency.
- Potential energy changes are neglected. Kinetic energy changes are kept, because they create the thrust.
- Thrust is uninstalled net thrust: m_e V_e - m_0 V_0 + (p_e - p_0) A_e, with no nozzle divergence loss and no external drag.
- Standard atmosphere (ISA), piecewise, 0 to 60 km.
- Efficiencies: thermal = gain in kinetic energy of the jet (using the effective exhaust speed F/m0 + V0, which includes pressure thrust and neglects the fuel mass) / fuel energy; propulsive = F V0 / kinetic-energy gain; overall = F V0 / fuel energy.
- Time plots: a fluid parcel is followed through an assumed 3 m long engine (shocks and freestream 0.3 m, inlet 0.84 m, combustor 0.84 m, nozzle 0.78 m, exhaust 0.24 m). Inlet and nozzle values use local isentropic area-Mach relations with linear area change (the nozzle first converges to a throat when its entry is subsonic). Combustor values are smoothly interpolated between its entry and exit states, as if heat release were spread over the duct. Shocks are instantaneous jumps. Flow time is the integral of dx/V, played back in slow motion.
- Conservation checks: mass, stagnation enthalpy and combustor momentum residuals are computed from the solved states; an error above 1 % is flagged CHECK.
# Ramjet sandbox|ram
- Compression by oblique ramps plus a terminal normal shock; subsonic diffuser and combustor; converging-diverging nozzle choked at the throat.
- Intended for roughly Mach 1.5 to 5. Below Mach 1.5 there is almost no ram compression, which is flagged.
# Scramjet sandbox|scram
- No normal shock: the flow stays supersonic through the combustor, using supersonic-branch area-Mach relations. A subsonic flow is reported as inlet unstart.
- Intended for Mach 4 and above. Finite-rate mixing and ignition delay are lumped into the fixed combustion efficiency; shock/boundary-layer interaction and wall heat transfer are not modelled.
# Report|rep
- A run is logged when no variable has changed for about 1.1 s, and only if something differs from the last logged design of that page (or on Capture now). The first entry for each page is its starting design.
- Each run stores the full engine solution, so reports use exactly the shared engine model and its assumptions.
- Peak finder: sweeps one input of the selected run over its allowed range (40 points) with every other input held. Points with choked, unstarted or detached flow are excluded, so the peak is always a valid design within that range.
- Peaks across runs are the best of the runs you have tried, not a global optimum. Lowest TSFC is the best (minimum) value.
- The trade-off plot highlights runs not beaten in both thrust and thermal efficiency by any other run.
# Compare engines|cmp
- Each engine is solved independently with the shared engine model; the two flows do not interact.
- 'Same flight conditions' forces both engines to the same altitude and Mach, which is the fair test. Untick it to compare engines at their own design points.
- Areas are entered as A1 plus ratios. Combustion efficiency is a fixed value per engine (no pressure dependence).
- Thrust scales with inlet area, so thrust per inlet area and specific thrust are shown as size-independent metrics, alongside the efficiencies.
- Green marks the better value and red the worse: higher thrust, efficiency, Isp and specific thrust, or lower TSFC and warning count. Differences under 0.1 % count as ties; other rows are informational and stay neutral.
- Both engines use the same assumed 3 m length, so the parcel race shows real differences in flow speed.
# Lows and Highs game|game
- Each altitude is a steady-state engine solution at constant Mach (an autothrottle holds Mach). Supersonic uses the ramjet at Mach 3, hypersonic the scramjet at Mach 7.
- Net thrust = engine thrust - drag, with a parabolic drag polar for level flight (lift = weight): D = q S CD0 + k W^2 / (q S), S = 3 m^2, CD0 = 0.012, k = 0.15, W = 15 kN. Low altitude means large parasitic drag; high altitude means low air density (little thrust) and higher induced drag. This gives an interior optimum.
- Combustion efficiency depends on combustor pressure, eta_c = 0.95 exp(-0.5 (ln(p2/p_opt)/0.9)^2), with a fuel-specific best pressure p_opt. This is a simple engineering stand-in for ignition and mixing limits, not measured data.
- Vertical motion is a simplified point mass (lift 24 m/s^2 while a key is held, gravity 10 or 18 m/s^2, speed limit 5 km/s). It is a control task, not a trajectory simulation.
- Score = time-averaged net thrust / best achievable net thrust. Reported efficiency and fuel use integrate the engine model over the run. Dynamic-pressure limit: 150 kPa.
# Maximizing the Inlet missions|mis
- Each challenge picks a ramjet (Mach 3) or scramjet (Mach 6), randomizes the fixed design variables, and sets a target from a hidden, valid reference design, so the target is always reachable. Targets are 95 % of that design's output (105 % for a fuel-flow limit), or its exact value inside a tolerance band.
- Designs with choked, unstarted or detached flow count as invalid and cannot meet a target.
- How High?: neither Mach nor altitude is an input. For each altitude from 0 to 35 km (2.5 km steps) the cruise Mach is the highest valid Mach (0.25 steps, Mach 2 to 12) where engine thrust >= drag in steady level flight (drag polar above). The mission output is the top of that curve. The target is Mach 3 (ramjet), 5 (either engine) or 7 (scramjet), and the hidden design exceeds it by at least 0.3.
- Fuel-air mass ratio = fuel mass flow / air mass flow = equivalence ratio x the fuel's stoichiometric ratio, so for a fixed fuel it can only be lowered by getting the thrust from a smaller phi (better geometry).
- Hints use the hidden reference design and a local sensitivity check; the reference is one valid answer, not the only one.
- Graphs re-solve the full engine model at each point (28 points per curve; the top-cruise-Mach graph uses a coarser 5 km / 0.5 Mach search with 18 points); gaps mark invalid flow.
- Combustion efficiency is a free or fixed input (no pressure dependence). The saved score is the margin over the target (%), recorded automatically when the target is first met.
"""

def show_assump(topic):
    APP['nb'].select(APP['tab']); APP['txt'].yview(topic + '_m')

class Nav(ttk.Frame):
    """Light, friendly sidebar with colour-coded sections; scrolls when the window is short."""
    COL = {"ENGINES": '#4f6df5', "ANALYSIS": '#9333ea', "MISSIONS": '#f08c00', "LEARN": '#16a34a'}
    def __init__(s, master):
        super().__init__(master); s.w = S(236); s.side = tk.Frame(s, bg='#fff', width=s.w); s.side.pack(side='left', fill='y'); s.side.pack_propagate(False); tk.Frame(s, bg=LINE, width=1).pack(side='left', fill='y')
        s.sc = tk.Canvas(s.side, bg='#fff', highlightthickness=0, width=s.w); s.sc.pack(fill='both', expand=True); s.inner = tk.Frame(s.sc, bg='#fff'); s.sc.create_window((0, 0), window=s.inner, anchor='nw', width=s.w)
        s.inner.bind('<Configure>', lambda e: s.sc.configure(scrollregion=s.sc.bbox('all'))); wheel = lambda e: s.sc.yview_scroll(-1 if (e.delta > 0 or e.num == 4) else 1, 'units')
        s.side.bind('<Enter>', lambda e: [s.sc.bind_all(ev, wheel) for ev in ('<MouseWheel>', '<Button-4>', '<Button-5>')]); s.side.bind('<Leave>', lambda e: [s.sc.unbind_all(ev) for ev in ('<MouseWheel>', '<Button-4>', '<Button-5>')])
        tk.Label(s.inner, text="Ramjet & Scramjet Lab", bg='#fff', fg=ACC, font=('TkDefaultFont', 14, 'bold'), justify='left', wraplength=s.w - S(30)).pack(anchor='w', padx=S(20), pady=(S(22), 0))
        tk.Label(s.inner, text="Learn by tinkering", bg='#fff', fg=MUTED, font=('TkDefaultFont', 9)).pack(anchor='w', padx=S(20), pady=(0, S(8)))
        s.body = ttk.Frame(s); s.body.pack(side='left', fill='both', expand=True); s.body.rowconfigure(0, weight=1); s.body.columnconfigure(0, weight=1); s.items = {}; s.cur = None; s.dot = ACC
    def heading(s, text): s.dot = s.COL.get(text, ACC); tk.Label(s.inner, text=text, bg='#fff', fg=MUTED, font=('TkDefaultFont', 8, 'bold')).pack(anchor='w', padx=S(20), pady=(S(12), S(2)))
    def add(s, frame, text):
        row = tk.Frame(s.inner, bg='#fff', cursor='hand2'); row.pack(fill='x', padx=S(10), pady=1); d = tk.Label(row, text="\u25cf", bg='#fff', fg=s.dot, font=('TkDefaultFont', 8)); d.pack(side='left', padx=(S(10), S(6)))
        b = tk.Label(row, text=text, anchor='w', justify='left', wraplength=s.w - S(84), bg='#fff', fg=INK, font=('TkDefaultFont', 10), pady=S(6)); b.pack(side='left', fill='x', expand=True)
        for w in (row, d, b): w.bind('<Button-1>', lambda e: s.select(frame)); w.bind('<Enter>', lambda e: s.hov(frame, True)); w.bind('<Leave>', lambda e: s.hov(frame, False))
        frame.grid(in_=s.body, row=0, column=0, sticky='nsew', padx=S(20), pady=S(14)); frame.grid_remove(); s.items[frame] = (row, d, b)
        if s.cur is None: s.select(frame)
    def paint(s, frame, bg, fg, bold):
        row, d, b = s.items[frame]
        for w in (row, d, b): w.config(bg=bg)
        b.config(fg=fg, font=('TkDefaultFont', 10, 'bold' if bold else 'normal'))
    def hov(s, frame, on):
        if s.cur is not frame: s.paint(frame, '#f1f4fb' if on else '#fff', INK, False)
    def select(s, frame):
        if s.cur is not None: s.cur.grid_remove(); s.paint(s.cur, '#fff', INK, False)
        s.cur = frame; frame.grid(); s.paint(frame, '#e6ebff', ACC, True)

def rrect(c, x1, y1, x2, y2, r, **kw):
    pts = [x1 + r, y1, x2 - r, y1, x2, y1, x2, y1 + r, x2, y2 - r, x2, y2, x2 - r, y2, x1 + r, y2, x1, y2, x1, y2 - r, x1, y1 + r, x1, y1]
    return c.create_polygon(pts, smooth=True, **kw)

class Tile(tk.Canvas):
    """Rounded card that grows toward the edges of its cell when hovered."""
    def __init__(s, parent, title, desc, cmd, w=None, h=None):
        s.w, s.h = w or S(268), h or S(132); super().__init__(parent, width=s.w, height=s.h, bg=BG, highlightthickness=0, cursor='hand2')
        s.m0, s.m1 = S(12), S(2); s.m = s.tm = s.m0; s.busy = False; s.title, s.desc = title, desc
        s.bind('<Enter>', lambda e: s.go(s.m1)); s.bind('<Leave>', lambda e: s.go(s.m0)); s.bind('<Button-1>', lambda e: cmd()); s.draw()
    def go(s, t):
        s.tm = t
        if not s.busy: s.busy = True; s.step()
    def step(s):
        if s.m == s.tm: s.busy = False; return
        s.m += 1 if s.tm > s.m else -1; s.draw(); s.after(10, s.step)
    def draw(s):
        m = s.m; hot = m < s.m0; s.delete('all'); rrect(s, m + 2, m + 4, s.w - m + 2, s.h - m + 4, 20, fill='#e3e8f5', outline='')   # soft shadow
        rrect(s, m, m, s.w - m, s.h - m, 20, fill='#fff', outline=ACC if hot else LINE, width=2 if hot else 1)
        s.create_text(m + S(18), m + S(30), anchor='w', text=s.title, fill=ACC if hot else INK, font=('TkDefaultFont', 12, 'bold'), width=s.w - 2 * m - S(32))
        s.create_text(m + S(18), m + S(50), anchor='nw', text=s.desc, fill=MUTED, width=s.w - 2 * m - S(32), font=('TkDefaultFont', 9))

def main():
    global UIS
    root = tk.Tk(); APP['root'] = root; UIS = max(1.0, root.winfo_fpixels('1i') / 96.0); root.title("Ramjet & Scramjet Lab"); root.geometry("%dx%d" % (min(1400, root.winfo_screenwidth() - 60), min(940, root.winfo_screenheight() - 110))); root.minsize(min(1180, root.winfo_screenwidth() - 40), min(720, root.winfo_screenheight() - 80)); style(root)
    nav = Nav(root); nav.pack(fill='both', expand=True); b = nav.body
    home = ttk.Frame(b); ram = EngineFrame(b, 'ram'); sc = EngineFrame(b, 'scram'); cmp_ = Compare(b); game = Game(b); mis = {n: MissionTab(b, n) for n in MISSIONS}; rep_ = ReportTab(b); tut = ttk.Frame(b); asm = ttk.Frame(b)
    nav.add(home, "Home"); nav.heading("ENGINES"); nav.add(ram, "Ramjet"); nav.add(sc, "Scramjet"); nav.add(cmp_, "Compare engines"); nav.heading("ANALYSIS"); nav.add(rep_, "Report")
    nav.heading("MISSIONS"); nav.add(game, "Lows and Highs")
    for n, f in mis.items(): nav.add(f, n)
    nav.heading("LEARN"); nav.add(tut, "Tutorial"); nav.add(asm, "Assumptions")
    ban = tk.Canvas(home, height=S(130), bg=BG, highlightthickness=0); ban.pack(fill='x', pady=(8, 18))
    def paint(e=None):
        ban.delete('all'); bh = max(ban.winfo_height(), 100); rrect(ban, 2, 2, max(ban.winfo_width(), 300) - 2, bh - 4, 28, fill=ACC, outline='')
        ban.create_text(36, bh * .36, anchor='w', text="Welcome! Let's explore how ramjets and scramjets fly", fill='#fff', font=('TkDefaultFont', 22, 'bold'))
        ban.create_text(36, bh * .68, anchor='w', text="Slide, compare and play: everything updates as you go.", fill='#dbe3ff', font=('TkDefaultFont', 12))
    ban.bind('<Configure>', paint)
    qs = ttk.Frame(home); qs.pack(anchor='w', pady=(0, 14)); ttk.Label(qs, text="Not sure where to start?", foreground=MUTED).pack(side='left', padx=(2, 10))
    for t_, f_ in (("1  Play with a sandbox", ram), ("2  Compare two engines", cmp_), ("3  Try a mission", mis["Combustion Function"])): Btn(qs, text=t_, style='Ghost.TButton', command=lambda f_=f_: nav.select(f_)).pack(side='left', padx=4)
    g = ttk.Frame(home); g.pack(anchor='w')
    items = [(ram, "Ramjet sandbox", "Shocks, subsonic combustion and live time plots."), (sc, "Scramjet sandbox", "Supersonic combustion at Mach 5 and above."),
             (cmp_, "Compare engines", "Ramjet vs ramjet, scramjet vs scramjet, or ramjet vs scramjet."), (game, "Lows and Highs", "Fly to the altitude of peak net thrust."),
             (rep_, "Report", "Auto-generated run reports with collapsible peak graphs."), (mis["Combustion Function"], "Target missions", "Seven challenges with some design variables fixed."), (tut, "Tutorial", "How every mode works."), (asm, "Modeling assumptions", "What each model includes and neglects.")]
    for i, (f, t, d) in enumerate(items): Tile(g, t, d, lambda f=f: nav.select(f)).grid(row=i // 3, column=i % 3, padx=4, pady=4)
    try: best = json.load(open(SCORES)); ttk.Label(home, text="Your best results: " + ",  ".join("%s %.3g" % kv for kv in best.items()), foreground=MUTED).pack(anchor='w', pady=10)
    except Exception: pass
    def doc(frame, text):
        t = tk.Text(frame, wrap='word', bg='#fff', relief='flat', padx=36, pady=24, font=('TkDefaultFont', 11), spacing1=2, spacing3=6, highlightthickness=1, highlightbackground=LINE)
        t.tag_configure('h', font=('TkDefaultFont', 15, 'bold'), foreground=ACC, spacing1=14); t.pack(fill='both', expand=True)
        for ln in text.splitlines():
            if ln.startswith('# '):
                title, _, key = ln[2:].partition('|')
                if key: t.mark_set(key + '_m', 'end-1c'); t.mark_gravity(key + '_m', 'left')
                t.insert('end', title + '\n', 'h')
            else: t.insert('end', ('  \u2022 ' + ln[2:] if ln.startswith('- ') else ln) + '\n')
        t.config(state='disabled'); return t
    doc(tut, TUTORIAL); APP.update(nb=nav, tab=asm, txt=doc(asm, ASSUME))
    root.mainloop()

if __name__ == "__main__": main()
