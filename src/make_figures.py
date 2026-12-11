#!/usr/bin/env python3
"""Generate 3 publication-grade vector PDF + PNG figures for the Av(1324) barrier bound paper."""
import json
import math
import os
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(ROOT, "data")
FIG_DIR = os.path.join(ROOT, "paper", "figures")
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.2,
    "axes.linewidth": 0.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

BLUE = "#1B4F72"
TEAL = "#148F77"
RED = "#A93226"
AMBER = "#B9770E"
GRAY = "#566573"
LGRAY = "#D5D8DC"


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), gridspec_kw={"width_ratios": [1.08, 1.0]})

    # Left panel: Historical progression 2012-2026
    labels = [
        "CJS (2012)",
        "Bóna (2014)",
        "Bóna (2015)",
        "BBEPP (2020)",
        "Brignall (Oct 2026)",
        "This work ($k=3$)",
        "This work ($k=4$)",
    ]
    vals = [16.0, 13.93, 13.73718, 13.5, 13.167248, 13.065308, 13.061659]
    colors = [GRAY, GRAY, GRAY, "#5D6D7E", AMBER, TEAL, BLUE]
    x = np.arange(len(labels))
    bars = ax1.bar(x, vals, width=0.58, color=colors, edgecolor="#1C2833", linewidth=0.7, zorder=3)
    ax1.axhline(math.exp(math.pi * math.sqrt(2.0 / 3.0)), color=RED, linestyle="--", linewidth=1.1,
                label=r"CJS conj. $e^{\pi\sqrt{2/3}} \approx 13.002$", zorder=4)
    ax1.axhline(13.0532, color=BLUE, linestyle=":", linewidth=1.1,
                label=r"$(x,s_1)$ $\infty$-lookahead floor $\approx 13.053$", zorder=4)
    ax1.set_ylim(12.85, 16.45)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, rotation=27, ha="right", fontsize=8.0)
    ax1.set_ylabel(r"Rigorous upper bound on $\mathrm{gr}(\mathrm{Av}(1324))$")
    ax1.set_title("(a) Historical progression of upper bounds (2012–2026)", pad=8)
    ax1.grid(axis="y", linestyle=":", alpha=0.45, zorder=0)
    for rect, v in zip(bars, vals):
        ax1.text(rect.get_x() + rect.get_width() / 2, v + 0.06, f"{v:.3f}" if v >= 13.5 else f"{v:.4f}",
                 ha="center", va="bottom", fontsize=7.4, fontweight="bold" if v < 13.1 else "normal")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor=LGRAY)

    # Right panel: Zoomed 2026 lookahead frontier
    k_bri = [1, 2, 3]
    y_bri = [13.279, 13.175, 13.167248]  # Brignall 2026 k=1,2,3 progression
    k_ours = [2, 3, 4]
    y_ours_4p = [13.115121, 13.079735, 13.0797]  # 4-param (y1,y2) without s1 split
    y_ours_s1 = [13.150191, 13.065308, 13.061659]  # Certified (x, s1) 2-param model

    ax2.plot(k_bri, y_bri, "o--", color=AMBER, linewidth=1.5, markersize=6,
             label="Brignall (Oct 2026, 4-letter alphabet)")
    ax2.plot([2, 3], [13.115121, 13.079735], "s:", color="#7D3C98", linewidth=1.4, markersize=5.5,
             label=r"6-letter barrier + $(y_1, y_2)$ (no $s_1$ split)")
    ax2.plot([3, 4], [13.065308, 13.061659], "D-", color=BLUE, linewidth=2.0, markersize=7,
             label=r"Certified $(x, s_1)$ barrier (this work)")
    ax2.axhline(13.053217, color=BLUE, linestyle=":", linewidth=1.2,
                label=r"Exact $(x,s_1)$ $\infty$-lookahead floor ($13.0532$)")
    ax2.axhline(math.exp(math.pi * math.sqrt(2.0 / 3.0)), color=RED, linestyle="--", linewidth=1.2,
                label=r"CJS conjecture ($13.0020$)")

    ax2.annotate(r"Brignall record: $13.1672$", xy=(3, 13.167248), xytext=(2.05, 13.195),
                 arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.0), fontsize=8.0, color="#7E5109")
    ax2.annotate(r"Lean-certified $k=3$: $13.0653$", xy=(3, 13.065308), xytext=(1.05, 13.073),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.0), fontsize=7.9, color=TEAL, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor="none", alpha=0.88))
    ax2.annotate(r"Record $k=4$: $13.0617$" + "\n" + r"($-0.1056$ vs Brignall)", xy=(4, 13.061659), xytext=(2.65, 13.020),
                 arrowprops=dict(arrowstyle="->", color=BLUE, lw=1.1), fontsize=8.0, color=BLUE, fontweight="bold")

    ax2.set_xlim(0.8, 4.35)
    ax2.set_ylim(12.99, 13.30)
    ax2.set_xticks([1, 2, 3, 4])
    ax2.set_xlabel(r"Lookahead buffer depth $k$")
    ax2.set_ylabel(r"Upper bound on $\mathrm{gr}(\mathrm{Av}(1324))$")
    ax2.set_title(r"(b) Zoomed 2026 lookahead frontier & $(x, s_1)$ barrier", pad=8)
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor=LGRAY, fontsize=7.6)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(os.path.join(FIG_DIR, "fig1_progression.pdf"), bbox_inches="tight")
    fig.savefig(os.path.join(FIG_DIR, "fig1_progression.png"), dpi=220, bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.3), gridspec_kw={"width_ratios": [1.05, 1.05]})

    # Left panel: Geometric proof of Theorem 1(a) (General (p,q)-External Barrier)
    ax1.set_xlim(0, 10)
    ax1.set_ylim(0, 10)
    ax1.set_xticks([])
    ax1.set_yticks([])
    ax1.set_xlabel(r"Position coordinate $x$ (left to right)")
    ax1.set_ylabel(r"Value coordinate $y$ (bottom to top)")
    ax1.set_title(r"(a) Proof of Theorem 1(a): $(p,q)$-External Barrier", pad=8)

    # Shaded horizontal strip (y(b), y(r))
    ax1.axhspan(3.6, 6.4, color="#FEF9E7", alpha=0.9, zorder=0)
    ax1.axhline(3.6, color=BLUE, linestyle="--", linewidth=0.9, alpha=0.7)
    ax1.axhline(6.4, color=RED, linestyle="--", linewidth=0.9, alpha=0.7)
    ax1.text(0.25, 5.0, "Horizontal strip\n" + r"$y(b) < y < y(r)$:" + "\n" + r"$< p$ blue $\bar{b}$," + "\n" + r"$< q$ red $\bar{r}$",
             fontsize=7.8, color="#7D6608", va="center",
             bbox=dict(boxstyle="round,pad=0.3", facecolor="white", edgecolor="#D4AC0D", alpha=0.9))

    # Points: f_j (1), r (3), b (2), e_i (4)
    fj = (1.6, 1.4)
    f_in = (2.8, 4.7)
    r_pt = (3.8, 6.4)
    b_pt = (6.2, 3.6)
    e_in = (7.4, 5.2)
    ei = (8.6, 8.0)

    # Staircase separator curve (schematic)
    sx = np.linspace(0.6, 9.4, 100)
    sy = 9.5 - 0.85 * sx
    ax1.plot(sx, sy, color=GRAY, linestyle="-.", linewidth=0.9, alpha=0.55)
    ax1.text(7.6, 1.5, "Staircase boundary:\n" + r"$y(r)>y(b)\Rightarrow x(r)<x(b)$",
             fontsize=7.4, color=GRAY, ha="center")

    # Forbidden 1324 pattern polyline
    px = [fj[0], r_pt[0], b_pt[0], ei[0]]
    py = [fj[1], r_pt[1], b_pt[1], ei[1]]
    ax1.plot(px, py, color="#1C2833", linewidth=1.6, linestyle="-", zorder=2)

    # Draw points
    ax1.scatter([fj[0], f_in[0]], [fj[1], f_in[1]], s=75, facecolors="white", edgecolors=RED, linewidths=1.8, zorder=4)
    ax1.scatter([r_pt[0]], [r_pt[1]], s=85, color=RED, zorder=4)
    ax1.scatter([b_pt[0]], [b_pt[1]], s=85, color=BLUE, zorder=4)
    ax1.scatter([ei[0], e_in[0]], [ei[1], e_in[1]], s=75, facecolors="white", edgecolors=BLUE, linewidths=1.8, zorder=4)

    ax1.text(fj[0] + 0.25, fj[1] - 0.50, r"$f_j \in \bar{r}$ (1)" + "\n" + r"$y(f_j)<y(b)$", fontsize=8.0, color=RED)
    ax1.text(f_in[0] + 0.25, f_in[1] - 0.15, r"$\bar{r}$ in strip", fontsize=7.3, color=RED, alpha=0.9)
    ax1.text(r_pt[0] - 0.35, r_pt[1] + 0.35, r"$r \in r_q$ (3)", fontsize=8.5, color=RED, fontweight="bold")
    ax1.text(b_pt[0] + 0.22, b_pt[1] - 0.55, r"$b \in b_p$ (2)", fontsize=8.5, color=BLUE, fontweight="bold")
    ax1.text(e_in[0] + 0.22, e_in[1] - 0.12, r"$\bar{b}$ in strip", fontsize=7.3, color=BLUE, alpha=0.9)
    ax1.text(ei[0] - 2.35, ei[1] - 0.35, r"$e_i \in \bar{b}$ (4)" + "\n" + r"$y(e_i)>y(r)$", fontsize=8.0, color=BLUE)

    ax1.text(5.0, 9.25, r"Pigeonhole $\Rightarrow$ forbidden $\mathbf{1324}$ pattern $(f_j, r, b, e_i)$!",
             ha="center", fontsize=8.3, fontweight="bold", color="#1C2833",
             bbox=dict(boxstyle="round,pad=0.25", facecolor="#FADBD8", edgecolor=RED, lw=0.9))

    # Right panel: Exact 6-reachable-state (c0, c1) minimal barrier automaton for K = 2
    ax2.set_xlim(-0.6, 5.6)
    ax2.set_ylim(-0.7, 3.8)
    ax2.axis("off")
    ax2.set_title(r"(b) $9$-state $(c_0, c_1)$ deficit automaton ($K=2$; $6$-state min.\ quotient)", pad=8)

    # Check reachable (c0, c1) states from (0,0):
    # From (0,0): b1->(1,0), b2->(2,0); from (1,0): r0->(0,1); from (2,0): r0->(0,2);
    # from (0,1): b1->(1,1), b2->(2,1); from (0,2): b1->(1,2), b2->(2,2)!
    # Wait: ALL 9 states (c0, c1) in {0,1,2}^2 ARE reachable! Let's draw the clean 3x3 grid!
    pos = {}
    for c0 in range(3):
        for c1 in range(3):
            pos[(c0, c1)] = (c0 * 2.1 + 0.4, (2 - c1) * 1.35 + 0.35)

    # Color nodes by allowed red internal letters!
    # c0=0, c1=0: r0, r1, r2 ALL allowed (green/teal)
    # c0=0, c1>0: r0, r1 allowed; r2 FORBIDDEN (amber)
    # c0>0: ONLY r0 allowed; r1, r2 FORBIDDEN (red tint)
    for (c0, c1), (nx, ny) in pos.items():
        if c0 == 0 and c1 == 0:
            fc, ec, tag = "#D1F2EB", TEAL, r"$\bar{r}, r_1, r_2$"
        elif c0 == 0:
            fc, ec, tag = "#FCF3CF", AMBER, r"$\bar{r}, r_1$"
        else:
            fc, ec, tag = "#FADBD8", RED, r"$\bar{r}$ only"
        box = FancyBboxPatch((nx - 0.56, ny - 0.34), 1.12, 0.68,
                             boxstyle="round,pad=0.06,rounding_size=0.14",
                             facecolor=fc, edgecolor=ec, linewidth=1.3, zorder=3)
        ax2.add_patch(box)
        ax2.text(nx, ny + 0.08, f"$({c0},{c1})$", ha="center", va="center", fontsize=8.8, fontweight="bold", zorder=4)
        ax2.text(nx, ny - 0.17, tag, ha="center", va="center", fontsize=7.0, color="#2C3E50", zorder=4)

    # Schematic transition annotations (clean legend arrows instead of tangled 54 edges!)
    # Draw key blue transitions on top row c1=0 and red reset arrows to column c0=0!
    def draw_arr(p1, p2, col, rad=0.15, ls="-", lw=1.1):
        arr = FancyArrowPatch(p1, p2, connectionstyle=f"arc3,rad={rad}",
                              arrowstyle="-|>", mutation_scale=10,
                              color=col, linestyle=ls, linewidth=lw, zorder=2)
        ax2.add_patch(arr)

    # Top row blue arrows: (0,0) -> (1,0) [b1], (1,0) -> (2,0) [b2], (2,0) -> (1,0) -> (0,0) [b0]
    draw_arr((0.98, 3.22), (1.92, 3.22), BLUE, rad=-0.22)
    ax2.text(1.45, 3.55, r"$b_1$", color=BLUE, fontsize=7.8, ha="center", fontweight="bold")
    draw_arr((3.08, 3.22), (4.02, 3.22), BLUE, rad=-0.22)
    ax2.text(3.55, 3.55, r"$b_2$", color=BLUE, fontsize=7.8, ha="center", fontweight="bold")
    draw_arr((4.02, 2.88), (3.08, 2.88), BLUE, rad=-0.22, ls="--")
    draw_arr((1.92, 2.88), (0.98, 2.88), BLUE, rad=-0.22, ls="--")
    ax2.text(2.50, 2.58, r"$\bar{b}$ decrements $(c_0, c_1)$", color=BLUE, fontsize=7.3, ha="center",
             bbox=dict(boxstyle="round,pad=0.12", facecolor="white", edgecolor="none", alpha=0.9), zorder=5)

    # Key red r0 arrows: (1,0) -> (0,1) and (2,0) -> (0,2) curved cleanly below (1,1)
    draw_arr((1.95, 2.75), (0.98, 2.02), RED, rad=0.14)
    ax2.text(1.42, 2.30, r"$\bar{r}$", color=RED, fontsize=8.0, fontweight="bold")
    draw_arr((4.15, 2.68), (0.98, 0.55), RED, rad=-0.26)
    ax2.text(3.40, 1.15, r"$\bar{r}: (c_0, c_1)\!\mapsto\!(0, c_0)$", color=RED, fontsize=7.4,
             bbox=dict(boxstyle="round,pad=0.16", facecolor="white", edgecolor="#F5B7B1", alpha=0.95), zorder=5)

    # Bottom caption box summarizing exact transition rules
    ax2.text(2.5, -0.45,
             r"Rules: $\bar{b}\!: (c_0{-}1, c_1{-}1)_+$; $b_1\!: (\max(c_0,1), c_1)$; $b_2\!: (2, c_1)$; "
             r"$\bar{r}\!: (0, c_0)$; $r_1\![c_0{=}0]\!: (0, c_1)$; $r_2\![c_0{=}c_1{=}0]\!: (0,0)$.",
             ha="center", va="center", fontsize=7.4, color="#1C2833",
             bbox=dict(boxstyle="round,pad=0.25", facecolor="#F8F9F9", edgecolor=LGRAY))

    fig.tight_layout(w_pad=1.6)
    fig.savefig(os.path.join(FIG_DIR, "fig2_barrier_automaton.pdf"), bbox_inches="tight")
    fig.savefig(os.path.join(FIG_DIR, "fig2_barrier_automaton.png"), dpi=220, bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    # Load both Krawczyk certificates and k=3/k=4 Bellman weight slack ratios!
    with open(os.path.join(DATA, "krawczyk_34_2125.json")) as fh:
        kc3 = json.load(fh)
    with open(os.path.join(DATA, "krawczyk_149200_8371000.json")) as fh:
        kc4 = json.load(fh)

    def extract_krawczyk_curve(kc):
        d2 = kc["d2"][0] / kc["d2"][1]
        zs, Ds, dzs = [], [], []
        for st in kc["steps"]:
            za = st["za"][0] / st["za"][1]
            zb = st["zb"][0] / st["zb"][1]
            zm = 0.5 * (za + zb)
            Db = st["w_mid"][2][0] / st["w_mid"][2][1]
            Dval = 1.0 + 2.0 * zm + d2 * zm * zm + (zm ** 3) * Db
            zs.append(zm)
            Ds.append(Dval)
            dzs.append(zb - za)
        return np.array(zs), np.array(Ds), np.array(dzs)

    z3, D3, dz3 = extract_krawczyk_curve(kc3)
    z4, D4, dz4 = extract_krawczyk_curve(kc4)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.1), gridspec_kw={"width_ratios": [1.05, 1.0]})

    # Left panel: Exact Pareto curve of (x, s1) floor vs k=3 and k=4 bounds
    xs = np.array([0.700, 0.710, 0.715, 0.720, 0.730, 0.740, 0.745, 0.750, 0.755, 0.760, 0.770, 0.780, 0.790, 0.800])
    fl = np.array([13.05411, 13.05324, 13.05322, 13.05345, 13.05470, 13.05694, 13.05842,
                   13.06013, 13.06208, 13.06424, 13.06924, 13.07508, 13.08173, 13.08918])
    x_k3 = np.array([0.740, 0.745, 0.750, 0.755, 0.760])
    b_k3 = np.array([13.06645, 13.06466, 13.06335, 13.06230, 13.06428])
    x_k4 = np.array([0.740, 0.745, 0.750, 0.755, 0.760])
    b_k4 = np.array([13.06279, 13.05961, 13.06027, 13.06224, 13.06442])

    ax1.plot(xs, fl, "-", color=GRAY, linewidth=1.6, label=r"$\infty$-lookahead floor ($N{=}50$ est.)")
    ax1.plot(x_k3, b_k3, "s--", color=TEAL, linewidth=1.4, markersize=5, label=r"$k=3$ ($7{,}106$ states, $N{=}50$ est.)")
    ax1.plot(x_k4, b_k4, "o-", color=BLUE, linewidth=1.5, markersize=5, label=r"$k=4$ ($48{,}683$ states, $N{=}50$ est.)")
    ax1.scatter([0.75], [13.065308], s=95, marker="*", color=TEAL, edgecolor="#1C2833", linewidth=0.7, zorder=5,
                label=r"Exact-$\mathbb{Q}$ cert. $k=3$: $13.06531$")
    ax1.scatter([0.745], [13.061659], s=95, marker="*", color=RED, edgecolor="#1C2833", linewidth=0.7, zorder=5,
                label=r"Exact-$\mathbb{Q}$ cert. $k=4$: $13.06166$")

    ax1.set_xlim(0.695, 0.805)
    ax1.set_ylim(13.048, 13.095)
    ax1.set_xlabel(r"Internal point / run weight $x$ ($\lambda = 1 + 1/x$)")
    ax1.set_ylabel(r"Upper bound $\lambda \cdot \mu(x, s_1)$")
    ax1.set_title(r"(a) Exact $(x, s_1)$ Pareto frontier vs $\infty$-lookahead floor", pad=8)
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor=LGRAY, fontsize=7.4)

    # Right panel: Certified Krawczyk continuation D(z) and step size dz(z) across [0, z_cert]
    ax2.plot(z3, D3, "-", color=TEAL, linewidth=1.7, label=r"$D(z;\,\frac{3}{4},\frac{21}{25})$ ($66$ Krawczyk boxes)")
    ax2.plot(z4, D4, "--", color=BLUE, linewidth=1.6, label=r"$D(z;\,\frac{149}{200},\frac{837}{1000})$ ($64$ Krawczyk boxes)")
    ax2.axvline(17859 / 100000, color=TEAL, linestyle=":", linewidth=1.0)
    ax2.axvline(7173 / 40000, color=BLUE, linestyle=":", linewidth=1.0)
    ax2.scatter([17859 / 100000, 7173 / 40000], [D3[-1], D4[-1]], color=[TEAL, BLUE], s=42, zorder=5)
    ax2.set_xlabel(r"Series variable $z \in [0, z_{\mathrm{cert}}]$")
    ax2.set_ylabel(r"Weighted domino generating function $D(z; x, s_1)$")
    ax2.set_title(r"(b) Certified rational Krawczyk continuation to $z_{\mathrm{cert}}$", pad=8)
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor=LGRAY, fontsize=7.6)

    # Inset showing adaptive step size dz approaching singularity (log scale)
    ax_in = ax2.inset_axes([0.16, 0.45, 0.45, 0.34])
    ax_in.semilogy(z3, dz3, ".-", color=TEAL, markersize=3, linewidth=1.0)
    ax_in.semilogy(z4, dz4, ".-", color=BLUE, markersize=3, linewidth=1.0)
    ax_in.set_title(r"Adaptive step $\Delta z_j$", fontsize=7.3, pad=2)
    ax_in.tick_params(labelsize=6.8)
    ax_in.grid(True, linestyle=":", alpha=0.4)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(os.path.join(FIG_DIR, "fig3_pareto_krawczyk.pdf"), bbox_inches="tight")
    fig.savefig(os.path.join(FIG_DIR, "fig3_pareto_krawczyk.png"), dpi=220, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("GENERATED 3 VECTOR PDF + PNG FIGURES OK")
