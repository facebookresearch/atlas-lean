# Sheffield's conformal welding theorem and the quantum gravity zipper

Conformally welding two independent $\gamma$-LQG quantum wedges of weights $W_1, W_2 > 0$ with $W_1 + W_2 \ge \gamma^2/2$ according to their $\gamma$-LQG boundary length measures yields a single quantum wedge of weight $W_1 + W_2$ decorated by an independent chordal $\mathrm{SLE}_{\gamma^2}(W_1 - 2; W_2 - 2)$ interface (plain $\mathrm{SLE}_{\gamma^2}$ when $W_1 = W_2 = 2$).

Fix $\gamma \in (0, 2)$ and set $\kappa := \gamma^2 \in (0, 4)$. Let $\mathcal{W}_1$ and $\mathcal{W}_2$ be two independent $\gamma$-LQG quantum wedges of weights $W_1 > 0$ and $W_2 > 0$ with $W_1 + W_2 \ge \frac{\gamma^2}{2}$, each equipped with its $\gamma$-LQG boundary length measure $\nu^\gamma$ on its left and right boundary rays from $0$ to $\infty$. Recall that chordal $\mathrm{SLE}_\kappa(\rho_1; \rho_2)$ with force points at $0^-$ and $0^+$ is the variant of chordal $\mathrm{SLE}_\kappa$ whose Loewner driving process $W_t$ receives additional drift $\frac{\rho_1}{W_t - V_t^-} dt + \frac{\rho_2}{W_t - V_t^+} dt$ from the tracked boundary images $V_t^\pm = g_t(0^\pm)$ (reducing to ordinary chordal $\mathrm{SLE}_\kappa$ when $\rho_1 = \rho_2 = 0$).

1. **Conformal welding of independent wedges:** Almost surely, identifying the right boundary ray of $\mathcal{W}_1$ with the left boundary ray of $\mathcal{W}_2$ by matching equal $\gamma$-LQG boundary lengths from $0$ produces a unique (up to conformal automorphism) quantum surface $\mathcal{W}$ decorated by a simple curve $\eta$ from $0$ to $\infty$ (the welding interface). The welded surface $\mathcal{W}$ has the law of a $\gamma$-LQG quantum wedge of weight $W_1 + W_2$, and the interface $\eta$ is independent of $\mathcal{W}$ with the law of a chordal $\mathrm{SLE}_\kappa(W_1 - 2; W_2 - 2)$ process from $0$ to $\infty$ with force points at $0^-$ and $0^+$.

2. **Weight-2 case and plain $\mathrm{SLE}_{\gamma^2}$:** In the canonical case $W_1 = W_2 = 2$, welding two independent weight-$2$ quantum wedges yields a weight-$4$ quantum wedge decorated by an independent ordinary chordal $\mathrm{SLE}_{\gamma^2}$ curve $\eta$, and conversely cutting a weight-$4$ wedge along an independent $\mathrm{SLE}_{\gamma^2}$ splits it into two independent weight-$2$ wedges whose $\gamma$-LQG boundary lengths along the left and right sides of $\eta$ agree almost surely.

3. **Zipping invariance (quantum zipper):** In the setting of item 2, shifting the welding interface by any deterministic $\gamma$-LQG boundary length $r \in \mathbb{R}$ preserves the law of the marked wedge–curve pair.

## Expansion

Break this conformal-welding theorem into intermediate results:

1. **Reverse Loewner coupling with the free-boundary GFF:** Couple the reverse chordal $\mathrm{SLE}_\kappa$ Loewner flow $(f_t)_{t \ge 0}$ with a free-boundary GFF $h$ plus a log-singularity at the origin so that $h \circ f_t + Q\log|f_t'|$ is stationary in law (the capacity-time zipper).
2. **Agreement of left and right quantum boundary lengths:** Prove that under the reverse Loewner flow, the images of the intervals $[0, x_+(t)]$ and $[x_-(t), 0]$ zipped onto the two sides of $\eta([0, t])$ carry identical $\gamma$-LQG boundary length measures.
3. **Quantum-length reparameterization and wedge weight additivity:** Change time from half-plane capacity to $\gamma$-LQG boundary length along $\eta$ and compute the radial drift shift showing that weights add as $W = W_1 + W_2$ with force parameters $\rho_i = W_i - 2$.
4. **Measurability and uniqueness of the welding:** Show that the pair $(\mathcal{W}_1, \mathcal{W}_2)$ almost surely determines $(\mathcal{W}, \eta)$ uniquely via conformal removability of $\mathrm{SLE}_\kappa$ curves for $\kappa < 4$.

## Depends on

- [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](quantum-wedge-and-quantum-cone.md)
- [Liouville quantum gravity boundary length measure](lqg-boundary-length-measure.md)
- [Schramm's characterization of chordal $\mathrm{SLE}_\kappa$](../../percolation/schramm-loewner-evolution/schramm-conformal-invariance-domain-markov-characterization.md)
- [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](../../percolation/schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)

## Proof depends on

- [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](quantum-wedge-and-quantum-cone.md)
- [Liouville quantum gravity boundary length measure](lqg-boundary-length-measure.md)
- [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](../../percolation/schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)
- [Conditional GFF law along chordal SLE4](../../percolation/schramm-loewner-evolution/sle4-conditional-gff-coupling.md)
- [The Gaussian free field determines its SLE4 level line](../../percolation/schramm-loewner-evolution/sle4-level-line-determined-by-gff.md)

## Sources

- S. Sheffield, *Conformal weldings of random surfaces: SLE and the quantum gravity zipper*, Ann. Probab. 44 (2016), 3474–3545, [Project Euclid](https://doi.org/10.1214/15-AOP1055), Proposition 1.7 and Theorem 1.8.
- B. Duplantier, J. Miller, and S. Sheffield, *Liouville quantum gravity as a mating of trees*, Astérisque 427, Société Mathématique de France (2021), [SMF](https://doi.org/10.24033/ast.1149), Theorem 1.2.
