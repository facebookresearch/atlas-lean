# Sheffield's decomposition of a weight-4 quantum wedge by an independent $\mathrm{SLE}_{\gamma^2}$

Cutting a quantum wedge of weight $4$ along an independent chordal $\mathrm{SLE}_{\gamma^2}$ gives two independent quantum wedges of weight $2$ whose $\gamma$-LQG boundary lengths along the curve agree, and these two wedges determine the original wedge and the curve.

Fix $\gamma \in (0, 2)$ and set $\kappa := \gamma^2$ and $Q := \frac{2}{\gamma} + \frac{\gamma}{2}$. Let $\mathcal{S}$ be a quantum wedge of weight $4$ ([Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](../quantum-wedge-and-quantum-cone.md)), which is Sheffield's $(\gamma - 2/\gamma)$-quantum wedge, with canonical description $h$: the representative $(\mathbb{H}, h)$, marked at $0$ and $\infty$, whose $\gamma$-LQG area measure ([Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](../liouville-quantum-gravity-coordinate-change.md)) satisfies $\mu_h(B_1(0) \cap \mathbb{H}) = 1$. Let $\eta$ be a chordal $\mathrm{SLE}_\kappa$ in $\mathbb{H}$ from $0$ to $\infty$ ([Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](../../../percolation/schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)), chosen independently of $h$; it is a simple curve. Let $D_1$ and $D_2$ be the left and right components of $\mathbb{H} \setminus \eta$, and $h_{D_1}$, $h_{D_2}$ the restrictions of $h$ to them. The quantum boundary length of an arc on the $D_i$ side is computed in a conformal chart $\psi:\mathbb H\to D_i$ with transformed field $h|_{D_i}\circ\psi+Q\log|\psi'|$, by measuring the interval of boundary prime ends corresponding to the arc with the [$\gamma$-LQG boundary length measure](../lqg-boundary-length-measure.md). For an initial segment of $\eta$ one can use the centered forward Loewner chart to unzip the two sides, as in Sheffield §5.1, p. 56; no smooth extension of the chart along the trace is assumed.

1. **Wedge decomposition:** the quantum surfaces $(D_1, h_{D_1})$ and $(D_2, h_{D_2})$, marked at $0$ and $\infty$, are independent quantum wedges of weight $2$ (Sheffield's $\gamma$-quantum wedges), and their quantum boundary lengths along $\eta$ agree: the boundary length measure of $\eta$ seen from $D_1$ equals the one seen from $D_2$.
2. **Welding:** the two independent weight-$2$ wedges almost surely determine $h$ and $\eta$ uniquely.

The two directions together say that conformally welding two independent quantum wedges of weight $2$ along their boundary rays, according to quantum boundary length, gives a quantum wedge of weight $4$ decorated by an independent chordal $\mathrm{SLE}_{\gamma^2}$. Duplantier, Miller and Sheffield extend this to arbitrary positive weights in [Conformal welding and cutting of quantum wedges](../sheffield-quantum-zipper-conformal-welding.md).

## Expansion

Sheffield proves item 1 in §5.4 (pp. 65–71), by zooming in at a quantum-length-typical point of the capacity zipper. A good expansion adds these steps as pages:

1. **The two-sided stationary extension of the unzipping transitions:** the process of law $\Gamma$ from §5.2, pp. 57–58, (5.2), and its reweightings in §§5.2–5.3 (Propositions 5.1–5.4). Its input is Theorem 1.2 in the unzipping direction; it does not require Theorems 1.3–1.4 or Corollary 1.5.
2. **The zipping law under the length-weighted measure:** Lemma 5.6 (pp. 66–68): given the sampled point $x$, the zipping-up process is the modified $\mathrm{SLE}$ of Theorem 4.5 (§4.2, p. 51), with $\rho$ equal to $\gamma^2$ times a Dirac mass at $x$ minus $\gamma^2$ times a unit of uniformly distributed mass on the unit circle; the weighting is of the stationary process of law $\Gamma$, not of the deterministic zipper group of Corollary 1.5.
3. **The zoomed-in limits:** by Lemma 5.6 and the argument of Proposition 1.6, the limit is a weight-4 wedge decorated by an independent $\mathrm{SLE}_\kappa$, and each side is a weight-2 wedge by Proposition 1.6 and left–right symmetry (pp. 69–70).
4. **Equal lengths:** invariance under unzipping by a fixed quantum length, the ergodic theorem applied to the ratio of the right to the left quantum length, scale invariance, a zero–one law for the germ of the field and the curve at $0$ (Duplantier–Miller–Sheffield, Lemma 8.2, and the zero–one law for Brownian motion), and left–right symmetry (p. 70).
5. **Independence:** Proposition 5.5 together with the Markov property of the free-boundary GFF (pp. 70–71).
6. **Boundary-side charts for the length:** identify the boundary interval of the chosen side of each finite initial arc of the slit under the centered forward unzipping chart. The chart has two boundary sides over the interior of the slit; push the line length measure back from the interval for the chosen side. Use Sheffield (1.3) and its discussion of nonsmooth boundaries (p. 8), Figure 1.5 (p. 18) and §5.1 (p. 56).

Item 2 comes from the removability of the $\mathrm{SLE}_\kappa$ curve, through Theorem 1.4 and the discussion after it (pp. 16–17 and 26).

## Depends on

- [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](../quantum-wedge-and-quantum-cone.md)
- [Liouville quantum gravity boundary length measure](../lqg-boundary-length-measure.md)
- [Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](../liouville-quantum-gravity-coordinate-change.md)
- [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](../../../percolation/schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$](../../../percolation/schramm-loewner-evolution/sle-phase-transitions-at-four-and-eight.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Biholomorphic maps between open sets of the plane](../../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Zooming in at a quantum-boundary-typical point gives a $\gamma$-quantum wedge](boundary-typical-point-gamma-wedge-limit.md)
- [Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF](reverse-sle-free-boundary-gff-coupling.md)
- [Conformal removability of chordal $\mathrm{SLE}_\kappa$ for $\kappa \in (0, 4)$](sle-conformal-removability.md)
- [Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$](../../../percolation/schramm-loewner-evolution/sle-phase-transitions-at-four-and-eight.md)
- [Blumenthal zero-one law](../../../stochastic-calculus/blumenthal-zero-one-law/zero-one-natural-germ.md)

## Sources

- S. Sheffield, [*Conformal weldings of random surfaces: SLE and the quantum gravity zipper*](https://doi.org/10.1214/15-AOP1055), Ann. Probab. 44 (2016), 3474–3545. In [arXiv:1012.4797v2](https://arxiv.org/pdf/1012.4797v2), see Theorem 1.8 (wedge decomposition) and the sentence after it on uniqueness (§1.6, p. 26), welding the two wedges in the reverse direction (pp. 19–20), the meaning of agreement of the two lengths (§5.1, p. 56), the canonical description (p. 21), the simplicity of $\mathrm{SLE}_\kappa$ for $\kappa \le 4$ (p. 11), boundary length on non-smooth boundaries through (1.3) (p. 8) and the two sides under unzipping (Figure 1.5, p. 18), the overview of the proof (pp. 27–28, Figure 1.7), and the proof (§5.4, pp. 65–71).
- B. Duplantier, J. Miller, and S. Sheffield, [*Liouville quantum gravity as a mating of trees*](https://doi.org/10.24033/ast.1149), Astérisque 427 (2021). In [arXiv:1409.7055v4](https://arxiv.org/pdf/1409.7055v4), see §1.1.2, pp. 13–14, for Sheffield's wedges as weights ($\alpha = \gamma$, $W = 2$; $\alpha = \gamma - 2/\gamma$, $W = 4$), and §1, p. 5, for this theorem as the case of two weight-2 wedges.
