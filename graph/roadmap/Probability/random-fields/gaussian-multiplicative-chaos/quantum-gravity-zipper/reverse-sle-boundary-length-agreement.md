# Agreement of quantum boundary lengths along reverse $\mathrm{SLE}_\kappa$

For $\kappa < 4$, in Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF, the two boundary intervals that the flow zips together into each point of the curve have the same $\gamma$-LQG boundary length.

Fix $\kappa \in (0, 4)$ and set $\gamma := \sqrt{\kappa}$, so that $Q = \frac{2}{\gamma} + \frac{\gamma}{2}$. Couple $h$ and $\eta_T$ as in [Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF](reverse-sle-free-boundary-gff-coupling.md): sample the Brownian motion $B$ up to time $T$ to generate $f_T$ by the reverse Loewner flow, choose $\tilde h$ independently, and set

$$
h := h_T + \tilde h \circ f_T, \qquad \eta_T((0, T]) := \mathbb{H} \setminus f_T(\mathbb{H}).
$$

The field $h$ is defined modulo an additive constant: fix the constant arbitrarily (for example by making the mean of $h$ on some set zero), or regard the $\gamma$-LQG boundary length measure $\nu_h$ of $h$ on $\mathbb{R}$ (as in [Liouville quantum gravity boundary length measure](../lqg-boundary-length-measure.md)) as defined up to a global multiplicative constant; the statement is the same either way. Use the boundary measure for the log-singular coupling in Sheffield §1.4, pp. 15–16, i.e. the semicircle measure away from $0$ with its atom-free extension there. For an interior point $z$ of the slit, let $z^- < 0 < z^+$ be the two points of $\mathbb{R}$ that $f_T$, extended continuously to $\mathbb{R}$, maps to $z$. Then almost surely

$$
\nu_h([z^-, 0]) = \nu_h([0, z^+]) \qquad \text{for all such } z.
$$

The same interval equality includes the tip, with both preimages $0$, and the origin, with the two endpoints of the zipped intervals.

## Expansion

Sheffield proves this last (§5.4, pp. 71–72), from the agreement of the two quantum lengths along an independent $\mathrm{SLE}_\kappa$ drawn on a weight-4 quantum wedge ([Sheffield's decomposition of a weight-4 quantum wedge by an independent $\mathrm{SLE}_{\gamma^2}$](weight-four-wedge-sle-decomposition.md)). A good expansion adds the remaining inputs as pages:

- **Length on the singular field:** the log-singular free-boundary measure and its extension across the atom-free origin (Sheffield §1.4, pp. 15–16, and §5.1, p. 56).

1. **Absolute continuity of the two fields:** away from $B_1(0)$, the restriction to a compact set of the canonical description of the weight-4 wedge is absolutely continuous with respect to the restriction of the field $h$ above, modulo additive constants (p. 72, using the conditional law of the wedge field outside $B_1(0)$ and the absolute continuity results that Sheffield cites from Schramm and Sheffield's contour-line paper, §3.1).
2. **Scale invariance:** agreement outside every ball centered at $0$ gives agreement along the whole curve (p. 72).

## Depends on

- [Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF](reverse-sle-free-boundary-gff-coupling.md)
- [Liouville quantum gravity boundary length measure](../lqg-boundary-length-measure.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Atomless measure](../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Sheffield's decomposition of a weight-4 quantum wedge by an independent $\mathrm{SLE}_{\gamma^2}$](weight-four-wedge-sle-decomposition.md)
- [Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF](reverse-sle-free-boundary-gff-coupling.md)

## Sources

- S. Sheffield, [*Conformal weldings of random surfaces: SLE and the quantum gravity zipper*](https://doi.org/10.1214/15-AOP1055), Ann. Probab. 44 (2016), 3474–3545. In [arXiv:1012.4797v2](https://arxiv.org/pdf/1012.4797v2), see Theorem 1.3 and the remark on the additive constant before it (pp. 15–16), $\gamma = \sqrt{\kappa}$ for $\kappa < 4$ (§4.1, p. 44), and the proof (§5.4, pp. 71–72).
