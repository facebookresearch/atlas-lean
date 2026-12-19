# The quantum welding homeomorphism determines reverse $\mathrm{SLE}_\kappa$

For $\kappa < 4$, in Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF, the homeomorphism that matches boundary points at equal quantum length from the origin determines the curve, so the field determines the curve.

Fix $\kappa \in (0, 4)$ and couple $h$ and $\eta_T$ as in [Agreement of quantum boundary lengths along reverse $\mathrm{SLE}_\kappa$](reverse-sle-boundary-length-agreement.md), with its boundary length measure $\nu_h$ on $\mathbb{R}$, which is almost surely atom free, locally finite, positive on every nonempty open interval, and has infinite mass on each half-line, as in Sheffield’s whole-half-line welding convention (§1.4, p. 16). Define $R = R_h : (-\infty, 0] \to [0, \infty)$ by

$$
\nu_h([x, 0]) = \nu_h([0, R(x)]) \qquad (x \le 0).
$$

Let $[0^-, 0^+]$ be the interval of $\mathbb{R}$ that $f_T$, extended continuously to $\mathbb{R}$, maps onto $\eta_T$; its endpoints depend on $T$. Then $R$ restricts to a homeomorphism from $[0^-, 0]$ onto $[0, 0^+]$, the conformal welding of these two intervals. For this fixed $T$, almost surely the complete interval homeomorphism determines $\eta_T$. Compare simple segments starting at $0$ whose centered reverse Loewner charts have the same marked welding: the complete domain and range intervals are $[0^-,0]$ and $[0,0^+]$, with the same homeomorphism, not just agreement on a proper subinterval of a larger welding. The charts have leading coefficient one at infinity and send the common point $0$ of the source intervals to the tip. Then the segments coincide. In particular $h$ determines $\eta_T$ almost surely. The full half-line map $R_h$, distinguished from that restricted welding at time $T$, is used for the reverse flow in Corollary 1.5.

## Expansion

A good expansion adds the local Schwarz reflection principle in Sheffield's proof (§1.4, pp. 16–17): reflection of a map holomorphic on the upper side of a neighborhood of an interval of $\mathbb R$, continuous and real on that interval. The existing [Schwarz reflection principle](../../../../Analysis/complex-analysis/cauchy-theory/schwarz-reflection.md) treats maps holomorphic on all of $\mathbb H$. Keep the [conformal removability](sle-conformal-removability.md) and [affine entire homeomorphism](../../../../Analysis/complex-analysis/entire-functions/exists-affine-of-differentiable-injectiv.md) inputs separate.

## Depends on

- [Agreement of quantum boundary lengths along reverse $\mathrm{SLE}_\kappa$](reverse-sle-boundary-length-agreement.md)
- [Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF](reverse-sle-free-boundary-gff-coupling.md)
- [Liouville quantum gravity boundary length measure](../lqg-boundary-length-measure.md)
- [Atomless measure](../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

- [Agreement of quantum boundary lengths along reverse $\mathrm{SLE}_\kappa$](reverse-sle-boundary-length-agreement.md)
- [Conformal removability of chordal $\mathrm{SLE}_\kappa$ for $\kappa \in (0, 4)$](sle-conformal-removability.md)
- [Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF](reverse-sle-free-boundary-gff-coupling.md)
- [Injective entire functions are affine](../../../../Analysis/complex-analysis/entire-functions/exists-affine-of-differentiable-injectiv.md)

## Sources

- S. Sheffield, [*Conformal weldings of random surfaces: SLE and the quantum gravity zipper*](https://doi.org/10.1214/15-AOP1055), Ann. Probab. 44 (2016), 3474–3545. In [arXiv:1012.4797v2](https://arxiv.org/pdf/1012.4797v2), see the definition of $R$ and Theorem 1.4 with its proof (§1.4, pp. 16–17), the welding picture (Figure 1.5, p. 18), and the law of the reverse-flow segment for fixed $T$ (p. 13).
