# The quantum welding homeomorphism determines reverse $\mathrm{SLE}_\kappa$

For $\kappa < 4$, in Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF, the homeomorphism that matches boundary points at equal quantum length from the origin determines the curve, so the field determines the curve.

Fix $\kappa \in (0, 4)$ and couple $h$ and $\eta_T$ as in [Agreement of quantum boundary lengths along reverse $\mathrm{SLE}_\kappa$](reverse-sle-boundary-length-agreement.md), with its boundary length measure $\nu_h$ on $\mathbb{R}$, which is almost surely atom free. Define $R = R_h : (-\infty, 0] \to [0, \infty)$ by

$$
\nu_h([x, 0]) = \nu_h([0, R(x)]) \qquad (x \le 0).
$$

Let $[0^-, 0^+]$ be the interval of $\mathbb{R}$ that $f_T$, extended continuously to $\mathbb{R}$, maps onto $\eta_T$; its endpoints depend on $T$. Then $R$ restricts to a homeomorphism from $[0^-, 0]$ onto $[0, 0^+]$, the conformal welding of these two intervals. Almost surely, this restriction determines $\eta_T$: if $\tilde\eta$ is any other simple curve in $\mathbb{H}$ such that the homeomorphism induced by its reverse Loewner flow, which matches the two points of $\mathbb{R}$ sent to each point of $\tilde\eta$, agrees with $R$ on $[0^-, 0]$, then $\tilde\eta = \eta_T$. In particular, $h$ determines $\eta_T$ almost surely.

## Expansion

Sheffield's proof (§1.4, pp. 16–17): for a second candidate $\tilde\eta$ with reverse Loewner map $\tilde f$, the map $\varphi = \tilde f \circ f_T^{-1}$, extended continuously to $\mathbb{R}$ and to $\mathbb{C}$ by Schwarz reflection, would be a homeomorphism of $\mathbb{C}$ with $\varphi(z) - z \to 0$ as $z \to \infty$ that is conformal on $\mathbb{C} \setminus (\eta_T \cup \overline{\eta_T})$, so it suffices that no such map other than the identity exists, that is, that $\eta_T \cup \overline{\eta_T}$ is removable ([Conformal removability of chordal $\mathrm{SLE}_\kappa$ for $\kappa \in (0, 4)$](sle-conformal-removability.md)). A good expansion adds:

1. **Reflection across $\mathbb{R}$:** the Schwarz reflection principle for a map that is holomorphic on a domain symmetric about an interval of $\mathbb{R}$, continuous up to the interval and real on it; the [Schwarz reflection principle](../../../../Analysis/complex-analysis/cauchy-theory/schwarz-reflection.md) here states the case of a map holomorphic on all of $\mathbb{H}$.
2. **Conclusion:** a homeomorphism of $\mathbb{C}$ that is conformal everywhere is affine ([Injective entire functions are affine](../../../../Analysis/complex-analysis/entire-functions/exists-affine-of-differentiable-injectiv.md)).

## Depends on

- [Agreement of quantum boundary lengths along reverse $\mathrm{SLE}_\kappa$](reverse-sle-boundary-length-agreement.md)
- [Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF](reverse-sle-free-boundary-gff-coupling.md)
- [Liouville quantum gravity boundary length measure](../lqg-boundary-length-measure.md)

## Proof depends on

- [Agreement of quantum boundary lengths along reverse $\mathrm{SLE}_\kappa$](reverse-sle-boundary-length-agreement.md)
- [Conformal removability of chordal $\mathrm{SLE}_\kappa$ for $\kappa \in (0, 4)$](sle-conformal-removability.md)
- [Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF](reverse-sle-free-boundary-gff-coupling.md)
- [Injective entire functions are affine](../../../../Analysis/complex-analysis/entire-functions/exists-affine-of-differentiable-injectiv.md)

## Sources

- S. Sheffield, [*Conformal weldings of random surfaces: SLE and the quantum gravity zipper*](https://doi.org/10.1214/15-AOP1055), Ann. Probab. 44 (2016), 3474–3545. In [arXiv:1012.4797v2](https://arxiv.org/pdf/1012.4797v2), see the definition of $R$ and Theorem 1.4 with its proof (§1.4, pp. 16–17), the welding picture (Figure 1.5, p. 18), and the law of the reverse-flow segment for fixed $T$ (p. 13).
