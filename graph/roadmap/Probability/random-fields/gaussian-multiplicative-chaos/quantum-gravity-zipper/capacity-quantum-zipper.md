# Stationarity of Sheffield's capacity quantum zipper

For $\kappa \in (0, 4)$, cutting Sheffield's free-boundary field along an independent chordal $\mathrm{SLE}_\kappa$ and zipping the two sides up or down by any amount of half-plane capacity leaves the law of the pair of quantum surfaces unchanged.

Fix $\kappa \in (0, 4)$. Let $h = h_0 + \tilde h$ be the field of [Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF](reverse-sle-free-boundary-gff-coupling.md), defined modulo an additive constant, and let $\eta$ be a chordal $\mathrm{SLE}_\kappa$ in $\mathbb{H}$ from $0$ to $\infty$ ([Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](../../../percolation/schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)), independent of $h$. Let $D_1$ and $D_2$ be the left and right components of $\mathbb{H} \setminus \eta$, and $h_{D_1}$, $h_{D_2}$ the restrictions of $h$ to them.

Define the full half-line welding homeomorphism $R = R_h$ from the boundary length measure $\nu_h$ as in [The quantum welding homeomorphism determines reverse $\mathrm{SLE}_\kappa$](welding-homeomorphism-determines-reverse-sle.md). Unlike its restriction at any fixed $T$, this full map determines the entire reverse Loewner evolution $f^h_t$, $t \ge 0$, which is in law a reverse $\mathrm{SLE}_\kappa$ flow; let $f^\eta_t=g_t-W_t$ be the centered forward Loewner flow of $\eta$. Here $t$ is Sheffield’s capacity time in the equation with coefficient $2$: $g_t(z)=z+2t/z+o(1/z)$ at infinity, before centering. A conformal map $f$ acts on a pair $(D, h)$ by the coordinate change $f(D, h) := \bigl(f(D),\, h \circ f^{-1} + Q \log|(f^{-1})'|\bigr)$, with $Q = \frac{2}{\sqrt{\kappa}} + \frac{\sqrt{\kappa}}{2}$. For $t \ge 0$ put

$$
Z^{\mathrm{CAP}}_t\bigl((D_1, h_{D_1}), (D_2, h_{D_2})\bigr) := \bigl(f^h_t(D_1, h_{D_1}),\, f^h_t(D_2, h_{D_2})\bigr),
$$

$$
Z^{\mathrm{CAP}}_{-t}\bigl((D_1, h_{D_1}), (D_2, h_{D_2})\bigr) := \bigl(f^\eta_t(D_1, h_{D_1}),\, f^\eta_t(D_2, h_{D_2})\bigr).
$$

Both $h$ and $\eta$, and the flows $f^h_t$ and $f^\eta_t$, are almost surely determined by the pair $\bigl((D_1, h_{D_1}), (D_2, h_{D_2})\bigr)$, so these maps are defined for almost every such pair. Then the law of the pair $\bigl((D_1, h_{D_1}), (D_2, h_{D_2})\bigr)$ is invariant under $Z^{\mathrm{CAP}}_t$ for every $t \in \mathbb{R}$, and for all $s$ and $t$, almost surely

$$
Z^{\mathrm{CAP}}_{s+t} = Z^{\mathrm{CAP}}_s Z^{\mathrm{CAP}}_t.
$$

Applying $Z^{\mathrm{CAP}}_t$ with $t > 0$ is zipping the pair up by $t$ capacity units, and $Z^{\mathrm{CAP}}_{-t}$ is zipping it down.

## Expansion

Sheffield obtains this as an immediate corollary of the domain Markov property for $\mathrm{SLE}$ and Theorems 1.2, 1.3 and 1.4 (§1.5, p. 17). This deterministic group is distinct from the stationary process of law $\Gamma$ constructed from the unzipping transitions in §5.2 (5.2). A good expansion adds a page for the domain Markov property of chordal $\mathrm{SLE}_\kappa$: the image of the curve after a fixed capacity time under the centered forward Loewner map is again a chordal $\mathrm{SLE}_\kappa$, independent of the curve up to that time.

## Depends on

- [Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF](reverse-sle-free-boundary-gff-coupling.md)
- [The quantum welding homeomorphism determines reverse $\mathrm{SLE}_\kappa$](welding-homeomorphism-determines-reverse-sle.md)
- [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](../../../percolation/schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)
- [Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](../liouville-quantum-gravity-coordinate-change.md)
- [Liouville quantum gravity boundary length measure](../lqg-boundary-length-measure.md)
- [Maximal chordal Loewner evolution](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/satisfies-maximal-loewner-equation.md)
- [Hydrodynamic normalization with half-plane capacity](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/has-half-plane-capacity.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)
- [Biholomorphic maps between open sets of the plane](../../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md)
- [Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$](../../../percolation/schramm-loewner-evolution/sle-phase-transitions-at-four-and-eight.md)

## Proof depends on

- [Sheffield's coupling of reverse $\mathrm{SLE}_\kappa$ with the free-boundary GFF](reverse-sle-free-boundary-gff-coupling.md)
- [Agreement of quantum boundary lengths along reverse $\mathrm{SLE}_\kappa$](reverse-sle-boundary-length-agreement.md)
- [The quantum welding homeomorphism determines reverse $\mathrm{SLE}_\kappa$](welding-homeomorphism-determines-reverse-sle.md)

## Sources

- S. Sheffield, [*Conformal weldings of random surfaces: SLE and the quantum gravity zipper*](https://doi.org/10.1214/15-AOP1055), Ann. Probab. 44 (2016), 3474–3545. In [arXiv:1012.4797v2](https://arxiv.org/pdf/1012.4797v2), see Corollary 1.5 and the discussion before and after it (§1.5, pp. 17–18, Figure 1.5), the centered forward flow $f_t = g_t - W_t$ (p. 11), and the coordinate change (1.3) (§1.2, p. 8).
