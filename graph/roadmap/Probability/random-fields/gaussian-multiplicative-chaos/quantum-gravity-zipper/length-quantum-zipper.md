# Stationarity of Sheffield's quantum-length zipper

Zipping the two weight-2 wedges of Sheffield's decomposition up or down along the curve by a fixed amount of quantum length, and rescaling, leaves the law of the pair unchanged.

Fix $\gamma \in (0, 2)$, $\kappa := \gamma^2$ and $Q := \frac{2}{\gamma} + \frac{\gamma}{2}$, and take $h$, $\eta$ and the pair $\bigl((D_1, h_{D_1}), (D_2, h_{D_2})\bigr)$ as in [Sheffield's decomposition of a weight-4 quantum wedge by an independent $\mathrm{SLE}_{\gamma^2}$](weight-four-wedge-sle-decomposition.md). A conformal map $f$ acts on a pair $(D, h)$ by $f(D, h) := \bigl(f(D),\, h \circ f^{-1} + Q \log|(f^{-1})'|\bigr)$. For $t \ge 0$, define $Z^{\mathrm{LEN}}_{-t}$ of the pair as follows. Find the point $z$ of $\eta$ such that the arc of $\eta$ between $0$ and $z$ has quantum boundary length $t$ both as a boundary arc of $(D_1, h_{D_1})$ and as a boundary arc of $(D_2, h_{D_2})$. Let $t_0$ be the time at which $\eta$ hits $z$ in Sheffield’s capacity parametrization (the hydrodynamic coefficient of $g_{t_0}$ is $2t_0$), and let $f^\eta_{t_0} = g_{t_0} - W_{t_0}$ be the centered forward Loewner map of $\eta$ at that time. Then

$$
Z^{\mathrm{LEN}}_{-t}\bigl((D_1, h_{D_1}), (D_2, h_{D_2})\bigr) := \text{the rescaling of } \bigl(f^\eta_{t_0}(D_1, h_{D_1}),\, f^\eta_{t_0}(D_2, h_{D_2})\bigr),
$$

where the rescaling $(\mathbb{H}, h) \mapsto (\mathbb{H}, h(a\,\cdot) + Q \log a)$ uses the $a > 0$ for which $B_1(0)$ has $\gamma$-LQG area $1$ ([Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](../liouville-quantum-gravity-coordinate-change.md)) in the transformed field. Then:

1. **Zipping up:** the inverse $Z^{\mathrm{LEN}}_t$ of $Z^{\mathrm{LEN}}_{-t}$ is almost surely uniquely defined, by conformal welding.
2. **Group property:** for all $s, t \in \mathbb{R}$, almost surely $Z^{\mathrm{LEN}}_{s+t} = Z^{\mathrm{LEN}}_s Z^{\mathrm{LEN}}_t$.
3. **Stationarity:** the law of the pair $\bigl((D_1, h_{D_1}), (D_2, h_{D_2})\bigr)$ is invariant under $Z^{\mathrm{LEN}}_t$ for every $t \in \mathbb{R}$.

Applying $Z^{\mathrm{LEN}}_t$ with $t > 0$ is zipping the pair up by $t$ units of quantum length, and $Z^{\mathrm{LEN}}_{-t}$ is unzipping it. Unlike the [capacity quantum zipper](capacity-quantum-zipper.md), these maps need the additive constant of the field to be fixed.

## Expansion

In Sheffield's proof of Theorem 1.8 (§5.4, pp. 70–71), the invariance of the pair under zipping up or down by quantum length is established along the way, and the properties of $Z^{\mathrm{LEN}}_t$ are then immediate; uniqueness of the welding comes from the removability of the $\mathrm{SLE}_\kappa$ curve. A good expansion adds:

1. **Invariance under unzipping by quantum length:** state the intermediate invariance for a weight-4 wedge with an independent $\mathrm{SLE}_\kappa$, when a fixed amount of length is measured on the left side, as used in the proof on p. 70.

## Depends on

- [Sheffield's decomposition of a weight-4 quantum wedge by an independent $\mathrm{SLE}_{\gamma^2}$](weight-four-wedge-sle-decomposition.md)
- [Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](../liouville-quantum-gravity-coordinate-change.md)
- [Liouville quantum gravity boundary length measure](../lqg-boundary-length-measure.md)
- [Maximal chordal Loewner evolution](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/satisfies-maximal-loewner-equation.md)
- [Hydrodynamic normalization with half-plane capacity](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/has-half-plane-capacity.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](../../../percolation/schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)
- [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](../quantum-wedge-and-quantum-cone.md)
- [Biholomorphic maps between open sets of the plane](../../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md)

## Proof depends on

- [Sheffield's decomposition of a weight-4 quantum wedge by an independent $\mathrm{SLE}_{\gamma^2}$](weight-four-wedge-sle-decomposition.md)
- [Conformal removability of chordal $\mathrm{SLE}_\kappa$ for $\kappa \in (0, 4)$](sle-conformal-removability.md)

## Sources

- S. Sheffield, [*Conformal weldings of random surfaces: SLE and the quantum gravity zipper*](https://doi.org/10.1214/15-AOP1055), Ann. Probab. 44 (2016), 3474–3545. In [arXiv:1012.4797v2](https://arxiv.org/pdf/1012.4797v2), see Theorem 1.8 (zipper stationarity) with the definition of $Z^{\mathrm{LEN}}_{-t}$ and the discussion after it (§1.6, pp. 26–27), the rescaling (1.8) (p. 21), the centered forward flow (p. 11), and the end of the proof of Theorem 1.8 (§5.4, pp. 70–71).
