# Zooming in at a quantum-boundary-typical point gives a $\gamma$-quantum wedge

Near a point sampled from the $\gamma$-LQG boundary length measure of a free-boundary field, the field looks like a $\gamma$-quantum wedge, that is, a quantum wedge of weight $2$, even after conditioning on the quantum lengths of the two boundary pieces on either side of the point.

Fix $\gamma\in(0,2)$ and $Q=2/\gamma+\gamma/2$. Let $D$ be a bounded upper half-disk centered on $\mathbb R$, and let $[a,b]$ be a nondegenerate closed subinterval in the interior of its flat boundary. Let $\tilde h$ be the GFF on $D$ with zero boundary conditions off $\mathbb R$ and free boundary conditions on the flat boundary. Let $h_0$ be continuous on $D$ and extend continuously to $(a,b)$. Write $dh$ for the law of $h_0+\tilde h$, and $\mu_h,\nu_h$ for its $\gamma$-LQG area and boundary length measures. Assume $0<\int\nu_h([a,b])\,dh<\infty$.

First sample $h$ from the probability measure proportional to $\nu_h([a,b])\,dh$, which has density proportional to $\nu_h([a,b])$ with respect to $dh$. Then sample $x$ from $\nu_h$ restricted to $[a,b]$, normalized by its total length on that interval. The zoom chart is centered at $x$. Choose a radius $r>0$ small enough that the half-disk $B^+_r(x)=B_r(x)\cap\mathbb H$ lies in $D$ once $x$ is sampled; almost surely $x\in(a,b)$. For sufficiently large $C$, choose the area-normalizing radius $a_C\in(0,r)$ by $e^C\mu_h(B^+_{a_C}(x))=1$ and use the chart $z\mapsto x+a_Cz$. The transformed field is

$$
h(x+a_C\,\cdot)+C/\gamma+Q\log a_C
$$

on the scaled domain $(D-x)/a_C$ only. The sampled point becomes the mark at $0$. The second mark $\infty$ is the far end of the limiting half-plane; the finite chart need not contain it. Use the area-one representative of the limiting wedge, as in Sheffield (1.8). Convergence on bounded half-plane windows is weak convergence in law of the rescaled area measures, tested on each fixed bounded window by continuous functions supported there. No field is extended off the scaled domain; a window is tested once contained in it. Equivalently the finite-chart measures can be restricted to the test window, taking zero mass off their domains.

1. **Zooming in:** as $C\to\infty$ the rescaled surfaces converge in this local sense to a $\gamma$-quantum wedge (the wedge $\alpha=\gamma$, of weight $2$).
2. **Conditioning on the two lengths:** the same limit holds under the regular conditional law of the sampled pair $(h,x)$ given $L_1=\nu_h([a,x])$ and $L_2=\nu_h([x,b])$, for almost every value of $(L_1,L_2)$ under its joint law.

This is the locally flat half-disk setting of Sheffield's Proposition 1.6 and Proposition 5.5. The range $\gamma\in(0,2)$ is the subcritical range used by the linked measures.

## Expansion

A good expansion adds the inputs of the two proofs in Sheffield (pp. 25 and 65–66) as pages:

- **Mixed-boundary field and local normalization:** the GFF on the half-disk with Dirichlet data on the semicircle and free data on the diameter, and the area-one normalization and restriction to bounded windows in the local chart (Sheffield §1.2, pp. 6–8, (1.8) p. 21 and Proposition 1.6 pp. 24–25).

1. **Quantum typical points:** under the weighted law, the marginal law of $x$ is absolutely continuous with respect to Lebesgue measure, and given $x$ the field has its original law plus $-\gamma \log|x - \cdot|$ plus a deterministic smooth function (the description that Sheffield takes from Duplantier and Sheffield's KPZ paper, §6).
2. **The radial process:** after adding $C/\gamma$ to the radial part of such a log-singular field and translating its graph horizontally so that it first hits zero at the origin, its law converges as $C \to \infty$ to that of the process $A$ defining the $\gamma$-quantum wedge (p. 25).
3. **Conditioning:** Sheffield's Gaussian projection argument for item 2 (proof of Proposition 5.5, pp. 65–66).

## Depends on

- [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](../quantum-wedge-and-quantum-cone.md)
- [Liouville quantum gravity boundary length measure](../lqg-boundary-length-measure.md)
- [Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](../liouville-quantum-gravity-coordinate-change.md)
- [Continuum zero-boundary Gaussian free field](../../gaussian-free-field/continuum-gaussian-free-field.md)
- [Regular conditional distribution (measure-valued family)](../../../foundations/regular-conditional-distributions/regular-conditional-distribution.md)
- [Integrating against a Radon–Nikodym derivative](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](../quantum-wedge-and-quantum-cone.md)
- [Liouville quantum gravity boundary length measure](../lqg-boundary-length-measure.md)

## Sources

- S. Sheffield, [*Conformal weldings of random surfaces: SLE and the quantum gravity zipper*](https://doi.org/10.1214/15-AOP1055), Ann. Probab. 44 (2016), 3474–3545. In [arXiv:1012.4797v2](https://arxiv.org/pdf/1012.4797v2), see the canonical description and the rescaling (1.8) (§1.6, p. 21), the $\alpha$-quantum wedge (1.10) (p. 22), convergence of doubly marked quantum surfaces (pp. 23–24), Proposition 1.6 with its proof (pp. 24–25), and Proposition 5.5 with its proof (§5.4, pp. 65–66).
- B. Duplantier, J. Miller, and S. Sheffield, [*Liouville quantum gravity as a mating of trees*](https://doi.org/10.24033/ast.1149), Astérisque 427 (2021). In [arXiv:1409.7055v4](https://arxiv.org/pdf/1409.7055v4), see the identification of Sheffield's wedge at a boundary-measure-typical point as $\alpha = \gamma$, $W = 2$ (§1.1.2, pp. 13–14), and Proposition 7.6, which restates both items (pp. 128–129), and Proposition 4.7(ii), pp. 77–78, for the alternative circle-average zoom chart. The area-one chart here uses Sheffield’s normalization (1.8).
