# Zooming in at a quantum-boundary-typical point gives a $\gamma$-quantum wedge

Near a point sampled from the $\gamma$-LQG boundary length measure of a free-boundary field, the field looks like a $\gamma$-quantum wedge, that is, a quantum wedge of weight $2$, even after conditioning on the quantum lengths of the two boundary pieces on either side of the point.

Fix $\gamma \in (0, 2)$ and $Q := \frac{2}{\gamma} + \frac{\gamma}{2}$; let $\mu_h$ and $\nu_h$ be the $\gamma$-LQG area and boundary length measures ([Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](../liouville-quantum-gravity-coordinate-change.md), [Liouville quantum gravity boundary length measure](../lqg-boundary-length-measure.md)). A field $h$ on $\mathbb{H}$ describes a quantum surface $\mathcal{S}_h$ with marked points $0$ and $\infty$, unchanged by the rescalings $(\mathbb{H}, h) \mapsto (\mathbb{H}, h(a\,\cdot) + Q \log a)$, $a > 0$. Its **canonical description** is the representative with $\mu_h(B_1(0) \cap \mathbb{H}) = 1$. A sequence $\mathcal{S}_{h_i}$ **converges** to $\mathcal{S}_h$ when, for their canonical descriptions, the measures $\mu_{h_i}$ converge weakly to $\mu_h$ on all bounded subsets of $\mathbb{H}$. The **$\gamma$-quantum wedge** is the $\alpha$-quantum wedge with $\alpha = \gamma$, that is, the quantum wedge of weight $2$ of [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](../quantum-wedge-and-quantum-cone.md).

Let $D$ be a bounded subdomain of $\mathbb{H}$ such that $\partial D \cap \mathbb{R}$ is a segment of positive length. Let $\tilde h$ be a Gaussian free field on $D$ with zero boundary conditions on $\partial D \setminus \mathbb{R}$ and free boundary conditions on $\partial D \cap \mathbb{R}$. Let $[a, b]$ be a subinterval of $\partial D \cap \mathbb{R}$, and let $h_0$ be a continuous function on $D$ that extends continuously to $(a, b)$. Let $dh$ be the law of $h_0 + \tilde h$, and let $\nu_h([a, b])\, dh$ be the measure with Radon–Nikodym derivative $\nu_h([a, b])$ with respect to $dh$, assumed finite. Now:

- sample $h$ from $\nu_h([a, b])\, dh$, normalized to a probability measure;
- then sample $x$ from $\nu_h$ restricted to $[a, b]$, normalized to a probability measure;
- and let $h^*$ be $h$ translated by $-x$ units horizontally, so that $x$ becomes the origin.

1. **Zooming in:** as $C \to \infty$, the random quantum surfaces $\mathcal{S}_{h^* + C/\gamma}$ converge in law, in the topology of convergence of doubly marked quantum surfaces above, to a $\gamma$-quantum wedge.
2. **Conditioning on the lengths on either side:** the conclusion of item 1 still holds if, when $h$ and $x$ are chosen, one conditions on a particular pair of values of $L_1 = \nu_h([a, x])$ and $L_2 = \nu_h([x, b])$.

Sheffield states item 1 for $\gamma \in [0, 2)$; this page takes $\gamma \in (0, 2)$, the range of the linked LQG pages.

## Expansion

A good expansion adds the inputs of the two proofs in Sheffield (pp. 25 and 65–66) as pages:

1. **Quantum typical points:** under the weighted law, the marginal law of $x$ is absolutely continuous with respect to Lebesgue measure, and given $x$ the field has its original law plus $-\gamma \log|x - \cdot|$ plus a deterministic smooth function (the description that Sheffield takes from Duplantier and Sheffield's KPZ paper, §6).
2. **The radial process:** after adding $C/\gamma$ to the radial part of such a log-singular field and translating its graph horizontally so that it first hits zero at the origin, its law converges as $C \to \infty$ to that of the process $A$ defining the $\gamma$-quantum wedge (p. 25).
3. **Conditioning:** Sheffield's Gaussian projection argument for item 2 (proof of Proposition 5.5, pp. 65–66).

## Depends on

- [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](../quantum-wedge-and-quantum-cone.md)
- [Liouville quantum gravity boundary length measure](../lqg-boundary-length-measure.md)
- [Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](../liouville-quantum-gravity-coordinate-change.md)

## Proof depends on

- [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](../quantum-wedge-and-quantum-cone.md)
- [Liouville quantum gravity boundary length measure](../lqg-boundary-length-measure.md)

## Sources

- S. Sheffield, [*Conformal weldings of random surfaces: SLE and the quantum gravity zipper*](https://doi.org/10.1214/15-AOP1055), Ann. Probab. 44 (2016), 3474–3545. In [arXiv:1012.4797v2](https://arxiv.org/pdf/1012.4797v2), see the canonical description and the rescaling (1.8) (§1.6, p. 21), the $\alpha$-quantum wedge (1.10) (p. 22), convergence of doubly marked quantum surfaces (pp. 23–24), Proposition 1.6 with its proof (pp. 24–25), and Proposition 5.5 with its proof (§5.4, pp. 65–66).
- B. Duplantier, J. Miller, and S. Sheffield, [*Liouville quantum gravity as a mating of trees*](https://doi.org/10.24033/ast.1149), Astérisque 427 (2021). In [arXiv:1409.7055v4](https://arxiv.org/pdf/1409.7055v4), see the identification of Sheffield's wedge at a boundary-measure-typical point as $\alpha = \gamma$, $W = 2$ (§1.1.2, pp. 13–14), and Proposition 7.6, which restates both items (p. 128).
