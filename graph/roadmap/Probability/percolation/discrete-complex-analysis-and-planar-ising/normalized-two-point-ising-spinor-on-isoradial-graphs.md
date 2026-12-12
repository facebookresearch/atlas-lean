# Convergence of the normalized two-point Ising spinor on isoradial graphs

The normalized critical order–disorder fermion with two interior branch points converges, uniformly away from the branch points and the boundary, to the solution of a holomorphic boundary value problem.

Let $\Omega$ be a bounded simply connected planar domain with $C^1$ boundary. Let the discrete domains $\Omega_\delta$ approximate it on $\delta$-isoradial lattices with the same bounded-angles parameter $\eta>0$, and assume that each boundary is within Euclidean distance $C\delta$ of the other, for a fixed $C$ and all small $\delta$. Give the face spins critical couplings $e^{-2\beta J_e}=\tan(\theta_e/2)$, where $\theta_e$ is the rhombus half-angle at the primal endpoints of $e$, and impose wired boundary conditions, identifying the boundary spins. Let $v_\delta$ be a primal vertex tending to $v\in\Omega$, let $w_\delta$ be a face center tending to $w\in\Omega\setminus\{v\}$, and take a face center $u_\delta$ adjacent to $v_\delta$.

Use the normalized real corner spinor

$$
X_\delta(c)=\frac{\mathbb E_{\Omega_\delta}^{\mathrm w}[\chi_c\mu_{v_\delta}\sigma_{w_\delta}]}{\mathbb E_{\Omega_\delta}^{\mathrm w}[\sigma_{u_\delta}\sigma_{w_\delta}]},
\qquad \chi_c=\mu_{v(c)}\sigma_{u(c)}.
$$

Here $c=(v(c),u(c))$ is a corner joining a primal vertex to a face center. The medial corner graph has one vertex per edge of the diamond graph, with two corners adjacent when their edges are consecutive on a rhombus boundary. For a primal disorder path $\gamma$ from $p$ to $q$, the insertion $\mu_p\mu_q$ multiplies the integrand in the original Gibbs expectation by

$$
\exp\!\left(-2\beta\sum_{e\in\gamma} J_e\sigma_{a(e)}\sigma_{b(e)}\right),
$$

where $a(e),b(e)$ are the two faces separated by $e$. For a spin configuration satisfying the boundary identification, the original unnormalized Gibbs weight is $\exp(\beta\sum_e J_e\sigma_{a(e)}\sigma_{b(e)})$, with the sum over interaction edges. The partition function is the sum of these original weights, and is unchanged in the disorder insertion. A spinor changes sign under sheet exchange. The sign of the mixed correlation is tracked on the double cover of the medial corner graph ramified at every face except the two corresponding to $v_\delta,w_\delta$. On this cover $X_\delta=1$ at the chosen lift of the corner joining $v_\delta$ to $u_\delta$.

The unit phase $\eta_c=e^{i\pi/4}e^{-i\arg(v(c)-u(c))/2}$ is a spinor on the double cover of the same corner graph ramified at every face, including those two. The product $\eta_c X_\delta(c)$ is read on the cover ramified only over $v_\delta,w_\delta$: a lift there is represented by a pair of lifts of the same corner on the two covers, with simultaneous sheet exchange identifying the pairs. For a lift of a rhombus center on this product cover, use the four incident corner lifts adjacent to it. The critical complex observable $F_\delta$ has projection $\delta^{-1/2}\eta_c X_\delta(c)$ onto $\eta_c\mathbb R$ at each of those corners.

The limit of $F_\delta$ is $\sqrt{2/\pi}\,f_{\Omega;v,w}$ on matching sheets, uniformly on compact subsets away from $v,w$. Here $f_{\Omega;v,w}$ is the normalized holomorphic spinor on the double cover ramified at $v,w$. It extends continuously to the boundary and obeys $\operatorname{Im}(f_{\Omega;v,w}(\zeta)\sqrt{\tau(\zeta)})=0$ there, where $\tau$ is the counterclockwise unit tangent. The singular expansions, on the chosen local sheets, are

$$
\begin{aligned}
f_{\Omega;v,w}(z)&=e^{-i\pi/4}(z-v)^{-1/2}+O(|z-v|^{1/2}),\\
f_{\Omega;v,w}(z)&=e^{i\pi/4}B_\Omega(v,w)(z-w)^{-1/2}+O(|z-w|^{1/2}),\qquad B_\Omega(v,w)\ge0.
\end{aligned}
$$

The convergence is also uniform in the marked-point positions when they and the observation point stay a definite distance from one another and from the boundary.

## Expansion

State the corner-cover order–disorder observable and its propagation identity, the full-plane inverse-square-root kernel, and the uniform bounds for the discrete primitive and for the boundary values of its subsequential limits. Keep this interior-branch problem separate from a boundary-to-boundary fermion.

## Depends on

- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)
- [Spin-holomorphic (s-holomorphic) functions on isoradial graphs](s-holomorphic-functions-on-isoradial-graphs.md)
- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)
- [Ising partition function](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-z.md): the sum of the original weights, here with the edge-dependent couplings above.
- [Expectation under a finite weight](../../moments/finite-probability-moments-least-squares-and-mod/expectation.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Interior of a subset](../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability in local coordinates on the punctured cover.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

- [Discrete primitive of an s-holomorphic function](s-holomorphic-primitive-and-superharmonicity.md)
- [Harmonicity and uniform regularity of discrete holomorphic functions on isoradial graphs](discrete-holomorphic-harmonicity-and-beurling-regularity.md)

## Sources

- D. Chelkak, K. Izyurov, and R. Mahfouf, *Universality of spin correlations in the Ising model on isoradial graphs*, Ann. Probab. 51 (2023), 840–898, [arXiv:2104.12858v1](https://arxiv.org/abs/2104.12858v1), §2.1, Fig. 1, Eqs. (2.1)–(2.3) and the disorder-insertion definition before Eq. (2.5); §2.2, Remark 2.2; Definition 3.1 at $m=0$; §4.2, Eqs. (4.7)–(4.10), Remark 4.5, Proposition 4.7(iii) and Theorem 4.8, pp. 8–12, 16 and 29–34 of the authors' version.
