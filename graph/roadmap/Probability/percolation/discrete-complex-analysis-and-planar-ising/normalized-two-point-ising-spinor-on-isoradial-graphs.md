# Convergence of the normalized two-point Ising spinor on isoradial graphs

The normalized critical order–disorder fermion with two interior branch points converges, uniformly away from the branch points and the boundary, to the solution of a holomorphic boundary value problem.

Let $\Omega$ be a bounded simply connected planar domain with $C^1$ boundary. Let the discrete domains $\Omega_\delta$ approximate it on $\delta$-isoradial lattices with the same bounded-angles parameter $\eta>0$, and assume that the Hausdorff distance between their boundaries and $\partial\Omega$ is $O(\delta)$. Give the face spins critical couplings $e^{-2\beta J_e}=\tan(\theta_e/2)$, where $\theta_e$ is the rhombus half-angle at the primal endpoints of $e$, and impose wired boundary conditions, identifying the boundary spins. Let $v_\delta$ be a primal vertex tending to $v\in\Omega$, let $w_\delta$ be a face center tending to $w\in\Omega\setminus\{v\}$, and take a face center $u_\delta$ adjacent to $v_\delta$.

Use the normalized real corner spinor

$$
X_\delta(c)=\frac{\mathbb E_{\Omega_\delta}^{\mathrm w}[\chi_c\mu_{v_\delta}\sigma_{w_\delta}]}{\mathbb E_{\Omega_\delta}^{\mathrm w}[\sigma_{u_\delta}\sigma_{w_\delta}]},
\qquad \chi_c=\mu_{v(c)}\sigma_{u(c)}.
$$

Here $c=(v(c),u(c))$ joins a primal vertex to a face center, and $\mu_p\mu_q$ in an expectation reverses the coupling signs along a disorder path from $p$ to $q$. The sign of the mixed expectation is tracked on the corner double cover, with $X_\delta=1$ at the chosen lift of the corner adjacent to $u_\delta$ and $v_\delta$. On that cover use the unit phase $\eta_c=e^{i\pi/4}e^{-i\arg(v(c)-u(c))/2}$ with the corresponding sheet sign. The critical complex observable $F_\delta$ at a rhombus center is specified by its projections $\delta^{-1/2}\eta_c X_\delta(c)$ onto $\eta_c\mathbb R$ at the four incident corners. It is a spinor on the cover ramified over $v_\delta,w_\delta$.

The limit of $F_\delta$ is $\sqrt{2/\pi}\,f_{\Omega;v,w}$ on matching sheets, uniformly on compact subsets away from $v,w$. Here $f_{\Omega;v,w}$ is holomorphic on the double cover ramified at $v,w$ and obeys $\operatorname{Im}(f_{\Omega;v,w}(\zeta)\sqrt{\tau(\zeta)})=0$ on the boundary, where $\tau$ is its counterclockwise unit tangent. The singular expansions, on the chosen local sheets, are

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

## Proof depends on

- [Discrete primitive of an s-holomorphic function](s-holomorphic-primitive-and-superharmonicity.md)
- [Harmonicity and uniform regularity of discrete holomorphic functions on isoradial graphs](discrete-holomorphic-harmonicity-and-beurling-regularity.md)

## Sources

- D. Chelkak, K. Izyurov, and R. Mahfouf, *Universality of spin correlations in the Ising model on isoradial graphs*, Ann. Probab. 51 (2023), 840–898, [arXiv:2104.12858v1](https://arxiv.org/abs/2104.12858v1), §§2.1–2.2, Definition 3.1 at $m=0$, §4.2, Eqs. (4.7)–(4.10), Remark 4.5 and Theorem 4.8, pp. 9–12, 16 and 29–34 of the authors' version.
