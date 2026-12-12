# ADM Hamiltonian, constraints and the vacuum Einstein equations

**Theorem (Arnowitt–Deser–Misner; Dirac).** The momentum conjugate to $q_{ij}$ is $\pi^{ij} = \sqrt q\,(K^{ij} - Kq^{ij})$, the Hamiltonian is $\int_\Sigma (N\mathcal H + N^i\mathcal H_i)\,d^3x$, and Hamilton's equations with the constraints $\mathcal H = \mathcal H_i = 0$ are equivalent to the vacuum Einstein equations for the metric built from $(N, N^i, q_{ij})$.

Setting. Units with $16\pi G = 1$. $\Sigma$ is a closed (compact, boundaryless) oriented three-manifold, $I \subseteq \mathbb{R}$ an open interval, and on $I \times \Sigma$ the metric $g$ is built from a lapse $N > 0$, a shift $N^i$ and Riemannian metrics $q_{ij}$ as on [ADM 3+1 decomposition of a Lorentzian metric](adm-three-plus-one-decomposition.md), whose extrinsic curvature $K_{ij}$, Levi-Civita connection $D$ and scalar curvature $R(q)$ are used below; $q = \det q_{ij}$, indices move with $q_{ij}$, and $\pi = q_{ij}\pi^{ij}$.

1. (Lagrangian and momentum.) Up to a total time derivative and a divergence on $\Sigma$, the Einstein–Hilbert action $\int \sqrt{-\det g}\, R(g)\, d^4x$ equals $\int_I \int_\Sigma N\sqrt q\, \big(R(q) + K_{ij}K^{ij} - K^2\big)\, d^3x\, dt$. Its momentum conjugate to $q_{ij}$ is

    $$
    \pi^{ij} = \sqrt q\, \big(K^{ij} - K q^{ij}\big), \qquad \text{equivalently} \qquad K_{ij} = q^{-1/2}\big(\pi_{ij} - \tfrac12 \pi\, q_{ij}\big),
    $$

    and the lapse and shift have no conjugate momenta.
2. (Hamiltonian and constraints.) The Legendre transform is, up to a divergence on $\Sigma$,

    $$
    H_{\mathrm{ADM}}[N, \vec N] = \int_\Sigma \big( N \mathcal{H} + N^i \mathcal{H}_i \big)\, d^3x,
    \qquad
    \mathcal{H} = q^{-1/2}\big(\pi_{ij}\pi^{ij} - \tfrac12 \pi^2\big) - \sqrt q\, R(q),
    \qquad
    \mathcal{H}_i = -2\, q_{ij} D_k \pi^{jk} .
    $$

    By the Gauss–Codazzi identities, $\mathcal{H} = -2\sqrt q\, G(n, n)$ and $\mathcal{H}_i = -2\sqrt q\, G(n, \partial_i)$, so $\mathcal H = 0$ and $\mathcal H_i = 0$ are the Hamiltonian and momentum constraints of [the vacuum constraint equations](../causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md).
3. (Equivalence.) Let $N > 0$ and $N^i$ be arbitrary smooth functions of $(t, x)$ and $t \mapsto (q_{ij}(t), \pi^{ij}(t))$ a smooth curve of fields on $\Sigma$. Then the following are equivalent:
    - Hamilton's equations $\partial_t q_{ij} = \delta H_{\mathrm{ADM}}/\delta \pi^{ij}$, $\partial_t \pi^{ij} = -\delta H_{\mathrm{ADM}}/\delta q_{ij}$ hold, and $\mathcal{H} = 0$, $\mathcal{H}_i = 0$ at every $t \in I$;
    - the metric $g$ built from $(N, N^i, q_{ij})$ satisfies $R_{ab}(g) = 0$ on $I \times \Sigma$, and $\pi^{ij}$ is given by part 1.

    The first Hamilton equation reads $\partial_t q_{ij} = 2N q^{-1/2}\big(\pi_{ij} - \tfrac12 \pi q_{ij}\big) + D_i N_j + D_j N_i$, which is part 1 combined with the formula for $K_{ij}$; given it, the second is equivalent, where $\mathcal H = 0$, to the spatial Ricci equation of the ADM decomposition.

Lapse and shift are Lagrange multipliers: their variations give the constraints, and they are not determined by the equations, reflecting the freedom to choose the time function and the time-flow field.

## Depends on

- [ADM 3+1 decomposition of a Lorentzian metric](adm-three-plus-one-decomposition.md)
- [Vacuum Einstein constraint equations on a spacelike slice](../causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)

## Proof depends on

- [ADM 3+1 decomposition of a Lorentzian metric](adm-three-plus-one-decomposition.md)
- [Vacuum Einstein constraint equations on a spacelike slice](../causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)

## Remarks

For asymptotically flat data on a noncompact $\Sigma$ the volume integral is not differentiable in $q_{ij}$ without a boundary term at infinity; Regge and Teitelboim showed that adding the surface integral defining the ADM energy (and momentum) makes $H_{\mathrm{ADM}}$ a well-defined generator, whose value on solutions of the constraints is the ADM energy of [asymptotically flat initial data](../positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md), in the normalization fixed by $16\pi G = 1$, when $N \to 1$, $N^i \to 0$ at infinity. The constraints close under Poisson brackets in [Dirac's hypersurface-deformation algebra](dirac-hypersurface-deformation-algebra.md).

## Sources

- P. A. M. Dirac, "The theory of gravitation in Hamiltonian form", *Proceedings of the Royal Society of London A* 246 (1958), 333–343. https://doi.org/10.1098/rspa.1958.0142
- R. Arnowitt, S. Deser and C. W. Misner, "The dynamics of general relativity", in L. Witten (ed.), *Gravitation: An Introduction to Current Research*, Wiley, 1962, pp. 227–265; republished in *General Relativity and Gravitation* 40 (2008), 1997–2027. https://doi.org/10.1007/s10714-008-0661-1
- T. Regge and C. Teitelboim, "Role of surface integrals in the Hamiltonian formulation of general relativity", *Annals of Physics* 88 (1974), 286–318. https://doi.org/10.1016/0003-4916(74)90404-7
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, Appendix E.2 (Hamiltonian formulation of general relativity).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §32.1 (canonical quantum gravity).
