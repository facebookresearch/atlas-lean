# ADM 3+1 decomposition of a Lorentzian metric

**Definition.** Given a time function with spacelike level sets and a transverse time-flow vector field, a Lorentzian metric is encoded by a positive lapse $N$, a shift $N^i$ and a Riemannian metric $q_{ij}$ on each slice, as $ds^2 = -(N^2 - N_iN^i)dt^2 + 2N_i\,dx^i dt + q_{ij}dx^idx^j$; the slices' extrinsic curvature $K_{ij}$ then obeys the Gauss–Codazzi identities.

Setting. $(M, g)$ is a smooth time-oriented Lorentzian four-manifold of signature $(-, +, +, +)$, $\Sigma$ a smooth three-manifold, and $t : M \to \mathbb{R}$ a smooth function whose level sets $\Sigma_s = t^{-1}(s)$ are spacelike hypersurfaces, all diffeomorphic to $\Sigma$, with $dt \neq 0$. Such $t$ exists, with Cauchy level sets and $M \cong \mathbb{R} \times \Sigma$, whenever $(M, g)$ is globally hyperbolic ([Geroch–Bernal–Sánchez splitting](../causal-hierarchy-and-einstein-cauchy-problem/geroch-bernal-sanchez-splitting-theorem.md)). Let $n$ be the future-directed unit normal to the slices, $g(n, n) = -1$, and let $\tau$ (often written $\partial_t$) be a smooth **time-flow vector field** with $dt(\tau) = 1$.

1. (Lapse, shift and spatial metric.) The **lapse** is $N = -g(\tau, n) = (-g^{-1}(dt, dt))^{-1/2} > 0$, the **shift** is the tangential part $\vec N = \tau - N n$, tangent to the slices, and $q$ is the Riemannian metric induced on each slice. In coordinates $(t, x^i)$ adapted to $\tau = \partial_t$, with $N_i = q_{ij}N^j$,

    $$
    g = -(N^2 - N_i N^i)\, dt^2 + 2 N_i\, dx^i\, dt + q_{ij}\, dx^i dx^j, \qquad \sqrt{-\det g} = N \sqrt{\det q} .
    $$

    Conversely, for smooth families $N > 0$, $N^i$ and Riemannian $q_{ij}$ on $\Sigma$ depending on $t$ in an interval, this formula defines a Lorentzian metric for which $t$ has spacelike level sets, $N$ is the lapse and $N^i$ the shift. The inverse metric has $g^{tt} = -N^{-2}$, $g^{ti} = N^i N^{-2}$, $g^{ij} = q^{ij} - N^iN^jN^{-2}$.
2. (Extrinsic curvature.) The **extrinsic curvature** of the slices is $K_{ij} = g(\nabla_{\partial_i} n, \partial_j)$, symmetric in $i, j$, with $K = q^{ij}K_{ij}$; with $D$ the Levi-Civita connection of $q$,

    $$
    K_{ij} = \frac{1}{2N} \big( \partial_t q_{ij} - D_i N_j - D_j N_i \big) .
    $$

    This is the second fundamental form $k$ of [the constraint equations](../causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md), with the same sign convention.
3. (Gauss–Codazzi identities.) With $R(q)$ the scalar curvature of $q$ and $G_{ab} = R_{ab} - \frac12 R g_{ab}$ the Einstein tensor of $g$, on every slice

    $$
    2 G(n, n) = R(q) + K^2 - K_{ij}K^{ij}, \qquad G(n, \partial_i) = D_j K^j{}_i - D_i K .
    $$

4. (Ricci equation.) If $R_{ab}(g) = 0$, then

    $$
    \partial_t K_{ij} = D_i D_j N - N\big( R_{ij}(q) + K K_{ij} - 2 K_{ik}K^k{}_j \big) + \mathcal{L}_{\vec N} K_{ij} ,
    $$

    where indices on $K$ are moved with $q$ and $\mathcal{L}_{\vec N}$ is the Lie derivative on $\Sigma$.

## Depends on

- [Geroch–Bernal–Sánchez smooth orthogonal splitting theorem](../causal-hierarchy-and-einstein-cauchy-problem/geroch-bernal-sanchez-splitting-theorem.md)
- [Vacuum Einstein constraint equations on a spacelike slice](../causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)

## Proof depends on

- [Geroch–Bernal–Sánchez smooth orthogonal splitting theorem](../causal-hierarchy-and-einstein-cauchy-problem/geroch-bernal-sanchez-splitting-theorem.md)
- [Vacuum Einstein constraint equations on a spacelike slice](../causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)

## Remarks

The sign convention $K_{ij} = +\nabla_i n_j$ follows Wald; Misner, Thorne and Wheeler define $K_{ij}$ with the opposite sign. The splitting theorem gives an orthogonal splitting, that is zero shift; a nonzero shift corresponds to a time-flow field that is not normal to the slices, the coordinate freedom that the shift encodes.

## Sources

- R. Arnowitt, S. Deser and C. W. Misner, "The dynamics of general relativity", in L. Witten (ed.), *Gravitation: An Introduction to Current Research*, Wiley, 1962, pp. 227–265; republished in *General Relativity and Gravitation* 40 (2008), 1997–2027. https://doi.org/10.1007/s10714-008-0661-1
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, §10.2 (initial value formulation, lapse, shift and extrinsic curvature) and Appendix E.2 (Hamiltonian formulation of general relativity).
- C. W. Misner, K. S. Thorne and J. A. Wheeler, *Gravitation*, W. H. Freeman, 1973, Chapter 21 (variational principle and initial-value data, the ADM formalism).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §32.1 (canonical quantum gravity).
