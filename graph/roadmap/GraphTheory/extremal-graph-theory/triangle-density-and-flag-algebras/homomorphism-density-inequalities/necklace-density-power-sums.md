# Necklace densities as eigenvalue power sums

A kernel is a bounded symmetric measurable function $W:[0,1]^2\to\mathbb R$. For integers $c\ge 3$ and $q\ge 2$, make the necklace $N_{c,q}$ from the cycle of length $c$ by adjoining $q-2$ private vertices to each edge and making them a clique with its endpoints. Different edges have disjoint sets of new vertices. Thus $N_{c,2}$ is the cycle itself.

Fix two vertices of the complete graph $K_q$ at $z_1=x$ and $z_2=y$ and integrate over the others. This gives the symmetric kernel

$$
M_{W,q}(x,y)=\int_{[0,1]^{q-2}}\prod_{1\le i<j\le q} W(z_i,z_j)\,dz_3\cdots dz_q.
$$

For $q=2$ this is $W(x,y)$. Let $\lambda_j$ be the nonzero eigenvalues, counted with multiplicity, of the integral operator $u\mapsto\int_0^1 M_{W,q}(\cdot,y)u(y)\,dy$ on $L^2([0,1])$. With $t$ given by the [homomorphism-density integral](../../../random-graphs/graph-limits/graphon-hom-density.md), one has

$$
t(N_{c,q},W)=\sum_j \lambda_j^c.
$$

The sum converges absolutely, and is zero for an empty eigenvalue list. In particular, $t(N_{4,q},W)\ge 0$; if it is zero, then so are $t(N_{8,q},W)$ and $t(N_{12,q},W)$.

## Proof sketch

Integrating the private vertices of each clique first leaves the density of the length-$c$ cycle in $M_{W,q}$. The bounded symmetric kernel defines a self-adjoint Hilbert–Schmidt operator. Its cycle integral is the trace of its $c$th power, which the spectral decomposition gives as the sum above. Square summability of the eigenvalues suffices for absolute convergence for $c\ge 3$. The fourth powers are nonnegative, so their sum can vanish only when there are no nonzero eigenvalues.

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Homomorphism density in a graphon](../../../random-graphs/graph-limits/graphon-hom-density.md), using the same integral for signed kernels.

## Proof depends on

- [Spectral decomposition for compact self-adjoint operators](../../../../Analysis/operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md)

## Sources

- G. Blekherman, A. Raymond and F. Wei, “Undecidability of polynomial inequalities in weighted graph homomorphism densities”, *Forum of Mathematics, Sigma* 12 (2024), e40, [doi:10.1017/fms.2024.19](https://doi.org/10.1017/fms.2024.19), pp. 2, 6–7: the kernel and density conventions, Definitions 2.1–2.3, Lemma 2.5 and the fourth-power formula in Lemma 2.7.
