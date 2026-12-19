# Mogulskii's sample-path large deviation principle

The rescaled path of a random walk with finite exponential moments satisfies a large deviation principle in the space of bounded functions, with rate the time integral of the Cramér rate evaluated at the path's velocity.

**Theorem (Mogulskii).** Let $X_1,X_2,\dots$ be independent identically distributed random vectors in $\mathbb{R}^d$ with $\Lambda(\lambda)=\log Ee^{\langle\lambda,X_1\rangle}<\infty$ for every $\lambda\in\mathbb{R}^d$, and let $\Lambda^*$ be its Legendre transform. Let $\mathcal B$ be the space of bounded functions $\phi:[0,1]\to\mathbb{R}^d$ (genuine functions, not equivalence classes) with the pointwise supremum norm $\|\phi\|=\sup_{t\in[0,1]}|\phi(t)|$, and for $n\ge1$ define $Z_n\in\mathcal B$ by $Z_n(t)=n^{-1}\sum_{i=1}^{\lfloor nt\rfloor}X_i$. Then the laws of $Z_n$ satisfy a large deviation principle in $\mathcal B$, with speed $n$ and good rate function

$$
I(\phi)=\begin{cases}\int_0^1\Lambda^*\big(\dot\phi(t)\big)\,dt, & \phi\ \text{absolutely continuous},\ \phi(0)=0,\\ \infty, & \text{otherwise}.\end{cases}
$$

The same principle holds for the polygonal interpolations of the walk in $C([0,1];\mathbb{R}^d)$ with the supremum norm.

## Expansion

The proof first establishes the LDP for the finite-dimensional marginals $(Z_n(t_1),\dots,Z_n(t_k))$, well defined because elements of $\mathcal B$ are functions, from Cramér's theorem applied to independent increments; the projective limit over partitions (Dawson-Gärtner) gives an LDP in the pointwise topology with rate $\sup_{\text{partitions}}\sum_j(t_j-t_{j-1})\Lambda^*(\Delta\phi_j/\Delta t_j)$, identified with $I$ by convexity. Exponential tightness in the supremum norm, which uses finiteness of $\Lambda$ everywhere, upgrades the topology; the step and polygonal paths are exponentially equivalent in the supremum norm. Pages needed: the identification of the partition supremum with the integral and the exponential tightness estimate.

## Depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)
- [Cramér's theorem in ℝᵈ](../cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)
- [Legendre transform](../legendre-transform/legendre-transform.md)

## Proof depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)
- [Cramér's theorem in ℝᵈ](../cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)
- [Legendre transform](../legendre-transform/legendre-transform.md)
- [Dawson-Gärtner projective limit theorem](dawson-gartner-projective-limit-theorem.md)

## Sources

- A. A. Mogul'skii, Large deviations for trajectories of multi-dimensional random walks, Theory of Probability and Its Applications 21(2) (1977), 300-315, main theorem, <https://doi.org/10.1137/1121035>
- A. Dembo and O. Zeitouni, Large Deviations Techniques and Applications, 2nd ed., Applications of Mathematics 38, Springer (1998), Chapter 5 (Sample Path Large Deviations), Theorem 5.1.2, <https://doi.org/10.1007/978-1-4612-5320-4>
