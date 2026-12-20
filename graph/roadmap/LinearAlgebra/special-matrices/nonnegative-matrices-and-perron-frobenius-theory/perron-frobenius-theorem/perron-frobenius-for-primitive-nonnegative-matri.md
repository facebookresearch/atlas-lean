# Perron–Frobenius theorem for primitive nonnegative matrices

Let $M$ be a real square matrix indexed by a nonempty finite set. Assume $M$ is primitive: its entries are nonnegative and some power $M^k$, with $k\ge1$, has strictly positive entries. Let $r$ be the spectral radius of its [complexification](to-complex-matrix.md).

Then $r>0$, and there are strictly positive real vectors $u$ and $v$ satisfying

$$Mu=ru,\qquad v^{\mathsf T}M=rv^{\mathsf T},\qquad \sum_i u_i=1,\qquad v^{\mathsf T}u=1.$$

The eigenvalue $r$ has algebraic multiplicity one in the characteristic polynomial of the complexification. Every other complex eigenvalue $\mu$ satisfies $|\mu|<r$. With the normalizations above,

$$r^{-j}M^j\longrightarrow uv^{\mathsf T}\qquad (j\to\infty).$$

Convergence is entrywise, equivalently in any matrix norm in this finite-dimensional space. No stochasticity or diagonalizability is required. Matrices of order one are included; the empty index set is excluded.

## Related topics

- [Perron–Frobenius theorem for irreducible nonnegative matrices](perron-frobenius-2.md)
- [Power convergence for primitive stochastic matrices](../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)

## Sources

- H. Cheriyath and N. Agarwal, *On the Perron root and eigenvectors associated with a subshift of finite type*, *Linear Algebra and its Applications* 633 (2022), 42–70, §1, Perron–Frobenius theorem, p. 1 of [arXiv:2005.03282v6](https://arxiv.org/pdf/2005.03282v6), for positivity, simplicity, strict dominance and the power limit with $v^{\mathsf T}u=1$. The additional normalization $\sum_i u_i=1$ is derived here.
- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer (1981), Chapter 1.
