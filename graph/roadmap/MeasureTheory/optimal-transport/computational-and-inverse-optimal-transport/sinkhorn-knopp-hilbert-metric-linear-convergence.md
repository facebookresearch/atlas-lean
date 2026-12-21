# Linear convergence of the Sinkhorn–Knopp algorithm in Hilbert's projective metric

For any strictly positive Gibbs kernel $K_{ij} = e^{-C_{ij}/\varepsilon}$ and strictly positive discrete marginals $(a, b)$, the Sinkhorn–Knopp alternating scaling iterates converge globally at a geometric (linear) rate $\lambda(K)^2 = \tanh(\Delta(K)/4)^2 < 1$ in Hilbert's projective metric.

**Theorem (Franklin–Lorenz, 1989).** Let $n, m \ge 1$, let $a \in \mathbb{R}_{>0}^n$ and $b \in \mathbb{R}_{>0}^m$ satisfy $\sum_{i=1}^n a_i = \sum_{j=1}^m b_j = 1$, and let $K \in \mathbb{R}_{>0}^{n \times m}$ be a strictly positive matrix (in particular $K_{ij} = e^{-C_{ij}/\varepsilon}$ for a real cost matrix $C$ and $\varepsilon > 0$). Starting from any $v^{(0)} \in \mathbb{R}_{>0}^m$, define the **Sinkhorn–Knopp iterates** by coordinatewise division

$$
u^{(k+1)} := \frac{a}{K v^{(k)}}, \qquad v^{(k+1)} := \frac{b}{K^\top u^{(k+1)}} \qquad (k = 0, 1, 2, \dots).
$$

Let $(u^*, v^*) \in \mathbb{R}_{>0}^n \times \mathbb{R}_{>0}^m$ be a positive scaling pair (unique up to $(t u^*, t^{-1} v^*)$) solving $\operatorname{diag}(u^*) K \operatorname{diag}(v^*) \mathbf{1}_m = a$ and $(\operatorname{diag}(u^*) K \operatorname{diag}(v^*))^\top \mathbf{1}_n = b$. Then with $\lambda(K) := \tanh(\Delta(K)/4) \in [0, 1)$,

$$
d_H\bigl(u^{(k)}, u^*\bigr) \le \lambda(K)^{2k - 1}\, d_H\bigl(v^{(0)}, v^*\bigr), \qquad d_H\bigl(v^{(k)}, v^*\bigr) \le \lambda(K)^{2k}\, d_H\bigl(v^{(0)}, v^*\bigr) \qquad (k \ge 1).
$$

Consequently, the primal transport plans $P^{(k)} := \operatorname{diag}(u^{(k)}) K \operatorname{diag}(v^{(k)})$ converge linearly in $\ell^1$ to the unique entropic optimal transport plan $P^* = \operatorname{diag}(u^*) K \operatorname{diag}(v^*)$.

**Proof.** Coordinatewise multiplication by a fixed positive vector $a$ or $b$ and coordinatewise inversion $w \mapsto 1/w$ are both exact isometries of Hilbert's projective metric: $d_H(a / x, a / y) = d_H(x, y)$ for all $x, y \in \mathbb{R}_{>0}^n$. Furthermore, $\Delta(K^\top) = \Delta(K)$, so $\lambda(K^\top) = \lambda(K)$. Applying the Birkhoff–Hopf contraction theorem to each half-step gives

$$
d_H\bigl(u^{(k+1)}, u^*\bigr) = d_H\bigl(a / (K v^{(k)}), a / (K v^*)\bigr) = d_H\bigl(K v^{(k)}, K v^*\bigr) \le \lambda(K)\, d_H\bigl(v^{(k)}, v^*\bigr),
$$

and symmetrically $d_H(v^{(k+1)}, v^*) \le \lambda(K)\, d_H(u^{(k+1)}, u^*) \le \lambda(K)^2 d_H(v^{(k)}, v^*)$. Induction over $k$ yields the geometric bounds, and normalizing the projective error controls $\|P^{(k)} - P^*\|_1$.

## Depends on

- [Birkhoff–Hopf contraction theorem in Hilbert's projective metric](birkhoff-hopf-contraction-theorem.md)
- [Existence, uniqueness, and Gibbs-kernel form of entropic optimal transport](entropic-ot-existence-uniqueness-gibbs-kernel.md)
- [Scaling to prescribed row and column sums](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/stochastic-and-doubly-stochastic-matrices/matrix-scaling-to-doubly-stochastic-form/scaling-to-prescribed-row-and-column-sums.md)

## Proof depends on

- [Birkhoff–Hopf contraction theorem in Hilbert's projective metric](birkhoff-hopf-contraction-theorem.md)
- [Scaling to prescribed row and column sums](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/stochastic-and-doubly-stochastic-matrices/matrix-scaling-to-doubly-stochastic-form/scaling-to-prescribed-row-and-column-sums.md)

## Sources

- J. Franklin and J. Lorenz, [*On the scaling of multidimensional matrices*](https://doi.org/10.1016/0024-3795(89)90490-4), Linear Algebra Appl. 114–115 (1989), 717–735: Theorem 2 and Corollary 1.
- G. Peyré and M. Cuturi, [*Computational Optimal Transport*](https://doi.org/10.1561/2200000073), Found. Trends Mach. Learn. 11(5–6) (2019): Theorem 4.2 and Remark 4.14.
