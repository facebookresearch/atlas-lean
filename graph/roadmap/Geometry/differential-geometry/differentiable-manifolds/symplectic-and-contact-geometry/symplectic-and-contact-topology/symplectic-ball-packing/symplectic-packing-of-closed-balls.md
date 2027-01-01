# Symplectic packing of closed balls

Let $n \ge 1$, and give $\mathbb{C}^n$ the standard symplectic form
$\omega(v, w) = \sum_{j=1}^n (\Re v_j \Im w_j - \Im v_j \Re w_j)$. For $r > 0$ the **closed ball of capacity**
$r$ and the open ball of the same capacity are

$$
B(r) = \Bigl\{z \in \mathbb{C}^n : \pi \sum_{j=1}^n |z_j|^2 \le r\Bigr\}, \qquad
B^{\circ}(r) = \Bigl\{z \in \mathbb{C}^n : \pi \sum_{j=1}^n |z_j|^2 < r\Bigr\},
$$

so that $B(r)$ has radius $\sqrt{r/\pi}$.

A **symplectic embedding** of $B(r)$ into an open set $W \subseteq \mathbb{C}^n$ is a smooth map
$f \colon U \to \mathbb{C}^n$, defined on an open neighbourhood $U$ of $B(r)$, that is a homeomorphism onto its
image, satisfies $\omega(Df_z v, Df_z w) = \omega(v, w)$ for all $z \in U$ and $v, w \in \mathbb{C}^n$, and maps
$B(r)$ into $W$.

Let $k \ge 1$ and $r_1, \dots, r_k, R > 0$. A **symplectic packing** of $B^{\circ}(R)$ by closed balls of
capacities $r_1, \dots, r_k$ is a family of symplectic embeddings $f_i$ of $B(r_i)$ into $B^{\circ}(R)$,
$i = 1, \dots, k$, whose images $f_i(B(r_i))$ are pairwise disjoint.

## Expansion

A good expansion first checks the definition against the source below: the closed source balls, the open
target ball, and the normalisation of the size of a ball by its area.

## Depends on

- [Standard Symplectic Form](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/standard-symplectic-form.md),
  for the standard symplectic form

## Sources

- K. Siegel and Y. Yao, "On symplectic packing problems in higher dimensions", *Math. Ann.* 392 (2025),
  5361–5392, <https://doi.org/10.1007/s00208-025-03221-7>, abstract, for the closed ball, and Section 1,
  Conjecture A, for the packing (not read; unverified).
