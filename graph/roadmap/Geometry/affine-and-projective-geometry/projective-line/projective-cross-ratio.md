# Projective cross-ratio

The cross-ratio $[A, B; C, D] \in K \cup \{\infty\}$ of four collinear points $A, B, C, D$ on a projective line over a field $K$ (with $A, B, C$ pairwise distinct) is the coordinate of $D$ in the unique projective chart sending $(A, B, C)$ to $(\infty, 0, 1)$.

Let $K$ be a field and let $\ell = \mathbb{P}(U)$ be a projective line ($\dim_K U = 2$). Let $A, B, C, D \in \ell$ with $A, B, C$ pairwise distinct. By the sharp $3$-transitivity of projectivities on projective lines, there exists a unique projectivity $t : \ell \to \mathbb{P}(K^2) \cong K \cup \{\infty\}$ such that $t(A) = \infty$, $t(B) = 0$, and $t(C) = 1$. The **cross-ratio** of $(A, B; C, D)$ is defined by

$$[A, B; C, D] = t(D) \in K \cup \{\infty\}.$$

Here $\mathbb{P}(K^2) \cong K \cup \{\infty\}$ via the standard bijection $[x : 1] \mapsto x$ ($x \in K$) and $[1 : 0] \mapsto \infty$. Equivalently, in any affine chart identifying $\ell \setminus \{P_\infty\}$ with $K$ such that $A, B, C, D \in \ell \setminus \{P_\infty\}$ have coordinates $a, b, c, d \in K$ with $a, b, c$ pairwise distinct: if $d = a$ then $[A, B; C, D] = \infty$, and if $d \ne a$ (so $(c - b)(d - a) \ne 0$) then

$$[A, B; C, D] = \frac{(c - a)(d - b)}{(c - b)(d - a)} \in K.$$

## Depends on

- [Existence and uniqueness of a projectivity on projective frames](../projective-transformations-and-cross-ratio/fundamental-theorem-of-projective-frames.md)

## Proof depends on

- [Existence and uniqueness of a projectivity on projective frames](../projective-transformations-and-cross-ratio/fundamental-theorem-of-projective-frames.md)

## Sources

- M. Berger, [*Geometry I*](https://doi.org/10.1007/978-3-540-93815-6), Springer, 1987, Ch. 6, §6.1, Definition 6.1.1, pp. 142–144.
- P. Samuel, [*Projective Geometry*](https://doi.org/10.1007/978-1-4612-3896-6), Springer, 1988, Ch. II, §1, pp. 50–52.
