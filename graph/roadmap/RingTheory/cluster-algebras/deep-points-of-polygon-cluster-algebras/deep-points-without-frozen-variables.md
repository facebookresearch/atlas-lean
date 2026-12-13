# Deep points of a coefficient-free cluster algebra of type A

Let $k$ be a field and $n\ge1$. Use a convex polygon with $n+3$ vertices numbered clockwise. The coefficient-free cluster algebra of type $A_n$ is the polygon's Plücker algebra over $\mathbb Z$ with each boundary generator set equal to $1$. Its cluster variables $x_{i,j}$ are the internal diagonals, with $i<j$, and its clusters are the triangulations. A $k$-point is a unital ring map to $k$; it is deep when it sends at least one diagonal of every triangulation to zero.

There is exactly one deep point if $n\equiv3\pmod 4$, or if $n\equiv1\pmod4$ and $\operatorname{char}(k)=2$. In every other case there are no deep points. In the cases of existence, the unique deep point $p$ is given on the diagonals by

$$
p(x_{i,j})=
\begin{cases}
0 &\text{if }j-i\text{ is even},\\
(-1)^{(j-i-1)/2} &\text{if }j-i\text{ is odd}.
\end{cases}
$$

## Depends on

- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md) implements the relations $x_{i,j}-1=0$ for the boundary edges, so all edge values in a point of this algebra are $1$ (Beyer–Muller, v1, p. 8).
- Definition 2.3 and the polygon model recalled in Theorem 3.1 (v1, pp. 5, 8) specify which cluster variables must vanish for a point to be deep.

## Proof depends on

- Corollary 3.2 (v1, pp. 8–9) identifies these points with Ptolemy assignments with edge values $1$ and the same triangulation test for depth.
- [Boundary values that extend to a deep point of a polygon cluster algebra](boundary-values-and-deep-points.md) applies with $N=n+3$ and all boundary values $1$: (3.2) gives the field-dependent sign condition when $N$ is even, and (3.3) becomes (3.5) (proof of Theorem 3.11, v1, p. 12).

## Expansion

Formalize Theorem 3.11 with the polygon size distinguished from the Dynkin rank and with the characteristic-two alternative explicit.

## Sources

- James Beyer and Greg Muller, [*Deep points of cluster algebras*](https://doi.org/10.1093/imrn/rnaf027), *International Mathematics Research Notices* **2025**, no. 4, article rnaf027. Locators for [arXiv:2403.15589v1](https://arxiv.org/abs/2403.15589v1): Definition 2.3, p. 5; polygon presentation, Theorem 3.1 and Corollary 3.2, pp. 7–9; Theorem 3.7 and (3.2)–(3.3), p. 10; Theorem 3.11, (3.5) and proof, p. 12.
