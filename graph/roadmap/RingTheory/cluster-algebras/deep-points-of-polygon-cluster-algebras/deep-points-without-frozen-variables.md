# Deep points of a coefficient-free cluster algebra of type A

Let $k$ be a field and $n\ge1$. Number the vertices of a convex polygon with $n+3$ vertices clockwise from $1$ to $n+3$. The coefficient-free cluster algebra of type $A_n$ is the quotient of the polynomial ring over $\mathbb Z$ in generators $x_{i,j}$, one for each pair $1\le i<j\le n+3$, by the Ptolemy relations

$$
x_{i,h}x_{j,\ell}=x_{i,j}x_{h,\ell}+x_{i,\ell}x_{j,h}\qquad(i<j<h<\ell)
$$

together with $x_{i,i+1}=1$ for $1\le i\le n+2$ and $x_{1,n+3}=1$ on the boundary edges. Its cluster variables $x_{i,j}$ are the internal diagonals, with $i<j$, and its clusters are the triangulations. A $k$-point is a unital ring map to $k$; it is deep when it sends at least one diagonal of every triangulation to zero.

There is exactly one deep point if $n\equiv3\pmod 4$, or if $n\equiv1\pmod4$ and $\operatorname{char}(k)=2$. In every other case there are no deep points. In the cases of existence, the unique deep point $p$ is given on the diagonals by

$$
p(x_{i,j})=
\begin{cases}
0 &\text{if }j-i\text{ is even},\\
(-1)^{(j-i-1)/2} &\text{if }j-i\text{ is odd}.
\end{cases}
$$

## Depends on

- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) implements the relations $x_{i,j}-1=0$ for the boundary edges, so all edge values in a point of this algebra are $1$ (Beyer–Muller, v1, p. 8).
- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md) gives the polynomial ring over $\mathbb Z$ in the generators $x_{i,j}$.
- [Field](../../../Algebra/rings-and-fields/field.md) is the target of the points, and [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) gives the condition $\operatorname{char}(k)=2$.
- [Cluster variables of a seed pattern](../seed-mutation-and-the-laurent-phenomenon/cluster-variables.md) are realized here by the internal diagonals, with clusters indexed by triangulations, as recalled from Fomin–Zelevinsky in Theorem 3.1 (v1, p. 8).
- Definition 2.3 and the polygon model recalled in Theorem 3.1 (v1, pp. 5, 8) specify which cluster variables must vanish for a point to be deep.

## Proof depends on

- Corollary 3.2 (v1, pp. 8–9) identifies these points with Ptolemy assignments with edge values $1$ and the same triangulation test for depth.
- [Boundary values that extend to a deep point of a polygon cluster algebra](boundary-values-and-deep-points.md) applies with $N=n+3$ and all boundary values $1$: (3.2) gives the field-dependent sign condition when $N$ is even, and (3.3) becomes (3.5) (proof of Theorem 3.11, v1, p. 12).

## Expansion

Formalize Theorem 3.11 with the polygon size distinguished from the Dynkin rank and with the characteristic-two alternative explicit.

## Sources

- James Beyer and Greg Muller, [*Deep points of cluster algebras*](https://doi.org/10.1093/imrn/rnaf027), *International Mathematics Research Notices* **2025**, no. 4, article rnaf027. Locators for [arXiv:2403.15589v1](https://arxiv.org/abs/2403.15589v1): Definition 2.3, p. 5; polygon presentation, Theorem 3.1 and Corollary 3.2, pp. 7–9; Theorem 3.7 and (3.2)–(3.3), p. 10; Theorem 3.11, (3.5) and proof, p. 12.
