# Four free generators for the invariants of a fourfold binary tensor

Let $V=(\mathbb C^2)^{\otimes 4}$. The four factors of $G=\mathrm{SL}_2(\mathbb C)^4$ act separately: $(g_1,g_2,g_3,g_4)$ acts by $g_1\otimes g_2\otimes g_3\otimes g_4$. In the standard tensor basis write $A_{ijkl}=a_{8i+4j+2k+l}$ for the sixteen coordinate functions, where $i,j,k,l\in\{0,1\}$. Then the invariant ring is the polynomial algebra

$$
\mathbb C[V]^G=\mathbb C[H,L,M,D_{xt}].
$$

The four generators defined below are algebraically independent. In total degree in the $a_r$, their degrees are $2,4,4,6$, respectively. Thus every invariant polynomial has a unique expression as a polynomial in these four elements.

The quadratic generator is

$$
H=a_0a_{15}-a_1a_{14}-a_2a_{13}+a_3a_{12}
  -a_4a_{11}+a_5a_{10}+a_6a_9-a_7a_8.
$$

The quartics are the determinants of two ways of arranging the tensor coordinates into a matrix, with the following row and column orders:

$$
L=\det\begin{pmatrix}
a_0&a_4&a_8&a_{12}\\
a_1&a_5&a_9&a_{13}\\
a_2&a_6&a_{10}&a_{14}\\
a_3&a_7&a_{11}&a_{15}
\end{pmatrix},\qquad
M=\det\begin{pmatrix}
a_0&a_8&a_2&a_{10}\\
a_1&a_9&a_3&a_{11}\\
a_4&a_{12}&a_6&a_{14}\\
a_5&a_{13}&a_7&a_{15}
\end{pmatrix}.
$$

For the sextic, form the polynomial $A(x,y,z,t)=\sum_{i,j,k,l=0}^1 A_{ijkl}x_i y_j z_k t_l$ in four pairs of auxiliary variables. Take the determinant in the complementary pair $y,z$:

$$
b_{xt}(x,t)=\det\!\left(\frac{\partial^2 A}{\partial y_j\,\partial z_k}\right)_{0\le j,k\le1}.
$$

This has degree two in $x$ and two in $t$. Define its coefficient matrix $B_{xt}$ and the invariant $D_{xt}$ by

$$
b_{xt}(x,t)=
\begin{pmatrix}x_0^2&x_0x_1&x_1^2\end{pmatrix}
B_{xt}
\begin{pmatrix}t_0^2\\ t_0t_1\\ t_1^2\end{pmatrix},
\qquad D_{xt}=\det B_{xt}.
$$

The middle monomials in both quadratic bases are unscaled.

## Depends on

- [Invariant polynomial of a matrix group](../../finiteness-of-rings-of-invariants/is-invariant.md) gives the meaning of invariance for the image of this tensor action in $\mathrm{GL}_{16}(\mathbb C)$.
- [Algebraically independent family](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md) gives the meaning of algebraic independence over $\mathbb C$ for $H,L,M,D_{xt}$, viewed in the fraction field of $\mathbb C[V]$.
- Luque–Thibon, (1), (3)–(7) and (12)–(14), pp. 1–2, specify the coordinates, the two flattening determinants and the determinant of the biquadratic coefficient matrix.

## Proof depends on

- The Hilbert series in (2), p. 1, is $1/((1-s^2)(1-s^4)^2(1-s^6))$, the series of a polynomial ring on generators of the indicated degrees.
- The rank-four [Jacobian matrix of a regular function](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/jacobian.md) for $(H,L,M,D_{xt})$ certifies algebraic independence, as explained just before (19) on p. 2.
- [The coefficient determinant of a binary biquadratic under substitution](determinant-of-a-binary-biquadratic-under-substitution.md) applies after taking the determinant in $y,z$.
- The alternating form on $\mathbb C^2$ is preserved by $\mathrm{SL}_2$. The [Kronecker product of matrices](../../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/kronecker.md) of two determinant-one binary changes of basis has determinant one.
- [A nonzero Jacobian on the complementary-coordinate slice](jacobian-on-the-complementary-coordinate-slice.md) tests independence after restricting to $a_0=a_{15}=u$, $a_3=a_{12}=v$, $a_5=a_{10}=w$, $a_6=a_9=z$, with all other coordinates zero. Every polynomial relation survives restriction.
- A graded inclusion of complex vector spaces with finite-dimensional homogeneous pieces and equal Hilbert series is an equality in each degree.

## Expansion

Check the coordinate orders and Hilbert series against the source. Express $2H$ by contraction with four alternating forms, check both flattenings and apply the biquadratic determinant rule to $D_{xt}$. Restrict to the complementary-coordinate slice and compare the graded dimensions only after proving independence.

## Sources

- Jean-Gabriel Luque and Jean-Yves Thibon, [*The polynomial invariants of four qubits*](https://doi.org/10.1103/PhysRevA.67.042303), *Phys. Rev. A* **67** (2003), 042303. Locators refer to [arXiv:quant-ph/0212069v6](https://arxiv.org/pdf/quant-ph/0212069v6): §§I–II, (1)–(2), p. 1; §III, (3)–(7), (12)–(14), and the generator statement (19), pp. 1–2.
