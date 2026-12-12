# Conformal Geometric Algebra Cl(4, 1) and the null-cone embedding

Embedding Euclidean space $\mathbb{R}^n$ onto the horosphere section of the null cone in $\mathbb{R}^{n+1, 1}$ linearizes Euclidean squared distance as an inner product inside the Conformal Geometric Algebra $C\ell(n+1, 1)$, specializing for $n = 3$ to $C\ell(4, 1)$.

Let $n$ be a natural number ($n = 0$ included, where $\mathbb{R}^0 = \{0\}$ and the basis $\{e_1, \dots, e_n\}$ below is empty), and extend Euclidean space $\mathbb{R}^n$ (orthonormal basis $\{e_1, \dots, e_n\}$, $e_i^2 = +1$) by a hyperbolic plane $\mathbb{R}^{1, 1}$ with orthonormal basis $\{e_+, e_-\}$ ($e_+^2 = +1$, $e_-^2 = -1$, orthogonal to $\mathbb{R}^n$) to form $\mathbb{R}^{n+1, 1} \subset C\ell(n + 1, 1)$. Define the **Witt null basis** of $\mathbb{R}^{1, 1}$ by

$$
n_0 = \frac{1}{2}(e_- - e_+), \qquad n_\infty = e_- + e_+,
$$

representing the origin and point at infinity. They satisfy $n_0^2 = n_\infty^2 = 0$ and $n_0 \cdot n_\infty = -1$.

**Theorem (Horosphere null-cone embedding).** Define the embedding $F : \mathbb{R}^n \to \mathbb{R}^{n+1, 1}$ by

$$
F(x) = x + \frac{1}{2}\|x\|^2\, n_\infty + n_0 \qquad (x \in \mathbb{R}^n).
$$

Then:

1. **Bijection onto the horosphere:** $F$ is a bijection from $\mathbb{R}^n$ onto the normalized null-cone slice $\mathcal{H} = \{X \in \mathbb{R}^{n+1, 1} : X^2 = 0,\; X \cdot n_\infty = -1\}$.
2. **Projective compactification:** Give the real projective space $\mathbb{RP}^{n+1}$ of lines through the origin in $\mathbb{R}^{n+1, 1}$ the quotient topology from $\mathbb{R}^{n+1, 1} \setminus \{0\}$, write $[X]$ for the line of a nonzero vector $X$, and give the projective null quadric $\mathbb{P}(\mathcal{N}) = \{[X] \in \mathbb{RP}^{n+1} : X^2 = 0\}$ the subspace topology. There is a homeomorphism $\Phi$ from the one-point compactification $\mathbb{R}^n \cup \{\infty\}$ onto $\mathbb{P}(\mathcal{N})$ with $\Phi(x) = [F(x)]$ for $x \in \mathbb{R}^n$ and $\Phi(\infty) = [n_\infty]$, and $\mathbb{P}(\mathcal{N})$ is homeomorphic to the unit sphere $S^n = \{z \in \mathbb{R}^{n+1} : \|z\| = 1\}$.
3. **Clifford algebra in dimension three:** If $n = 3$, the real Clifford algebra $C\ell(4, 1)$ above, in which every vector $X$ satisfies $X^2 = X \cdot X$, is isomorphic as a real algebra to $M_4(\mathbb{C})$, the algebra of complex $4 \times 4$ matrices.
4. **Distance identity:** For all $x, y \in \mathbb{R}^n$,

$$
F(x) \cdot F(y) = -\frac{1}{2}\|x - y\|^2.
$$

## Depends on

- [Inner and outer decomposition of the geometric product](../geometric-algebra-and-calculus/geometric-product-inner-and-outer-decomposition.md)
- [Null Quadric](../../../../Physics/relativity-and-mathematical-physics/conformal-compactification-of-minkowski-space/null-quadric.md)

## Proof depends on

- [Inner and outer decomposition of the geometric product](../geometric-algebra-and-calculus/geometric-product-inner-and-outer-decomposition.md)
- [Null Quadric](../../../../Physics/relativity-and-mathematical-physics/conformal-compactification-of-minkowski-space/null-quadric.md)

## Sources

- H. Li, D. Hestenes, and A. Rockwood, *Generalized homogeneous coordinates for computational geometry*, in *Geometric Computing with Clifford Algebras*, Springer, 2001, pp. 27–59, DOI 10.1007/978-3-662-04621-0_2.
- L. Dorst, D. Fontijne, and S. Mann, *Geometric Algebra for Computer Science*, Morgan Kaufmann, 2007, Ch. 13, DOI 10.1016/B978-0-12-369465-2.X5000-2.
- C. Doran and A. Lasenby, *Geometric Algebra for Physicists*, Cambridge University Press, 2003, Ch. 10, §10.2 (p. 351), DOI 10.1017/CBO9780511807497.

The two homeomorphisms and the real algebra isomorphism for $n=3$ are proved here.
