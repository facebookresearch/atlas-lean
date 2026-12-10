# Circulant matrices are diagonalized by the Fourier matrix

Let $n \ge 1$, let $v : \mathbb{Z}/n\mathbb{Z} \to \mathbb{C}$, and let $C(v)$ be the circulant
matrix whose entry in row $k$ and column $l$ is $v(k - l)$. Then

$$C(v)\, F_n = F_n \operatorname{diag}\bigl(\lambda_j(v)\bigr)_{j \in \mathbb{Z}/n\mathbb{Z}},$$

where $F_n$ is the [Fourier matrix](../the-fourier-matrix/fourier-matrix.md) and
$\lambda_j(v) = \sum_k v(k)\, \zeta_n^{-kj}$ are the [Fourier eigenvalues](circulant-eigenvalue.md),
$\zeta_n = e^{2\pi i/n}$. Since $F_n$ is invertible, every circulant matrix is diagonalized by the
Fourier matrix.

## Expansion

Derived here, not stated by the cited sources. **Midpoint polygons.** Give the vertices $z_j$ of a plane polygon cyclic indices modulo $n\ge2$. Joining consecutive edge midpoints applies the circulant $(Tz)_j=(z_j+z_{j+1})/2$. In the convention above its first column has weights $1/2$ at $0,-1$. The multiplier on Fourier mode $k$ is $(1+\zeta_n^k)/2$. Only the constant mode, the vertex mean $b$, has modulus-one multiplier. Hence all vertices tend to $b$, as does the polygon in Hausdorff distance since it lies in their convex hull; this collapse is the one Paulin proves (see the Sources). For $n=2$ one step suffices.

Suppose instead that the vertices traverse once the boundary of a positive-area convex polygon, and after each step dilate about $b$ to restore its original area. The **unlabelled** polygons have two distinct limits, one on each parity: a single invertible affine map takes the regular $n$-gon and its half-step rotation to these limits. For example, a triangle alternates with its central reflection. A quadrilateral is a parallelogram after the first midpoint step.

Here is the distinction between Fourier decay and preservation of shape. Set $\rho=\cos(\pi/n)$ and $e(t)=(\cos t,\sin t)$. Among the nonconstant modes, only $k=\pm1$ have modulus $\rho$; their phases are $\pm\pi/n$. Their sine and cosine coefficients give a real-linear map $L$ with

$$\rho^{-m}\big((T^m z)_j-b\big)=L\big(e(2\pi j/n+m\pi/n)\big)+o(1).$$

Why does the limiting ellipse not flatten? For each nonzero real linear functional $u$, the differences $d_j=u(z_{j+1}-z_j)$ have a positive and a negative run in cyclic order, ignoring zeros: the two convex boundary chains between the supporting lines are monotone in this projection. Both signs occur by positive area. If $uL=0$, the first Fourier coefficient of $u(z_j)$ and hence of its differences vanishes. But $\sum_j d_j=0$, so $\sum_j d_j\zeta_n^j=0$ would give equal weighted averages of roots of unity on the two runs. A chord through the two gaps strictly separates them. Thus $L$ is invertible. Collinear consecutive edges or repeated consecutive vertices do not affect the argument.

Midpoint iteration preserves convex cyclic order and its first harmonic still has rank two, so every iterate has positive area. The displayed asymptotic has just two phases **up to cyclic relabelling**, both of the same positive area by the determinant rule. By the shoelace formula the areas converge after this scaling; restoring the exact initial area merely multiplies by a scalar tending to a positive constant. The two unlabelled limits are distinct because a half-step interchanges vertices and the intervening directions. With labels kept, advancing two steps shifts the labels by one: there are $2n$ limiting phases, not two.

Convexity rules out the case of a limiting segment, which Darboux sets aside. This application is not part of the statement above.

## Sources

- Frédéric Paulin, *Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne*, lecture notes, Université Paris-Saclay, 2025–2026, [Exercise E.7(2), p. 32](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=32): for a plane polygon with $n\ge2$ vertices, the iterated midpoint polygons converge in Hausdorff distance to the isobarycentre of the vertices; the exercise then asks what happens when $P_0$ is convex and each new polygon is dilated to the area of the previous one. The [correction, pp. 61–62](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=61), proves the convergence by diagonalising the circulant midpoint matrix, and does not treat the dilated polygons.
- G. Darboux, “Sur un problème de géométrie élémentaire”, *Bulletin des sciences mathématiques et astronomiques*, 2e série, 2 (1878), 298–304, [pp. 301–303](https://www.numdam.org/item/BSMA_1878_2_2_1_298_1.pdf#page=5): the successive midpoint polygons of a plane or skew polygon shrink to the centre of mean distances of its vertices, and “tendent à devenir semblables à des polygones semi-réguliers inscrits dans une ellipse” (p. 303); the limiting polygon has only two positions, according to the parity of the number of steps (pp. 302–303). The case where the leading terms define a straight line is set aside (p. 303).
