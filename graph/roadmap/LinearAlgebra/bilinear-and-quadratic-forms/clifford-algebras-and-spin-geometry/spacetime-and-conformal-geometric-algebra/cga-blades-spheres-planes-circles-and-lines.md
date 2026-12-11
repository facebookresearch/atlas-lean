# Representation of spheres, planes, circles, and lines as blades in Cl(4, 1)

In Conformal Geometric Algebra $C\ell(4, 1)$, spheres, planes, circles, and lines are represented uniformly by homogeneous blades whose inner-product and outer-product null spaces encode point incidence and geometric intersections.

Work in $C\ell(4, 1)$ with Euclidean $\mathbb{R}^3$, null vectors $n_0, n_\infty$ ($n_0 \cdot n_\infty = -1$), horosphere embedding $F(x) = x + \frac{1}{2}\|x\|^2 n_\infty + n_0$, and pseudoscalar $I_5 = e_1 e_2 e_3 e_+ e_-$ ($I_5^2 = -1$). For any blade $A \in C\ell(4, 1)$, its **inner-product null space** (IPNS) is $\{x \in \mathbb{R}^3 : F(x) \lrcorner A = 0\}$ and its **outer-product null space** (OPNS) is $\{x \in \mathbb{R}^3 : F(x) \wedge A = 0\}$, which are swapped by geometric duality $A \mapsto A^* = A I_5^{-1}$.

1. **Dual (IPNS) $1$-vector representation of spheres and planes:**
   - For any center $c \in \mathbb{R}^3$ and radius $r > 0$, the vector $S = F(c) - \frac{1}{2} r^2 n_\infty$ has $S^2 = r^2 > 0$ and satisfies $F(x) \cdot S = -\frac{1}{2}(\|x - c\|^2 - r^2)$, so $F(x) \cdot S = 0$ if and only if $\|x - c\| = r$.
   - For any unit normal $\hat{n} \in S^2 \subset \mathbb{R}^3$ and signed offset $d \in \mathbb{R}$, the vector $\pi = \hat{n} + d n_\infty$ has $\pi^2 = 1$ and satisfies $F(x) \cdot \pi = x \cdot \hat{n} - d$, so $F(x) \cdot \pi = 0$ if and only if $x$ lies on the affine plane $x \cdot \hat{n} = d$.

2. **Direct (OPNS) outer-product representation of flats and rounds:**
   - **Line** through distinct points $x_1, x_2 \in \mathbb{R}^3$: the $3$-blade $L = F(x_1) \wedge F(x_2) \wedge n_\infty$.
   - **Circle** through three non-collinear points $x_1, x_2, x_3 \in \mathbb{R}^3$: the $3$-blade $C = F(x_1) \wedge F(x_2) \wedge F(x_3)$.
   - **Plane** through three non-collinear points $x_1, x_2, x_3 \in \mathbb{R}^3$: the $4$-blade $\Pi = F(x_1) \wedge F(x_2) \wedge F(x_3) \wedge n_\infty$ (dual to $\pi$).
   - **Sphere** through four non-coplanar points $x_1, x_2, x_3, x_4 \in \mathbb{R}^3$: the $4$-blade $\Sigma = F(x_1) \wedge F(x_2) \wedge F(x_3) \wedge F(x_4)$ (dual to $S$).

3. **Intersections via dual wedge:** For two distinct spheres or planes with dual vectors $A, B \in \mathbb{R}^{4, 1}$, the $2$-blade $A \wedge B$ has IPNS equal to the intersection of their surfaces, classified by the sign of $(A \wedge B)^2$:
   - $(A \wedge B)^2 < 0$: a real circle (or a line when $A$ and $B$ are both planes);
   - $(A \wedge B)^2 = 0$: a single point of tangency (or parallel disjoint planes when $A$ and $B$ are parallel planes);
   - $(A \wedge B)^2 > 0$: an empty intersection in $\mathbb{R}^3$ (an imaginary circle).

## Depends on

- [Conformal Geometric Algebra Cl(4, 1) and the null-cone embedding](conformal-geometric-algebra-null-cone-embedding.md)
- [Left contraction algebra and pseudoscalar duality](../geometric-algebra-and-calculus/left-contraction-and-blade-duality.md)

## Proof depends on

- [Conformal Geometric Algebra Cl(4, 1) and the null-cone embedding](conformal-geometric-algebra-null-cone-embedding.md)
- [Left contraction algebra and pseudoscalar duality](../geometric-algebra-and-calculus/left-contraction-and-blade-duality.md)

## Sources

- L. Dorst, D. Fontijne, and S. Mann, [*Geometric Algebra for Computer Science*](https://doi.org/10.1016/B978-0-12-369465-2.X5000-2), Morgan Kaufmann, 2007, Ch. 14.
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 10, §§10.4–10.5 (pp. 360–369).
- H. Li, D. Hestenes, and A. Rockwood, [*Generalized homogeneous coordinates for computational geometry*](https://doi.org/10.1007/978-3-662-04621-0_2), in *Geometric Computing with Clifford Algebras*, Springer, 2001, pp. 27–59.
