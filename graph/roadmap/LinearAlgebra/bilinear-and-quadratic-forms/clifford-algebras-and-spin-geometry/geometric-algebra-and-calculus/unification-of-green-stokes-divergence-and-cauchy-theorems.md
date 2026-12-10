# Unification of Green's, Stokes', divergence, and Cauchy integral theorems

Grade-projecting the Fundamental Theorem of Geometric Calculus recovers the classical Gauss divergence theorem, Stokes' and Green's curl theorems, and Cauchy's integral theorem and formula in the plane as special cases of a single multivector identity.

Let $M \subset \mathbb{R}^{n, 0}$ ($n \ge 2$) be a compact oriented $m$-dimensional $C^1$ Euclidean submanifold with smooth (or piecewise-$C^1$) boundary $\partial M$, outward unit normal $\hat{n}$ in $TM$, and directed volume element $d^m x = I_m |d^m x|$ with outward-first boundary element $d^{m-1} x = \hat{n} I_m |d^{m-1} x|$. Applying the Fundamental Theorem of Geometric Calculus yields:

1. **Gauss divergence theorem ($m = n$):** Setting $F \equiv I_n^{-1}$ and $G = v : M \to \mathbb{R}^n$ a $C^1$ vector field in $\int_M F\,\dot{\partial}\, d^n x\,\dot{G} = \oint_{\partial M} F\, d^{n-1} x\, G$, cancelling the common factor $(-1)^{n-1}$ from moving $I_n^{-1}$ past $\dot{\partial}$ and $\hat{n}$, yields $\int_M (\nabla v)\,|d^n x| = \oint_{\partial M} \hat{n}\, v\,|d^{n-1} x|$; taking the scalar part gives

$$
\int_M (\nabla \cdot v)\, |d^n x| = \oint_{\partial M} (v \cdot \hat{n})\, |d^{n-1} x|.
$$

2. **Classical Stokes' and Green's theorems ($m = 2$, $n = 2$ or $3$):** For a $C^1$ vector field $v$ on an oriented surface $M \subset \mathbb{R}^3$ (with unit normal $\hat{\nu}$ and $I_2 = I_3 \hat{\nu}$, or a planar domain $M \subset \mathbb{R}^2$), taking the scalar part of $\int_M \dot{\partial}\, d^2 x\,\dot{v} = \oint_{\partial M} d^1 x\, v$ gives $\int_M \langle \widetilde{d^2 x}\,(\partial \wedge v) \rangle_0 = \oint_{\partial M} d^1 x \cdot v$, i.e.

$$
\int_M (\nabla \times v) \cdot \hat{\nu}\, |d^2 x| = \oint_{\partial M} v \cdot d\mathbf{r},
$$

specializing for $M \subset \mathbb{R}^2$ and $v = P e_1 + Q e_2$ directly to Green's theorem $\iint_M (\partial_x Q - \partial_y P)\, dx\, dy = \oint_{\partial M} (P\, dx + Q\, dy)$.

3. **Cauchy's integral theorem and formula ($m = n = 2$):** In $C\ell(2, 0)$ with pseudoscalar $I = e_{12}$ ($I^2 = -1$), identify $\mathbb{C}$ with $C\ell^+(2, 0)$ via $i \leftrightarrow I$ and $z = x + I y = e_1 \mathbf{x}$. A $C^1$ function $f = u + I v : M \to C\ell^+(2, 0)$ satisfies $\nabla f = 0$ if and only if $u, v$ obey the Cauchy–Riemann equations (i.e. $f$ is holomorphic). For such $f$, the one-sided theorem yields Cauchy's theorem $\oint_{\partial M} f(z)\, dz = 0$, and for every interior point $x_0 \in \operatorname{int}(M)$ applying the two-sided theorem on $M \setminus B_\varepsilon(x_0)$ with $F(\mathbf{x}) = \frac{1}{2\pi}\frac{\mathbf{x} - \mathbf{x}_0}{\|\mathbf{x} - \mathbf{x}_0\|^2} I^{-1}$ yields Cauchy's integral formula $f(z_0) = \frac{1}{2\pi i}\oint_{\partial M} \frac{f(z)}{z - z_0}\, dz$.

## Depends on

- [Fundamental Theorem of Geometric Calculus](fundamental-theorem-of-geometric-calculus.md)

## Proof depends on

- [Fundamental Theorem of Geometric Calculus](fundamental-theorem-of-geometric-calculus.md)
- [Left contraction algebra and pseudoscalar duality](left-contraction-and-blade-duality.md)

## Sources

- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 6, §§6.3–6.4 (pp. 178–201).
- D. Hestenes and G. Sobczyk, [*Clifford Algebra to Geometric Calculus*](https://doi.org/10.1007/978-94-009-6292-7), D. Reidel / Springer, 1984, Ch. 7.
