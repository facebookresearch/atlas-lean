# Conformal reflections, inversions, dilators, and the Möbius cover in Cl(n+1, 1)

In $C\ell(n + 1, 1)$ ($n \ge 3$), hyperplane reflections, sphere inversions, and dilations act by versor sandwich products, with $\mathrm{Pin}^{\uparrow}(n + 1, 1) \twoheadrightarrow \operatorname{Conf}(S^n)$ and $\mathrm{Spin}^+(n + 1, 1) \twoheadrightarrow \operatorname{Conf}^+(S^n)$ realizing double covers of the Möbius group.

Work in Conformal Geometric Algebra $C\ell(n + 1, 1)$ ($n \ge 3$; $n = 3$ gives $C\ell(4, 1)$) with horosphere embedding $F : \mathbb{R}^n \to \mathbb{R}^{n+1, 1}$ onto $\mathcal{H} \subset \mathcal{N}$ and projective identification $\mathbb{P}(\mathcal{N}) \cong S^n = \mathbb{R}^n \cup \{\infty\}$.

1. **Hyperplane reflection:** For any affine hyperplane with unit normal $\hat{n} \in S^{n-1}$ and offset $d \in \mathbb{R}$, the unit vector $\pi = \hat{n} + d n_\infty$ ($\pi^2 = 1$) acts by

$$
-\pi\, F(x)\, \pi = F\bigl(x - 2(x \cdot \hat{n} - d)\hat{n}\bigr) \qquad (x \in \mathbb{R}^n).
$$

2. **Sphere inversion:** For any sphere $S = F(c) - \frac{1}{2} r^2 n_\infty$ ($c \in \mathbb{R}^n$, $r > 0$, $S^2 = r^2$, $S^{-1} = r^{-2} S$), for every $x \in \mathbb{R}^n \setminus \{c\}$,

$$
-S\, F(x)\, S^{-1} = \frac{\|x - c\|^2}{r^2}\, F\!\left(c + \frac{r^2}{\|x - c\|^2}(x - c)\right),
$$

while $-S F(c) S^{-1} = \frac{1}{2} r^2 n_\infty$ (exchanging $c$ and $\infty$). Projectively on $\mathbb{P}(\mathcal{N}) \cong S^n$, $X \mapsto -S X S^{-1}$ is exact inversion in the sphere of center $c$ and radius $r$.

3. **Isotropic dilator:** For any scale factor $\lambda > 0$, the hyperbolic rotor $D_\lambda = \exp\bigl(-\frac{1}{2}(\ln\lambda)\, e_+ e_-\bigr) = \exp\bigl(\frac{1}{2}(\ln\lambda)\, n_0 \wedge n_\infty\bigr) \in \mathrm{Spin}^+(n + 1, 1)$ satisfies

$$
D_\lambda\, F(x)\, \widetilde{D_\lambda} = \lambda^{-1}\, F(\lambda x) \qquad (x \in \mathbb{R}^n),
$$

inducing isotropic dilation $x \mapsto \lambda x$ on $\mathbb{P}(\mathcal{N})$.

4. **Conformal covers (Liouville–Cartan–Dieudonné):** Every smooth conformal diffeomorphism of $S^n$ ($n \ge 3$) is a finite composition of reflections and sphere inversions (Liouville's theorem), so $\operatorname{Conf}(S^n) \cong \mathrm{PO}(n + 1, 1) \cong \mathrm{O}^+(n + 1, 1)$ (the orthochronous orthogonal group preserving the positive half of the null cone). Under the projective action on $\mathbb{P}(\mathcal{N})$:
   - $\mathrm{Pin}(n + 1, 1) \twoheadrightarrow \operatorname{Conf}(S^n)$ is a $4$-to-$1$ cover with kernel $\{\pm 1, \pm I_{n+2}\}$ (since $\widetilde{\operatorname{Ad}}_{I_{n+2}} = -\mathrm{id}_{\mathbb{R}^{n+1, 1}}$; this kernel is $\mathbb{Z}/4\mathbb{Z}$ when $I_{n+2}^2 = -1$, including $n = 3$, and $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ when $I_{n+2}^2 = +1$);
   - restricting to the orthochronous preimage $\mathrm{Pin}^{\uparrow}(n + 1, 1)$ of $\mathrm{O}^+(n + 1, 1)$ yields a $2$-to-$1$ double cover $\mathrm{Pin}^{\uparrow}(n + 1, 1) \twoheadrightarrow \operatorname{Conf}(S^n)$ with kernel $\{\pm 1\}$, which restricts further to the orientation-preserving double cover $\mathrm{Spin}^+(n + 1, 1) \twoheadrightarrow \operatorname{Conf}^+(S^n) \cong \mathrm{SO}^+(n + 1, 1)$ with kernel $\{\pm 1\}$.

## Depends on

- [Euclidean motors and rigid-body kinematics in Cl(4, 1)](cga-euclidean-motors-and-rigid-body-kinematics.md)
- [Conformal group](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/conformal-group/conformal-group.md)
- [O24 Act](../../../../Physics/relativity-and-mathematical-physics/conformal-compactification-of-minkowski-space/o24-act.md)

## Proof depends on

- [Euclidean motors and rigid-body kinematics in Cl(4, 1)](cga-euclidean-motors-and-rigid-body-kinematics.md)
- [Exact double-cover sequences for Pin, Spin, and reduced Spin groups](../pin-spin-and-spin-c-groups/pin-and-spin-double-cover-exact-sequences.md)
- [Conformal group](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/conformal-group/conformal-group.md)
- [O24 Act](../../../../Physics/relativity-and-mathematical-physics/conformal-compactification-of-minkowski-space/o24-act.md)

## Sources

- L. Dorst, D. Fontijne, and S. Mann, [*Geometric Algebra for Computer Science*](https://doi.org/10.1016/B978-0-12-369465-2.X5000-2), Morgan Kaufmann, 2007, Ch. 16.
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 10, §§10.3–10.5 (pp. 355–369).
- I. R. Porteous, [*Clifford Algebras and the Classical Groups*](https://doi.org/10.1017/CBO9780511470912), Cambridge University Press, 1995, Ch. 23 (pp. 245–255).
