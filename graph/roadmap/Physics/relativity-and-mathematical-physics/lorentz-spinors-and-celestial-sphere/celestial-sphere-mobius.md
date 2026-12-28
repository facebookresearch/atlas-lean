# Lorentz transformations act on the celestial sphere by Möbius maps

**Theorem.** Identify the future null directions of Minkowski space with the Riemann sphere through $\zeta = (x + i y)/(t - z)$. Then every restricted Lorentz transformation acts on this sphere as a Möbius transformation, and this gives an isomorphism of the restricted Lorentz group $SO^{+}(1,3)$ with $PSL(2, \mathbb{C})$.

Setting. Minkowski space is $\mathbb{R}^{1,3}$ with $\eta = t^2 - x^2 - y^2 - z^2$. To $k = (t, x, y, z)$ assign the Hermitian matrix

$$
X(k) = \begin{pmatrix} t + z & x + i y \\ x - i y & t - z \end{pmatrix}, \qquad \det X(k) = \eta(k, k).
$$

The celestial sphere $S^{+}$ is the set of future-pointing null vectors modulo multiplication by positive reals.

1. For each future-pointing null $k$ there is $\xi \in \mathbb{C}^2 \setminus \{0\}$ with $X(k) = \xi \xi^\dagger$, unique up to a phase. The map $[k] \mapsto [\xi]$ is a homeomorphism $S^{+} \to \mathbb{CP}^1$, given in the affine coordinate $\zeta = \xi^0/\xi^1$ by $\zeta = (x + i y)/(t - z)$, which is stereographic projection of the direction $(x, y, z)/t$ from the direction of the positive $z$-axis.
2. For $A \in SL(2, \mathbb{C})$ the map $X \mapsto A X A^\dagger$ defines $\Lambda(A) \in SO^{+}(1,3)$, and $\Lambda : SL(2, \mathbb{C}) \to SO^{+}(1,3)$ is surjective with kernel $\{\pm I\}$.
3. For $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$, $\Lambda(A)$ acts on $S^{+}$ by $\zeta \mapsto (a\zeta + b)/(c\zeta + d)$. Matrices in $SU(2)$ act by rigid rotations of the sphere of directions, and positive Hermitian matrices other than $I$ (pure boosts) act by conformal maps that are not isometries. Every restricted Lorentz transformation acts on the sphere of directions as an orientation-preserving conformal map, and the induced homomorphism $SO^{+}(1,3) \to PSL(2, \mathbb{C})$ is an isomorphism.

For the formal statement, represent each ray by $(1,p)$ with $p\cdot p=1$, so $k=t(1,p)$ with $t>0$. The north pole $t=z$ corresponds to $\xi^1=0$, the point at infinity. The Möbius formula uses homogeneous coordinates $[u:v]\mapsto[au+bv:cu+dv]$, also when the affine denominator vanishes.

For a restricted Lorentz transformation $L$, let $f(p)$ be the spatial part of $L(1,p)$ divided by its positive time component. Orientation-preserving conformality means that at each $p$ there are a scale $s>0$ and a rotation $R\in SO(3)$ with $Rp=f(p)$ and $Df_p(v)=sRv$ for every tangent vector $v$ satisfying $p\cdot v=0$. A non-isometry changes the dot product of some pair of unit directions, equivalently their angular distance.

## Expansion

A future-pointing null $k$ gives a positive semidefinite Hermitian $X(k)$ of rank one, which is $\xi \xi^\dagger$; then $\xi^0 \bar\xi^0 = t + z$, $\xi^0 \bar\xi^1 = x + i y$ and $\xi^1 \bar\xi^1 = t - z$, so $\zeta = (x + i y)/(t - z)$. Since $(A\xi)(A\xi)^\dagger = A X A^\dagger$, the action on $\xi$ is linear and the action on $\zeta$ is the Möbius map of $A$. Part 2 is the spinor covering; the celestial content is parts 1 and 3. The same holds for the past celestial sphere, the field of view of an observer, which is used by the [apparent shape of a moving sphere](apparent-shape-of-moving-sphere.md). Oblak's account uses other sign and projection conventions (see Sources); the formulas above follow from the conventions of this page by the computation just given. Möbius maps send circles to circles. Up to the normalization factor of the twistor pages, $\xi$ corresponds to the conjugate $\bar\pi^A$ of the spinor part $\pi_{A'}$ of a null twistor, whose light ray has direction $\bar\pi^A \pi^{A'}$ ([real points and light rays](../twistor-geometry/null-twistors-and-light-rays.md)).

## Sources

- R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 1: Two-Spinor Calculus and Relativistic Fields*, Cambridge University Press, 1984, Chapter 1. https://doi.org/10.1017/CBO9780511564048
- R. Penrose, "The apparent shape of a relativistically moving sphere", Proceedings of the Cambridge Philosophical Society 55 (1959), 137–139. https://doi.org/10.1017/S0305004100033776
- B. Oblak, "From the Lorentz group to the celestial sphere", arXiv:1508.00920v3, Section 2.3.2, the theorem (2.22) (part 2); Section 3, eqs. (3.23)–(3.24) (Möbius transformations); and Section 4.2.3, eq. (4.8) with the Remark after it (Lorentz transformations act on the celestial sphere by Möbius maps, part 3). Oblak writes Hermitian matrices with $\tau_1 = -\sigma_1$ (2.23), projects stereographically from the south pole (4.1), and uses the sphere of incoming light rays, that is, past null directions. https://arxiv.org/abs/1508.00920v3
