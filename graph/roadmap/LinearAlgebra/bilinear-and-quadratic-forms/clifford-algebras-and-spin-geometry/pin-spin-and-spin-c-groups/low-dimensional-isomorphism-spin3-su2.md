# Low-dimensional isomorphism Spin(3) ≅ SU(2)

Identifying the even subalgebra $C\ell^+(3, 0) \cong \mathbb{H}$ with the algebra of $2 \times 2$ matrices of the form $\begin{pmatrix}\alpha & -\bar{\beta} \\ \beta & \bar{\alpha}\end{pmatrix}$ restricts to a Lie group isomorphism $\mathrm{Spin}(3) \xrightarrow{\sim} \mathrm{SU}(2) \cong S^3$ intertwining the double cover of $\mathrm{SO}(3)$ with the adjoint action on traceless skew-Hermitian matrices.

Let $C\ell^+(3, 0) \cong \mathbb{H}$ via $(e_{23}, e_{31}, e_{12}) \leftrightarrow (-i, -j, -k)$, and represent $q = a + b i + c j + d k \in \mathbb{H}$ by the $2 \times 2$ complex matrix

$$
\Psi(q) = \begin{pmatrix} a - i d & -c - i b \\ c - i b & a + i d \end{pmatrix} = a I_2 - i(b \sigma_1 + c \sigma_2 + d \sigma_3) \in M_2(\mathbb{C}),
$$

with $\alpha = a - i d$ and $\beta = c - i b$ (so $\Psi(i) = -i\sigma_1$, $\Psi(j) = -i\sigma_2$, $\Psi(k) = -i\sigma_3$, satisfying $\Psi(i)\Psi(j) = -i\sigma_3 = \Psi(k)$).

**Theorem.**

1. **Group isomorphism:** $\Psi$ is an injective $\mathbb{R}$-algebra homomorphism satisfying $\Psi(\bar{q}) = \Psi(q)^\dagger$ and $\det \Psi(q) = a^2 + b^2 + c^2 + d^2 = |q|^2$. Restricting $\Psi \circ \Phi$ to unit-norm elements yields a Lie group isomorphism

$$
\mathrm{Spin}(3) \xrightarrow{\;\sim\;} \mathrm{Sp}(1) \xrightarrow{\;\sim\;} \mathrm{SU}(2) \cong S^3.
$$

2. **Compatibility with $\mathrm{SO}(3)$:** Identifying $\mathbb{R}^3$ with the $3$-dimensional real Euclidean space $\mathfrak{su}(2) = \{X \in M_2(\mathbb{C}) : X^\dagger = -X,\; \operatorname{tr} X = 0\}$ via $(x_1, x_2, x_3) \mapsto -i(x_1 \sigma_1 + x_2 \sigma_2 + x_3 \sigma_3)$ with inner product $\langle X, Y \rangle = -\frac{1}{2}\operatorname{tr}(X Y)$, the isomorphism $\mathrm{Spin}(3) \cong \mathrm{SU}(2)$ intertwines $\widetilde{\operatorname{Ad}} : \mathrm{Spin}(3) \to \mathrm{SO}(3)$ with the adjoint double cover $\operatorname{Ad} : \mathrm{SU}(2) \to \mathrm{SO}(\mathfrak{su}(2)) \cong \mathrm{SO}(3)$, $U \mapsto (X \mapsto U X U^\dagger)$.

## Depends on

- [Worked Cl(3, 0) capstone: even subalgebra isomorphism with the quaternions](worked-cl30-even-subalgebra-quaternion-isomorphism.md)
- [Pin, Spin, reduced Spin, and Spin-c groups](pin-spin-and-spinc-groups-definitions.md)
- [Characterization of $\mathrm{SU}(2)$](../../../../GroupTheory/linear-groups/the-special-unitary-group-su-2/mem-special-unitary-group-fin-two-iff.md)

## Proof depends on

- [Worked Cl(3, 0) capstone: unit rotor action and explicit 2-to-1 double cover Spin(3) -> SO(3)](worked-cl30-rotor-double-cover-so3.md)
- [Characterization of $\mathrm{SU}(2)$](../../../../GroupTheory/linear-groups/the-special-unitary-group-su-2/mem-special-unitary-group-fin-two-iff.md)
- [Unit quaternions to SO(3)](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/unitary-hom-special-orthogonal-group.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76).
- I. R. Porteous, [*Clifford Algebras and the Classical Groups*](https://doi.org/10.1017/CBO9780511470912), Cambridge University Press, 1995, Ch. 16 (pp. 140–147).
