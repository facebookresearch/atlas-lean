# Ising fusion ring, quantum dimensions, and non-invertibility

The rank-$3$ Ising fusion category $\mathrm{Ising}$ has simple objects $\{1, \sigma, \psi\}$, quantum dimensions $d_1 = d_\psi = 1$ and $d_\sigma = \sqrt{2}$, total quantum dimension $\mathcal{D} = 2$, and a genuinely non-invertible simple object $\sigma$.

Let $\mathrm{Ising}$ be a unitary (spherical) [fusion category](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md) over $\mathbb{C}$ of [rank](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md) $3$ with simple objects $\mathrm{Irr}(\mathrm{Ising}) = \{1, \sigma, \psi\}$ (all self-dual: $1^* = 1$, $\sigma^* = \sigma$, $\psi^* = \psi$) and [fusion rules](fusion-ring-and-fusion-rules.md)

$$
\psi \otimes \psi \cong 1, \qquad \sigma \otimes \psi \cong \psi \otimes \sigma \cong \sigma, \qquad \sigma \otimes \sigma \cong 1 \oplus \psi,
$$

with $1$ the monoidal unit and nontrivial skeletal [$F$-matrix](f-symbols-and-pentagon-equation.md) $[F^{\sigma\sigma\sigma}_\sigma]_{e,f}$ ($e, f \in \{1, \psi\}$) given (for Frobenius–Schur indicator $\varkappa_\sigma = +1$) by

$$
[F^{\sigma\sigma\sigma}_\sigma] = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}, \qquad [F^{\psi\sigma\psi}_\sigma]_{\sigma,\sigma} = [F^{\sigma\psi\sigma}_\psi]_{\sigma,\sigma} = -1,
$$

and all other admissible $F$-symbols equal to $1$.

**Theorem (Ising dimensions and non-invertibility witness).**

1. The left fusion matrices in the basis $(1, \sigma, \psi)$ are

$$
N_1 = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}, \qquad N_\sigma = \begin{pmatrix} 0 & 1 & 0 \\ 1 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix}, \qquad N_\psi = \begin{pmatrix} 0 & 0 & 1 \\ 0 & 1 & 0 \\ 1 & 0 & 0 \end{pmatrix},
$$

defining a commutative associative fusion ring $K_0(\mathrm{Ising})$.
2. Applying the positive ring homomorphism [Frobenius–Perron dimension](frobenius-perron-dimension.md) (which coincides with the unitary [quantum dimension](quantum-dimension-and-global-dimension.md) $d_a > 0$) yields $d_1 = 1$, $d_\psi^2 = d_1 = 1 \implies d_\psi = 1$, and $d_\sigma^2 = d_1 + d_\psi = 1 + 1 = 2 \implies d_\sigma = \sqrt{2}$.
3. The global and total quantum dimensions are

$$
\dim(\mathrm{Ising}) = d_1^2 + d_\sigma^2 + d_\psi^2 = 1 + 2 + 1 = 4, \qquad \mathcal{D} = \sqrt{\dim(\mathrm{Ising})} = 2.
$$

4. The simple object $\sigma$ has no tensor inverse in $\mathrm{Ising}$: by the Frobenius–Perron characterization of invertible objects, every invertible object $a$ satisfies $a \otimes a^* \cong 1$ and $\operatorname{FPdim}(a) = 1$, whereas $d_\sigma = \sqrt{2} > 1$ (and $\sigma \otimes \sigma^* \cong 1 \oplus \psi \not\cong 1$).

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Rank of a fusion category](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md)
- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)
- [F-symbols and the skeletal pentagon equation](f-symbols-and-pentagon-equation.md)
- [Frobenius–Perron dimension of a fusion category](frobenius-perron-dimension.md)
- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Rank of a fusion category](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md)
- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)
- [F-symbols and the skeletal pentagon equation](f-symbols-and-pentagon-equation.md)
- [Frobenius–Perron dimension of a fusion category](frobenius-perron-dimension.md)
- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)

## Sources

- [A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006), 2–111, Sections 8.3–8.4, Appendix E.1, and Table 1](https://doi.org/10.1016/j.aop.2005.10.005)
- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Example 4.10.6 and Section 8.24](https://doi.org/10.1090/surv/205)
