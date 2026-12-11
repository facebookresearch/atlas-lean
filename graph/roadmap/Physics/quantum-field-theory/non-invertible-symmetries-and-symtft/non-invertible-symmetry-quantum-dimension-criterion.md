# Quantum-dimension lower bound for topological defect lines

In a unitary compact 1+1D conformal field theory with a unique vacuum $|\Omega\rangle$ and fusion-category symmetry $\mathcal{C}$, every simple topological defect line $a \in \mathrm{Irr}(\mathcal{C})$ has vacuum expectation value $\langle \Omega | \widehat{\mathcal{L}}_a | \Omega \rangle = d_a \ge 1$, with equality if and only if $a$ is invertible.

Let $\mathcal{C}$ be a unitary (hence pseudo-unitary) [fusion category](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md) over $\mathbb{C}$ with [quantum dimensions](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md) $d_a = \operatorname{FPdim}(X_a) \ge 1$, realized as a [1+1D fusion-category symmetry](fusion-category-symmetries-in-two-dimensions.md) by topological defect line operators $\{\widehat{\mathcal{L}}_a : a \in \mathrm{Irr}(\mathcal{C})\}$ in a unitary compact 1+1D conformal field theory on $S^1$ with unique normalized vacuum $|\Omega\rangle$.

**Theorem (Vacuum expectation value bound and invertibility criterion).** For every simple topological defect line $a \in \mathrm{Irr}(\mathcal{C})$:

1. **Lower bound on vacuum expectation value:** By modular invariance and compactness of the 1+1D CFT together with the fusion ring (Chang–Lin–Shao–Wang–Yin, Section 2.2.4, eqs. (2.13)–(2.14)), the vacuum expectation value $\langle \Omega | \widehat{\mathcal{L}}_a | \Omega \rangle$ of $\widehat{\mathcal{L}}_a$ is non-negative and equals its quantum dimension $d_a$ (which equals its [Frobenius–Perron dimension](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md) $\operatorname{FPdim}(X_a)$ for unitary $\mathcal{C}$), satisfying

$$
\langle \Omega | \widehat{\mathcal{L}}_a | \Omega \rangle = d_a \ge 1.
$$

2. **Invertibility criterion:** Equality $\langle \Omega | \widehat{\mathcal{L}}_a | \Omega \rangle = 1$ holds if and only if $a$ is invertible in $\mathcal{C}$ ($a \otimes a^* \cong \mathbf{1}$, EGNO Corollary 3.3.10). Consequently, any simple topological defect line with $\langle \Omega | \widehat{\mathcal{L}}_a | \Omega \rangle > 1$ (such as the [Ising](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md) duality line $\sigma$ with $d_\sigma = \sqrt{2}$) is non-invertible.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)
- [Ising fusion ring, quantum dimensions, and non-invertibility](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md)
- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)
- [Ising fusion ring, quantum dimensions, and non-invertibility](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md)
- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)

## Sources

- [C.-M. Chang, Y.-H. Lin, S.-H. Shao, Y. Wang, X. Yin, *Topological defect lines and renormalization group flows in two dimensions*, JHEP 01 (2019), 026, Section 2.2.4, eqs. (2.13)–(2.14)](https://doi.org/10.1007/jhep01(2019)026)
- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Corollary 3.3.10](https://doi.org/10.1090/surv/205)
