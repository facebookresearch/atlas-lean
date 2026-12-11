# Anomalies of fusion-category symmetries and fiber-functor obstruction

A 1+1D fusion-category symmetry $\mathcal{C}$ is anomaly-free (admits a $\mathcal{C}$-symmetric gapped phase with a unique ground state) if and only if $\mathcal{C}$ admits a fiber functor $\mathcal{C} \to \mathrm{Vec}_{\mathbb{C}}$; consequently, any fusion category with a simple object of non-integer Frobenius–Perron dimension is anomalous.

Let $\mathcal{C}$ be a unitary [fusion category](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md) over $\mathbb{C}$ realized as a [1+1D symmetry](fusion-category-symmetries-in-two-dimensions.md). A **fiber functor** on $\mathcal{C}$ is an exact faithful $\mathbb{C}$-linear strong monoidal functor $F : \mathcal{C} \to \mathrm{Vec}_{\mathbb{C}}$; equivalently, it is a rank-$1$ finite semisimple [$\mathcal{C}$-module category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md) $\mathcal{M} \simeq \mathrm{Vec}_{\mathbb{C}}$.

**Theorem (Fiber-functor criterion for anomaly-free categorical symmetries).**

1. **Equivalence with trivially gapped symmetric phases:** A 1+1D theory with fusion-category symmetry $\mathcal{C}$ can flow in the infrared to a $\mathcal{C}$-symmetric gapped phase with a unique ground state on $S^1$ (a $\mathcal{C}$-symmetric invertible 2D TQFT) if and only if $\mathcal{C}$ admits a fiber functor $F : \mathcal{C} \to \mathrm{Vec}_{\mathbb{C}}$.
2. **Integrality obstruction:** If $\mathcal{C}$ admits a fiber functor $F : \mathcal{C} \to \mathrm{Vec}_{\mathbb{C}}$, then $X \mapsto \dim_{\mathbb{C}} F(X)$ is a positive $\mathbb{Z}_{>0}$-valued ring homomorphism on $K_0(\mathcal{C})$; by uniqueness of the [Frobenius–Perron dimension](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md), $\operatorname{FPdim}(X_a) = \dim_{\mathbb{C}} F(X_a) \in \mathbb{Z}_{>0}$ for every simple object $a \in \mathrm{Irr}(\mathcal{C})$.
3. **Intrinsic anomalies of Ising and Fibonacci:** Because the [Ising](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md) ($d_\sigma = \sqrt{2} \notin \mathbb{Z}$) and [Fibonacci](fibonacci-golden-chain-non-invertible-defect.md) ($d_\tau = \varphi \notin \mathbb{Z}$) categories each contain a simple object of non-integer Frobenius–Perron dimension, neither admits a fiber functor; every 1+1D system with exact $\mathrm{Ising}$ or $\mathrm{Fib}$ symmetry is either gapless or has degenerate ground states (spontaneous symmetry breaking).
4. **Finite-group cohomology specialization:** For $\mathcal{C} = \mathrm{Vec}_G^\omega$, by [Ostrik's classification](../module-categories-and-morita-equivalence/ostrik-classification-of-vec-g-omega-modules.md), a fiber functor exists if and only if the 't Hooft anomaly class vanishes: $[\omega] = 1 \in H^3(G, U(1))$.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)
- [Semisimple module category over a fusion category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md)
- [Ostrik's classification of module categories over Vec_G^omega](../module-categories-and-morita-equivalence/ostrik-classification-of-vec-g-omega-modules.md)
- [Ising fusion ring, quantum dimensions, and non-invertibility](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md)
- [Fibonacci golden chain and non-invertible Fibonacci symmetry defect](fibonacci-golden-chain-non-invertible-defect.md)
- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)
- [Semisimple module category over a fusion category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md)
- [Ostrik's classification of module categories over Vec_G^omega](../module-categories-and-morita-equivalence/ostrik-classification-of-vec-g-omega-modules.md)
- [Ising fusion ring, quantum dimensions, and non-invertibility](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md)
- [Fibonacci golden chain and non-invertible Fibonacci symmetry defect](fibonacci-golden-chain-non-invertible-defect.md)
- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)

## Sources

- [R. Thorngren, Y. Wang, *Fusion category symmetry. Part I. Anomaly in-flow and gapped phases*, JHEP 04 (2024), 132, Sections 2.3 and 2.4, Theorem 3](https://doi.org/10.1007/jhep04(2024)132)
- [C.-M. Chang, Y.-H. Lin, S.-H. Shao, Y. Wang, X. Yin, *Topological defect lines and renormalization group flows in two dimensions*, JHEP 01 (2019), 026, Section 7.1](https://doi.org/10.1007/jhep01(2019)026)
- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Section 5.1](https://doi.org/10.1090/surv/205)
