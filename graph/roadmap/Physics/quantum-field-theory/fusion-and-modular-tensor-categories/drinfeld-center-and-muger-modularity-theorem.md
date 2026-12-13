# Drinfeld center and Müger's modularity theorem

For any spherical fusion category $\mathcal{C}$ over $\mathbb{C}$ with non-vanishing global dimension, its Drinfeld center $\mathcal{Z}(\mathcal{C})$ is a modular tensor category satisfying $\dim(\mathcal{Z}(\mathcal{C})) = \dim(\mathcal{C})^2$ and $\operatorname{FPdim}(\mathcal{Z}(\mathcal{C})) = \operatorname{FPdim}(\mathcal{C})^2$.

Let $\mathcal{C}$ be a [spherical fusion category](pivotal-and-spherical-fusion-categories.md) over $\mathbb{C}$ with [global dimension](quantum-dimension-and-global-dimension.md) $\dim(\mathcal{C}) \ne 0$ (which holds automatically over $\mathbb{C}$) and [Frobenius–Perron dimension](frobenius-perron-dimension.md) $\operatorname{FPdim}(\mathcal{C})$. Recall that the **Drinfeld center** (monoidal center) $\mathcal{Z}(\mathcal{C})$ has objects $(Z, \gamma_Z)$ where $Z \in \mathcal{C}$ and $\gamma_{Z,-} : Z \otimes (-) \xrightarrow{\sim} (-) \otimes Z$ is a natural half-braiding satisfying the hexagon compatibility with $\alpha$; $\mathcal{Z}(\mathcal{C})$ is a braided monoidal category with forgetful monoidal functor $F : \mathcal{Z}(\mathcal{C}) \to \mathcal{C}$.

**Theorem (Müger's modularity theorem).** Let $\mathcal{C}$ be a spherical fusion category over $\mathbb{C}$.

1. $\mathcal{Z}(\mathcal{C})$ is a braided fusion category equipped with a canonical [spherical](pivotal-and-spherical-fusion-categories.md) (hence [ribbon](ribbon-categories-and-topological-twists.md)) structure inherited from $\mathcal{C}$, with forgetful functor $F$ preserving quantum dimensions and admitting a two-sided adjoint $I : \mathcal{C} \to \mathcal{Z}(\mathcal{C})$ (the induction functor, satisfying $F(I(X)) \cong \bigoplus_{a \in \mathrm{Irr}(\mathcal{C})} X_a \otimes X \otimes X_a^*$).
2. The braiding on $\mathcal{Z}(\mathcal{C})$ is non-degenerate, so $\mathcal{Z}(\mathcal{C})$ is a [modular tensor category](modular-tensor-category-and-nondegeneracy.md).
3. The categorical and Frobenius–Perron dimensions of $\mathcal{Z}(\mathcal{C})$ satisfy

$$
\dim(\mathcal{Z}(\mathcal{C})) = \dim(\mathcal{C})^2, \qquad \operatorname{FPdim}(\mathcal{Z}(\mathcal{C})) = \operatorname{FPdim}(\mathcal{C})^2.
$$

Its total quantum dimension is $\mathcal{D}_{\mathcal{Z}(\mathcal{C})} = \dim(\mathcal{C}) > 0$, its Gauss sum is $\tau_+(\mathcal{Z}(\mathcal{C})) = \dim(\mathcal{C})$, and its multiplicative chiral central charge is trivial: $\tau_+(\mathcal{Z}(\mathcal{C})) / \mathcal{D}_{\mathcal{Z}(\mathcal{C})} = 1$ (so $c_-(\mathcal{Z}(\mathcal{C})) \equiv 0 \pmod 8$).

## Depends on

- [Pivotal and spherical fusion categories](pivotal-and-spherical-fusion-categories.md)
- [Frobenius–Perron dimension of a fusion category](frobenius-perron-dimension.md)
- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)
- [Ribbon fusion categories and topological twists](ribbon-categories-and-topological-twists.md)
- [Non-degenerate braiding and modular tensor categories](modular-tensor-category-and-nondegeneracy.md)

## Proof depends on

- [Pivotal and spherical fusion categories](pivotal-and-spherical-fusion-categories.md)
- [Frobenius–Perron dimension of a fusion category](frobenius-perron-dimension.md)
- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)
- [Ribbon fusion categories and topological twists](ribbon-categories-and-topological-twists.md)
- [Non-degenerate braiding and modular tensor categories](modular-tensor-category-and-nondegeneracy.md)

## Sources

- [M. Müger, *From subfactors to categories and topology II: The quantum double of tensor categories and subfactors*, J. Pure Appl. Algebra 180 (2003), 159–219, Theorem 1.2](https://doi.org/10.1016/s0022-4049(02)00248-7)
- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Theorem 7.14.6, Proposition 8.20.12, and Proposition 9.3.4](https://doi.org/10.1090/surv/205)
