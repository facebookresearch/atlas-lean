# Failure of modularity and the Verlinde formula in Rep(Z/2)

Dropping non-degeneracy of the braiding breaks modularity and the Verlinde formula: the symmetric ribbon fusion category $\mathrm{Rep}(\mathbb{Z}/2)$ has singular $S$-matrix $S = \frac{1}{\sqrt{2}} [[1, 1], [1, 1]]$, for which $S^2 \ne I_2$ and the Verlinde sum contradicts the fusion rules.

Let $\mathcal{B} = \mathrm{Rep}(\mathbb{Z}/2)$ be the category of finite-dimensional complex representations of $\mathbb{Z}/2$ equipped with the standard symmetric swap braiding $c_{V,W}(v \otimes w) = w \otimes v$ and trivial twists $\theta_V = \mathrm{id}_V$. By [Maschke's theorem](../../../RepresentationTheory/finite-group-representations/maschke-s-theorem/maschke-decomposition.md) and [Schur's lemma](../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/finrank-intertwining-map-eq-one-or-zero.md), $\mathrm{Rep}(\mathbb{Z}/2)$ is a unitary [ribbon fusion category](ribbon-categories-and-topological-twists.md) of [rank](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md) $2$ with simple objects $\{1, \varepsilon\}$ (trivial and sign representations), [fusion rules](fusion-ring-and-fusion-rules.md) $\varepsilon \otimes \varepsilon \cong 1$, [quantum dimensions](quantum-dimension-and-global-dimension.md) $d_1 = d_\varepsilon = 1$, and total quantum dimension $\mathcal{D} = \sqrt{1^2 + 1^2} = \sqrt{2}$.

**Theorem (Failure of modularity and Verlinde under degenerate braiding).**

1. Because the braiding is symmetric, $c_{Y,X} \circ c_{X,Y} = \mathrm{id}_{X \otimes Y}$ for all $X, Y$, so the Müger center is the entire category ($\mathcal{Z}_2(\mathrm{Rep}(\mathbb{Z}/2)) = \mathrm{Rep}(\mathbb{Z}/2) \not\simeq \mathrm{Vec}_{\mathbb{C}}$), violating non-degeneracy.
2. Every unnormalized entry is $\tilde{S}_{ab} = \operatorname{tr}(\mathrm{id}_{X_a \otimes X_b}) = d_a d_b = 1$, so the normalized [$S$-matrix](modular-s-and-t-matrices.md) is

$$
S = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix},
$$

which has $\det(S) = 0$ and rank $1 < 2$. In particular, $S$ is not invertible and fails the modular relation $S^2 = C = I_2$:

$$
S^2 = S^\dagger S = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} \ne I_2.
$$

3. Because all columns of $S$ are identical (yielding only the single trivial character $\chi_x(a) = S_{ax} / S_{1x} = 1$ on $K_0(\mathrm{Rep}(\mathbb{Z}/2))$), $S$ cannot diagonalize the rank-$2$ fusion algebra; in particular, evaluating the unitary [Verlinde](verlinde-formula.md) sum (whose denominators $S_{1,1} = S_{1,\varepsilon} = 1/\sqrt{2}$ are nonzero) gives

$$
\sum_{x \in \{1, \varepsilon\}} \frac{S_{ax} S_{bx} \overline{S_{cx}}}{S_{1x}} = 2 \cdot \frac{(1/\sqrt{2})^3}{1/\sqrt{2}} = 1
$$

for every triple $(a, b, c) \in \{1, \varepsilon\}^3$, contradicting $N_{1,1}^\varepsilon = N_{1,\varepsilon}^1 = N_{\varepsilon,1}^1 = N_{\varepsilon,\varepsilon}^\varepsilon = 0$.

## Depends on

- [Rank of a fusion category](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md)
- [Maschke's theorem](../../../RepresentationTheory/finite-group-representations/maschke-s-theorem/maschke-decomposition.md)
- [Schur's lemma, dimension form](../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/finrank-intertwining-map-eq-one-or-zero.md)
- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)
- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)
- [Ribbon fusion categories and topological twists](ribbon-categories-and-topological-twists.md)
- [Modular S- and T-matrices and Gauss sums](modular-s-and-t-matrices.md)
- [Non-degenerate braiding and modular tensor categories](modular-tensor-category-and-nondegeneracy.md)
- [The Verlinde formula for modular tensor categories](verlinde-formula.md)

## Proof depends on

- [Rank of a fusion category](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md)
- [Maschke's theorem](../../../RepresentationTheory/finite-group-representations/maschke-s-theorem/maschke-decomposition.md)
- [Schur's lemma, dimension form](../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/finrank-intertwining-map-eq-one-or-zero.md)
- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)
- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)
- [Ribbon fusion categories and topological twists](ribbon-categories-and-topological-twists.md)
- [Modular S- and T-matrices and Gauss sums](modular-s-and-t-matrices.md)
- [Non-degenerate braiding and modular tensor categories](modular-tensor-category-and-nondegeneracy.md)
- [The Verlinde formula for modular tensor categories](verlinde-formula.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Example 8.13.5, Section 8.14, and Section 8.20](https://doi.org/10.1090/surv/205)
- [B. Bakalov, A. Kirillov Jr., *Lectures on Tensor Categories and Modular Functors*, University Lecture Series 21, AMS (2001), Section 3.1](https://doi.org/10.1090/ulect/021)
