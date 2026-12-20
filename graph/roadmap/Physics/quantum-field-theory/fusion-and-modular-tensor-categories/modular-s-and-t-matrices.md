# Modular S- and T-matrices and Gauss sums

For a ribbon fusion category $\mathcal{B}$ over $\mathbb{C}$, the unnormalized $S$-matrix records the categorical traces of double braidings $\tilde{S}_{ab} = \operatorname{tr}(c_{X_b, X_a} \circ c_{X_a, X_b})$ and the diagonal $T$-matrix records the topological twists $\theta_a$.

Let $\mathcal{B}$ be a [ribbon fusion category](ribbon-categories-and-topological-twists.md) over $\mathbb{C}$ of [rank](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md) $r \ge 1$, with simple objects $\mathrm{Irr}(\mathcal{B})$, [fusion rules](fusion-ring-and-fusion-rules.md) $N_{ab}^c$, [quantum dimensions](quantum-dimension-and-global-dimension.md) $d_a \ne 0$, total quantum dimension $\mathcal{D} = \sqrt{\dim(\mathcal{B})} > 0$, and topological twists $\theta_a \in \mathbb{C}^\times$.

The **unnormalized $S$-matrix** $\tilde{S} \in M_r(\mathbb{C})$ and **normalized $S$-matrix** $S = \mathcal{D}^{-1} \tilde{S}$ have entries for $a, b \in \mathrm{Irr}(\mathcal{B})$ defined by

$$
\tilde{S}_{ab} = \operatorname{tr}(c_{X_b, X_a} \circ c_{X_a, X_b}) = \frac{1}{\theta_a \theta_b} \sum_{c \in \mathrm{Irr}(\mathcal{B})} N_{ab}^c \, d_c \, \theta_c, \qquad S_{ab} = \frac{\tilde{S}_{ab}}{\mathcal{D}},
$$

where the denominators $\theta_a \theta_b \ne 0$ and $\mathcal{D} > 0$ are non-vanishing. By sphericality and cyclicity of the categorical trace, $S$ is symmetric ($S_{ab} = S_{ba}$), satisfies $S_{1 a} = d_a / \mathcal{D} \ne 0$, and satisfies $S_{a^* b} = S_{a b^*}$ (and $S_{a^* b} = \overline{S_{ab}}$ when $\mathcal{B}$ is unitary).

The **$T$-matrix** is the diagonal invertible matrix $T_{ab} = \theta_a \delta_{ab}$, the **charge conjugation matrix** is the permutation matrix $C_{ab} = \delta_{a, b^*}$ ($C^2 = I_r$), and the **Gauss sums** of $\mathcal{B}$ are

$$
\tau_+ = \sum_{a \in \mathrm{Irr}(\mathcal{B})} d_a^2 \, \theta_a, \qquad \tau_- = \sum_{a \in \mathrm{Irr}(\mathcal{B})} d_a^2 \, \theta_a^{-1}.
$$

When $\mathcal{B}$ is non-degenerate (modular), $\tau_+ \tau_- = \dim(\mathcal{B}) = \mathcal{D}^2$, and in the unitary modular case $|\tau_+| = \mathcal{D}$ so that the ratio $\tau_+ / \mathcal{D} \in U(1)$ defines the **multiplicative chiral central charge** $\exp(2\pi i c_- / 8)$ (fixing $c_- \pmod 8$).

## Depends on

- [Rank of a fusion category](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md)
- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)
- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)
- [Ribbon fusion categories and topological twists](ribbon-categories-and-topological-twists.md)

## Proof depends on

- [Rank of a fusion category](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md)
- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)
- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)
- [Ribbon fusion categories and topological twists](ribbon-categories-and-topological-twists.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Sections 8.13 and 8.15](https://doi.org/10.1090/surv/205)
- [B. Bakalov, A. Kirillov Jr., *Lectures on Tensor Categories and Modular Functors*, University Lecture Series 21, AMS (2001), Section 3.1](https://doi.org/10.1090/ulect/021)
- [A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006), 2–111, Appendix E.4](https://doi.org/10.1016/j.aop.2005.10.005)
