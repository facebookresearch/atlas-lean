# Ribbon fusion categories and topological twists

A ribbon fusion category is a braided fusion category equipped with a ribbon twist automorphism $\theta_X : X \xrightarrow{\sim} X$ compatible with the braiding and duals, equivalently a braided spherical fusion category.

Let $\mathcal{B}$ be a braided [fusion category over $\mathbb{C}$](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md) with braiding $c_{X,Y} : X \otimes Y \xrightarrow{\sim} Y \otimes X$. A **ribbon structure** (or **topological twist**) on $\mathcal{B}$ is a natural automorphism $\theta : \mathrm{Id}_{\mathcal{B}} \xrightarrow{\sim} \mathrm{Id}_{\mathcal{B}}$ satisfying the **balancing axiom** and **dual compatibility** for all objects $X, Y \in \mathcal{B}$:

$$
\theta_{X \otimes Y} = c_{Y,X} \circ c_{X,Y} \circ (\theta_X \otimes \theta_Y), \qquad \theta_{X^*} = (\theta_X)^*, \qquad \theta_{\mathbf{1}} = \mathrm{id}_{\mathbf{1}}.
$$

Ribbon structures on a braided fusion category $\mathcal{B}$ are in canonical bijection with [spherical structures](pivotal-and-spherical-fusion-categories.md) $j$ on $\mathcal{B}$ via the Drinfeld isomorphism $u_X : X \xrightarrow{\sim} X^{**}$ (defined from the braiding and evaluation/coevaluation), with $\theta_X = u_X^{-1} \circ j_X$, where $u_X = (\mathrm{ev}_X \otimes \mathrm{id}_{X^{**}}) \circ (c_{X,X^*} \otimes \mathrm{id}_{X^{**}}) \circ (\mathrm{id}_X \otimes \mathrm{coev}_{X^*})$.

On each simple object $X_a \in \mathrm{Irr}(\mathcal{B})$, Schur's lemma identifies $\theta_{X_a} = \theta_a \, \mathrm{id}_{X_a}$ with a nonzero scalar $\theta_a \in \mathbb{C}^\times$ satisfying $\theta_{\mathbf{1}} = 1$ and $\theta_{a^*} = \theta_a$. In terms of the skeletal [$R$-symbols](braiding-r-symbols-and-hexagon-equations.md) (in the multiplicity-free case with $N_{ab}^c = 1$), the balancing axiom takes the form

$$
R^{ab}_c R^{ba}_c = \frac{\theta_c}{\theta_a \theta_b},
$$

and every ribbon twist $\theta_a$ of a ribbon fusion category over $\mathbb{C}$ is a root of unity (Vafa's theorem).

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Braiding R-symbols and the skeletal hexagon equations](braiding-r-symbols-and-hexagon-equations.md)
- [Pivotal and spherical fusion categories](pivotal-and-spherical-fusion-categories.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Braiding R-symbols and the skeletal hexagon equations](braiding-r-symbols-and-hexagon-equations.md)
- [Pivotal and spherical fusion categories](pivotal-and-spherical-fusion-categories.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Sections 8.9–8.11 and Theorem 8.18.2](https://doi.org/10.1090/surv/205)
- [B. Bakalov, A. Kirillov Jr., *Lectures on Tensor Categories and Modular Functors*, University Lecture Series 21, AMS (2001), Section 2.2](https://doi.org/10.1090/ulect/021)
