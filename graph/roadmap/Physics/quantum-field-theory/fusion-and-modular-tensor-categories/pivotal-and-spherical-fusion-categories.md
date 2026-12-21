# Pivotal and spherical fusion categories

A pivotal structure on a rigid monoidal category is a monoidal natural isomorphism $j : \mathrm{Id}_{\mathcal{C}} \xrightarrow{\sim} (-)^{**}$; a pivotal fusion category is spherical when the induced left and right categorical traces agree on every endomorphism.

Let $\mathbb{F}$ be a field and let $\mathcal{C}$ be a [fusion category over $\mathbb{F}$](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md) with left duals $(X^*, \mathrm{ev}_X, \mathrm{coev}_X)$, where $\mathrm{ev}_X : X^* \otimes X \to \mathbf{1}$ and $\mathrm{coev}_X : \mathbf{1} \to X \otimes X^*$. A **pivotal structure** on $\mathcal{C}$ is a monoidal natural isomorphism $j : \mathrm{Id}_{\mathcal{C}} \xrightarrow{\sim} (-)^{**}$, meaning a family of isomorphisms $j_X : X \xrightarrow{\sim} X^{**}$ natural in $X$ and compatible with the canonical monoidal isomorphism $(X \otimes Y)^{**} \cong X^{**} \otimes Y^{**}$ and unit $\mathbf{1}^{**} \cong \mathbf{1}$.

Given a pivotal structure $j$, every endomorphism $f \in \operatorname{End}_{\mathcal{C}}(X)$ has a **left categorical trace** and a **right categorical trace** in $\operatorname{End}_{\mathcal{C}}(\mathbf{1}) \cong \mathbb{F}$ (when $\mathbb{F}$ is algebraically closed):

$$
\operatorname{tr}_L(f) = \mathrm{ev}_{X^*} \circ ((j_X \circ f) \otimes \mathrm{id}_{X^*}) \circ \mathrm{coev}_X, \qquad \operatorname{tr}_R(f) = \mathrm{ev}_X \circ (\mathrm{id}_{X^*} \otimes (f \circ j_X^{-1})) \circ \mathrm{coev}_{X^*}.
$$

A pivotal fusion category $(\mathcal{C}, j)$ is **spherical** if $\operatorname{tr}_L(f) = \operatorname{tr}_R(f)$ for every object $X \in \mathcal{C}$ and every $f \in \operatorname{End}_{\mathcal{C}}(X)$; equivalently, over an algebraically closed field $\mathbb{F}$, the left and right dimensions satisfy $\operatorname{tr}_L(\mathrm{id}_{X_a}) = \operatorname{tr}_R(\mathrm{id}_{X_a})$ (equivalently $\operatorname{tr}_L(\mathrm{id}_{X_a}) = \operatorname{tr}_L(\mathrm{id}_{X_a^*})$) for every simple object $X_a \in \mathrm{Irr}(\mathcal{C})$. In a spherical fusion category, we write $\operatorname{tr}(f) = \operatorname{tr}_L(f) = \operatorname{tr}_R(f)$, which is cyclic ($\operatorname{tr}(g \circ h) = \operatorname{tr}(h \circ g)$ for $h : X \to Y$, $g : Y \to X$) and multiplicative on tensor products ($\operatorname{tr}(f \otimes g) = \operatorname{tr}(f)\operatorname{tr}(g)$).

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Sections 4.7.1–4.7.5](https://doi.org/10.1090/surv/205)
- [J. W. Barrett, B. W. Westbury, *Invariants of piecewise-linear 3-manifolds*, Trans. Amer. Math. Soc. 348 (1996), 3997–4022, Section 2](https://doi.org/10.1090/s0002-9947-96-01660-1)
