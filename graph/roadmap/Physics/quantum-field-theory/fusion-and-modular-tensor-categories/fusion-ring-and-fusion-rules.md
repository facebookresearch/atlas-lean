# Fusion ring and fusion rules of a fusion category

The Grothendieck ring $K_0(\mathcal{C})$ of a fusion category $\mathcal{C}$ over an algebraically closed field $\mathbb{F}$ is a unital based ring whose basis consists of isomorphism classes of simple objects and whose structure constants are the fusion multiplicities $N_{ab}^c \in \mathbb{Z}_{\ge 0}$.

Let $\mathbb{F}$ be an algebraically closed field and let $\mathcal{C}$ be a [fusion category over $\mathbb{F}$](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md) of [rank](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md) $r \ge 1$, with a fixed complete set of pairwise non-isomorphic simple objects $\mathrm{Irr}(\mathcal{C}) = \{X_0, X_1, \dots, X_{r-1}\}$ where $X_0 = \mathbf{1}$ is the monoidal unit. Because $\mathcal{C}$ is abelian, $\mathbb{F}$-linear, semisimple, and has finite-dimensional Hom spaces over an algebraically closed field, Schur's lemma gives $\dim_{\mathbb{F}} \operatorname{Hom}_{\mathcal{C}}(X_a, X_b) = \delta_{ab}$.

For every $a, b, c \in \mathrm{Irr}(\mathcal{C})$, the **fusion multiplicity** (or **fusion rule coefficient**) is the nonnegative integer

$$
N_{ab}^c = \dim_{\mathbb{F}} \operatorname{Hom}_{\mathcal{C}}(X_a \otimes X_b, X_c) = \dim_{\mathbb{F}} \operatorname{Hom}_{\mathcal{C}}(X_c, X_a \otimes X_b) \in \mathbb{Z}_{\ge 0},
$$

so that the tensor product decomposes into simple summands as

$$
X_a \otimes X_b \cong \bigoplus_{c \in \mathrm{Irr}(\mathcal{C})} X_c^{\oplus N_{ab}^c}.
$$

The **fusion ring** (Grothendieck ring) $K_0(\mathcal{C})$ is the free abelian group $\bigoplus_{a \in \mathrm{Irr}(\mathcal{C})} \mathbb{Z}[X_a]$ equipped with the associative unital multiplication $[X_a][X_b] = \sum_{c} N_{ab}^c [X_c]$ with identity $[\mathbf{1}]$, and the anti-involution $[X_a] \mapsto [X_a^*]$ induced by left (equivalently right) duality. Associativity of $\otimes$ and rigidity imply the fusion identities for all $a, b, c, d \in \mathrm{Irr}(\mathcal{C})$:

$$
\sum_{e \in \mathrm{Irr}(\mathcal{C})} N_{ab}^e N_{ec}^d = \sum_{f \in \mathrm{Irr}(\mathcal{C})} N_{bc}^f N_{af}^d, \qquad N_{ab}^c = N_{b c^*}^{a^*} = N_{a^* c}^b = N_{b^* a^*}^{c^*}, \qquad N_{1 a}^b = N_{a 1}^b = \delta_{ab}.
$$

For each simple object $a \in \mathrm{Irr}(\mathcal{C})$, the **left fusion matrix** $N_a \in M_r(\mathbb{Z}_{\ge 0})$ is defined by $(N_a)_{c,b} = N_{ab}^c$ (the matrix of left multiplication by $[X_a]$ in the ordered basis $\mathrm{Irr}(\mathcal{C})$), so that $a \mapsto N_a$ is a ring representation satisfying $N_a N_b = \sum_{c} N_{ab}^c N_c$.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Rank of a fusion category](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Rank of a fusion category](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Sections 3.1 and 4.5](https://doi.org/10.1090/surv/205)
- [B. Bakalov, A. Kirillov Jr., *Lectures on Tensor Categories and Modular Functors*, University Lecture Series 21, AMS (2001), Chapter 2](https://doi.org/10.1090/ulect/021)
