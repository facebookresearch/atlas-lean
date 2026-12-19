# Disjoint-block factorization of iterated Beilinson–Drinfeld Grassmannians

Let $G$ be a split connected reductive group over a finite field $\mathbb F_q$, and let $X$ be a smooth projective geometrically irreducible curve over $\mathbb F_q$. For a finite set $A$ with ordered partition $\mathcal P$, the iterated Beilinson–Drinfeld Grassmannian $\operatorname{Gr}_A^{\mathcal P}$ is the ind-scheme over $X^A$, with structure map given by the legs, that classifies over each $\mathbb F_q$-scheme $S$ the iterated Hecke data with trivial level structure $N=\varnothing$ together with a trivialization of the final torsor on $X\times S$ (V. Lafforgue, Definition 1.6).

**Lemma (V. Lafforgue, Remark 1.9).** Let $\zeta:I\to J$ be a surjection of finite sets, and let $\mathcal P=(B_1,\ldots,B_m)$ be an ordered partition of $I$. For $j\in J$, put $I_j=\zeta^{-1}(j)$ and let $\mathcal P_j$ be the ordered partition of $I_j$ obtained by intersecting each $B_k$ with $I_j$ and discarding empty intersections. Let $U_\zeta\subset X^I$ be the open locus of tuples $(x_i)_{i\in I}\in X^I$ such that $x_i\ne x_{i'}$ for all $i,i'\in I$ with $\zeta(i)\ne\zeta(i')$. There is a canonical isomorphism over $U_\zeta$:

$$\left.\operatorname{Gr}_I^{\mathcal P}\right|_{U_\zeta}\simeq \left(\prod_{j\in J}\operatorname{Gr}_{I_j}^{\mathcal P_j}\right)\times_{X^I}U_\zeta.$$

On the right, the product is over $\mathbb F_q$ and maps to $X^I$ through $\prod_{j\in J}X^{I_j}\simeq X^I$. The open condition does not require distinct legs within a single fiber of $\zeta$.

## Depends on

- [Iterated Hecke stack with level structure](iterated-hecke-stack-with-level-structure.md)

## Sources

- V. Lafforgue, “Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale,” J. Amer. Math. Soc. 31 (2018), 719–891 ([DOI](https://doi.org/10.1090/jams/897)); [arXiv v10](https://arxiv.org/pdf/1209.5352v10), §1, Remark 1.4 and Definition 1.6, p. 43, and Remark 1.9, pp. 44–45.
