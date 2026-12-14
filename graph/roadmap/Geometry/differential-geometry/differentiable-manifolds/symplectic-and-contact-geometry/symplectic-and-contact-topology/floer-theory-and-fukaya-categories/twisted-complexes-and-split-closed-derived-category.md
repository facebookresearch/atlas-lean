# Twisted complexes and the split-closed derived category of an $A_\infty$-category

Forming iterated cones (twisted complexes) and adjoining images of cohomological idempotents turns any cohomologically unital $A_\infty$-category into a triangulated split-closed derived category invariant under $A_\infty$ quasi-equivalences.

Let $\mathcal A$ be a cohomologically unital $A_\infty$-category over a field $\mathbb K$ (or Novikov field $\Lambda$).

1. **Twisted complexes:** First form the additive enlargement $\Sigma \mathcal A$ allowing formal shifts and finite direct sums of objects of $\mathcal A$. A **twisted complex** is a pair $(X, \delta_X)$ where $X = \bigoplus_{i=1}^r X_i[k_i]$ is an object of $\Sigma \mathcal A$ and $\delta_X \in \hom^1_{\Sigma \mathcal A}(X, X)$ is a strictly lower-triangular degree-$1$ endomorphism satisfying the generalized Maurer–Cartan equation

    $$
    \sum_{d=1}^\infty \mu^d_{\Sigma \mathcal A}(\delta_X, \dots, \delta_X) = 0
    $$

    (a finite sum because $\delta_X$ is strictly lower-triangular). Twisted complexes form a pre-triangulated $A_\infty$-category $\operatorname{Tw}(\mathcal A)$ whose degree-$0$ cohomology category $D(\mathcal A) = H^0(\operatorname{Tw}(\mathcal A))$ is triangulated.

2. **Idempotent completion:** Passing to the Karoubi (idempotent) completion $\Pi\operatorname{Tw}(\mathcal A)$ (adjoining formal summands for homotopy idempotents) yields the **split-closed derived category**

    $$
    D^\pi(\mathcal A) = H^0\bigl(\Pi\operatorname{Tw}(\mathcal A)\bigr),
    $$

    which is a triangulated, idempotent-complete category; any cohomologically unital $A_\infty$ quasi-equivalence $\mathcal A \to \mathcal B$ induces a triangulated equivalence $D^\pi(\mathcal A) \xrightarrow{\sim} D^\pi(\mathcal B)$.

## Depends on

- [$A_\infty$-algebras and $A_\infty$-categories](a-infinity-algebras-and-categories.md)

## Proof depends on

- [$A_\infty$-algebras and $A_\infty$-categories](a-infinity-algebras-and-categories.md)

## Sources

- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, Zurich Lectures in Advanced Mathematics, European Mathematical Society, 2008, [doi:10.4171/063](https://doi.org/10.4171/063), Chapter 1, §3l and §4c (Twisted complexes $\operatorname{Tw}(\mathcal A)$ and split-closed derived category $D^\pi(\mathcal A)$).
- B. Keller, *Introduction to $A$-infinity algebras and modules*, Homology Homotopy Appl. 3 (2001), 1–35, §7, [doi:10.4310/HHA.2001.v3.n1.a1](https://doi.org/10.4310/HHA.2001.v3.n1.a1).
