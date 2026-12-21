# Twisted complexes over an $A_\infty$-category

Twisted complexes formally adjoin shifts, finite direct sums, and iterated mapping cones to an $A_\infty$-category via strictly lower-triangular solutions of the generalized Maurer–Cartan equation, producing a pre-triangulated $A_\infty$-category whose degree-$0$ cohomology is triangulated.

Let $\mathcal A$ be a cohomologically unital $A_\infty$-category over a commutative ring $R$.

1. **Additive enlargement $\Sigma \mathcal A$:** First form the $A_\infty$-category $\Sigma \mathcal A$ whose objects are finite formal direct sums $X = \bigoplus_{i=1}^r X_i[k_i]$ of shifted objects of $\mathcal A$ ($r \ge 0$, $k_i \in \mathbb Z$), with matrix morphism complexes $\hom_{\Sigma \mathcal A}(X, Y) = \bigoplus_{i, j} \hom_{\mathcal A}(X_i, Y_j)[k_j - k_i]$ and operations $\mu^d_{\Sigma \mathcal A}$ induced componentwise with Koszul shift signs.

2. **Twisted complexes and the Maurer–Cartan equation:** A **twisted complex** over $\mathcal A$ is a pair $(X, \delta_X)$ where $X = \bigoplus_{i=1}^r X_i[k_i] \in \operatorname{Ob}(\Sigma \mathcal A)$ and $\delta_X = (\delta_{ji}) \in \hom^1_{\Sigma \mathcal A}(X, X)$ is a **strictly lower-triangular** degree-$1$ endomorphism ($\delta_{ji} = 0$ for $j \le i$) satisfying the generalized Maurer–Cartan equation

$$
\sum_{d=1}^{\infty} \mu^d_{\Sigma \mathcal A}(\delta_X, \dots, \delta_X) = 0.
$$

Because $\delta_X$ is strictly lower-triangular on a finite direct sum of length $r$, every term with $d \ge r$ vanishes identically, so the sum is finite without topological completion.

3. **Pre-triangulated structure and $D(\mathcal A)$:** The category $\operatorname{Tw}(\mathcal A)$ of twisted complexes has morphism spaces $\hom_{\operatorname{Tw}(\mathcal A)}((X, \delta_X), (Y, \delta_Y)) = \hom_{\Sigma \mathcal A}(X, Y)$ and twisted operations

$$
\mu^d_{\operatorname{Tw}}(a_d, \dots, a_1) = \sum_{i_0, \dots, i_d \ge 0} \mu^{d + i_0 + \cdots + i_d}_{\Sigma \mathcal A}(\underbrace{\delta_{X_d}, \dots, \delta_{X_d}}_{i_d}, a_d, \underbrace{\delta_{X_{d-1}}, \dots, \delta_{X_{d-1}}}_{i_{d-1}}, a_{d-1}, \dots, a_1, \underbrace{\delta_{X_0}, \dots, \delta_{X_0}}_{i_0}).
$$

Then $\operatorname{Tw}(\mathcal A)$ is a cohomologically unital $A_\infty$-category closed under shifts and mapping cones $\operatorname{Cone}(c) = (X[1] \oplus Y, \delta_{\operatorname{Cone}})$ for closed degree-$0$ morphisms $c$, and $D(\mathcal A) = H^0(\operatorname{Tw}(\mathcal A))$ is a triangulated category.

## Depends on

- [$A_\infty$-categories and the cohomological category](a-infinity-category-and-cohomological-category.md)
- [The $A_\infty$-Yoneda embedding and strictification](a-infinity-yoneda-embedding.md)
- [The derived category of an abelian category](../../../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)

## Proof depends on

- [$A_\infty$-categories and the cohomological category](a-infinity-category-and-cohomological-category.md)
- [The $A_\infty$-Yoneda embedding and strictification](a-infinity-yoneda-embedding.md)
- [The derived category of an abelian category](../../../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)

## Sources

- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §3l (Twisted complexes and triangulated structure of $H^0(\operatorname{Tw}(\mathcal A))$), [doi:10.4171/063](https://doi.org/10.4171/063).
- A. I. Bondal and M. M. Kapranov, *Enhanced triangulated categories*, Math. USSR-Sb. 70 (1991), no. 1, 93–107, §1–4, [doi:10.1070/SM1991v070n01ABEH001253](https://doi.org/10.1070/SM1991v070n01ABEH001253).
- B. Keller, *Introduction to $A$-infinity algebras and modules*, Homology Homotopy Appl. 3 (2001), 1–35, §7.6–7.7, [doi:10.4310/hha.2001.v3.n1.a1](https://doi.org/10.4310/hha.2001.v3.n1.a1).
