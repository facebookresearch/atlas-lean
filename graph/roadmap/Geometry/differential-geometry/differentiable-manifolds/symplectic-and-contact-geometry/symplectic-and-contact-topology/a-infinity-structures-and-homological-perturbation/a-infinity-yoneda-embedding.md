# The $A_\infty$-Yoneda embedding and strictification

For any cohomologically unital $A_\infty$-category $\mathcal A$, the Yoneda $A_\infty$-functor into the dg-category of right $A_\infty$-modules is cohomologically full and faithful, yielding a canonical dg-strictification of $\mathcal A$.

Let $\mathcal A$ be a cohomologically unital $A_\infty$-category over a commutative ring $R$ (with $H^*(\hom_{\mathcal A}(X, Y))$ projective over $R$, or over a field $\mathbb K$).

1. **Yoneda $A_\infty$-functor:** Each object $Y \in \operatorname{Ob}(\mathcal A)$ defines a representable right $A_\infty$-module $\mathcal Y_Y^r$ with $\mathcal Y_Y^r(X) = \hom_{\mathcal A}(X, Y)$ and structure maps $\mu_{\mathcal Y_Y^r}^d = \mu_{\mathcal A}^d$. Sending $Y \mapsto \mathcal Y_Y^r$ and defining multilinear components $\mathcal Y^d(a_d, \dots, a_1)^s(b_s, \dots, b_1) = \mu_{\mathcal A}^{d+s}(a_d, \dots, a_1, b_s, \dots, b_1)$ yields a cohomologically unital $A_\infty$-functor

$$
\mathcal Y : \mathcal A \longrightarrow \operatorname{mod}(\mathcal A).
$$

2. **$A_\infty$-Yoneda lemma:** For every right $A_\infty$-module $\mathcal M \in \operatorname{mod}(\mathcal A)$ and every object $Y \in \operatorname{Ob}(\mathcal A)$, evaluating a module pre-morphism at a cohomological unit $e_Y \in \hom^0_{\mathcal A}(Y, Y)$ induces a natural cohomology isomorphism

$$
H^*\bigl(\hom_{\operatorname{mod}(\mathcal A)}(\mathcal Y_Y^r, \mathcal M)\bigr) \xrightarrow{\;\sim\;} H^*(\mathcal M(Y)).
$$

3. **Full faithfulness and strictification:** Specializing to $\mathcal M = \mathcal Y_Z^r$, the Yoneda embedding $\mathcal Y : \mathcal A \to \operatorname{mod}(\mathcal A)$ is cohomologically full and faithful. Consequently, $\mathcal A$ is $A_\infty$-quasi-equivalent to the full dg-subcategory of $\operatorname{mod}(\mathcal A)$ spanned by the representable modules $\{\mathcal Y_Y^r\}_{Y \in \operatorname{Ob}(\mathcal A)}$.

## Depends on

- [Yoneda lemma, covariant form](../../../../../../CategoryTheory/categories-and-functors/representable-functors-and-the-yoneda-lemma/yoneda-lemma.md)
- [$A_\infty$-modules, $A_\infty$-bimodules, and bar tensor products](a-infinity-modules-and-bimodules.md)

## Proof depends on

- [Yoneda lemma, covariant form](../../../../../../CategoryTheory/categories-and-functors/representable-functors-and-the-yoneda-lemma/yoneda-lemma.md)
- [$A_\infty$-modules, $A_\infty$-bimodules, and bar tensor products](a-infinity-modules-and-bimodules.md)
- [$A_\infty$-functors and quasi-equivalences](a-infinity-functors-and-quasi-equivalences.md)

## Sources

- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §1l and §2g (Lemma 2.12, Cohomological full faithfulness of the $A_\infty$-Yoneda embedding), [doi:10.4171/063](https://doi.org/10.4171/063).
- B. Keller, *Introduction to $A$-infinity algebras and modules*, Homology Homotopy Appl. 3 (2001), 1–35, §4.2, [doi:10.4310/hha.2001.v3.n1.a1](https://doi.org/10.4310/hha.2001.v3.n1.a1).
- M. Kontsevich and Y. Soibelman, *Notes on $A_\infty$-algebras, $A_\infty$-categories and non-commutative geometry*, Springer, 2009, §5, [doi:10.1007/978-3-540-68030-7_6](https://doi.org/10.1007/978-3-540-68030-7_6).
