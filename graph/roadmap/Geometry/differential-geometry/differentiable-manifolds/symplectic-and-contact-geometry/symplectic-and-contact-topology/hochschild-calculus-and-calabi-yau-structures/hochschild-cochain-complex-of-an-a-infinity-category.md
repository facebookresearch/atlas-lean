# Hochschild cochain complex of an $A_\infty$-category

The Hochschild cochain complex $CC^*(\mathcal A, \mathcal M)$ of an $A_\infty$-category with coefficients in a bimodule collects multilinear maps from composable morphism chains into the bimodule, with differential built from all higher compositions; for the diagonal bimodule of a cohomologically unital $A_\infty$-category, its cohomology $HH^*(\mathcal A)$ computes derived endomorphisms of the identity functor.

Let $\mathcal A$ be a small $A_\infty$-category over a field $\mathbb K$ (or commutative ring $R$) and let $\mathcal M$ be an $(\mathcal A, \mathcal A)$-$A_\infty$-bimodule.

1. **Hochschild cochain space:** For each integer $r \in \mathbb Z$, the degree-$r$ **Hochschild cochains** of $\mathcal A$ with coefficients in $\mathcal M$ form the direct product over lengths $d \ge 0$:

$$
CC^r(\mathcal A, \mathcal M) = \prod_{d=0}^{\infty} \prod_{X_0, \dots, X_d \in \operatorname{Ob}(\mathcal A)} \operatorname{Hom}_{\mathbb K}^r\bigl(\hom_{\mathcal A}(X_{d-1}, X_d)[1] \otimes \cdots \otimes \hom_{\mathcal A}(X_0, X_1)[1],\; \mathcal M(X_0, X_d)\bigr).
$$

For $d = 0$, the empty tensor product is $\mathbb K$, contributing $\prod_{X \in \operatorname{Ob}(\mathcal A)} \mathcal M^r(X, X)$.

2. **Hochschild differential:** For $\phi = (\phi^0, \phi^1, \dots) \in CC^r(\mathcal A, \mathcal M)$, its differential $(d_{CC}\phi)^d$ is given on homogeneous composable morphisms $(a_d, \dots, a_1)$ by

$$
(d_{CC}\phi)^d(a_d, \dots, a_1) = -\sum_{i+j+k=d} (-1)^{r \maltese_k} \mu_{\mathcal M}^{i|1|k}\bigl(a_d, \dots, \phi^j(a_{k+j}, \dots, a_{k+1}), \dots, a_1\bigr) + \sum_{m, n} (-1)^{r + \maltese_n} \phi^{d-m+1}\bigl(a_d, \dots, \mu_{\mathcal A}^m(a_{n+m}, \dots, a_{n+1}), \dots, a_1\bigr),
$$

which satisfies $d_{CC}^2 = 0$ by the $A_\infty$-relations for $\mathcal A$ and $\mathcal M$.

3. **Hochschild cohomology:** The cohomology $HH^*(\mathcal A, \mathcal M) = H^*(CC^*(\mathcal A, \mathcal M), d_{CC})$ is the **Hochschild cohomology** of $\mathcal A$ with coefficients in $\mathcal M$; for the diagonal bimodule $\mathcal M = \mathcal A_\Delta$, one writes $CC^*(\mathcal A) = CC^*(\mathcal A, \mathcal A_\Delta)$ and $HH^*(\mathcal A) = H^*(CC^*(\mathcal A))$, and, when $\mathcal A$ is cohomologically unital, $CC^*(\mathcal A)$ is canonically quasi-isomorphic to $\hom_{\mathcal A\text{-}\mathcal A}(\mathcal A_\Delta, \mathcal A_\Delta)$.

## Depends on

- [$A_\infty$-modules, $A_\infty$-bimodules, and bar tensor products](../a-infinity-structures-and-homological-perturbation/a-infinity-modules-and-bimodules.md)
- [Bar coalgebra and coderivation characterization of $A_\infty$-algebras](../a-infinity-structures-and-homological-perturbation/a-infinity-bar-construction-and-coderivations.md)

## Proof depends on

- [$A_\infty$-modules, $A_\infty$-bimodules, and bar tensor products](../a-infinity-structures-and-homological-perturbation/a-infinity-modules-and-bimodules.md)
- [Bar coalgebra and coderivation characterization of $A_\infty$-algebras](../a-infinity-structures-and-homological-perturbation/a-infinity-bar-construction-and-coderivations.md)

## Sources

- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §1e (Hochschild cochains of an $A_\infty$-category), [doi:10.4171/063](https://doi.org/10.4171/063).
- M. Kontsevich and Y. Soibelman, *Notes on $A_\infty$-algebras, $A_\infty$-categories and non-commutative geometry*, Springer, 2009, §6, [doi:10.1007/978-3-540-68030-7_6](https://doi.org/10.1007/978-3-540-68030-7_6).
- S. Ganatra, *Symplectic cohomology and duality for the wrapped Fukaya category*, Ph.D. thesis, MIT, 2012, §2.9, [hdl:1721.1/77781](https://dspace.mit.edu/handle/1721.1/77781).
