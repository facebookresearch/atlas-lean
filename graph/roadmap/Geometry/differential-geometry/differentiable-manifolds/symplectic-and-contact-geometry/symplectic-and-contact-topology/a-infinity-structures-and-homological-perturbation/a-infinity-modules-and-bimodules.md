# $A_\infty$-modules, $A_\infty$-bimodules, and bar tensor products

Right $A_\infty$-modules over an $A_\infty$-category form a differential graded category, while $A_\infty$-bimodules carry coherent left and right higher actions, include the diagonal bimodule, and admit a two-sided bar tensor product computing derived Hom and Hochschild invariants.

Let $\mathcal A$ and $\mathcal B$ be $A_\infty$-categories over a commutative ring $R$.

1. **Right $A_\infty$-modules:** A **right $A_\infty$-module** $\mathcal M$ over $\mathcal A$ assigns a $\mathbb Z$-graded $R$-module $\mathcal M(X)$ to each $X \in \operatorname{Ob}(\mathcal A)$ and multilinear maps of degree $2 - d$ ($d \ge 1$),

$$
\mu_{\mathcal M}^d : \mathcal M(X_{d-1}) \otimes_R \hom_{\mathcal A}(X_{d-2}, X_{d-1}) \otimes_R \cdots \otimes_R \hom_{\mathcal A}(X_0, X_1) \to \mathcal M(X_0)[2 - d],
$$

satisfying the $A_\infty$-module quadratic relations (equivalently, $\mathcal M$ is an $A_\infty$-functor $\mathcal A^{\mathrm{op}} \to \operatorname{Ch}_R$). Pre-morphisms $t = \{t^d\}_{d \ge 1} : \mathcal M \to \mathcal N$ of degree $k$ form a cochain complex with differential $(\partial t)^d$ and strict associative composition, making $\operatorname{mod}(\mathcal A)$ a **differential graded category**.

2. **$A_\infty$-bimodules and the diagonal bimodule:** An **$(\mathcal A, \mathcal B)$-$A_\infty$-bimodule** $\mathcal P$ assigns a graded $R$-module $\mathcal P(X, Y)$ to $(X, Y) \in \operatorname{Ob}(\mathcal A) \times \operatorname{Ob}(\mathcal B)$ and structure maps $\mu_{\mathcal P}^{r|1|s}$ ($r, s \ge 0$) of degree $1 - r - s$ taking $r$ inputs in $\mathcal A$, one in $\mathcal P$, and $s$ in $\mathcal B$, obeying the bimodule $A_\infty$-relations. With the convention that $\mathcal P(X, Y)$ carries a right $\mathcal B$-action on the first slot $X$ and a left $\mathcal A$-action on the second slot $Y$ (so $\mu_{\mathcal P}^{r|1|s}$ maps $\hom_{\mathcal A}(Y_{r-1}, Y_r) \otimes \cdots \otimes \hom_{\mathcal A}(Y_0, Y_1) \otimes \mathcal P(X_s, Y_0) \otimes \hom_{\mathcal B}(X_{s-1}, X_s) \otimes \cdots \otimes \hom_{\mathcal B}(X_0, X_1) \to \mathcal P(X_0, Y_r)[1 - r - s]$), the **diagonal bimodule** $\mathcal A_\Delta$ has $\mathcal A_\Delta(X, Y) = \hom_{\mathcal A}(X, Y)$ with operations $\mu_{\mathcal A_\Delta}^{r|1|s} = (-1)^{\maltese_s + 1}\mu_{\mathcal A}^{r+1+s}$.

3. **Two-sided bar tensor product:** For a right $\mathcal A$-module $\mathcal M$ and a left $\mathcal A$-module $\mathcal N$, their **bar tensor product** is the cochain complex

$$
\mathcal M \otimes_{\mathcal A} \mathcal N = \bigoplus_{k \ge 0} \bigoplus_{X_0, \dots, X_k} \mathcal M(X_k) \otimes_R \hom_{\mathcal A}(X_{k-1}, X_k)[1] \otimes_R \cdots \otimes_R \hom_{\mathcal A}(X_0, X_1)[1] \otimes_R \mathcal N(X_0)
$$

with differential collapsing consecutive morphisms via $\mu_{\mathcal M}$, $\mu_{\mathcal A}$, and $\mu_{\mathcal N}$; analogously, convolution $\mathcal P \otimes_{\mathcal B} \mathcal Q$ composes $(\mathcal A, \mathcal B)$- and $(\mathcal B, \mathcal C)$-bimodules.

## Depends on

- [$A_\infty$-categories and the cohomological category](a-infinity-category-and-cohomological-category.md)
- [$A_\infty$-functors and quasi-equivalences](a-infinity-functors-and-quasi-equivalences.md)

## Proof depends on

- [$A_\infty$-categories and the cohomological category](a-infinity-category-and-cohomological-category.md)
- [$A_\infty$-functors and quasi-equivalences](a-infinity-functors-and-quasi-equivalences.md)

## Sources

- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §1j (Modules over $A_\infty$-categories), [doi:10.4171/063](https://doi.org/10.4171/063).
- B. Keller, *Introduction to $A$-infinity algebras and modules*, Homology Homotopy Appl. 3 (2001), 1–35, §4.1–4.3, [doi:10.4310/hha.2001.v3.n1.a1](https://doi.org/10.4310/hha.2001.v3.n1.a1).
- S. Ganatra, *Symplectic cohomology and duality for the wrapped Fukaya category*, Ph.D. thesis, MIT, 2012, §2.3–2.8, [hdl:1721.1/77781](https://dspace.mit.edu/handle/1721.1/77781).
