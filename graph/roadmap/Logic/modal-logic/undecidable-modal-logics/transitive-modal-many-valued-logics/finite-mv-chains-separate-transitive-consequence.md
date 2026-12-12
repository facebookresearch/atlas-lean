# A transitive local consequence that holds over the finite MV-chains but not over the standard MV-algebra

Let $[0,1]_{\mathrm{Ł}}$ be the [standard MV-algebra](../modal-lukasiewicz-and-product-logics/standard-mv-algebra.md), and for $n \geq 1$ let $MV_n$ be its subalgebra with universe $\{0, \frac{1}{n}, \dots, \frac{n}{n}\}$. Let $K_{\mathrm{Ł}}$ be the class of [safe](../modal-many-valued-logics/safe-kripke-model.md) $[0,1]_{\mathrm{Ł}}$-Kripke models and $K_{\omega\mathrm{Ł}}$ the class of safe $MV_n$-Kripke models for $n \geq 1$, and let $4K_{\mathrm{Ł}}$ and $4K_{\omega\mathrm{Ł}}$ be their [transitive members](transitive-safe-kripke-models.md). For a variable $x$, with $\bot$ the constant $0$ and $(\square x)^2 = \square x \cdot \square x$ as in the [many-valued modal formulas](../modal-many-valued-logics/modal-formula.md),

$$
x \leftrightarrow (\square x)^2,\ \square(x \leftrightarrow (\square x)^2),\ \neg\lozenge\square\bot \vdash^l_{4K_{\omega\mathrm{Ł}}} \neg x \vee x
\qquad\text{and}\qquad
x \leftrightarrow (\square x)^2,\ \square(x \leftrightarrow (\square x)^2),\ \neg\lozenge\square\bot \nvdash^l_{4K_{\mathrm{Ł}}} \neg x \vee x,
$$

where $\vdash^l$ is [local consequence](../modal-many-valued-logics/local-consequence.md). The page assumes that $n \geq 1$ in the source's class $\{MV_n : n \in \omega\}$, for which $MV_n$ has the $n + 1$ elements above.

## Remarks

The source states: "**Lemma 4.6.** *The following hold:* $x \leftrightarrow (\square x)^2, \square(x \leftrightarrow (\square x)^2), \neg\lozenge\square\bot \vdash_{4\mathbb{K}_{\omega\mathrm{Ł}}} \neg x \vee x$ *and* $x \leftrightarrow (\square x)^2, \square(x \leftrightarrow (\square x)^2), \neg\lozenge\square\bot \nvdash_{4\mathbb{K}_{\mathrm{Ł}}} \neg x \vee x$." (p. 16), where "$MV_n$, the ***finite MV algebra*** of $n + 1$ elements, is the subalgebra of $[0,1]_{\mathrm{Ł}}$ with respect to the subuniverse $\{0, \frac{1}{n}, \dots, \frac{n}{n}\}$" (p. 4), and "we will let $\mathbb{K}_{\mathrm{Ł}}$, $\mathbb{K}_{\omega\mathrm{Ł}}$ and $\mathbb{K}_\Pi$ to denote respectively $\mathbb{K}_{[0,1]_{\mathrm{Ł}}}$, $\mathbb{K}_{\{MV_n \colon n \in \omega\}}$ and $\mathbb{K}_{[0,1]_\Pi}$." (p. 5). Its countermodel for the second statement is "$\mathfrak{M} \coloneqq \langle \omega, \{\langle n, m \rangle \colon n < m \in \omega\}, e \rangle$ with $e(0, x) = 0.1$ (any arbitrary value in $(0, 1)$ serves our porpoise) and $e(n + 1, x) = \frac{e(n, x) + 1}{2}$" (p. 16).

## Depends on

- [Bounded commutative integral residuated lattice](../modal-many-valued-logics/flew-algebra.md)
- [The standard MV-algebra](../modal-lukasiewicz-and-product-logics/standard-mv-algebra.md)
- [Safe many-valued Kripke model](../modal-many-valued-logics/safe-kripke-model.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Local consequence in many-valued Kripke models](../modal-many-valued-logics/local-consequence.md)
- [Transitive safe many-valued Kripke models](transitive-safe-kripke-models.md)

## Proof depends on

None.

## Sources

- A. Vidal, "On transitive modal many-valued logics", *Fuzzy Sets and Systems* 407:97–114, 2021, [doi:10.1016/j.fss.2020.01.011](https://doi.org/10.1016/j.fss.2020.01.011); read as [arXiv:1904.01407v1](https://arxiv.org/abs/1904.01407v1), whose numbering and page numbers are used here: Section 2, pp. 3–5 (the algebras $[0,1]_{\mathrm{Ł}}$ and $MV_n$ and the classes $\mathbb{K}_{\mathrm{Ł}}$ and $\mathbb{K}_{\omega\mathrm{Ł}}$), and Section 4, Lemma 4.6 and its proof, pp. 16–17.
