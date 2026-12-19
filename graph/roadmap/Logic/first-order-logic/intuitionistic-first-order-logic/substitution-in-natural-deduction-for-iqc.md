# Substitution in natural deduction for intuitionistic first-order logic

Let $\Gamma$ be a finite set of formulas and $\varphi$ a formula in [natural deduction for intuitionistic first-order logic](natural-deduction-for-intuitionistic-first-order-logic.md) over a first-order signature $L$. Let $\sigma$ assign an $L$-term $\sigma(x)$ to each variable $x$, write $\psi[\sigma]$ for the result of simultaneously substituting $\sigma(x)$ for every free occurrence of each variable $x$ in $\psi$ with renaming of bound variables to avoid capture, and write $\Gamma[\sigma] = \{\psi[\sigma] \mid \psi \in \Gamma\}$. If $\Gamma \vdash \varphi$ in natural deduction for IQC, then $\Gamma[\sigma] \vdash \varphi[\sigma]$.

## Depends on

- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Natural deduction for intuitionistic first-order logic](natural-deduction-for-intuitionistic-first-order-logic.md)

## Proof depends on

None.

## Sources

- Y. Forster, D. Kirst, and D. Wehr, "Completeness theorems for first-order logic analysed in constructive type theory", *Journal of Logic and Computation* 31(1) (2021), 112–151, doi:10.1093/logcom/exaa073 (not read; unverified); read as arXiv:2006.04399v2, dated 14 December 2021, <https://arxiv.org/abs/2006.04399v2>, whose numbering and page numbers are used: Section 2.1, Definitions 1–2 (pp. 4–5), Section 2.2, Lemma 3 (p. 5, second conjunct), and Appendix B, Definition 90 (p. 37). The source represents variables by natural numbers with de Bruijn indices for binders and contexts as finite lists; here formulas are identified up to renaming of bound variables and contexts are finite sets, as on the linked natural deduction page.
