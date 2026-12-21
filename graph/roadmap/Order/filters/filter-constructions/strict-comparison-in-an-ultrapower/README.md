# Strict comparison in an ultrapower

Let $U$ be an ultrafilter on a type $X$ and let $f,g$ map $X$ into a preorder. Write $[f]$ for the class of $f$ under equality on a member of $U$. The order on classes has $[f]\le[g]$ when $f(x)\le g(x)$ eventually along $U$; strict comparison means $[f]\le[g]$ but not $[g]\le[f]$. Then $[f]<[g]$ exactly when $f(x)<g(x)$ eventually along $U$.

## Idea

For an ultrafilter, a condition that is not eventually true is eventually false. Thus an eventual weak inequality and failure of the eventual reverse inequality give an eventual strict inequality, even in a preorder that is not linear. This fails for the cofinite filter on the natural numbers: let $f$ be zero and let $g$ be one on even numbers and zero on odd numbers. Then $[f]<[g]$, although strict inequality fails at every odd index.

## Statements

- [Strict comparison in an ultrapower (`Filter.Germ.coe_lt`)](strict-comparison-in-an-ultrapower.md).
