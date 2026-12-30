# Summation by parts on a half-open interval

Let $A$ be a ring, not necessarily commutative, and $M$ a left $A$-module whose underlying additive group is abelian. For sequences $f:\mathbb N\to A$ and $g:\mathbb N\to M$, put $G(k)=\sum_{0\le j<k}g(j)$. For all natural numbers $m<n$,

$$
\sum_{m\le i<n} f(i)\cdot g(i)
= f(n-1)\cdot G(n)-f(m)\cdot G(m)
-\sum_{m\le i<n-1}\bigl(f(i+1)-f(i)\bigr)\cdot G(i+1).
$$

Here $\cdot$ denotes scalar multiplication. The indices start at zero, so $G(0)=0$; the last sum is empty when $n=m+1$.

Source: Mathlib, [Module, lines 21–30](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Module.lean#L21-L30 "Finset.sum_Ico_by_parts").
