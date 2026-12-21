# Classifying power maps by a single element

For a monoid $M$, its elements correspond bijectively to maps $f:\mathbb N\to M$ satisfying $f(0)=1$ and $f(m+n)=f(m)f(n)$ for all natural numbers $m,n$. An element $x$ gives the map $n\mapsto x^n$; the inverse correspondence evaluates $f$ at $1$.

Source: [Mathlib, `powersHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Nat/Hom.lean#L74 "powersHom").
