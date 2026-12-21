# The last predecessor step before bottom

Let $P$ be a partially ordered set with a least element, decidable equality and an order predecessor $p$ giving the greatest strictly smaller element at a nonminimal point and fixing minimal points. Suppose every smaller or equal point is reached by finitely many predecessor steps from the larger one. For $r\in P$, let $n$ be the least natural number of steps from $r$ to the least element. The selected point is obtained from $r$ by $n-1$ applications of $p$, with subtraction truncated at zero.

## Sources

- Mathlib, [`IsPredArchimedean.findAtom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SuccPred/Tree.lean#L39 "IsPredArchimedean.findAtom").
