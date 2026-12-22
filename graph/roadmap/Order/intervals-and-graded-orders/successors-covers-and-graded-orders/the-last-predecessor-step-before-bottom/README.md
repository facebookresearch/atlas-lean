# The last predecessor step before bottom

Let $P$ be a partially ordered set with a least element, decidable equality and an order predecessor $p$ giving the greatest strictly smaller element at a nonminimal point and fixing minimal points. Suppose every smaller or equal point is reached by finitely many predecessor steps from the larger one. For $r\in P$, let $n$ be the least natural number of steps from $r$ to the least element. The selected point is obtained from $r$ by $n-1$ applications of $p$, with subtraction truncated at zero.

## Idea

When the descent starts above bottom, stop one step before reaching it; starting at bottom requires no step.

## Statements

- [The last predecessor step before bottom (`IsPredArchimedean.findAtom`)](the-last-predecessor-step-before-bottom.md).
