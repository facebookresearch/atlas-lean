# Closure operators on preorders

Let $X$ be a preorder. A closure operator on $X$ consists of a monotone map $c:X\to X$ with $x\le c(x)$ and $c(c(x))=c(x)$ for every $x\in X$. It also specifies which elements are closed, with $x$ closed exactly when $c(x)=x$; the fixed-point condition itself is the default closedness predicate.

## Sources

- Mathlib, [`ClosureOperator`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Closure.lean#L59 "ClosureOperator").
