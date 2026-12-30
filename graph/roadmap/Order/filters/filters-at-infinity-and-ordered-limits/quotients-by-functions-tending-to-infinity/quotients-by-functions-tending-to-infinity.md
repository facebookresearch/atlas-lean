# Quotients by functions tending to infinity

Let $K$ be a field with a linear order that makes it a strictly ordered ring, and give $K$ its order topology. Let $F$ be a filter on a type $X$, let $f,g:X\to K$, and let $a\in K$. Suppose that $f(x)$ tends to $a$ along $F$, and that $g$ tends along $F$ to the upper-tail filter: for every threshold $b\in K$, the values $g(x)$ are eventually at least $b$ along $F$. Then the quotient $x\mapsto f(x)/g(x)$ tends to $0$ along $F$. Division by zero follows the convention $y/0=0$.

## Sources

- Mathlib, [`Filter.Tendsto.div_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Order/Field.lean#L241 "Filter.Tendsto.div_atTop").
