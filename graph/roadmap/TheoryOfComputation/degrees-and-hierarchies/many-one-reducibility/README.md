# Many-one reducibility

For predicates $P$ on $X$ and $Q$ on $Y$, suppose the types have natural-number encodings with partial decoders whose decode-and-re-encode operations are primitive recursive (including a code for failure). Then $P$ is many-one reducible to $Q$ if there is a total computable map $f:X\to Y$ with $P(x)$ true exactly when $Q(f(x))$ is true, for every $x$.

## Idea

A decision procedure for the target predicate could be reused without interpreting its answer: transform the input once and return the target’s yes or no.

## Statements

- [A computable transformation of inputs](a-computable-transformation-of-inputs.md) (`ManyOneReducible`)

## In Mathlib

- [`OneOneReducible`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L72 "OneOneReducible") — The one-one variant also requires distinct inputs to have distinct images (`Mathlib/Computability/Reduce`).
