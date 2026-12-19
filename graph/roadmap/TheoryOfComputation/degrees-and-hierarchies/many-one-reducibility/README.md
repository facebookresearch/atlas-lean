# Many-one reducibility

Let $P$ and $Q$ be predicates on types $X$ and $Y$, respectively. Each type has a natural-number encoder and a decoder that either returns an element or fails. Decoding an element’s own code returns that element. For each type, the function on natural numbers that decodes its input and returns $0$ on failure or $1$ plus the decoded element’s code on success must be primitive recursive. Then $P$ is many-one reducible to $Q$ if there is a total computable map $f:X\to Y$ such that $P(x)$ holds exactly when $Q(f(x))$ holds, for every $x\in X$. Computability here means that the lift to natural-number codes is partial recursive: when the input decodes to $x$, it returns the code of $f(x)$; when decoding fails, the lift is undefined.

## Idea

A decision procedure for the target predicate could be reused without interpreting its answer: transform the input once and return the target’s yes or no.

## Statements

- [Many-one reducibility of predicates](a-computable-transformation-of-inputs.md) (`ManyOneReducible`)

## In Mathlib

- [`OneOneReducible`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L72 "OneOneReducible") — The one-one variant also requires distinct inputs to have distinct images (`Mathlib/Computability/Reduce`).
