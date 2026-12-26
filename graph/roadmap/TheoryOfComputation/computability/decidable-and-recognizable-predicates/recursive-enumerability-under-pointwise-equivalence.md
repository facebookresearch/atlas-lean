# Recursive enumerability under pointwise equivalence

Let $P$ and $Q$ be predicates on the same type $X$ with a [primitive recursive coding](recursively-enumerable-predicates.md). Suppose $P$ is recursively enumerable and that for every $x\in X$,

$$
P(x)\quad\Longleftrightarrow\quad Q(x).
$$

Then $Q$ is recursively enumerable.

## Sources

- Mathlib, [`REPred.of_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/RE.lean#L160 "REPred.of_eq").
