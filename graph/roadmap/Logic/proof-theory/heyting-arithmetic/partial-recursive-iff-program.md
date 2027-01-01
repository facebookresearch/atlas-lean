# Partial recursive functions are exactly the functions computed by programs

A partial function $f : \mathbb{N} \rightharpoonup \mathbb{N}$ is partial recursive if and only if
there is a [program](program-godel-numbers.md) $c \in C$ such that, for every $x \in \mathbb{N}$,
[the output](program-evaluation-is-partial-recursive.md) $U(c,x)$ and $f(x)$ are both undefined
or both defined with the same value.

## Sources

- Mathlib, [`Nat.Partrec.Code.exists_code`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/PartrecCode.lean#L530 "Nat.Partrec.Code.exists_code").
