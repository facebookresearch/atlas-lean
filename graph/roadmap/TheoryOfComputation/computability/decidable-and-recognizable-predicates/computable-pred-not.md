# Computable predicates are closed under negation

Let $\alpha$ be a type with a `Primcodable` encoding. This consists of an encoding into $\mathbb N$ and a decoder that recovers each encoded value, with the following condition: decoding a natural number and then encoding the optional result (a value or a failure) is primitive recursive.

Suppose $p$ is a computable predicate on $\alpha$, meaning that it has a computable Boolean test for truth. Then the predicate $a\mapsto\neg p(a)$ on $\alpha$ is computable.

## Sources

Mathlib, [`ComputablePred.not`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/RE.lean#L201-L203 "ComputablePred.not"), with the definitions of [`Primcodable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Primrec/Basic.lean#L131-L132 "Primcodable") and [`ComputablePred`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/RE.lean#L128-L130 "ComputablePred").
