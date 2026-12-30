# Pairing natural numbers is primitive recursive

The [pairing function](../../../SetTheory/sets-functions-relations/pairing-two-natural-numbers/definition-of-pairing-two-natural-numbers.md)
$P : \mathbb{N} \times \mathbb{N} \to \mathbb{N}$, given by $P(a,b) = b^2 + a$ for $a < b$
and $P(a,b) = a^2 + a + b$ for $a \ge b$, is primitive recursive in its two arguments.

## Sources

- Mathlib, [`Primrec₂.natPair`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Primrec/Basic.lean#L365 "Primrec₂.natPair").
