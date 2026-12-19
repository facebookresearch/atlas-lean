# Canonical framed three-slot CNF language

A source formula is a [CNF formula](../../../Logic/propositional-logic/conjunctive-normal-form/cnf.md) in which every clause has exactly three literals. Its variables are named by natural numbers, and it is [satisfiable](../../../Logic/propositional-logic/conjunctive-normal-form/cnfsat.md) in the usual sense.

The canonical raw-word code starts each literal with a sign bit, with $1$ meaning positive and $0$ meaning negative, followed by the variable name's [prefix-free natural-number code](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/encode-nat-prefix.md). A clause is three consecutive literals. Each clause begins with a continuation bit $1$, and a final $0$ ends the clause list. Decoding uses the [canonical natural-number decoder](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/decode-nat-prefix.md) and rejects an incomplete clause, a noncanonical name, a missing list terminator, or trailing bits.

The canonical digit list of variable $0$ is empty, so its name code is the single bit $0$; the last payload bit of every nonzero canonical name is $1$. The empty clause list is satisfiable, so the one-bit word $0$ belongs to the language.

The canonical framed three-slot CNF language is the set of raw binary words that decode to a satisfiable source formula. This sign-first, fixed-three-literal framing differs from the existing [name-then-sign literal code](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/encode-lit.md), [length-prefixed clause code](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/encode-clause.md), and [length-prefixed formula code](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/encode-cnf.md).

## Depends on

- [CNF formula](../../../Logic/propositional-logic/conjunctive-normal-form/cnf.md)
- [Satisfiability of a CNF formula](../../../Logic/propositional-logic/conjunctive-normal-form/cnfsat.md)
- [Prefix-free code of a natural number](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/encode-nat-prefix.md)
- [Decoding a prefix-coded natural number](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/decode-nat-prefix.md)

## Proof depends on

None.

## Sources

- Fixed binary-formula and decoder specification at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [`Literal`, `Clause`, `Formula`, `decodeFormula`, and `BinaryLanguage.language`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.lean#L39-L122).
