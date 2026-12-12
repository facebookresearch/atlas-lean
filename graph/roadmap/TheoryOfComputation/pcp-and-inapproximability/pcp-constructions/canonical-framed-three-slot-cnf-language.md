# Canonical framed three-slot CNF language

A literal is a natural-number variable name together with a sign bit, with `true` meaning positive. It evaluates under an assignment $a : \mathbb N \to \{0,1\}$ to $a(x)$ when positive and to its negation otherwise. A clause is exactly three literals, a formula is a finite list of clauses, and a formula is satisfiable when one assignment makes every clause true.

A variable name is encoded by its canonical binary digits in least-significant-digit-first order: each digit $b$ is framed as the two bits $1b$, and a final $0$ ends the name. Decoding rejects a digit list unless it is exactly the canonical digit list of the natural number it represents. A literal begins with its sign bit, followed by its framed name. A clause consists of three consecutive literals. A formula begins each clause with $1$ and ends its clause list with $0$; decoding rejects an incomplete clause, a noncanonical name, a missing list terminator, or any trailing bits.

The canonical framed three-slot CNF language is the set of raw binary words that decode to a satisfiable formula in this sense. Thus membership in the bit language is exactly satisfiability of the decoded native three-slot formula, while every malformed word is outside the language.

## Depends on

Nothing named yet.

## Proof depends on

Nothing named yet.

## Sources

- Fixed binary-formula and decoder specification at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [`Literal`, `Clause`, `Formula`, `decodeFormula`, and `BinaryLanguage.language`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniqueGamesTheorem.lean#L39-L122).
