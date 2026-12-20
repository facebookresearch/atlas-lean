# Finite-variable three-CNF formulas and their bit code

A finite-variable three-CNF formula consists of a natural number $n$ and a [CNF formula](../../../Logic/propositional-logic/conjunctive-normal-form/cnf.md) whose literals have variable indices in $[n]$ and whose clauses each have exactly three literal slots. Repeated variables and repeated literals are allowed. It is [satisfiable](../../../Logic/propositional-logic/conjunctive-normal-form/cnfsat.md) when an assignment $[n]\to\{0,1\}$ makes every clause true. When $n=0$, only the empty clause list is possible, and it is satisfiable.

Its bit code serializes the natural-number list consisting of $n$, the number of clauses, and then, in clause and literal order, each literal's variable index followed by $1$ for a positive literal or $0$ for a negative literal. Every natural number $r$ in this list uses the same self-delimiting unary block as the [explicit unique-game bit code](explicit-nonempty-unique-game-bit-code.md): $r$ copies of $1$ followed by $0$. The formula code is the concatenation of these blocks.

## Depends on

- [CNF formula](../../../Logic/propositional-logic/conjunctive-normal-form/cnf.md)
- [Satisfiability of a CNF formula](../../../Logic/propositional-logic/conjunctive-normal-form/cnfsat.md)
- [Explicit nonempty unique games and their bit code](explicit-nonempty-unique-game-bit-code.md)

## Proof depends on

None.

## Sources

- Fixed target-formula and satisfiability definitions at openai/math commit `3344da59991ed94f9ba711217b29c1d760badfa6`: [`Target.Literal`, `Target.Clause`, `Target.Formula`, and `Target.Formula.Satisfiable`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Foundations/PinskerLemmas.lean#L490-L513).
- Fixed self-delimiting unary natural-number code at the same commit: [`encodeWord` and `encodeWords`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Model.lean#L145-L153).
- Fixed target bit-code definition at the same commit: [`literalWords`, `clauseWords`, `formulaWords`, and `formulaBits`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/UniqueGames/Machines/MachineSubroutineLemmas.lean#L363-L375).
