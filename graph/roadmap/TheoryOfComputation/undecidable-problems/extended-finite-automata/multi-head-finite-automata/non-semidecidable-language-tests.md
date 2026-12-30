# Language tests for multi-head finite automata are not semi-decidable

Fix an integer $k \ge 2$ and one of the four classes of $k$-head finite
automata: one-way deterministic or nondeterministic, or two-way deterministic
or nondeterministic. Inputs are finite descriptions of automata in that class.
Write $L(B)$ for the language accepted by $B$ over its input alphabet $A$.

Each of the following questions is not semi-decidable: there is no algorithm
that halts exactly on the yes instances of that question.

- For one automaton $B$, is $L(B)$ empty? Is it finite? Is it infinite?
  Is it all of $A^*$?
- Is $L(B)$ regular (accepted by an ordinary finite automaton)? Is it context-free?
- For two automata $B$ and $C$ over the same alphabet, is $L(B) \subseteq L(C)$?
  Is $L(B)=L(C)$?

## Depends on

- [Multi-head finite automata](multi-head-finite-automata.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Context-free languages](../../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)

## Proof depends on

- [Two one-way heads recognize valid accepting computations](two-head-automaton-for-valid-computations.md)
- [When the language of valid accepting computations is context-free](context-free-valid-computations.md)
- [The halting problem is not co-recognizable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-co-recognizable-halting.md)
- [Recognizability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)
- [Finite languages are regular](../../../automata-and-formal-languages/regular-languages-and-finite-automata/finite-languages/of-finite.md)
- [Regular languages over a finite alphabet are context-free](../../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/is-context-free.md)

## Sources

- M. Holzer, M. Kutrib and A. Malcher, [*Multi-Head Finite Automata: Characterizations, Concepts and Open Problems*](https://arxiv.org/pdf/0906.3051v1), EPTCS 1 (2009), 93–107, pp. 94–95, Definition 1 and the conventions following it, and p. 99, Theorem 15.
