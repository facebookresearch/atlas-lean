# Büchi automata for a fragment of linear temporal logic

Büchi automata for a fragment of linear temporal logic, and safety automata for the general safety fragment of LTL.

- [Propositional formulas](prop-formula.md)
- [Evaluating a propositional formula at a letter](eval.md)
- [Propositional formulas as LTL formulas](to-ltl.md)
- [Propositional formulas are evaluated at the first letter](satisfies-to-ltl.md)
- [Propositional formulas are evaluated at the current letter](satisfies-at-to-ltl.md)

## The `always` automaton

- [One-state Büchi automaton for always φ](always-na.md)
- [The always automaton recognizes G φ](language-always-na.md)

## The `G F` / `F G` automata

- [The infinitely-often automaton recognizes G F φ](language-always-eventually.md)
- [The eventually-always automaton recognizes F G φ](language-eventually-always.md)

## The propositional automaton

- [Büchi automaton for a propositional formula](prop-na.md)
- [The propositional automaton recognizes φ](language-prop-na.md)

## The shift automaton

- [The shift of a Büchi automaton](shift-buchi.md)
- [The shift automaton reads the tail](language-shift-buchi.md)

## The safety fragment

- [The restricted safety fragment of LTL](safety.md)
- [Safety formulas as LTL formulas](to-ltl-2.md)
- [Büchi automata for the restricted safety fragment](exists-buchi-of-safety.md)
- [Safety automata for the general safety fragment](safety-automaton-wanted.md)

## Related topics

- [Model checking for linear temporal logic](../model-checking-and-infinite-state-verification/model-checking-for-linear-temporal-logic/README.md): the translation of every LTL formula, not only this fragment, into a Büchi automaton with at most $4^{|\varphi|}$ states, by a truth-annotation tableau.
