# Quantum finite automata

One-way finite automata whose state is a quantum superposition, transformed by unitary maps and measured. With bounded error they
recognize only regular languages, some models strictly fewer, but they can be exponentially more succinct than probabilistic or
deterministic automata.

- [One-way quantum finite automata](one-way-quantum-finite-automata.md)
- [Bounded-error quantum finite automata recognize only regular languages](bounded-error-quantum-finite-automata-recognize-regular-languages.md)
- [Quantum finite automata can be exponentially smaller than probabilistic ones](quantum-finite-automata-can-be-exponentially-smaller.md)
- [The mixed modification of the Post correspondence problem is undecidable](mixed-pcp-undecidability.md)
- [Binary words embed into rational unitary matrices of size four](binary-words-rational-unitary-matrices.md)
- [Injectivity of measure-once quantum finite automata is undecidable](injectivity-of-measure-once-quantum-finite-autom.md)
- [Non-strict thresholds for measure-once quantum automata are undecidable](non-strict-thresholds-for-measure-once-quantum.md)
- [Marked Word](marked-word.md)
- [Dynamics](dynamics.md)
- [One Way QFA](one-way-qfa.md)
- [Basis Weight](basis-weight.md)
- [Measure Many Weight](measure-many-weight.md)
- [Acceptance Weight](acceptance-weight.md)
- [Recognizes With Bounded Error](recognizes-with-bounded-error.md)
- [Acceptance probabilities of one-way quantum finite automata](acceptance-probability.md)

## Reachability of quantum automata

Reachability concerns all infinite action paths from an initial subspace,
rather than acceptance of a finite input word. For Boolean conditions on
subspaces, Li and Ying prove undecidability separately for eventual, global,
ultimately-forever, and infinitely-often reachability. The eventual case uses
two-counter machine halting; the other three use quantum hyperplane emptiness.
For formulas without negation, global, ultimately-forever, and infinitely-often
reachability are decidable ([Li and Ying, Theorem 2.2](https://arxiv.org/abs/1401.6249v1));
that decidability result does not cover the eventual case.

- [Quantum automata for reachability](quantum-automaton-for-reachability.md)
- [Universal reachability for quantum automata](universal-quantum-reachability.md)
- [Universal eventual quantum reachability is undecidable](quantum-eventual-reachability-undecidable.md)
- [Universal global quantum reachability is undecidable](quantum-global-reachability-undecidable.md)
- [Universal ultimately-forever quantum reachability is undecidable](quantum-ultimate-reachability-undecidable.md)
- [Universal infinitely-often quantum reachability is undecidable](quantum-recurrence-undecidable.md)
- [Quantum hyperplane emptiness is undecidable](quantum-hyperplane-emptiness-undecidable.md)
