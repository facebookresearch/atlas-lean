# One-way quantum finite automata

Start with the [automaton data](one-way-qfa.md): a finite input alphabet, a finite state basis
with a specified initial basis state, an accepting set, and a choice of dynamics. The
[marked input](marked-word.md) puts a left marker before the word and a distinct right marker
after it; both markers have their own transitions.

The [dynamics](dynamics.md) distinguish the Moore–Crutchfield (measure-once), Kondacs–Watrous
(measure-many), and mixed-state channel models. See [acceptance weight](acceptance-weight.md)
for the final measurement in the measure-once and mixed-state models, and
[measure-many weight](measure-many-weight.md) for the measurement after each step and the
contribution of each accepting branch. [Bounded-error recognition](recognizes-with-bounded-error.md)
uses one error bound over all input words. The separate
[acceptance-probability statement](acceptance-probability.md) records the requested Lean
result that these weights define a probability-valued function with the same recognition
criterion.

For the two-state rotation example and its acceptance formula, see
[regular languages and bounded-error quantum automata](bounded-error-quantum-finite-automata-recognize-regular-languages.md).
The [succinctness construction](quantum-finite-automata-can-be-exponentially-smaller.md)
combines several such rotations.

## Sources

- A. Ambainis and A. Yakaryılmaz, [Automata and quantum computing](https://arxiv.org/abs/1507.01988v2), in J.-É. Pin (ed.), *Handbook of Automata Theory*, EMS Press, 2021; §4 before §4.1, models (1), (2), and (5), the acceptance criteria, and the example accompanying Lemma 4.1.
