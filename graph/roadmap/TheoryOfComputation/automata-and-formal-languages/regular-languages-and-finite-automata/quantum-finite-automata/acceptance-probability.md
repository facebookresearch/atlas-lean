# Acceptance probabilities of one-way quantum finite automata

For a finite alphabet
`α` and finite, nonempty basis `Q`, an automaton starts at `|initial⟩` and reads the left
end-marker, the input symbols in order, and the right end-marker. Its acceptance function
`f_M` takes values in `[0, 1]` and equals `acceptanceWeight` on every word.

`Dynamics.measureOnce` is the Moore–Crutchfield model: all transitions are unitary and
the final Born weight on `accepting` is the acceptance probability.
`Dynamics.measureMany` is the Kondacs–Watrous model: each unitary is followed by the
projective measurement into accepting, rejecting and non-halting subspaces. Acceptance
and rejection halt immediately, only the non-halting branch continues, and any such branch
left after the right end-marker rejects. `Dynamics.mixed` permits CPTP superoperators on
density operators, followed by final standard-basis measurement.

`RecognizesWithBoundedError` requires some `0 ≤ ε < 1/2`, uniformly over all words, with
`f_M(w) ≥ 1 - ε` on the language and `f_M(w) ≤ ε` off it. Finiteness of the input alphabet,
normalization of quantum states, nonnegativity of the error, and the final rejection
convention for the measure-many model follow the source.

## Sources

- A. Ambainis and A. Yakaryılmaz, "Automata and quantum computing", in J.-É. Pin (ed.), *Handbook of Automata Theory*, EMS Press, 2021; https://arxiv.org/abs/1507.01988, Section 4 (before Section 4.1), models (1), (2), and (5), and the acceptance criteria.
