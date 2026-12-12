# Language-boundedness of one-counter automata is undecidable

Let $A$ be a [one-counter automaton](../../../../undecidable-problems/extended-finite-automata/regular-separability-of-one-counter-automata/one-counter-automata-and-one-counter-nets.md) over a finite alphabet $\Omega$ whose initial and final counter values are both $0$, such that $L(A)=\Omega^*$. The automaton is *language-bounded* if there is $k\in\mathbb N$ such that every word in $\Omega^*$ has an accepting run of $A$ whose counter never exceeds $k$.

No algorithm decides whether such an automaton is language-bounded.

## Depends on

- [One-counter automata and one-counter nets](../../../../undecidable-problems/extended-finite-automata/regular-separability-of-one-counter-automata/one-counter-automata-and-one-counter-nets.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Boundedness of multi-counter Minsky machines is undecidable](boundedness-of-multi-counter-minsky-machines-is-undecidable.md)

## Proof sketch

From a multi-counter Minsky machine $M$, construct an OCA $A$ that reads finite sequences of transitions of $M$. At the start of a run, $A$ chooses one counter of $M$ and simulates that counter. If the sequence is invalid because a decrement is attempted at zero or a zero test is made when the chosen counter is nonzero, $A$ detects the error, empties its counter and accepts. If the simulation remains valid, it accepts with empty counter at the end.

When $M$ is bounded by $k$, every valid computation is simulated below $k$, while an invalid sequence has a first erroneous counter whose simulation accepts below $k$. Conversely, if $M$ is unbounded, it may be arranged that for every $k$ there is a computation in which every counter exceeds $k$; on the word encoding that computation, every accepting run of $A$ exceeds $k$. Thus $A$ is language-bounded exactly when $M$ is bounded.

## Sources

- S. Bose, S. N. Krishna, A. Muscholl, V. Penelle and G. Puppis, “On Synthesis of Resynchronizers for Transducers”, in *44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019)*, LIPIcs 138, paper 69, pp. 69:1–69:14, 2019, doi:[10.4230/LIPIcs.MFCS.2019.69](https://doi.org/10.4230/LIPIcs.MFCS.2019.69): p. 69:11, the definition of language-boundedness and Theorem 10. The full reduction is the proof of Theorem 13 in the extended version, arXiv:1906.08688v2.
