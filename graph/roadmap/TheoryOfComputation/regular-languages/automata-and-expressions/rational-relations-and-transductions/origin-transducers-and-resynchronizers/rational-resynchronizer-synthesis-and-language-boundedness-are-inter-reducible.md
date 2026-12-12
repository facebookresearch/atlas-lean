# Rational-resynchronizer synthesis and one-counter language-boundedness are inter-reducible

Consider two decision problems:

1. given real-time one-way transducers $T_1,T_2$ with unary output alphabet, decide whether there is a rational resynchronizer $R$ such that $T_1\subseteq_o R(T_2)$;
2. given a [one-counter automaton](../../../../undecidable-problems/extended-finite-automata/regular-separability-of-one-counter-automata/one-counter-automata-and-one-counter-nets.md) $A$ over $\Omega$, whose initial and final counter values are both $0$ and whose language is $L(A)=\Omega^*$, decide whether there is $k\in\mathbb N$ such that every word is accepted by a run whose counter never exceeds $k$.

These problems are inter-reducible. In the reduction from one-counter language-boundedness to synthesis, $T_1$ is functional.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Rational relations and transducers](../rational-relations-and-transducers.md)
- [One-counter automata and one-counter nets](../../../../undecidable-problems/extended-finite-automata/regular-separability-of-one-counter-automata/one-counter-automata-and-one-counter-nets.md)

## Proof depends on

- [Bounded-delay resynchronizers suffice for real-time one-way transducers](bounded-delay-resynchronizers-suffice-for-real-time-one-way-transducers.md)

## Proof sketch

From $T_1,T_2$, build an OCA that reads encodings of successful runs of $T_1$, guesses a successful run of $T_2$ on the same input, and records in its counter which partial output is ahead and by how much. On a malformed encoding it resets the counter and accepts every continuation, so malformed words do not obstruct language-boundedness; on a valid encoding it accepts with empty counter. Bounded accepting runs give a bounded-delay resynchronizer, while any rational witness may be replaced by a bounded-delay one.

Conversely, from $A$ construct transducers over the same input alphabet and a unary output alphabet $\{c\}$. The functional transducer $T_1$ outputs one $c$ per input letter. The transducer $T_2$ guesses an accepting run of $A$ and outputs $cc$ on a counter increment, no output on a decrement and $c$ when the counter is unchanged. Because an accepting run starts and ends with counter $0$, the two output words agree. A bound $k$ for $A$ yields a resynchronizer that simulates a counter in $[-k,k]$; in the other direction, bounded-delay sufficiency yields a bound for $A$.

## Sources

- S. Bose, S. N. Krishna, A. Muscholl, V. Penelle and G. Puppis, “On Synthesis of Resynchronizers for Transducers”, in *44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019)*, LIPIcs 138, paper 69, pp. 69:1–69:14, 2019, doi:[10.4230/LIPIcs.MFCS.2019.69](https://doi.org/10.4230/LIPIcs.MFCS.2019.69): Proposition 9 and its proof sketch. The complete reductions are Proposition 12 in the extended version, arXiv:1906.08688v2.
