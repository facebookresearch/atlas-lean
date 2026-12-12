# Turing-machine upper-bound argument for language comparison

The upper-bound step for comparing Petri-net languages uses the corresponding inclusion and equality tests for Turing machines reading infinite words. The relevant machines are nondeterministic: membership of a word means the existence of an accepting run, not acceptance by every run.

## Expansion

To expand this step, specify the effective Turing-machine and run encodings, the conditions on an accepting infinite computation, and how the blind-counter machine is represented. Track the upper bound for each comparison: inclusion quantifies universally over an input and a proposed accepting run of the first machine, then existentially over a run of the second; equality compares both directions. The source invokes these upper bounds, not a Turing-machine lower bound.

## Depends on

- [Analytical hierarchy and computable injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Real-time Büchi automata with blind counters](real-time-buchi-blind-counter-automata.md)
- [Büchi acceptance condition](../../emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

None.

## Sources

- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), Theorem 6.1, first sentence of the proof (citing [57] and [55]).
- O. Finkel, “Highly Undecidable Problems for Infinite Computations,” *RAIRO – Theoretical Informatics and Applications* 43(2), 339–364 (2009), [journal](https://doi.org/10.1051/ita/2009001), [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1), §3, Definitions 3.1–3.3 (infinite Turing computations) and the proof of Theorem 3.15 (the accepting-run formula for one-counter automata).
