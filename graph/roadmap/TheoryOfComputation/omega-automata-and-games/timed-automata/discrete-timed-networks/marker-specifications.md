# Specifications on the marked positions of an execution

A marked-position projection first deletes positions lacking a distinguished proposition $p$ and then restricts each remaining letter to the original propositions. The simulations of asymmetric broadcasts and of clocks use such projections. This page concerns the *specification* transformation, rather than a simulation of network states.

For a finite-word automaton or a finite-trace temporal formula, identify a transformation that tests the required finite projected words. For a Büchi automaton or an infinite-trace temporal formula, identify the transformation that tests the infinite projected words. In each case, specify which input words are admitted: an infinite input may have only finitely many marked positions, and the first input position need not be marked. For temporal formulas the verification must cover the next and until operators, not just atomic propositions. For the infinite-LTL undecidability conclusion of Corollary 4.7(1), identify the source-backed hardness instance and its transfer in the same formalism.

## Depends on

- [Parameterized model checking of local executions](local-model-checking.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Büchi acceptance condition](../../emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), §2.1 (the two operations on words), proof of Theorem 3.11, pp. 27:17–18, and the paragraph following the proof of Lemma 4.4, p. 27:24.
