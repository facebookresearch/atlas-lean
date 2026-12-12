# Set automata

Finite automata with a set of words as storage, queried by insert, remove and test operations.

- [Work-tape operation](action.md)
- [Configuration of a set automaton](configuration.md)
- [Operational data of a machine](semantics.md)
- [Reading a transition label](reads.md)
- [Effect of a work-tape operation](performs.md)
- [Initial configuration](initial-configuration.md)
- [Set automata](set-automata.md)

## Decision problems for nondeterministic set automata

Kutrib, Malcher and Wendlandt distinguish six questions about the language of a given machine. None is even semi-decidable: no algorithm accepts exactly the yes-instances. The first four test a language against all words or against another given language. The last two instead ask whether a machine of a specified kind exists.

- [Universality of nondeterministic set automata is not semi-decidable](universality.md)
- [Equivalence with a given regular language is not semi-decidable for nondeterministic set automata](equivalence-with-a-given-regular-language.md)
- [Language equivalence of two nondeterministic set automata is not semi-decidable](language-equivalence.md)
- [Language inclusion for nondeterministic set automata is not semi-decidable](language-inclusion.md)
- [Regularity of nondeterministic set automaton languages is not semi-decidable](regularity.md)
- [Deterministic realizability of nondeterministic set automaton languages is not semi-decidable](deterministic-realizability.md)

Emptiness behaves differently. Rubtsov and Vyalyi show that testing whether a nondeterministic set automaton accepts no word is in polynomial space, and that the emptiness problem for deterministic set automata is PSPACE-complete.

## Definitions and proof ingredients

- [Languages accepted by deterministic set automata](deterministic-set-languages.md)
- [Configurations of a one-tape Turing recognizer](configurations-of-a-turing-recognizer.md)
- [Accepting computation histories](accepting-computation-histories.md)
- [Universal simulation recognizes Turing-machine acceptance](universal-simulation-recognizes-acceptance.md)
- [Nonacceptance by a Turing machine is not recognizable](nonacceptance-by-a-turing-machine.md)
- [Emptiness of a Turing machine’s accepted language is not recognizable](emptiness-of-turing-machine-languages.md)
- [Recognizing invalid computations with a set automaton](recognizing-invalid-computations.md)
- [Proof reductions for regularity and deterministic realizability](language-class-reductions.md)

## Sources

- M. Kutrib, A. Malcher and M. Wendlandt, [“Set automata”](https://doi.org/10.1142/S0129054116400062), *International Journal of Foundations of Computer Science* 27(2) (2016), 187–214.
- A. A. Rubtsov and M. N. Vyalyi, “On computational complexity of set automata”, *Information and Computation* 281 (2021), 104797; [arXiv:1704.03730v2](https://arxiv.org/abs/1704.03730v2), §1.1, Theorem 3 (the six decision problems), and §4, Theorem 17 and Corollary 18 (emptiness).
