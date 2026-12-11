# Recognizing invalid computations with a set automaton

Rubtsov and Vyalyi identify recognition of invalid Turing machine computations by a nondeterministic set automaton as the ingredient in the undecidability proofs. The input to the automaton is a *word*, not a run supplied together with evidence that it is well formed.

Specify the computation alphabet and encoding in the construction of Kutrib, Malcher and Wendlandt. Give the effective construction of the set automaton from the Turing machine and establish both parts of its specification: every word that is not the code of an accepting computation is accepted, and no code of an accepting computation is accepted. The former includes malformed words as well as well-formed sequences with a wrong endpoint or an illegal step.

## Depends on

- [Set automata](set-automata.md)
- [Accepting computation histories](accepting-computation-histories.md)

## Proof depends on

None.

## Sources

- M. Kutrib, A. Malcher and M. Wendlandt, [“Set automata”](https://doi.org/10.1142/S0129054116400062), *International Journal of Foundations of Computer Science* 27(2) (2016), 187–214.
- A. A. Rubtsov and M. N. Vyalyi, “On computational complexity of set automata”, *Information and Computation* 281 (2021), 104797; [arXiv:1704.03730v2, §1.1, p. 3](https://arxiv.org/pdf/1704.03730v2#page=3), the sentence immediately before Theorem 3.
- M. Sipser, *Introduction to the Theory of Computation*, 2nd ed., Thomson Course Technology, §5.1, Definition 5.5 (the conditions on an accepting history).
