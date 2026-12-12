# Universality of nondeterministic set automata is not semi-decidable

No algorithm, given a finite description of a nondeterministic set automaton $A$ with input alphabet $\Sigma$, halts and answers yes exactly when $L(A)=\Sigma^*$. Here $L(A)$ consists of the words having an accepting run; universality includes the empty word.

## Proof idea

The invalid-computation argument turns absence of an accepting computation into universality. If the Turing machine has no accepting computation on any input, every word is invalid. If it has one, the word encoding that computation is missing. Thus the constructed automaton is universal exactly when the Turing machine’s accepted language is empty. A semi-decision procedure for universality would recognize $E_{\mathrm{TM}}$, not merely test whether a proposed history is valid.

## Depends on

- [Set automata](set-automata.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Recognizing invalid computations with a set automaton](recognizing-invalid-computations.md)
- [Emptiness of a Turing machine’s accepted language is not recognizable](emptiness-of-turing-machine-languages.md)
- [Recognizability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)

## Sources

- M. Kutrib, A. Malcher and M. Wendlandt, [“Set automata”](https://doi.org/10.1142/S0129054116400062), *International Journal of Foundations of Computer Science* 27(2) (2016), 187–214.
- A. A. Rubtsov and M. N. Vyalyi, “On computational complexity of set automata”, *Information and Computation* 281 (2021), 104797; [arXiv:1704.03730v2, §1.1, Theorem 3](https://arxiv.org/pdf/1704.03730v2#page=3), restating Kutrib, Malcher and Wendlandt.
- M. Sipser, *Introduction to the Theory of Computation*, 2nd ed., Thomson Course Technology, §5.1 (the computation-history argument) and §5.3 (mapping reductions and recognizability).
