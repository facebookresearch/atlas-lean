# Deterministic realizability of nondeterministic set automaton languages is not semi-decidable

No algorithm on descriptions of nondeterministic set automata $A$ halts and answers yes exactly when $L(A)$ belongs to $\mathsf{DSA}$. The witness would be a deterministic set automaton over the input alphabet of $A$ accepting the same language. It need not share the states, work alphabet or transitions of $A$: the property is about the language, not whether $A$ itself is deterministic.

## Depends on

- [Set automata](set-automata.md)
- [Languages accepted by deterministic set automata](deterministic-set-languages.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Proof reductions for regularity and deterministic realizability](language-class-reductions.md)

## Sources

- M. Kutrib, A. Malcher and M. Wendlandt, [“Set automata”](https://doi.org/10.1142/S0129054116400062), *International Journal of Foundations of Computer Science* 27(2) (2016), 187–214.
- A. A. Rubtsov and M. N. Vyalyi, “On computational complexity of set automata”, *Information and Computation* 281 (2021), 104797; [arXiv:1704.03730v2, §1.1, Theorem 3](https://arxiv.org/pdf/1704.03730v2#page=3), restating Kutrib, Malcher and Wendlandt.
- M. Kutrib, A. Malcher and M. Wendlandt, “Deterministic set automata”, *Developments in Language Theory*, LNCS 8633 (2014), 303–314; [authors’ report 1402, Definition 1 and the ensuing definition of the accepted language](https://www.informatik.uni-giessen.de/reports/Report1402.pdf).
