# Weighted automata over zero-sum-free semirings

Weighted automata with nonnegative or, more generally, zero-sum-free weights, and the undecidability of their big-O, boundedness and universal support problems.

- [Boundedness of weighted automata over the nonnegative rationals is undecidable](boundedness-of-weighted-automata-over-nonnegative.md)
- [Universal support of weighted automata over a zero-sum-free commutative semiring is undecidable](universal-support-over-zero-sum-free-semirings.md)

## The big-O problem

- [Non-negative rational weighted automata and word weights](nonnegative-rational-weighted-automaton.md)
- [Labeled Markov chains on finite words](labeled-markov-chain-on-finite-words.md)
- [The big-O relation on word weights](big-o-relation-on-word-weights.md)
- [The ratio variation function of a labeled Markov chain](ratio-variation-of-trace-distributions.md)
- [Ratio variation as a supremum over individual words](ratio-variation-over-individual-words.md)
- [Finite ratio variation is equivalent to big-O](finite-ratio-variation-iff-big-o.md)
- [The labeled Markov chain for the cut-point emptiness reduction](cut-point-reduction-chain.md)
- [The weight ratio for repeated accepting blocks](repeated-block-weight-ratio.md)
- [The branch weight bound for an empty cut-point language](empty-cut-point-branch-bound.md)
- [Cut-point emptiness distinguishes bounded from infinite ratio variation](empty-versus-unbounded-ratio.md)
- [The finite ratio gap for cut-point emptiness](finite-ratio-gap-for-cut-point-emptiness.md)
- [Distinguishing bounded from infinite ratio variation is undecidable](bounded-versus-infinite-ratio-is-undecidable.md)
- [The big-O problem is undecidable even for labeled Markov chains](undecidability-of-big-o-for-labeled-markov-chains.md)

The reduction distinguishes cut-point emptiness using $s$ and $s'$. The comparison with $s''$ instead gives a finite gap. Chistikov, Kiefer, Murawski and Purser use that gap for their threshold and approximation results: even under the promise of boundedness, the strict and non-strict threshold problems are undecidable, and the additive and multiplicative approximation tasks are recursively unsolvable, for both the asymmetric and symmetric variants.

The same paper relates the problem to differential privacy. Given a symmetric relation $R$ on starting states, a labeled Markov chain is $\varepsilon$-differentially private with respect to $R$ for some $\varepsilon\ge 0$ if and only if $r(s,s')<\infty$ for every $(s,s')\in R$. For unambiguous weighted automata the big-O problem is solvable in polynomial time; over a one-letter alphabet it is coNP-complete.

## Sources

- D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, [“The Big-O Problem”](https://arxiv.org/pdf/2007.07694v6), *Logical Methods in Computer Science* 18(1):40 (2022), §1 (pp. 40:3–40:4), Theorem 4.2 and Properties 4.3 (p. 40:9), and §4.1 (p. 40:10). The definitions and statements in the linked big-O pages are adapted from the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) journal version.
