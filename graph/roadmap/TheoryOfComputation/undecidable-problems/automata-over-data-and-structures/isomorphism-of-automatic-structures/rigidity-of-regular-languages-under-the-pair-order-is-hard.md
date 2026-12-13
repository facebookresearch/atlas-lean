# Rigidity of a regular language under the pair order is Π⁰₁-hard

For the fixed order on pairs of words, deciding whether a given regular language is rigid is as hard as the Π⁰₁ sets.

**Theorem.** Order $\{0,1\}$ by $0 < 1$ and let $\le^2_{\mathrm{lex}}$ be the order of [lexicographic orders on words and on convolutions](lexicographic-orders-on-words-and-convolutions.md) on $\{0,1\}^+ \otimes \{0,1\}^+$. A regular language is given by a finite automaton accepting it, and hardness is with respect to many-one reducibility.

1. The set of regular languages $L \subseteq \{0,1\}^+ \otimes \{0,1\}^+$ such that $(L; \le^2_{\mathrm{lex}})$ is rigid, and the set of those for which it is rigid and scattered, are [$\Pi^0_1$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)-hard.
2. The set of regular languages $L$ such that $(L; \le^2_{\mathrm{lex}})$ is automatically rigid, and the set of those for which it is automatically rigid and scattered, are $\Pi^0_1$-hard.

The order is fixed: only the language varies. The proof reduces the $\Pi^0_1$-complete set of pairs of polynomials that never agree, by sending $p, q$ to the regular language presenting the order built from them.

## Depends on

- [Scattered, rigid and automatically rigid linear orders](scattered-rigid-and-automatically-rigid-linear-orders.md)
- [Automatic structure](automatic-structure.md)
- [Lexicographic orders on words and on convolutions](lexicographic-orders-on-words-and-convolutions.md)
- [Arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [The order built from two polynomials is rigid exactly when they never agree](rigidity-of-the-order-built-from-two-polynomials.md)
- [The order built from two polynomials has a regular presentation](regular-presentation-of-the-order-built-from-two-polynomials.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

The set of pairs of polynomials in $\mathbb{N}[\bar x]$ that never agree is $\Pi^0_1$-complete, which the source takes from its reference [26], Matiyasevich's book on Hilbert's tenth problem; that is the set the reduction starts from.

## Sources

- D. Kuske, "Isomorphisms of scattered automatic linear orders", in *Computer Science Logic (CSL 2012)*, LIPIcs vol. 16, pp. 455–469, Schloss Dagstuhl, 2012, doi:[10.4230/LIPIcs.CSL.2012.455](https://doi.org/10.4230/LIPIcs.CSL.2012.455); the refereed conference version, read in the open copy on DROPS, whose numbering is used. It also appeared as *Theoretical Computer Science* 533:46–63, 2014, doi:[10.1016/j.tcs.2014.03.022](https://doi.org/10.1016/j.tcs.2014.03.022), whose text is paywalled and was not checked: Theorem 5, and the $\Pi^0_1$-completeness of the set of pairs of polynomials that never agree, which it takes from its reference [26].
- The same work, read in [arXiv:1204.5653v1](https://arxiv.org/abs/1204.5653v1), whose numbering differs: its Lemma 1 and Lemma 2 are the conference version's Lemma 3 and Lemma 4, its Theorem 2 and Corollary 1 are Theorem 5 and Corollary 6, its Theorem 1 is Corollary 2, and its references [21] and [25] are [22] and [26]: the proof of Theorem 2, which the conference version omits.
