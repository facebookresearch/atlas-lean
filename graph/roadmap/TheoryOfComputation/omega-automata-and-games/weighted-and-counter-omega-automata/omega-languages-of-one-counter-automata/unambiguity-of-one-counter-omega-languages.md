# Unambiguity of real-time Büchi one-counter ω-languages is Π¹₂-complete

Whether the $\omega$-language of a real-time Büchi one-counter automaton is accepted by some unambiguous such automaton is $\Pi^1_2$-complete.

**Theorem.** The unambiguity problem for [real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md) over $\Omega$ is $\Pi^1_2$-complete: the set of $z$ such that $L(\mathcal C_z)=L(\mathcal C_y)$ for some $\mathcal C_y$ having at most one accepting run on each infinite word is $\Pi^1_2$-complete.

The same holds for context-free $\omega$-languages given by Büchi pushdown automata (Corollary 3.22 of the source).

## Depends on

- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md)
- [$\Pi^1_n$-completeness under injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-complete.md)

## Proof depends on


- [Unambiguity of a real-time Büchi one-counter ω-language lies in Π¹₂](one-counter-language-unambiguity-bound.md)
- [An omitted even-coordinate word gives a non-Borel interleaving section](non-borel-interleaving-section.md)
- [The three padded word codings preserve non-Borelness](counter-word-codings-preserve-non-borel.md)

## Expansion

The membership bound uses the $\Pi^1_1$ test that any two accepting runs on the same word agree, the $\Pi^1_2$ language-equivalence test, and an existential number quantifier for the index of an unambiguous recognizer.

For hardness, the starting problem is $\Pi^1_2$-complete universality for nondeterministic Turing machines on infinite words with $1'$-acceptance. The reduction requires a fixed $\boldsymbol{\Sigma}^1_1$-complete language $L\subseteq\Sigma^\omega$ accepted by a one-counter automaton and an injective computable index map $\theta$ with $L(\mathcal M_{\theta(z)})=(L\otimes\Sigma^\omega)\cup(\Sigma^\omega\otimes L(\mathcal M_z))$. It also requires the effective simulation $H$ that realizes the successive word codings, with words outside each coding image adjoined, as the language of $\mathcal C_{H(\theta(z))}$.

In the universal case, the interleaved union fills $\Sigma^\omega$ and the simulation must yield $\Omega^\omega$. That language has an unambiguous one-state recognizer with an unchanged counter; the particular output automaton need not itself be unambiguous. In the nonuniversal case, fixing an omitted word in the even positions gives the section $L$. The section and coding lemmas give non-Borelness at the language level; the simulation identity is needed to transfer that conclusion to the output automaton. Finally, Finkel and Simonnet’s theorem that a non-Borel context-free $\omega$-language admits no unambiguous Büchi pushdown recognizer rules out an equivalent unambiguous real-time Büchi one-counter automaton.

## Sources

- Olivier Finkel, "Highly Undecidable Problems For Infinite Computations", *RAIRO - Theoretical Informatics and Applications* 43(2), 2009, pp. 339–364, doi:[10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001); read in arXiv:0901.0373v1 ([arXiv](https://arxiv.org/abs/0901.0373v1)), whose numbering is used: Theorem 3.21 and its proof; Corollary 3.22.
