# Partial codirectness with a deterministic context-free suffix filter is Σ⁰₁-complete

An input instance specifies the finite alphabets $\Sigma,\Gamma$, two word morphisms $u,v:\Sigma^*\to\Gamma^*$, a regular language $R\subseteq\Sigma^*$ given by a finite automaton, and a deterministic context-free language $R'\subseteq\Sigma^*$ given by a deterministic pushdown automaton.

The question is whether there is a word $\sigma\in R$ such that $u(\sigma)\sqsubseteq v(\sigma)$ and, for every suffix $\tau$ of $\sigma$ **that belongs to $R'$**, $u(\tau)\sqsubseteq v(\tau)$. Here $\sqsubseteq$ is scattered subword embedding. The whole-word test is required even if $\sigma\notin R'$.

The set of yes-instances is $\Sigma^0_1$-complete: it is in $\Sigma^0_1$, and every $\Sigma^0_1$ set many-one reduces to it by a total computable function.

## Depends on

- [The regular Post embedding problem](regular-post-embedding.md)
- [Deterministic pushdown automaton](../../context-free-languages/grammars-and-pushdown-automata/deterministic-context-free-languages/is-deterministic.md)
- [Deterministic context-free language](../../context-free-languages/grammars-and-pushdown-automata/deterministic-context-free-languages/is-deterministic-context-free.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Computable many-one reductions](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [The triple grammar constructed from a finite pushdown automaton](../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata-and-context-free-grammars/pda-grammar.md)
- [The triple grammar generates the language accepted by the automaton](../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata-and-context-free-grammars/pda-grammar-language.md)
- [Deciding membership of a word in the supplied grammar](../../decision-procedures/emptiness-of-context-free-grammars/tm2-decidable-mem-language.md)
- [The finite Post correspondence problem is Σ⁰₁-complete](finite-pcp-sigma01-complete.md)
- [A two-marker reduction from PCP to partial codirectness](pcp-to-partial-codirect-post-embedding.md)

## Sources

- P. Karandikar and Ph. Schnoebelen, [“Generalized Post Embedding Problems”](https://doi.org/10.1007/s00224-014-9561-9), *Theory of Computing Systems* 56 (2015), 697–716. [arXiv:1109.1691v4](https://arxiv.org/abs/1109.1691v4), §4, Definition 4 (suffix condition); §7, Theorem 18 (deterministic context-free case) and Lemma 19.
