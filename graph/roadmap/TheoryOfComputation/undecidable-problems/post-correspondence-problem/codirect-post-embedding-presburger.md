# Partial codirectness with a Presburger suffix filter is Σ⁰₁-complete

An input instance specifies the finite alphabets $\Sigma,\Gamma$, two word morphisms $u,v:\Sigma^*\to\Gamma^*$, a regular language $R\subseteq\Sigma^*$ given by a finite automaton, and a Presburger formula for a set $S\subseteq\mathbb N^{|\Sigma|}$. The suffix filter is the language of **all** words $\tau$ whose vector of letter counts $\Psi(\tau)$ belongs to $S$; equivalently, $S$ is given as a semilinear set.

The question is whether some $\sigma\in R$ satisfies $u(\sigma)\sqsubseteq v(\sigma)$ and, for every suffix $\tau$ of $\sigma$ with $\Psi(\tau)\in S$, also $u(\tau)\sqsubseteq v(\tau)$. The symbol $\sqsubseteq$ denotes scattered subword embedding; the test on $\sigma$ itself is unconditional.

The set of yes-instances is $\Sigma^0_1$-complete under computable many-one reductions.

## Depends on

- [The regular Post embedding problem](regular-post-embedding.md)
- [Parikh vector of a word](../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/parikh-vector.md)
- [Semilinear set of vectors](../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/is-semilinear.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Computable many-one reductions](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Quantifier elimination decides Presburger formulas at a given vector of letter counts](../../../Logic/first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md)
- [Effective equivalence of semilinear sets and Presburger-definable sets](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/semilinear-sets-are-the-presburger-definable-sets.md)
- [The finite Post correspondence problem is Σ⁰₁-complete](finite-pcp-sigma01-complete.md)
- [A two-marker reduction from PCP to partial codirectness](pcp-to-partial-codirect-post-embedding.md)

## Sources

- P. Karandikar and Ph. Schnoebelen, [“Generalized Post Embedding Problems”](https://doi.org/10.1007/s00224-014-9561-9), *Theory of Computing Systems* 56 (2015), 697–716. [arXiv:1109.1691v4](https://arxiv.org/abs/1109.1691v4), §4, Definition 4 (suffix condition); §7, Theorem 18 (Presburger case) and Lemma 19.
