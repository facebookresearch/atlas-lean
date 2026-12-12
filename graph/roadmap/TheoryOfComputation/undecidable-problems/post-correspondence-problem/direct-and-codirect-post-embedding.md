# Simultaneously direct and codirect Post embedding is Σ⁰₁-complete

An input instance specifies the finite alphabets $\Sigma,\Gamma$, two word morphisms $u,v:\Sigma^*\to\Gamma^*$, and a regular language $R\subseteq\Sigma^*$ given by a finite automaton. A solution is a word $\sigma\in R$ such that **for every** decomposition $\sigma=\tau\tau'$ one has

$$
u(\tau)\sqsubseteq v(\tau)\quad\text{and}\quad u(\tau')\sqsubseteq v(\tau').
$$

Here $\sqsubseteq$ is scattered subword embedding. Both tests concern the same word $\sigma$ and apply at every cut, including the cuts with an empty prefix or suffix. There is no filter choosing the cuts.

The problem of whether such a solution exists is $\Sigma^0_1$-complete: the set of codes of yes-instances belongs to $\Sigma^0_1$, and every $\Sigma^0_1$ set of natural numbers many-one reduces to it by a total computable function.

## Depends on

- [The regular Post embedding problem](regular-post-embedding.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Computable many-one reductions](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Regular-to-regular reachability in length-preserving semi-Thue systems is Σ⁰₁-complete](length-preserving-regular-reachability.md)
- [Encoding a length-preserving derivation by a direct and codirect solution](regular-reachability-to-post-embedding.md)

## Sources

- P. Karandikar and Ph. Schnoebelen, [“Generalized Post Embedding Problems”](https://doi.org/10.1007/s00224-014-9561-9), *Theory of Computing Systems* 56 (2015), 697–716. [arXiv:1109.1691v4](https://arxiv.org/abs/1109.1691v4), §7, “Combining directness and codirectness”, Theorem 20.
