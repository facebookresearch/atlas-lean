# Σₙ and Πₙ are closed under like quantifiers, conjunction and disjunction

Let $\langle x, y \rangle$ be the pairing bijection $\mathbb{N}^2 \to \mathbb{N}$ of the pages on [$\Sigma_n$](is-sigma.md) and [$\Pi_n$](is-pi.md).

1. For $n \ge 1$ and a predicate $Q$ on $\mathbb{N}$: if $Q$ is in $\Sigma_n$, then the predicate $x \mapsto \exists y\, Q(\langle x, y \rangle)$ is in $\Sigma_n$; if $Q$ is in $\Pi_n$, then $x \mapsto \forall y\, Q(\langle x, y \rangle)$ is in $\Pi_n$.
2. For every $n$, if predicates $P$ and $Q$ on $\mathbb{N}$ are both in $\Sigma_n$, then $P \wedge Q$ and $P \vee Q$ are in $\Sigma_n$, and the same holds for $\Pi_n$.

## Depends on

- [The arithmetical class $\Sigma_n$](is-sigma.md)
- [The arithmetical class $\Pi_n$](is-pi.md)

## Proof depends on

- [The hierarchy is closed under computable precomposition](comp-closure.md): the reindexing through the pairing function that merges two like quantifiers into one.
- [The pairing function is computable](computable-pair.md)
- [The first projection of the pairing function is computable](computable-unpair-fst.md)
- [The second projection of the pairing function is computable](computable-unpair-snd.md)
- [Computable predicates are closed under conjunction](../../computability/decidable-and-recognizable-predicates/and.md): the case $n = 0$ of part 2, and the base of the induction for higher $n$.
- [Computable predicates are closed under disjunction](../../computability/decidable-and-recognizable-predicates/or.md): likewise for disjunction.

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 38, Propositions 38.3 and 38.4, p. 100. The page states Proposition 38.3 for $n \ge 1$: for $n = 0$ it would make $\exists y\, B(x, y)$ computable for every computable $B$.
