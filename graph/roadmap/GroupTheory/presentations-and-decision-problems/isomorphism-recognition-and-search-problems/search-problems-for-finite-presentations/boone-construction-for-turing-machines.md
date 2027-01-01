# Boone's construction of presentations that encode the halting of a Turing machine

Fix a Turing machine $T$ over the tape alphabet $S$, and let $\Omega(S)$ be the set of words over $S$, the tapes of $T$.

**Theorem (Boone).** An [algorithm](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), uniform in $T$, constructs from $T$ a finite [group](../../../group-basics/group.md) presentation $B(T) = \langle X_T \mid R_T \rangle$, and an algorithm, uniform in $w$, turns each $w \in \Omega(S)$ into a word $\beta(w)$ over $X_T \cup X_T^{-1}$, such that $\beta(w)$ represents the identity of the [group given by](../../finite-generation-and-presentation/generators-and-relations/presented-group.md) $B(T)$ exactly when $T$ halts on $w$.

## Remarks

The source's claims beyond the statement above.

The source notes, without proof, that $B(T)$ is built from free groups by amalgamated free products and HNN extensions and that it is torsion-free (p. 5).

## Depends on

- [Group](../../../group-basics/group.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Dependencies not recorded.

## Expansion

The source states the theorem without proof (p. 5), citing Rotman's book (Lemma 12.7), which was not read here. A good expansion records a proof.

## Sources

- M. Chiodo, *Finding non-trivial elements and splittings in groups*, Journal of Algebra 331 (2011), no. 1, 271–284, doi:[10.1016/j.jalgebra.2010.12.013](https://doi.org/10.1016/j.jalgebra.2010.12.013) (not read; unverified); read in arXiv:1002.2786v3, <https://arxiv.org/abs/1002.2786v3>, by the same author with the same title, whose numbering and pagination are used: Definition 2.1 and Theorem 2.3 with the note after it (p. 5).
- J. J. Rotman, *An introduction to the theory of groups*, 4th edition, Springer, New York, 1995 (not read; unverified): Lemma 12.7.
- W. W. Boone, *The word problem*, Annals of Mathematics 70 (1959), 207–265 (not read; unverified).
