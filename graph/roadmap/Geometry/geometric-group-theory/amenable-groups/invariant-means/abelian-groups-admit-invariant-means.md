# Abelian groups admit left-invariant means

Every abelian group admits a left-invariant mean.

**Example (not part of the statement).** For $\mathbb{Z}$, if $\omega$ is a non-principal ultrafilter on $\mathbb{N}$, then $m(f)=\lim_{n\to\omega}\frac1{2n+1}\sum_{x=-n}^nf(x)$ is one, because the intervals $\{-n,\dots,n\}$ are almost invariant under translation.

## Depends on

- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [Left-invariant mean on a group](../left-invariant-mean.md)

Further prerequisites to separate are described under Expansion.

## Expansion

Separate the case of $\mathbb{Z}$, where the intervals $\{-n,\dots,n\}$ form a Følner sequence and Mathlib's [`IsFoelner.amenable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/FoelnerFilter.lean#L196 "IsFoelner.amenable") gives an invariant finitely additive probability measure (Löh gives the ultrafilter construction in full); the bridge from such a measure to a mean; its extension to finitely generated abelian groups through Følner sets; and the general case via the Markov–Kakutani fixed point theorem or a limit over finitely generated subgroups.

## Sources

- Clara Löh, *Group Cohomology*, lecture notes, Universität Regensburg, summer semester 2019 (version of July 30, 2019), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), Example 2.1.13.
