# Every word-hyperbolic group has a Dehn presentation on any non-empty finite generating set

Let $G$ be a word-hyperbolic group and let $S$ be a non-empty finite generating set of $G$. Then there is a Dehn presentation $(u_j,v_j)_{j=1}^n$ on $S$ such that the inclusion of $S$ induces an isomorphism $\langle S\mid u_jv_j^{-1}\ (j=1,\dots,n)\rangle\cong G$.

**Remark (not part of the statement).** The empty generating set of the trivial group admits no Dehn presentation, since the only word over the empty alphabet is the empty word; Löh's statement leaves this case implicit.

## Depends on

- [Word-hyperbolic groups](is-hyperbolic.md)
- [Dehn presentation](dehn-presentation.md)
- [Isomorphism of groups](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the presented group being isomorphic to $G$

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

Separate the short-cut lemma for cycles in a $\delta$-hyperbolic Cayley graph (Löh, Lemma 6.4.8: every cycle of positive length has a non-geodesic subpath of length at most $8\delta$), local geodesics in hyperbolic spaces (Löh, Lemma 6.4.10), and the choice of the pairs as all $(u,v)$ with $|u|\le\lceil8\delta\rceil+2$ and $v$ a geodesic word, shorter than $u$, representing the same element.

## Background

- [Hyperbolic groups have solvable word problem](word-problem-solvable-of-is-hyperbolic.md): the word problem of hyperbolic groups, a consequence with Dehn's algorithm.
- [Hyperbolic groups are finitely presented](is-finitely-presented-of-is-hyperbolic.md): finite presentability, another consequence.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Theorem 6.4.7 with Lemmas 6.4.8 and 6.4.10.
