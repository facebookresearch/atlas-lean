# Every word-hyperbolic group has a Dehn presentation on any non-empty finite generating set

Let $G$ be a word-hyperbolic group and let $S$ be a non-empty finite generating set of $G$. Then there is a Dehn presentation $(u_j,v_j)_{j=1}^n$ on $S$ such that the inclusion of $S$ induces an isomorphism $\langle S\mid u_jv_j^{-1}\ (j=1,\dots,n)\rangle\cong G$.

**Remark (not part of the statement).** The empty generating set of the trivial group admits no Dehn presentation, since the only word over the empty alphabet is the empty word; Löh's statement leaves this case implicit.

## Depends on

- [Word-hyperbolic groups](is-hyperbolic.md)
- [Dehn presentation](dehn-presentation.md)
- [Isomorphism of groups](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the presented group being isomorphic to $G$

## Proof depends on

The prerequisites to separate are described under Expansion.

- [Hyperbolicity does not depend on the finite generating set](is-delta-hyperbolic-of-is-hyperbolic.md)
- [Geodesic triangles in a hyperbolic space are thin](../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/triangles-thin-2.md)

## Expansion

- Define a geodesic triangle in a metric space to be $\delta$-slim if each of its sides lies within distance $\delta$ of the union of the other two (Löh, 2022, Definition 6.2.1).
- Prove that if $G$ is word-hyperbolic, then for every non-empty finite generating set $S$ there is $\delta>0$ such that every geodesic triangle in the geometric realisation of $\mathrm{Cay}(G,S)$ is $\delta$-slim (not covered in Löh, 2022, §6.3).
- Define, for $c>0$, a $c$-local geodesic in a metric space $X$ as a path $\gamma\colon[0,\ell]\to X$ with $d(\gamma(t),\gamma(t'))=|t-t'|$ whenever $|t-t'|\le c$ (Löh, 2022, Lemma 6.4.10).
- Prove that if every geodesic triangle in a geodesic space $X$ is $\delta$-slim and $c>8\delta$, then every $c$-local geodesic in $X$ lies within distance $2\delta$ of every geodesic with the same endpoints (stated without proof in Löh, 2022, Lemma 6.4.10).
- Prove that if every geodesic triangle in the geometric realisation of $\mathrm{Cay}(G,S)$ is $\delta$-slim with $\delta>0$, then the realisation $\gamma\colon[0,n]\to|\mathrm{Cay}(G,S)|$ of a graph-theoretic cycle of length $n>0$ is not a $c$-local geodesic for any $c>8\delta$ (Löh, 2022, proof of Lemma 6.4.8).
- Prove that such a $\gamma$ has a restriction $\gamma|_{[t,t']}$ of length at most $8\delta$ that is not geodesic (Löh, 2022, Lemma 6.4.8).
- Define the finite set of pairs $(u,v)$ of words over $S\cup S^{-1}$ with $|u|\le\lceil 8\delta\rceil+2$, $|u|>d_S(e,\pi(u))$, $\pi(v)=\pi(u)$ and $|v|=d_S(e,\pi(u))$, where $\pi$ maps a word to the element it represents (Löh, 2022, proof of Theorem 6.4.7).
- Prove that for letters $s,t\in S\cup S^{-1}$ with $\pi(st)=e$, the pair $(st,\varepsilon)$ is among these pairs (Löh, 2022, proof of Theorem 6.4.7).
- Prove that a non-empty word $w$ with $\pi(w)=e$ and no subword $st$ of two letters with $\pi(st)=e$ has a non-empty subword whose path in $\mathrm{Cay}(G,S)$ is a graph-theoretic cycle (Löh, 2022, proof of Theorem 6.4.7).
- Prove that such a word decomposes as $w=w'uw''$ with $d_S(e,\pi(u))<|u|\le\lceil 8\delta\rceil+2$ (Löh, 2022, proof of Theorem 6.4.7).

## Background

- [Hyperbolic groups have solvable word problem](word-problem-solvable-of-is-hyperbolic.md): the word problem of hyperbolic groups, a consequence with Dehn's algorithm.
- [Hyperbolic groups are finitely presented](is-finitely-presented-of-is-hyperbolic.md): finite presentability, another consequence.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Theorem 6.4.7 with Lemmas 6.4.8 and 6.4.10.
