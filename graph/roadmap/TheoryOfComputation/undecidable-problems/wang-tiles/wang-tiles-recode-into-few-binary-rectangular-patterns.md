# Wang tiles recode into few binary rectangular patterns

For every finite Wang tile set $T$, one can effectively find positive integers $N$ and $k$ such that, for every $n\ge N$ and $m\ge2$, one can effectively construct a set

$$
P\subseteq\{0,1\}^{D_{n,m}}
$$

with $|P|\le nm+k(n+m)$ for which $V(P)$ is nonempty exactly when $T$ tiles the plane. Moreover, $V(P)$ contains a configuration invariant under a nonzero translation exactly when $T$ admits a tiling invariant under a nonzero translation.

The construction in Section 6 of the source sets $t=|T'|$ after replacing $T$ by a parity-doubled tile set and later assumes $t\ge1$. When $T=\emptyset$, take $N=k=1$ and $P=\emptyset$ instead; this supplies the omitted degenerate case, and both sides of each stated equivalence are then false.

## Depends on

- [Subshifts from allowed rectangular patterns](allowed-rectangular-pattern-subshifts.md)
- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)

## Expansion

The proof is the whole recoding construction in Section 6. It needs separate pages for the distinct-differences coding of tiles (Lemma 23), the count $|P|\le nm+k(n+m)$ (Lemma 24), and the characterization of every valid binary configuration as a translate of an encoded Wang tiling (Lemma 25).

## Sources

- J. Kari and E. Moutot, "Decidability and periodicity of low complexity tilings", *Theory of Computing Systems* 67(1):125–148, 2023 (online 2021), doi:10.1007/s00224-021-10063-8; read in arXiv:1904.01267v2: Theorem 9 in Section 3 and Section 6, especially Lemmas 23–25 and the proof of Theorem 9; the assumption $t\ge1$ occurs in the count immediately before Lemma 24.
