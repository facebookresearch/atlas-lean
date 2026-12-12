# Nonemptiness is decidable for at most nm allowed rectangular patterns

There is an algorithm which, given positive integers $n,m$, a finite alphabet $A$, and a set $P\subseteq A^{D_{n,m}}$ satisfying $|P|\le nm$, decides whether $V(P)$ is nonempty. Both dimensions may vary with the input; the bound is the non-strict inequality $|P|\le nm$.

## Depends on

- [Subshifts from allowed rectangular patterns](allowed-rectangular-pattern-subshifts.md)

## Proof depends on

- [At most nm allowed rectangular patterns admit a periodic configuration](at-most-nm-patterns-admit-a-periodic-configuration.md)

## Expansion

The source dovetails a semialgorithm for emptiness with one for the existence of a doubly periodic configuration. A complete proof expansion needs pages for those two semialgorithms and for the fact, recalled in Section 2 of the source, that a two-dimensional subshift of finite type containing a configuration with one nonzero period also contains a doubly periodic configuration.

## Sources

- J. Kari and E. Moutot, "Decidability and periodicity of low complexity tilings", *Theory of Computing Systems* 67(1):125–148, 2023 (online 2021), doi:10.1007/s00224-021-10063-8; read in arXiv:1904.01267v2: Corollary 7 and its proof in Section 3, together with the paragraph after the definition of the domino problem in Section 2.2 (a periodic point in a two-dimensional SFT yields a two-periodic point).
