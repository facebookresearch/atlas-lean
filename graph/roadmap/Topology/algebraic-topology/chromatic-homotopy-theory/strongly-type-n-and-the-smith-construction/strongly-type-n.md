# Strongly type n

Fix a prime $p$ and an integer $n>0$. A [finite $p$-local spectrum](../../stable-homotopy-theory/finite-spectra.md) $Y$ is strongly type $n$ when the following conditions hold. Write $H^*(Y)=H^*(Y;\mathbb F_p)$, with its action by the [mod-$p$ Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/steenrod-algebra.md). Using the [Milnor dual Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/milnor-dual-steenrod-algebra.md), let $P_t^s$ denote the element dual to $\xi_t^{p^s}$ with respect to the monomial basis, for integers $0\le s<t$; for $i\ge0$, let $Q_i$ denote the element dual to $\tau_i$ at odd primes, and $Q_i=P_{i+1}^0$ at $p=2$.

1. At $p=2$, the Margolis homology groups $H_*(Y;P_t^s)$ vanish whenever $s+t\le n+1$ and $(s,t)\ne(0,n+1)$. At odd primes, $H_*(Y;P_t^s)$ vanishes whenever $s+t\le n$, and $H_*(Y;Q_i)$ vanishes for every integer $0\le i<n$.
2. $Q_n$ acts trivially on $H^*(Y)$.
3. The dimension of $H^*(Y)$ over $\mathbb F_p$ equals the rank of [Morava $K$-cohomology](../morava-k-theory.md) $K(n)^*(Y)$ over $K(n)^*$.

## Depends on

- [Finite spectra](../../stable-homotopy-theory/finite-spectra.md)
- [The mod-p Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/steenrod-algebra.md)
- [Milnor dual Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/milnor-dual-steenrod-algebra.md)
- [Morava K-theory](../morava-k-theory.md)

## Proof depends on

None.

## Expansion

- Define the Margolis homology groups: $H_*(Y;Q_i)$, and at $p=2$ also $H_*(Y;P_t^s)$, is the homology of $H^*(Y)$ with boundary multiplication by that operation; at odd $p$, $H_*(Y;P_t^s)$ is the homology of $M^+\oplus M^-$, two copies of $M=H^*(Y)$, with $d(m^+)=(P_t^sm)^-$ and $d(m^-)=((P_t^s)^{p-1}m)^+$ (Ravenel, 2026, Section 6.2, Definition 6.2.1).

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies 128, Princeton University Press, 1992, Definition 6.2.3 (worded for p-local finite CW-complexes; Section 6.2 after Definition 6.2.3 and Theorem C.3.2 apply it to finite p-local spectra, the reading used here) and the opening of Appendix C, Section C.3; read in the author's posted copy of the book, revised October 2026 (PDF created 2026-11-17, SHA-256 0879fb4f1521db1780df1b1a52667ca942cdc76468b2ba5697c773f92ed639d5), whose numbering the locators follow.
