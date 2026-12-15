# Strongly type n

Fix a prime $p$ and an integer $n>0$. A [finite $p$-local spectrum](../../stable-homotopy-theory/finite-spectra.md) $Y$ is strongly type $n$ when the following conditions hold. Write $H^*(Y)=H^*(Y;\mathbb F_p)$, with its action by the [mod-$p$ Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/steenrod-algebra.md). Using the [Milnor dual Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/milnor-dual-steenrod-algebra.md), let $P_t^s$ denote the element dual to $\xi_t^{p^s}$ for integers $0\le s<t$; at odd primes, let $Q_i$ denote the element dual to $\tau_i$ for $i\ge0$.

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

- Define the Margolis homology groups $H_*(Y;P_t^s)$ and $H_*(Y;Q_i)$ for the operations in condition 1 (Ravenel, §6.2).
- Define the operations $Q_i$ at $p=2$ (Ravenel, Definition 6.2.3).

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies 128, Princeton University Press, 1992, Definition 6.2.3 and the opening of Appendix C, Section C.3.
