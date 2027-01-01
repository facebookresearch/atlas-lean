# C-tight diffusion approximation gives a continuous solution law

Let $E$ be a compact metric space and $T>0$. For each $N\ge 1$ let $(Y_k^N)_{k\ge 0}$ be a Markov chain with values in $E_N\subseteq E$, and let $X_t^N=Y_{\lfloor tM_N\rfloor}^N$ for $0\le t\le T$, where the positive time scales $M_N$ tend to infinity. Let $A$ have domain in $C(E)$, let $\mu$ be a Borel probability measure on $E$, and suppose $X_0^N$ converges in law to $\mu$.

Assume the path laws on $D([0,T],E)$ with the $J_1$ topology are C-tight: they are tight, and every weak subsequential limit gives probability one to the continuous paths. Assume every weak subsequential limit solves the $(A,\mu)$ martingale problem on $[0,T]$ and that this problem has at most one law in $D([0,T],E)$. Then the path laws converge weakly to the unique solution law on $D([0,T],E)$, and that law is concentrated on $C([0,T],E)$. This is convergence on the Skorokhod space; the approximating paths need not be continuous.

## Depends on

- [Skorokhod space with the $J_1$ topology](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Martingale problems](martingale-problems-generic-definition.md)
- [C-tightness](../../convergence-of-measures/skorokhod-space/c-tightness-criterion.md), for the definition, not the maximal-jump sufficient condition.

## Proof depends on

- [Tightness, identification and uniqueness give convergence of the rescaled Markov chains](diffusion-approximation-via-identified-limit-laws.md)

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986), Chapter 3, §10 (continuous limit paths in a Skorokhod space), and the compactness and uniqueness step in the proof of Chapter 4, Theorem 8.10. Their theorem is on the infinite horizon; this page uses the compactness argument on $[0,T]$.
- W. Whitt, [*Proofs of the martingale FCLT*](https://doi.org/10.1214/07-PS122), *Probability Surveys* 4 (2007), 268–302, §3.3.1, p. 279, for the distinction between tightness and tightness with only continuous limit paths.
