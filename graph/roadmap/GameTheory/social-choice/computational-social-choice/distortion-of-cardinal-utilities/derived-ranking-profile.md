# Ranking profile derived from utilities

Let $u$ be a [cardinal profile](cardinal-profile.md) for voters $N$ and candidates $C$. A ranking profile $P$ assigns each voter $i$ a strict total order $\succ_i$ on $C$, with $a \succ_i b$ meaning that $i$ ranks $a$ above $b$. The profile $P$ is *derived from* $u$ if, for every $i \in N$ and $a,b \in C$,

$$
u^i_a > u^i_b \implies a \succ_i b.
$$

Distinct candidates with equal utility may be ranked in either order.

## Sources

Source: [A. D. Procaccia and J. S. Rosenschein, *The Distortion of Cardinal Preferences in Voting*, CIA 2006 (Definition 1)][procaccia2006distortion] (not read; unverified).

[procaccia2006distortion]: https://doi.org/10.1007/11839354_23
