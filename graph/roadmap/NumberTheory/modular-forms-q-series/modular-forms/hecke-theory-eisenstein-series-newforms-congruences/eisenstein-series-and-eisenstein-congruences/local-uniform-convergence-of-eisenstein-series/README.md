# Local uniform convergence of Eisenstein series

Fix an integer $k\geq3$, a natural number $N$, and a pair $a$ of residue classes modulo $N$. For each finite set $S$ of primitive integer pairs $(c,d)$ congruent to $a$ modulo $N$, form the sum of $(cz+d)^{-k}$ over $S$. As $S$ increases by inclusion, these sums converge to the Eisenstein series for $a$ locally uniformly on the upper half-plane: convergence is uniform on every compact subset. Here primitive means $\gcd(c,d)=1$; for $N=0$ the residue condition is equality in $\mathbb Z^2$.

## Idea

On a compact part of the upper half-plane, $|cz+d|$ is bounded below by a fixed positive multiple of $\max(|c|,|d|)$ for every primitive pair. The tails of a single convergent lattice sum therefore bound the tails at every point of the compact set. The bound need not be uniform on the entire upper half-plane.

## Statements

- [Uniform convergence on compact subsets of the upper half-plane](uniform-convergence-on-compact-subsets-of-the-up.md) — `EisensteinSeries.eisensteinSeries_tendstoLocallyUniformly`.
