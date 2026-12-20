# Uniform convergence on compact subsets of the upper half-plane

Fix an integer $k\geq3$, a natural number $N$, and a pair $a$ of residue classes modulo $N$. For each finite set $S$ of primitive integer pairs $(c,d)$ congruent to $a$ modulo $N$, form the sum of $(cz+d)^{-k}$ over $S$. As $S$ increases by inclusion, these sums converge to the Eisenstein series for $a$ locally uniformly on the upper half-plane: convergence is uniform on every compact subset. Here primitive means $\gcd(c,d)=1$; for $N=0$ the residue condition is equality in $\mathbb Z^2$.

Source: Mathlib, [`EisensteinSeries.eisensteinSeries_tendstoLocallyUniformly`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/EisensteinSeries/UniformConvergence.lean#L45 "EisensteinSeries.eisensteinSeries_tendstoLocallyUniformly").
