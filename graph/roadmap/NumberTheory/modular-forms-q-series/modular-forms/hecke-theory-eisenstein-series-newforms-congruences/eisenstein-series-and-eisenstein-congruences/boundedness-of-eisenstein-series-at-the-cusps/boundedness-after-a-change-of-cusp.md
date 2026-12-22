# Boundedness after a change of cusp

Let $N$ be a positive integer, $k\geq3$ an integer, and $a$ a pair of residue classes modulo $N$. For $z$ in the complex upper half-plane, write $E_a(z)$ for the sum of $(cz+d)^{-k}$ over integer pairs $(c,d)$ with $\gcd(c,d)=1$ and $(c,d)\equiv a\pmod N$. For every $A=\left(\begin{smallmatrix}\alpha&\beta\\ \gamma&\delta\end{smallmatrix}\right)\in\mathrm{SL}_2(\mathbb Z)$, the weight-$k$ transform $(\gamma z+\delta)^{-k}E_a((\alpha z+\beta)/(\gamma z+\delta))$ is bounded as $\operatorname{Im}z\to\infty$. Thus the bound is at the cusp represented by $A$, not just at infinity in the original coordinates.

Source: Mathlib, [`EisensteinSeries.isBoundedAtImInfty_eisensteinSeriesSIF`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/EisensteinSeries/IsBoundedAtImInfty.lean#L59 "EisensteinSeries.isBoundedAtImInfty_eisensteinSeriesSIF").
