# An Eisenstein modular form attached to a residue class

Let $N$ be a positive integer, $k$ an integer at least $3$, and $a=(a_1,a_2)$ a pair of residue classes modulo $N$. The Eisenstein modular form attached to $a$ has weight $k$ for the principal congruence subgroup $\Gamma(N)$, the matrices in $\mathrm{SL}_2(\mathbb Z)$ congruent to the identity modulo $N$. Its value at $z$ in the upper half-plane is the sum of $(cz+d)^{-k}$ over integer pairs $(c,d)$ with $\gcd(c,d)=1$ and $(c,d)\equiv a\pmod N$. An empty set of pairs gives the zero form.

Source: Mathlib, [`ModularForm.eisensteinSeriesMF`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/EisensteinSeries/Basic.lean#L35 "ModularForm.eisensteinSeriesMF").
