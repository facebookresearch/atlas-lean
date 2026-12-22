# An inequality for sums on a distributive lattice

Let $f_1,f_2,f_3,f_4$ be nonnegative functions on a distributive lattice with decidable equality, valued in a commutative semiring with a linear order in which $0\le 1$ and $0\ne 1$, adding an element preserves and reflects order ($b\le c$ if and only if $a+b\le a+c$), multiplying by a positive element preserves strict order, and $a\le b$ implies $b=a+c$ for some $c$. Write $a\wedge b$ and $a\vee b$ for the meet and join. Assume $f_1(a)f_2(b)≤f_3(a\wedge b)f_4(a\vee b)$ for all $a,b$. For finite subsets $S,T$, the product of the sums of $f_1$ over $S$ and $f_2$ over $T$ is at most the product of the sums of $f_3$ over the set of pairwise meets and $f_4$ over the set of pairwise joins from $S,T$.

Source: Mathlib, [`four_functions_theorem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SetFamily/FourFunctions.lean#L303 "four_functions_theorem").
