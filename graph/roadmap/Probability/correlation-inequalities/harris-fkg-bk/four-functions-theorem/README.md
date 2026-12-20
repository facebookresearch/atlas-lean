# Four functions theorem

Let $f_1,f_2,f_3,f_4$ be nonnegative functions on a distributive lattice with decidable equality, valued in a commutative semiring with a linear order in which $0\le 1$ and $0\ne 1$, adding an element preserves and reflects order ($b\le c$ if and only if $a+b\le a+c$), multiplying by a positive element preserves strict order, and $a\le b$ implies $b=a+c$ for some $c$. Write $a\wedge b$ and $a\vee b$ for the meet and join. Assume $f_1(a)f_2(b)≤f_3(a\wedge b)f_4(a\vee b)$ for all $a,b$. For finite subsets $S,T$, the product of the sums of $f_1$ over $S$ and $f_2$ over $T$ is at most the product of the sums of $f_3$ over the set of pairwise meets and $f_4$ over the set of pairwise joins from $S,T$.

## Idea

For a lattice of sets, the meet and join are intersection and union. The output sums count each distinct intersection or union once, even if several pairs produce it.

## Statements

- [An inequality for sums on a distributive lattice](an-inequality-for-sums-on-a-distributive-lattice.md) (`four_functions_theorem`)
