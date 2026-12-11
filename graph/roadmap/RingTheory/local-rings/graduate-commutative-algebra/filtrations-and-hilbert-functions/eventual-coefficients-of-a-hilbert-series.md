# Eventual polynomial for coefficients with denominator a power of one minus the variable

Let $F$ be a field of characteristic zero, $p\in F[t]$ and $d\geq0$ an integer. Expand $p(t)/(1-t)^d$ at zero as a formal power series over $F$. There is a unique polynomial $h\in F[T]$ such that for some $N\in\mathbb N$ and every integer $n>N$,

$$
[t^n]\frac{p(t)}{(1-t)^d}=h(n\cdot 1_F).
$$

Here $[t^n]$ denotes the coefficient of $t^n$.

## Sources

- C. Huneke, [*Commutative Algebra III*](https://home.adelphi.edu/~bstone/commalg-notes/commalg-3/algebra-notes-iii.pdf), notes by A. Banerjee, A. De Stefani and B. Stone, 16 April 2013, Chapter 1, §1.2, proof of Corollary 4, p. 6, for the binomial expansion producing the eventual polynomial over the rationals from a graded module’s series.
- Pinned Mathlib: [Polynomial.existsUnique_hilbertPoly](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/HilbertPoly.lean#L203 "Polynomial.existsUnique_hilbertPoly"), for the full statement above.
