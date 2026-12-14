# Irreducible ideals under intersection

An ideal $J$ in a commutative ring $A$ with identity is **irreducible under intersection**
if $J\neq A$ and there are no proper ideals $B,C$ strictly containing $J$ with $B\cap C=J$.

## Remarks

The order-theoretic definition [InfIrred](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Irreducible.lean#L49 "InfIrred") applies in any meet-semilattice.
It requires the element not to be maximal, and whenever it is the meet of two elements it
must equal one of them. In the lattice of ideals the top is $A$ and the meet is intersection.

## Sources

- Alireza Salehi Golsefidy, [*MATH 200C, Lecture 10*](https://mathweb.ucsd.edu/~asalehig/math200c-19-s-lecture10.pdf), Spring 2019, Definition 1, p. 1 (irreducibility for proper ideals).
