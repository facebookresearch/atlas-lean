# Irreducible ideals in a Noetherian ring are primary

Suppose $A$ is a commutative Noetherian ring with identity and $J$ is a proper ideal that
cannot be written as the intersection of two strictly larger ideals. Then $J$ is primary:
whenever $xy\in J$ with $x\notin J$, some positive power of $y$ belongs to $J$.

## Remarks

In [InfIrred.isPrimary](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Lasker.lean#L244 "InfIrred.isPrimary"), the scalar ring is commutative with identity and the module $M$
is Noetherian. Every meet-irreducible submodule $N$ of $M$ is primary: it is proper, and if
$rx\in N$ with $x\notin N$, then some power of $r$ carries all of $M$ into $N$.
The ring need not itself be Noetherian in this module statement. The ideal case takes
$M=A$, with $A$ acting on itself by multiplication.

## Sources

- Alireza Salehi Golsefidy, [*MATH 200C, Lecture 10*](https://mathweb.ucsd.edu/~asalehig/math200c-19-s-lecture10.pdf), Spring 2019 (PDF of May 3, 2019), Lemma 3, pp. 1–2.
