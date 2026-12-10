# Decomposition into irreducible ideals in a Noetherian ring

Let $I$ be a proper ideal of a commutative Noetherian ring $A$ with identity. There exist
$r\geq1$ and irreducible ideals $J_1,\ldots,J_r$ of $A$ such that

$$
I=\bigcap_{i=1}^r J_i.
$$

## Remarks

The general theorem [exists_infIrred_decomposition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Irreducible.lean#L131 "exists_infIrred_decomposition") applies to a meet-semilattice with a top element
in which the strict greater-than relation is well-founded. Every element is a finite meet of
meet-irreducibles; the empty meet is the top. For the ideals of a Noetherian ring the order
hypothesis is the ascending chain condition. A proper ideal is not the top, so its finite
meet cannot be empty.

## Sources

- Alireza Salehi Golsefidy, [*MATH 200C, Lecture 10*](https://mathweb.ucsd.edu/~asalehig/math200c-19-s-lecture10.pdf), Spring 2019 (PDF of May 3, 2019), Lemma 2, p. 1.
