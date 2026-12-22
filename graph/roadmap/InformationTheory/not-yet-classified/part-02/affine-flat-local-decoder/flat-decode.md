# Punctured affine decoder

Given a received table $w:F^m\to F$, a target $x$, and
$s$ direction vectors $A_j$ over the finite field $F$, return the negative sum of the
answers at $x+\sum_j z_j A_j$ over $z\in F^s\setminus\{0\}$. The query budget is $\max\{q^s-1,0\}$
for $q=|F|$; if different parameters give the same query, its multiplicity is retained.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §13.1, Algorithm 13.1.1 and Lemma 13.1.5, pp. 275–277, recover a missing value by interpolating the punctured affine restriction. The negative-sum implementation and its multiplicity convention are given here.
