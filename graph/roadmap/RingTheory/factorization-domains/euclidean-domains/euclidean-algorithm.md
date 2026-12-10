# The Euclidean algorithm for a pair of elements

In a classical Euclidean domain, choose quotients and remainders for nonzero divisors. Write $r(b,a)$ for the chosen remainder when dividing $b$ by $a$. The Euclidean algorithm is given by the following recursion:

$$
G(a,b)=
\begin{cases}
b,&a=0,\\
G(r(b,a),a),&a\ne0.
\end{cases}
$$

The zero first argument is the stopping test, and the algorithm returns the current second argument without unit normalization.

## Remarks

In [EuclideanDomain.gcd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/EuclideanDomain/Defs.lean#L180 "EuclideanDomain.gcd") equality is decidable and recursive calls decrease for the structure's well-founded remainder relation. The divisor properties of the result are given by [EuclideanDomain.gcd_dvd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/EuclideanDomain/Basic.lean#L136 "EuclideanDomain.gcd_dvd") and [EuclideanDomain.dvd_gcd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/EuclideanDomain/Basic.lean#L156 "EuclideanDomain.dvd_gcd").

## Sources

- Keith Conrad, [*Remarks about Euclidean Domains*](https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf), PDF of March 3, 2024, §1, pp. 1–2 (classical Euclidean algorithm).
- Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/math5230f12/handouts/Zinotes.pdf), PDF of August 29, 2012, Theorem 4.3, p. 7 (the Gaussian-integer case).
- Pinned formal statement: [EuclideanDomain.gcd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/EuclideanDomain/Defs.lean#L180 "EuclideanDomain.gcd").
