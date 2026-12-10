# The Euclidean algorithm for a pair of elements

Let $R$ be a Euclidean domain with decidable equality. Write $r(b,a)$ for the
remainder in the chosen division of $b$ by $a$. For any $a,b\in R$ the Euclidean gcd
operation is defined by

$$
G(a,b)=\begin{cases}
 b,&a=0,\\
 G(r(b,a),a),&a\ne0.
\end{cases}
$$

In the recursive case $r(b,a)$ precedes $a$ in the well-founded relation of the
division structure. The stopping rule returns $b$ itself, without replacing it by a
preferred associate; it applies also when both inputs are zero.

## Sources

- Keith Conrad, [*Remarks about Euclidean Domains*](https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf), PDF of March 3, 2024, §1, pp. 1–2: termination of the classical algorithm with a natural-valued Euclidean function, not this general well-founded recursion.
- Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/math5230f12/handouts/Zinotes.pdf), PDF of August 29, 2012, Theorem 4.3, p. 7: successive remainders for two nonzero Gaussian integers, not the convention for arbitrary inputs in a Euclidean domain.
- Pinned formal statement: [EuclideanDomain.gcd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/EuclideanDomain/Defs.lean#L180 "EuclideanDomain.gcd").
- For the divisor properties of the result, separately from the recursive definition: [EuclideanDomain.gcd_dvd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/EuclideanDomain/Basic.lean#L136 "EuclideanDomain.gcd_dvd") and [EuclideanDomain.dvd_gcd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/EuclideanDomain/Basic.lean#L156 "EuclideanDomain.dvd_gcd").
