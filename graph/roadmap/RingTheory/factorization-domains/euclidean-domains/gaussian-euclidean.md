# Euclidean division in the Gaussian integers

The Gaussian integers $\mathbb Z[i]=\{a+bi:a,b\in\mathbb Z\}$, with $i^2=-1$, carry a
Euclidean division structure for the norm $N(a+bi)=a^2+b^2$. For $w\ne0$, the chosen
quotient of $z$ by $w$ rounds the real and imaginary parts of the complex number $z/w$
separately to the nearest integers, taking the larger integer at a tie. With this quotient
$q$, the remainder $r=z-wq$ satisfies

$$
N(r)<N(w).
$$

For $w=0$ the quotient is zero and the remainder is $z$. The well-founded relation compares
the nonnegative integer norms strictly.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, chapter “Integral Domains,” [pinned PreTeXt, Gaussian-integer example (norm Euclidean function)](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L792-L854).
- Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/math5230f12/handouts/Zinotes.pdf), PDF of August 29, 2012, Theorem 3.1 and its proof, §3 (division by a nonzero Gaussian integer).
- Pinned formal statement: [GaussianInt.instEuclideanDomain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Zsqrtd/GaussianInt.lean#L229 "GaussianInt.instEuclideanDomain").
- For the chosen quotient and tie convention: [GaussianInt.div_def](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Zsqrtd/GaussianInt.lean#L166 "GaussianInt.div_def") and [round](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Round.lean#L48 "round").
