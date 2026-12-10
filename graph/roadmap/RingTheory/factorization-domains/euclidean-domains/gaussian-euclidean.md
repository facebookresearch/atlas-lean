# Euclidean division in the Gaussian integers

For $z,w\in\mathbb Z[i]$ with $w\ne0$, write $N(a+bi)=a^2+b^2$. A quotient $q\in\mathbb Z[i]$ can be chosen so that $z=wq+r$ with $N(r)<N(w)$. Thus this norm gives Euclidean division on the Gaussian integers.

## Remarks

[GaussianInt.instEuclideanDomain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Zsqrtd/GaussianInt.lean#L229 "GaussianInt.instEuclideanDomain") compares the natural absolute values of the norms. Its quotient rounds each rational coordinate of $z/w$ to a nearest integer, choosing the larger at equality. For division by zero it takes $q(z,0)=0$ and $r(z,0)=z$. See [GaussianInt.div_def](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Zsqrtd/GaussianInt.lean#L166 "GaussianInt.div_def") and [round](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Round.lean#L48 "round").

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, chapter “Integral Domains,” [pinned PreTeXt, Gaussian-integer example (norm Euclidean function)](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L792-L854).
- Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/math5230f12/handouts/Zinotes.pdf), PDF of August 29, 2012, Theorem 3.1 and its proof, §3 (division by a nonzero Gaussian integer).
- Pinned formal statement: [GaussianInt.instEuclideanDomain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Zsqrtd/GaussianInt.lean#L229 "GaussianInt.instEuclideanDomain").
