# Euclidean division in the Gaussian integers

The Gaussian integers $\mathbb Z[i]$ have a Euclidean division structure with size
$N(a+bi)=a^2+b^2$. For $z,w\in\mathbb Z[i]$ with $w\ne0$, its quotient $q(z,w)$ is
obtained by rounding the real and imaginary coordinates of $z/w$ separately to the
nearest integers. A tie in either coordinate is resolved toward the larger integer.
For $w=0$ the quotient is $0$.

For all $z,w$ the remainder is $r(z,w)=z-wq(z,w)$; in particular $r(z,0)=z$.
The well-founded relation compares the norms as natural numbers. If $w\ne0$, then
$N(r(z,w))<N(w)$, and multiplication by $w$ does not decrease the norm:
$N(zw)\geq N(z)$.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, [Integral Domains, Gaussian-integer example](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L792-L854): Euclidean division using the norm, not the total quotient or its fixed tie convention.
- Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/math5230f12/handouts/Zinotes.pdf), PDF of August 29, 2012, Theorem 3.1 and its proof, §3: division by a nonzero Gaussian integer using nearest integral coordinates; it leaves tie-breaking unspecified and excludes division by zero.
- Pinned formal statement: [GaussianInt.instEuclideanDomain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Zsqrtd/GaussianInt.lean#L229 "GaussianInt.instEuclideanDomain").
- For the coordinate quotient and tie convention: [GaussianInt.div_def](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Zsqrtd/GaussianInt.lean#L166 "GaussianInt.div_def") and [round](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Round.lean#L48 "round").
