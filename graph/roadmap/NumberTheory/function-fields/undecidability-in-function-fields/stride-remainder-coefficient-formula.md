# The coefficient formula for a stride remainder

Let $q$ be a prime power and $R=\mathbb F_q[Z]$ the polynomial ring in the indeterminate $Z$ over the field with $q$ elements. Let $w,s,d$ be nonnegative integers with $w\le s$, $s=q^\ell$ for some nonnegative integer $\ell$, and $d\ge 2$. For a nonzero polynomial its degree is its largest exponent with nonzero coefficient, and $\deg 0=-\infty$. For $G,F\in R$, the conditions $\deg G<wd$ and $F$ is the remainder of $G^s$ upon division by $Z^{sd}-Z$ hold if and only if there are coefficients $a_{ij}\in\mathbb F_q$, indexed by $0\le i<d$ and $0\le j<w$, such that

$$
G=\sum_{i=0}^{d-1}\sum_{j=0}^{w-1}a_{ij}Z^{i+dj},\qquad F=\sum_{i=0}^{d-1}\sum_{j=0}^{w-1}a_{ij}Z^{si+j}.
$$

Here the remainder condition means $G^s=(Z^{sd}-Z)Q+F$ for some $Q\in R$ with $\deg F<sd$, and an empty sum is zero.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None.

## Sources

- Jeroen Demeyer, "Recursively enumerable sets of polynomials over a finite field are Diophantine", Inventiones Mathematicae 170 (2007), 655–670, doi:10.1007/s00222-007-0078-6, Section 3, equation (2) and Lemma 3, p. 658.
