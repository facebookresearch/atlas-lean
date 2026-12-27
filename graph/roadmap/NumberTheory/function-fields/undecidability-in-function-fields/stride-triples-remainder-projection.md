# Stride triples are exactly the projections of remainder witnesses

Let $q$ be a prime power, let $R=\mathbb F_q[Z]$ be the polynomial ring in the indeterminate $Z$ over the field with $q$ elements, and let $M$ be the set of stride polynomial triples. For $F\in R$ and nonnegative integers $w,s$, membership $(F,w,s)\in M$ is equivalent to the following conditions: $w\le s$, $s=q^\ell$ for some nonnegative integer $\ell$, and there exist $G,Q\in R$ and an integer $d\ge 2$ such that

$$
\deg G<wd,\qquad G^s=(Z^{sd}-Z)Q+F,\qquad \deg F<sd.
$$

Degree is the largest exponent with nonzero coefficient for a nonzero polynomial, and $\deg 0=-\infty$.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Stride polynomial triples over a finite field](stride-polynomial-triples.md)

## Proof depends on

- [The coefficient formula for a stride remainder](stride-remainder-coefficient-formula.md)

## Sources

- Jeroen Demeyer, "Recursively enumerable sets of polynomials over a finite field are Diophantine", Inventiones Mathematicae 170 (2007), 655–670, doi:10.1007/s00222-007-0078-6, Section 3, equation (2) and Lemma 4, pp. 658–659.
