# Stride polynomial triples over a finite field

Let $q$ be a prime power, let $\mathbb F_q$ be the field with $q$ elements, and put $R=\mathbb F_q[Z]$, with indeterminate $Z$. Define $M$ to consist of the triples $(F,w,s)$ with $F\in R$ and nonnegative integers $w,s$ such that $0\le w\le s$, $s=q^\ell$ for a nonnegative integer $\ell$, and there are a nonnegative integer $d$ and coefficients $a_{ij}\in\mathbb F_q$ for $0\le i<d$ and $0\le j<w$ with

$$
F=\sum_{i=0}^{d-1}\sum_{j=0}^{w-1}a_{ij}Z^{si+j}.
$$

An empty sum is zero, so width $w=0$ permits only $F=0$. The realization of $M$ in $R^3$ uses the code $n\mapsto Z^n$ for each nonnegative integer coordinate.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None.

## Sources

- Jeroen Demeyer, "Recursively enumerable sets of polynomials over a finite field are Diophantine", Inventiones Mathematicae 170 (2007), 655–670, doi:10.1007/s00222-007-0078-6, Section 3, Definition 2 and equation (1), pp. 657–658.
