# Rounding exponents to make one subset sum tight

Let $D$ be a finite set and $\mathcal E$ a nonempty family of nonempty subsets of $D$ of sizes at most $e$. Take positive integers $e,m,t,r$ and write $a(E)=\sum_{i\in E}a_i$ for any vector $a$ of nonnegative integers indexed by $D$. Suppose

$$
a(E)\ge t(m+e-1)-e+r\qquad(E\in\mathcal E).
$$

Then $a=tb+c$ for nonnegative integer vectors $b,c$ such that

$$
\min_{E\in\mathcal E} b(E)=m,\qquad c(D)\ge (t-1)(e-1)+r-1.
$$

## Depends on

- Finite sums of nonnegative integers and the minimum of a nonempty finite set of integers.

## Proof depends on

- Division of a nonnegative integer by a positive integer gives a quotient and a remainder between zero and one less than the divisor.
- A coordinatewise bounded nonempty set of nonnegative integer vectors on a finite set has an element of least total sum.

## Expansion

Check the indices against the source. First round down after division by $t$, then decrease the total sum subject to all the lower bounds. Estimate the remainder on a subset attaining equality.

## Sources

- Susan M. Cooper, Robert J. D. Embree, Huy Tài Hà and Andrew H. Hoefel, *Symbolic powers of monomial ideals*, DOI 10.1017/S0013091516000110, for the containment problem.
