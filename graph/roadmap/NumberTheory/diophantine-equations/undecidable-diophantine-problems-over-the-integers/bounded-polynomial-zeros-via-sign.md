# Bounded polynomial solvability as a universal sign condition

Let $m\ge 1$ be an integer and let $P\in\mathbb Z[X,Z_1,\ldots,Z_m]$. There exist polynomials $L\in\mathbb Z[X]$ and $Q\in\mathbb Z[X,B,C,T]$, and positive integers $k_0,k_1,k_2,C_0,n$, with the following properties. The value $L(a)$ is positive for every $a\in\mathbb Z$. Put $R(a,c)=k_0(1+c)^{2k_1}L(a)+k_2$.

For every nonnegative integer $a$ and every integer $b\ge 2$,

$$
\bigl(\exists(z_1,\ldots,z_m)\in\{0,\ldots,b-1\}^m:\ P(a,z_1,\ldots,z_m)=0\bigr)
\quad\Longleftrightarrow\quad
\bigl(\exists c\in\mathbb Z\;\forall t\in\mathbb Z:\ Q(a,b,c,t)\ge 0\bigr).
$$

For these same $a,b$, and all integers $c,t$, one has $Q(a,b,c,t)\ge 0$ whenever $t<-c^2$ or $t>R(a,c)$. If $b\ge\max\{2,C_0L(a)\}$ and a zero exists in the indicated box, the witness $c$ on the right can be chosen to satisfy $b\mid c$ and $0<c<b^n$.

## Depends on

None.

## Proof depends on

- [An interval test for sparse base expansions](sparse-base-digits-interval-test.md)
- [A product sign test for integer points in short intervals](short-intervals-product-sign-test.md)
- [An interval test for a polynomial zero using base encoding](polynomial-zero-base-interval-test.md)

## Sources

- Zhi-Wei Sun, "Mixed quantifier prefixes over Diophantine equations with integer variables", J. Syst. Sci. Complex. 38 (2025), 2226–2251, doi:10.1007/s11424-024-4159-z; arXiv:2103.08302v3, Section 2, proof of Theorem 2.4, pp. 13–16: construction of $L$ and $Q$, the fixed-base equivalence, the witness estimate, and the outer sign bound from (2.3).
