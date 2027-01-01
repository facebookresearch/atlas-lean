# Power-free values of squarefree polynomials on symmetric intervals

Let $f\in\mathbb Z[T]$ be squarefree over $\mathbb Q$, of degree $d\ge 9$, and set
$k=d-2$. For each prime $p$ suppose there is an integer $m$ with $p^k\nmid f(m)$.
That is, the number $r_f(p^k)$ of roots modulo $p^k$ is strictly less than $p^k$
for every $p$.

For real $B>0$ put

$$
N_{f,k}(B)=\#\{x\in\mathbb Z: |x|\le B,\ p^k\nmid f(x)\text{ for every prime }p\}.
$$

Both signs of $f(x)$ are allowed, but $f(x)=0$ fails the test. The input $x=0$
is subject to the same test as every other input. There exists a real $A_{f,k}>0$
such that

$$
N_{f,k}(B)\sim A_{f,k}B\qquad(B\to+\infty).
$$

## Depends on

- [Polynomials in one variable](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Squarefree elements](../../../../../Algebra/divisibility-and-gcd/squarefree-elements/statement.md)
- [Prime number](../../../../primes-primality/prime-number.md)
- [Power-free natural numbers](is-power-free.md)
- [Relative error of smaller order](../../../../../Analysis/asymptotic-analysis/asymptotic-equivalence/relative-error-of-smaller-order.md)

## Proof depends on

- [Divisibility through the absolute value](divisibility-through-absolute-value.md)
- [Characterization of power-free numbers](is-power-free-iff.md)
- [Chinese remainders for a finite family of residue rings](chinese-remainders-for-residue-rings.md)
- [Counting tuples with local restrictions](counting-locally-restricted-tuples.md)
- [The Euler product for power-free values of squarefree polynomials](polynomial-euler-product.md)

## Expansion

Distinguish the count with small prime powers excluded from the two error counts
in the sieve: a square divisor from a medium prime, and a $k$th power divisor from
a large prime. The required error bounds are both $o(B)$.

## Sources

- K. Lapkova and S. Y. Xiao, [*Density of power-free values of polynomials*](https://arxiv.org/pdf/1801.04481), Mathematika, arXiv:1801.04481 (2018), §1, (1.1), p. 1 and Theorem 1.1, p. 2, with one variable. Browning's theorem, as stated there in §1, last paragraph of p. 1, gives the one-variable threshold $k\ge(3d+1)/4$. The squarefree hypothesis is that of Theorem 1.1.
- Only the existence of a positive coefficient is used here. Theorem 1.1 prints the Euler product as the coefficient of $B$ in one variable, but (1.1) counts a symmetric interval of $2\lfloor B\rfloor+1$ integers. The main term per residue class in (2.5), p. 4, uses $B$ rather than the size of that interval.
- For the sieve counts and bounds see §2.1, (2.1)–(2.4), p. 3 and Lemma 2.2, p. 5, and §3.1, pp. 10–11.
