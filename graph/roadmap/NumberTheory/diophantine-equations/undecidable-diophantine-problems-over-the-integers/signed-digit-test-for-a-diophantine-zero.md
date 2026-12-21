# A signed-digit test for a Diophantine zero

Use the sparse witness polynomials for positive integers $\delta,\lambda$ and integers $\rho_\alpha$ indexed by the tuples of total degree at most $\lambda$. Put $\nu=\lambda(\lambda+1)^\delta$. For $a,b,k\in\mathbb N=\{0,1,\ldots\}$ and $h\in\mathbb N^\delta$, assume $b=B(h,k)$ and $2|T_i(a,h)|<k$ for every $0\le i\le 2\nu$.

Then $R(a,h)=0$ if and only if there is a **signed integer** $z\in\mathbb Z$ such that

$$
-k^\nu<2\big(V(k)(1+ak+b)^\lambda-zk^{\nu+1}\big)<k^\nu.
$$

## Depends on

- [Sparse witness polynomials for Diophantine representations](sparse-witness-polynomials.md)

## Proof depends on

- [The central coefficient of the sparse witness product](central-coefficient-of-the-witness-product.md)

## Sources

- Yu. V. Matiyasevich and J. Robinson, [*Two universal 3-quantifier representations of recursively enumerable sets*](https://arxiv.org/pdf/0802.1052v1#page=4), Teoriya Algorifmov i Matematicheskaya Logika, Moscow, 1974, pp. 112–123, read in the English translation arXiv:0802.1052v1, §3, Lemma 1, conditions (10), (12) and test (13), pp. 4–6.
