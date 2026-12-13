# Revealing the mixing index in an f-divergence

Let $f$ be convex on $[0,\infty)$. Mix
pairs of finite output laws $(P_i,Q_i)$ using the same prior $\pi$ on $i$, and assume
$P_i(a)=0$ whenever $Q_i(a)=0$ and $\pi(i)>0$. The divergence of the joint laws with the index
revealed is the average of the component divergences; the divergence between the output
mixtures is no greater. Zero-weight rows and shared zero atoms are allowed.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.1, Proposition 7.2(4), (7.9), p. 117, gives the joint-law identity; §7.2, Theorem 7.5(c), pp. 120–121, gives the marginal bound. Here both are proved for finite sums with support inclusion on active rows, for any real generator convex on $[0,∞)$, without normalizing $f(1)$ or defining $f(0)$ by a limit. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
