# Rényi moments control the upper likelihood tail of relative entropy

For positive laws $p,q$ on a finite alphabet, write $r=p/q$ and let $a>0$ be the excess of
Rényi order over one. If $b>0$ and $a\log b\ge1$, the contribution of $r>b$ to KL is at most
$(\log b)b^{-a}\exp(aD_{1+a}(p\Vert q))$. The same tail has $p$-probability at most
$b^{-a}\exp(aD_{1+a}(p\Vert q))$. Both divergences use nats, and the Rényi moment is
$\sum_x p(x)r(x)^a$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part I, Exercise I.59(a), p. 189, asks for a divergence tail estimate at $b>e^{1/(\lambda-1)}$. The finite positive-law version in nats including the threshold endpoint, and the accompanying probability bound, are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
