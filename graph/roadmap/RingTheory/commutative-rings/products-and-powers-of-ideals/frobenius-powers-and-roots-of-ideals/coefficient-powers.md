# Coefficient powers in a containing Frobenius power

Let $R$ be a [commutative ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) of prime characteristic $p$ (that is, $p$ is a [prime number](../../../../NumberTheory/primes-primality/prime-number.md) and $p\cdot1=0$ in $R$), let $e\geq1$ be an integer, and set $q=p^e$ and $R^q=\{a^q:a\in R\}$. Assume that $R$ is [free](../../../../LinearAlgebra/bases-and-dimension/free-module.md) over $R^q$ with finite basis $v_1,\ldots,v_N$. Let $J=(g_1,\ldots,g_m)$ be an [ideal](../../ideal.md) of $R$, and let $h\in R$ have expressions

$$
h=\sum_{j=1}^N a_j^qv_j=\sum_{\ell=1}^m b_\ell g_\ell^q,
\qquad a_j,b_\ell\in R.
$$

For $1\leq j\leq N$, let $\varphi_j\in\operatorname{Hom}_{R^q}(R,R^q)$ be the $R^q$-[linear](../../../../Algebra/modules/linear-map.md) functional with $\varphi_j(v_k)=1$ if $j=k$ and $\varphi_j(v_k)=0$ otherwise. Then, for every $1\leq j\leq N$,

$$
a_j^q=\varphi_j(h)=\sum_{\ell=1}^m g_\ell^q\varphi_j(b_\ell)\in J^{[q]},
$$

where $J^{[q]}$ is the [Frobenius power](bracket-power.md) of $J$.

The generating family of $J$ may be empty; in that case $J=(0)$ and the second expression for $h$ is the empty sum, equal to zero.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)

## Proof depends on

- [Evaluation of the dual basis](../../../../LinearAlgebra/linear-maps-and-duality/dual-bases-of-perfect-pairings/dual-basis-apply.md)
- [Generators and iteration of Frobenius powers](generators-and-iteration.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*, [arXiv:math/0607660v2](https://arxiv.org/pdf/math/0607660v2) (2007), read, §2.1, proof of Proposition 2.5, pp. 5–6; published as Michigan Math. J. 57 (2008), 43–61.
