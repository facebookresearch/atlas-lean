# Coefficient powers in a containing Frobenius power

Let $R$ be a [commutative ring](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) of prime characteristic $p$ (that is, $p$ is a [prime number](../../../../../NumberTheory/primes-primality/prime-number.md) and $p\cdot1=0$ in $R$), which is *regular*, meaning that $R$ is [Noetherian](../../../../noetherian-and-artinian-rings/noetherian-ring.md) and its [localization](../../../../../Algebra/modules/module-localization.md) at every prime ideal is a [regular local ring](../../../../local-rings/regular-local-rings/regular-local-ring.md), and *$F$-finite*, meaning that $R$ is a [finitely generated module](../../../../modules/finitely-generated-module.md) over its subring $R^p=\{x^p:x\in R\}$, let $e\geq1$ be an integer, and set $q=p^e$ and $R^q=\{a^q:a\in R\}$. Assume that $R$ is [free](../../../../../LinearAlgebra/bases-and-dimension/free-module.md) over $R^q$ with finite basis $v_1,\ldots,v_N$. Let $J=(g_1,\ldots,g_m)$ be an [ideal](../../ideal.md) of $R$, and let $h\in R$ have expressions

$$
h=\sum_{j=1}^N a_j^qv_j=\sum_{\ell=1}^m b_\ell g_\ell^q,
\qquad a_j,b_\ell\in R.
$$

For $1\leq j\leq N$, let $\varphi_j\in\operatorname{Hom}_{R^q}(R,R^q)$ be the $R^q$-[linear](../../../../../Algebra/modules/linear-map.md) functional with $\varphi_j(v_k)=1$ if $j=k$ and $\varphi_j(v_k)=0$ otherwise. Then, for every $1\leq j\leq N$,

$$
a_j^q=\varphi_j(h)=\sum_{\ell=1}^m g_\ell^q\varphi_j(b_\ell)\in J^{[q]},
$$

where $J^{[q]}$ is the [Frobenius power](bracket-power.md) of $J$.

The generating family of $J$ may be empty; in that case $J=(0)$ and the second expression for $h$ is the empty sum, equal to zero.

## Depends on

- [Prime number](../../../../../NumberTheory/primes-primality/prime-number.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md)
- [Regular local ring](../../../../local-rings/regular-local-rings/regular-local-ring.md)
- [Finitely generated module](../../../../modules/finitely-generated-module.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)

## Proof depends on

- [Evaluation of the dual basis](../../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/dual-bases-of-perfect-pairings/dual-basis-apply.md)
- [Generators and iteration of Frobenius powers](generators-and-iteration.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*, Michigan Math. J. 57 (2008), 43–61, read in the publisher's PDF, <https://projecteuclid.org/journalArticle/Download?urlId=10.1307%2Fmmj%2F1220879396> (SHA-256 a543ef98468c3fb63ff1debed02b1411924b83b92d03040958890124bc6df1b0, fetched 18 December 2026), §2.1, Proposition 2.5 (p. 46) and its proof (p. 47).
