# A Frobenius membership test for the prime exponent

Let $R$ be a [commutative ring](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) of prime characteristic $p$ (that is, $p$ is a [prime number](../../../../../NumberTheory/primes-primality/prime-number.md) and $p\cdot1=0$ in $R$), which is *regular*, meaning that $R$ is [Noetherian](../../../../noetherian-and-artinian-rings/noetherian-ring.md) and its [localization](../../../../../Algebra/modules/module-localization.md) at every prime ideal is a [regular local ring](../../../../local-rings/regular-local-rings/regular-local-ring.md), and *$F$-finite*, meaning that $R$ is a [finitely generated module](../../../../modules/finitely-generated-module.md) over its subring $R^p=\{x^p:x\in R\}$. Assume that its Frobenius endomorphism $F:R\to R$, given by $F(u)=u^p$, is [faithfully flat](../../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithfully-flat-module.md). For every [ideal](../../ideal.md) $J$ of $R$ and every $u\in R$,

$$
u^p\in J^{[p]}\quad\Longleftrightarrow\quad u\in J.
$$

Here $J^{[p]}$ is the [Frobenius power](bracket-power.md) of $J$. The quantifiers include $J=(0)$, $J=R$, and $u=0$.

## Depends on

- [Prime number](../../../../../NumberTheory/primes-primality/prime-number.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md)
- [Regular local ring](../../../../local-rings/regular-local-rings/regular-local-ring.md)
- [Finitely generated module](../../../../modules/finitely-generated-module.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)
- [Faithfully flat module](../../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithfully-flat-module.md)

## Proof depends on

- [Extension and contraction of ideals along a ring homomorphism](../../prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)

## Expansion

- Find a source for: an ideal of $R$ is the [contraction of its extension](../../prime-ideals-and-radicals/extension-and-contraction-of-ideals.md) along a faithfully flat ring map $R\to S$.
- Prove that extension of scalars along the Frobenius map carries $R/J$ to $R/J^{[p]}$, that is, $R\otimes_{R,F}R/J\cong R/J^{[p]}$ as $R$-modules (stated without proof in Blickle, Mustață and Smith, 2008, §2, p. 44).

## Sources

- M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*, Michigan Math. J. 57 (2008), 43–61, read in the publisher's PDF, <https://projecteuclid.org/journalArticle/Download?urlId=10.1307%2Fmmj%2F1220879396> (SHA-256 a543ef98468c3fb63ff1debed02b1411924b83b92d03040958890124bc6df1b0, fetched 18 December 2026), §2, p. 44.
