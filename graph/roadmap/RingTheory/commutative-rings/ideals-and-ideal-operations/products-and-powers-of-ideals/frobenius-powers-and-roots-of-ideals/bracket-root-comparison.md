# Comparison between a bracket power and its Frobenius root

Suppose $R$ is a [commutative ring](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) of prime characteristic $p$, meaning that $p$ is a [prime number](../../../../../NumberTheory/primes-primality/prime-number.md) with $p\cdot1=0$ in $R$, which is *regular*, meaning that $R$ is [Noetherian](../../../../noetherian-and-artinian-rings/noetherian-ring.md) and its [localization](../../../../../Algebra/modules/module-localization.md) at every prime ideal is a [regular local ring](../../../../local-rings/regular-local-rings/regular-local-ring.md), and *$F$-finite*, meaning that $R$ is a [finitely generated module](../../../../modules/finitely-generated-module.md) over its subring $R^p=\{x^p:x\in R\}$. Let $q=p^e$, $q'=p^{e'}$ with $e,e'\geq1$. Write $J^{[r]}$ for the [bracket power](bracket-power.md) and $J^{[1/r]}$ for the [Frobenius root](least-root.md) of an ideal $J$ at a power $r$ of $p$, with the convention that $J^{[1]}=J^{[1/1]}=J$. For each [ideal](../../ideal.md) $J$ of $R$, if $q'\geq q$ then

$$ (J^{[q']})^{[1/q]} = J^{[q'/q]} \subseteq (J^{[1/q]})^{[q']}; $$

and if $q\geq q'$ then

$$ (J^{[q']})^{[1/q]} = J^{[1/(q/q')]} \subseteq (J^{[1/q]})^{[q']}. $$

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Prime number](../../../../../NumberTheory/primes-primality/prime-number.md)
- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md)
- [Regular local ring](../../../../local-rings/regular-local-rings/regular-local-ring.md)
- [Finitely generated module](../../../../modules/finitely-generated-module.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)
- [The least ideal defining a Frobenius root](least-root.md)

## Proof depends on

- [Generators and iteration of Frobenius powers](generators-and-iteration.md)
- [Frobenius powers preserve ideal inclusion](bracket-powers-preserve-inclusion.md)
- [The Frobenius map of a regular $F$-finite ring is finite projective](frobenius-is-finite-projective-on-a-regular-f-finite-ring.md), for flatness of the iterated Frobenius map
- [Faithfully flat ring maps](../../../../modules/flatness-and-faithfully-flat-descent/faithfully-flat-ring-maps/faithfully-flat-ring-maps.md), for the iterated Frobenius map
- [An ideal is the contraction of its faithfully flat extension](../../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithfully-flat-detection-and-descent/contracting-an-extended-ideal.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*, Michigan Math. J. 57 (2008), 43–61, read in the publisher's PDF, <https://projecteuclid.org/journalArticle/Download?urlId=10.1307%2Fmmj%2F1220879396> (SHA-256 a543ef98468c3fb63ff1debed02b1411924b83b92d03040958890124bc6df1b0, fetched 18 December 2026), §2.1, Lemma 2.4(iv) and its proof, p. 46.
