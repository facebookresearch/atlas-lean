# A regular $F$-finite local ring is free over its $q$th powers

Let $(R,\mathfrak m)$ be a [regular](../../../../local-rings/regular-local-rings/regular-local-ring.md) [$F$-finite](f-finite.md) [commutative](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) [local ring](../../../../local-rings/local-rings-and-residue-fields/local-ring.md) of prime characteristic $p$, that is, $p$ is a [prime number](../../../../../NumberTheory/primes-primality/prime-number.md) and $p\cdot1=0$ in $R$, and let $q=p^e$ with $e\geq1$. Write $R^q=\{r^q\mid r\in R\}$ for its $q$th-power [subring](../../../../../Algebra/rings-and-fields/subring-with-identity.md). Then $R$ is [free](../../../../../LinearAlgebra/bases-and-dimension/free-module.md) as a module over $R^q$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Local ring](../../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Regular local ring](../../../../local-rings/regular-local-rings/regular-local-ring.md)
- [An $F$-finite ring](f-finite.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Subring containing the identity](../../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Prime number](../../../../../NumberTheory/primes-primality/prime-number.md)

## Proof depends on

- [Kaplansky's theorem on projective modules over local rings](../../../../modules/kaplansky-projective-local-free.md)
- [Finitely generated module](../../../../modules/finitely-generated-module.md)
- [A finitely presented flat module is projective](../../../../modules/finitely-presented-flat-modules-are-projective.md)

## Expansion

- Prove that the Frobenius map of a regular ring $R$ of prime characteristic makes $R$ a flat module over itself, that is, tensoring with $R$ through $F$ preserves injective maps of $R$-modules (used without proof in Blickle, Mustață and Smith, 2007, arXiv:math/0607660v2, §2, standing notation, p. 3, citing E. Kunz, *Characterization of regular local rings in characteristic p*, Amer. J. Math. 91 (1969)).
- Prove that if the Frobenius map of $R$ is finite and flat then $R$ is a [finitely generated](../../../../modules/finitely-generated-module.md) projective module over $R^p$, that is, a direct summand of a free $R^p$-module (stated without proof in Blickle, Mustață and Smith, 2007, arXiv:math/0607660v2, §2, standing notation, p. 3).
- Prove that if $R$ has a finite basis $v_1,\ldots,v_N$ over $R^p$, then the products $v_{i_0}v_{i_1}^{p}\cdots v_{i_{e-1}}^{p^{e-1}}$ with $1\le i_0,\ldots,i_{e-1}\le N$ form a basis of $R$ over $R^{p^e}$ (not covered in Blickle, Mustață and Smith, 2007, arXiv:math/0607660v2, §2.1, proof of Lemma 2.7(2), p. 6).

## Sources

- M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*, [arXiv:math/0607660v2](https://arxiv.org/pdf/math/0607660v2) (2007), read, §2, standing notation and Example 2.1, p. 3; §2.1, proof of Lemma 2.7(2), p. 6; published as Michigan Math. J. 57 (2008), 43–61.
