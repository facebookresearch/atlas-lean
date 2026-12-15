# A basis over $q$th powers persists under completion

Let $(R,\mathfrak m)$ be a [regular](../../../local-rings/regular-local-rings/regular-local-ring.md) [$F$-finite](f-finite.md) [commutative](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) [local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md) of prime characteristic $p$, let $q=p^e$ with $e\geq1$, and let $\widehat R$ be its [$\mathfrak m$-adic completion](../../../local-rings/adic-completion/functoriality-of-adic-completions/completed-module-as-compatible-residues.md). Write $R^q=\{r^q\mid r\in R\}$ and $(\widehat R)^q=\{x^q\mid x\in\widehat R\}$ for the respective $q$th-power [subrings](../../../../Algebra/rings-and-fields/subring-with-identity.md). Every finite [basis](../../../../LinearAlgebra/bases-and-dimension/free-module.md) of $R$ as an $R^q$-[module](../../../../Algebra/modules/module.md) maps under the canonical completion map $R\to\widehat R$ to a basis of $\widehat R$ as an $(\widehat R)^q$-module.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Regular local ring](../../../local-rings/regular-local-rings/regular-local-ring.md)
- [An $F$-finite ring](f-finite.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [The adic completion of a module as compatible residues](../../../local-rings/adic-completion/functoriality-of-adic-completions/completed-module-as-compatible-residues.md)

## Proof depends on

None.

## Expansion

- Prove that, when the Frobenius map of $R$ is finite, extension of scalars along $F$ commutes with the inverse limit $\widehat R=\varprojlim_n R/\mathfrak m^n$ (Blickle–Mustață–Smith, Example 2.1, arXiv p. 3).
- Prove that if $R$ has a finite basis $v_1,\ldots,v_N$ over $R^p$, then the products $v_{i_0}v_{i_1}^{p}\cdots v_{i_{e-1}}^{p^{e-1}}$ with $1\le i_0,\ldots,i_{e-1}\le N$ form a basis of $R$ over $R^{p^e}$ (used without proof in Blickle–Mustață–Smith, proof of Lemma 2.7(2), arXiv p. 6).
- Define the ring structure on the $\mathfrak m$-adic completion $\widehat R$ and its canonical ring map $R\to\widehat R$ (used without definition in Blickle–Mustață–Smith, Example 2.1, arXiv p. 3).
- Define the tensor product of modules over a commutative ring (used without definition in Blickle–Mustață–Smith, Example 2.1, arXiv p. 3).

## Sources

- M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*, Michigan Math. J. 57 (2008), 43–61; [arXiv:math/0607660v2](https://arxiv.org/pdf/math/0607660v2) (1 May 2007), §2, Example 2.1, arXiv p. 3; §2.1, proof of Lemma 2.7(2), arXiv p. 6.
