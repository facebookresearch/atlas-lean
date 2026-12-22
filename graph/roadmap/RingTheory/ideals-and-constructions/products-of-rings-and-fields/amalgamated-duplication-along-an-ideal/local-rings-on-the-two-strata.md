# Localizing the duplication at primes above a base prime

Let $D=R\bowtie I$ for a commutative ring $R$ with identity and a nonzero proper ideal $I$. Let $\mathfrak p$ be prime in $R$, let $I_{\mathfrak p}=IR_{\mathfrak p}$, and write $P_i=\pi_i^{-1}(\mathfrak p)$.

- If $I\not\subseteq\mathfrak p$, the diagonal induces an isomorphism $R_{\mathfrak p}\to D_{P_i}$ for each of the two distinct primes $P_i$.
- If $I\subseteq\mathfrak p$, there is a single prime $P=P_1=P_2$ above $\mathfrak p$, and $D_P$ is canonically isomorphic to $R_{\mathfrak p}\bowtie I_{\mathfrak p}$.

## Depends on

- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Extension and contraction of ideals along a ring homomorphism](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Amalgamated duplication of a ring along an ideal](the-amalgamated-duplication.md)
- [One or two primes over a prime of the base ring](the-primes-over-a-base-prime.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)

## Proof depends on

- [Going up for integral ring maps](../../../integral-extensions/krull-cohen-seidenberg-theory/going-up.md)
- [The pullback subring of two ring homomorphisms](../../../local-rings/local-rings-and-residue-fields/subring-of-compatible-pairs.md)
- [Projection kernels of the amalgamated duplication](the-two-projections-and-their-kernels.md)
- [The integral embeddings on either side of the duplication](the-two-integral-embeddings.md)
- [One or two primes over a prime of the base ring](the-primes-over-a-base-prime.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)

## Expansion

- Prove that, for $I\subseteq\mathfrak p$, applying $R_{\mathfrak p}\otimes_R-$ to the pullback square of $D\to R$, $D\hookrightarrow R\times R$, $r\mapsto(r,r+I)$ and $(x,y)\mapsto(x,y+I)$ gives a pullback square with corners $R_{\mathfrak p}\otimes_R D$, $R_{\mathfrak p}$, $R_{\mathfrak p}\times R_{\mathfrak p}$ and $R_{\mathfrak p}\times(R_{\mathfrak p}/I_{\mathfrak p})$ (used without proof in D'Anna and Fontana, 2007, proof of Theorem 3.8(c), arXiv v2, p. 14, citing M. Fontana, *Topologically defined classes of commutative rings*, Ann. Mat. Pura Appl. 123 (1980), 331–355, Proposition 1.9).
- Prove that, for $I\subseteq\mathfrak p$, the ring $R_{\mathfrak p}\otimes_R D$ is local with maximal ideal corresponding to $P$ (D'Anna and Fontana, 2007, proof of Theorem 3.8(c), arXiv v2, p. 15).
- Prove that, for $I\subseteq\mathfrak p$, the canonical map $D_P\to R_{\mathfrak p}\otimes_R D$ is an isomorphism (D'Anna and Fontana, 2007, proof of Theorem 3.8(c), arXiv v2, p. 15).

## Sources

- M. D’Anna and M. Fontana, *An amalgamated duplication of a ring along an ideal: the basic properties*, *Journal of Algebra and Its Applications* **6** (2007), no. 3, 443–459, DOI `10.1142/S0219498807002326`. Locators below refer to the [authors’ arXiv:math/0605602v2](https://arxiv.org/pdf/math/0605602v2): Theorem 3.8(a),(c), pp. 13–14, and proof, pp. 14–15.
