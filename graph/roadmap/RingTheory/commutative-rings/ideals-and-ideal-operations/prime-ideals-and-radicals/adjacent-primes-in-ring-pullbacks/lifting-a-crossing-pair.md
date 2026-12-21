# Lifting adjacent primes across the projection kernel in a pullback along a surjective ring map

Take homomorphisms $\alpha:A\to C$ and $\beta:B\to C$ of commutative rings with identity, with $\beta$ surjective. Their pullback is the ring of compatible pairs

$$D=A\times_C B=\{(a,b)\in A\times B:\alpha(a)=\beta(b)\}.$$

Write $p_A:D\to A$ and $p_B:D\to B$ for the coordinate projections. Set $K=\ker(\beta)$ and $I=\ker(p_A)=\{0\}\times K$. Two primes $H'\subsetneq H''$ are **adjacent** if there is no prime strictly between them.

**D’Anna–Finocchiaro–Fontana, Proposition 2.7.** Suppose $H'\subsetneq H''$ are adjacent in $\operatorname{Spec}(D)$ and satisfy $I\not\subseteq H'$ and $I\subseteq H''$. One can choose primes $Q'\subsetneq Q''$ in $B$ such that

$$K\not\subseteq Q',\qquad p_B^{-1}(Q')=H',\qquad p_B^{-1}(Q'')=H''.$$

Adjacency is a hypothesis on the two primes in $D$; only strict inclusion is asserted for the lifts in $B$.

## Depends on

- Use [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) for the three rings and [Subring containing the identity](../../../../../Algebra/rings-and-fields/subring-with-identity.md) for the compatible pairs inside their two-factor product.
- [Ideal of a ring](../../ideal.md) and [Prime ideal of a commutative ring](../prime-ideal.md) specify the ideals and primes in the kernel conditions.
- [Extension and contraction of ideals along a ring homomorphism](../extension-and-contraction-of-ideals.md) identifies contraction with inverse image, here taken along the second projection.

## Proof depends on

- The off-kernel correspondence recalled in the proof gives a prime $Q'$ of $B$ missing some element of $K$ and contracting to $H'$ (p. 5). This correspondence has no page yet; see Expansion.
- Since $p_B^{-1}(Q'+K)=H'+I\subseteq H''$, the ideal $Q'+K$ misses the multiplicative set $p_B(D\setminus H'')$; [Zorn's lemma](../../../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md) gives a maximal such overideal $Q''$, which is prime by [Ideals maximal among those disjoint from a multiplicative subset are prime](../ideals-maximal-disjoint-from-multiplicative-set.md) (p. 5).
- [The preimage of a prime ideal under a ring homomorphism is prime](../preimage-of-prime-ideal.md) applies to $p_B^{-1}(Q'')$; since $H'\subsetneq H'+I\subseteq p_B^{-1}(Q'')\subseteq H''$, adjacency leaves $H''$ as its only possible value (p. 5).

## Expansion

A good expansion first adds a page for the off-kernel correspondence: when $\beta$ is surjective, contraction along $p_B$ is a bijection from the primes of $B$ not containing $K$ onto the primes of $D$ not containing $I$. The proof of Proposition 2.7 (p. 5) attributes it to M. Fontana, *Topologically defined classes of commutative rings*, *Annali di Matematica Pura ed Applicata* **123** (1980), 331–355, Theorem 1.4 (not read; unverified). Once that page exists and is linked from the first item under Proof depends on, every prerequisite of the proof has a page, and the node can be replaced by a statement page that keeps surjectivity on the $B$ side and the two different kernel conditions.

## Related results

- [One or two primes over a prime of the base ring](https://github.com/facebookresearch/atlas-lean/blob/7efbc11b9b3fea060cf4b0fe0ad17be51bc6f3ab/graph/roadmap/RingTheory/ideals-and-constructions/products-of-rings-and-fields/amalgamated-duplication-along-an-ideal/the-primes-over-a-base-prime.md) describes primes over a fixed prime along the diagonal embedding for a duplication, rather than lifting a chain across the projection kernel.

## Sources

- Marco D’Anna, Carmelo A. Finocchiaro and Marco Fontana, *Properties of chains of prime ideals in an amalgamated algebra along an ideal*, *Journal of Pure and Applied Algebra* **214** (2010), no. 9, 1633–1641. DOI `10.1016/j.jpaa.2009.12.008`; Zbl 1191.13006. Locators for [arXiv:1001.0472v1](https://arxiv.org/abs/1001.0472v1): Definition 2.2, p. 3; Proposition 2.7 and its proof, p. 5, including the lower-prime correspondence attributed there to [13, Theorem 1.4].
