# Comparison with two successive Frobenius roots

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, let $q=p^e$ and $q'=p^{e'}$ with $e,e'\geq1$, and let $I$ be an ideal of $R$. Then

$$I^{[1/(qq')]}\subseteq \left(I^{[1/q]}\right)^{[1/q']}.$$

The right side takes the $q$th root first, followed by the $q'$th root.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)
- [The least ideal defining a Frobenius root](least-root.md)

## Proof depends on

- [The least ideal defining a Frobenius root](least-root.md): defining containment at both root stages and minimality of the $(qq')$th root.
- [Generators and iteration of Frobenius powers](generators-and-iteration.md)
- Monotonicity of a Frobenius bracket power on ideals, $J\subseteq K\implies J^{[q]}\subseteq K^{[q]}$ for ideals $J,K$ of $R$: a required source step.

## Expansion

Proof inputs without a page:

- State and prove monotonicity of Frobenius bracket powers on ideals, $J\subseteq K\implies J^{[q]}\subseteq K^{[q]}$, which the proof of Lemma 2.4(5) uses without stating it.

## Related results

- [Adding iteration indices composes the Frobenius endomorphisms](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/composition.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2.1, Lemma 2.4(5), p. 4, and its leastness argument on p. 5.
