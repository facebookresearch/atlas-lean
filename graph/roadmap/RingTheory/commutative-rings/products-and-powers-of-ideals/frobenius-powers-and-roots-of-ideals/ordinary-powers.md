# An ordinary ideal power inside a higher Frobenius-root bound

Suppose $R$ is a regular $F$-finite commutative ring of prime characteristic $p$, and $q=p^e$, $q'=p^{e'}$ with $e,e'\geq1$. For each ideal $I$ of $R$,

$$ I^{[1/q]}\subseteq (I^{q'})^{[1/(qq')]}.$$

The inner $I^{q'}$ on the right is an ordinary power, whereas the outer brackets denote the Frobenius root.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [The least ideal defining a Frobenius root](least-root.md)

## Proof depends on

- [Comparison between a bracket power and its Frobenius root](bracket-root-comparison.md)
- [Frobenius roots preserve inclusion and sums](inclusion-and-sums.md)

## Expansion

Proof inputs:
- Prove $I^{[1/q]} = (I^{[q']})^{[1/(qq')]}$ from the comparison between a bracket power and its root.
- Prove $I^{[q']} \subseteq I^{q'}$: a bracket power lies in the ordinary power of the same exponent.
- Prove $(I^{[q']})^{[1/(qq')]} \subseteq (I^{q'})^{[1/(qq')]}$ from preservation of inclusion by Frobenius roots.

## Related results

- [Adding iteration indices composes the Frobenius endomorphisms](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/composition.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2.1, Lemma 2.4(6), p. 4, and the last paragraph of the proof, p. 5.
