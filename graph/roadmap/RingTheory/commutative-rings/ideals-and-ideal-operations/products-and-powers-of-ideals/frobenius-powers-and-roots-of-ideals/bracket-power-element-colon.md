# Frobenius powers of colons by an element

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, and let $q=p^e$ for an integer $e\geq 1$. For an ideal $J$ of $R$ and an element $s\in R$, set $(J:s)=\{x\in R:sx\in J\}$. Then

$$
(J:s)^{[q]}=(J^{[q]}:s^q).
$$

There is no requirement that $s$ be a nonzerodivisor.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [An $F$-finite ring](f-finite.md)
- [Frobenius power of an ideal](bracket-power.md)

## Proof depends on

- [Frobenius power of an ideal](bracket-power.md), for the ideal obtained by extension of scalars along Frobenius.
- [Tensoring with a flat module preserves exactness](../../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md), applied to extension of scalars along the iterated Frobenius.

## Proof

The kernel of multiplication by $s$ on $R/J$ is $(J:s)/J$. By regularity, the iterated Frobenius $F^e:R\to R$, $x\mapsto x^q$, is flat. Extension of scalars along $F^e$ takes $R/J$ to $R/J^{[q]}$ and the multiplication map to multiplication by $s^q$. By exactness it takes the original kernel, as a submodule of the new quotient, to $(J:s)^{[q]}/J^{[q]}$. The kernel of the new multiplication map is also $(J^{[q]}:s^q)/J^{[q]}$. Taking preimages in $R$ proves the equality.

## Remarks

The citation refers to the arXiv preprint version.

## Sources

- M. Blickle, M. Mustață, and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/html/math/0607660v2), arXiv:math/0607660v2 (2007), §2, opening notation for exact Frobenius base change and its action on quotients; §2.1, proof of Lemma 2.7(1) (p. 6); §2.3, the calculation leading to equation (6) for the same colon identity.
