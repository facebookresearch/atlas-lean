# On a nonzero finite module over a Noetherian local ring, a quasi-regular sequence in the maximal ideal is regular

Let $(R,\mathfrak m)$ be a [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
that is a [local ring](../local-rings-and-residue-fields/local-ring.md) with [maximal ideal](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md) $\mathfrak m$.
Let $M$ be a nonzero [finitely generated module](../../modules/finitely-generated-module.md)
over $R$, let $c \geq 0$ be an integer, and let
$f_1,\ldots,f_c \in \mathfrak m$ be an $M$-quasi-regular sequence.
Then $f_1,\ldots,f_c$ is an $M$-[regular sequence](../regular-sequence.md).

## Expansion

- Define $M$-quasi-regular sequences (Stacks Tag 061P).
- Prove that for an $M$-quasi-regular sequence $f_1, \ldots, f_c$ and any $i$, the images of $f_{i+1}, \ldots, f_c$ form an $M/(f_1, \ldots, f_i)M$-quasi-regular sequence over $R/(f_1, \ldots, f_i)$ (Stacks Tag 061R).

## Depends on

- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../local-rings-and-residue-fields/local-ring.md)
- [Maximal ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Regular sequence on a module](../regular-sequence.md)

## Proof depends on

- [Krull's intersection theorem for finitely generated modules over a Noetherian local ring](../adic-and-derived-completion/krull-intersection-theorem.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.69 (Quasi-regular sequences), Tag 061S, <https://stacks.math.columbia.edu/tag/061S>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.69 (Quasi-regular sequences), Definition, Tag 061P, <https://stacks.math.columbia.edu/tag/061P>.
