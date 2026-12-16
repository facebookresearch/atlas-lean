# Associated primes of a finite Cohen–Macaulay module are minimal in its support

Let $R$ be a [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md) that is a [local ring](../local-rings-and-residue-fields/local-ring.md). Let $M$ be a [finite](../../modules/finitely-generated-module.md) [Cohen–Macaulay module](cohen-macaulay-module.md) over $R$. Write $\operatorname{Ass}(M)$ for the associated primes of $M$. If $\mathfrak p \in \operatorname{Ass}(M)$, then for the [quotient ring](../../commutative-rings/quotient-ring.md) $R/\mathfrak p$,

$$
\dim(R/\mathfrak p) = \dim(\operatorname{Supp}(M)),
$$

where the dimensions are [Krull dimension](../krull-dimension/krull-dimension.md) and $\operatorname{Supp}(M)$ is the [support](../../modules/module-support.md) of $M$. Moreover, $\mathfrak p$ is a minimal prime in the support of $M$. In particular, $M$ has no embedded associated primes.

## Depends on

- [Cohen–Macaulay module over a Noetherian local ring](cohen-macaulay-module.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Krull dimension of a commutative semiring](../krull-dimension/krull-dimension.md)
- [Local ring](../local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Support of a module](../../modules/module-support.md)
- [Depth of a module over a local ring](local-depth.md)

## Proof depends on

- [Minimal primes over the annihilator of a finitely generated module over a Noetherian ring are associated primes](../../noetherian-and-artinian-rings/associated-primes-of-modules/minimal-primes-associated.md)

## Expansion

- Define the associated primes $\operatorname{Ass}(M)$ of a module.
- Prove that the [depth](local-depth.md) of $M$ satisfies $\operatorname{depth}(M) \le \dim(R/\mathfrak p)$ for every associated prime $\mathfrak p$ of a finite module $M$ over a Noetherian local ring $R$ (cited in the proof of Lemma 10.103.7).
- Prove that every associated prime of a module lies in its support (cited in the proof of Lemma 10.103.7).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.103 (Cohen-Macaulay modules), Lemma 10.103.7.
