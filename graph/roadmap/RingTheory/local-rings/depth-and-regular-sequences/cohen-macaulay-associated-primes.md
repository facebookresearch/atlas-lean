# Associated primes of a finite Cohen–Macaulay module are minimal in its support

Let $R$ be a [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md) that is a [local ring](../local-rings-and-residue-fields/local-ring.md). Let $M$ be a [finite](../../modules/finitely-generated-module.md) [Cohen–Macaulay module](cohen-macaulay-module.md) over $R$. Write $\operatorname{Ass}(M)$ for the associated primes of $M$. If $\mathfrak p \in \operatorname{Ass}(M)$, then for the [quotient ring](../../commutative-rings/quotient-ring.md) $R/\mathfrak p$,

$$
\dim(R/\mathfrak p) = \dim(\operatorname{Supp}(M)),
$$

where the dimensions are [Krull dimension](../krull-dimension/krull-dimension.md) and $\operatorname{Supp}(M)$ is the [support](../../modules/module-support.md) of $M$. Moreover, $\mathfrak p$ is a minimal prime in the support of $M$. In particular, $M$ has no embedded associated primes.

## Expansion

A good expansion of this node links, under Proof depends on, the results its proof uses that have no page of their own: the depth inequality $\operatorname{depth}(M) \le \dim(R/\mathfrak p)$ for $\mathfrak p \in \operatorname{Ass}(M)$; that $\mathfrak p \in \operatorname{Supp}(M)$ with $\dim(R/\mathfrak p) \le \dim(\operatorname{Supp}(M))$; that the minimal primes in the support are the minimal elements of $\operatorname{Ass}(M)$, giving no embedded associated primes (proof of Lemma 10.103.7, The Stacks Project, Section 10.103 (Cohen-Macaulay modules)).

## Depends on

- [Cohen–Macaulay module over a Noetherian local ring](cohen-macaulay-module.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Krull dimension of a commutative semiring](../krull-dimension/krull-dimension.md)
- [Local ring](../local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Support of a module](../../modules/module-support.md)

## Proof depends on

- The Stacks Project, Section 10.103 (Cohen-Macaulay modules): for $\mathfrak p \in \operatorname{Ass}(M)$, $\operatorname{depth}(M) \le \dim(R/\mathfrak p)$.
- The Stacks Project, Section 10.103 (Cohen-Macaulay modules): $\mathfrak p \in \operatorname{Supp}(M)$ and hence $\dim(R/\mathfrak p) \le \dim(\operatorname{Supp}(M))$.
- The Stacks Project, Section 10.103 (Cohen-Macaulay modules): the minimal primes in the support of $M$ are the minimal elements of $\operatorname{Ass}(M)$, and hence $M$ has no embedded associated primes.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.103 (Cohen-Macaulay modules), Lemma 10.103.7.
