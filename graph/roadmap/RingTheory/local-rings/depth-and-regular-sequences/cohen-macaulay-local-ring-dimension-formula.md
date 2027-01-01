# Dimension formula for a Cohen–Macaulay local ring

For a [Cohen–Macaulay local ring](cohen-macaulay-local-ring.md) $R$ and every [prime ideal](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md) $\mathfrak p$ of $R$,

$$
\dim R = \dim R_{\mathfrak p} + \dim R/\mathfrak p,
$$

that is, $\dim R = \operatorname{ht} \mathfrak p + \dim R/\mathfrak p$. Here $\dim$ is the [Krull dimension](../krull-dimension/krull-dimension.md), $R_{\mathfrak p}$ is the [localization at $\mathfrak p$](../../ideals-and-constructions/localization-of-rings-and-modules/localization-at-a-prime-ideal/localization-at-a-prime-ideal.md), $\operatorname{ht} \mathfrak p$ is the [height](../krull-dimension/height-of-prime-ideal.md) of $\mathfrak p$ and $R/\mathfrak p$ is the [quotient ring](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md). Moreover, every maximal chain of prime ideals of $R$ has length $\dim R$. A chain $\mathfrak p_0 \subsetneq \cdots \subsetneq \mathfrak p_n$ of prime ideals of $R$ is *maximal* when no further prime ideal fits into it, below $\mathfrak p_0$, above $\mathfrak p_n$ or between two consecutive members.

## Depends on

- [Cohen–Macaulay local ring](cohen-macaulay-local-ring.md)
- [Krull dimension of a commutative semiring](../krull-dimension/krull-dimension.md)
- [Prime ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Localization at a prime ideal](../../ideals-and-constructions/localization-of-rings-and-modules/localization-at-a-prime-ideal/localization-at-a-prime-ideal.md)
- [Height of a prime ideal](../krull-dimension/height-of-prime-ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [Maximal chains of primes under a Cohen–Macaulay module of full support](maximal-prime-chains-under-a-full-support-cm-module.md), applied to the module $R$, whose support is $\operatorname{Spec}(R)$.
- [The height of a prime ideal of a commutative ring equals the Krull dimension of the localization at it](../height-equals-dimension-localization.md)
- [The annihilator cuts out the support of a finite module](../graduate-commutative-algebra/supports-and-annihilators/finite-module.md), for $\operatorname{Supp}(R) = V(0) = \operatorname{Spec}(R)$.
- [Cohen–Macaulay module over a Noetherian local ring](cohen-macaulay-module.md), for $R$ as a Cohen–Macaulay module over itself.

## Sources

- The Stacks Project Authors, *The Stacks Project*, version 586f51c (24 December 2026, the latest commit the site listed when it was read on 29 December 2026), Section 10.104 (Cohen–Macaulay rings), Lemmas 10.104.3 and 10.104.4 with their proofs, <https://stacks.math.columbia.edu/tag/00N9> and <https://stacks.math.columbia.edu/tag/00NA>.
