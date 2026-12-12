# Prime exponents in the quotient of two nonzero ideals of a principal ideal domain

Let $I=(a)$ and $J=(b)$ be nonzero ideals of a principal ideal domain $R$. Write the generators up to units using one finite list of pairwise nonassociate primes $p_1,\ldots,p_t$: the exponent of $p_i$ is $u_i$ in $a$ and $v_i$ in $b$, with exponent zero when it is absent. The ideal quotient $(I:J)$ consists of the $r\in R$ with $rJ\subseteq I$. Then

$$
(I:J)=\left(\prod_{i=1}^{t}p_i^{\max(u_i-v_i,\,0)}\right).
$$

The product is $1$ for an empty list.

## Depends on

- [Principal ideal ring and principal ideal domain](../../factorization-domains/principal-ideal-ring.md)
- [Ideal of a ring](../ideal.md)
- [Finite set](../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

- [Testing a generating set suffices for the colon of a submodule](testing-a-generating-set.md)
- [Every principal ideal domain is a unique factorization domain](../../factorization-domains/principal-ideal-domain-is-unique-factorization-domain.md)
- [Ideal of a ring](../ideal.md)

## Expansion

Gathmann’s Example 1.4(d) computes the generator by comparing the prime exponents in the divisibility condition $a\mid rb$.

## Sources

- Andreas Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), TU Kaiserslautern course notes, 2013/14, Example 1.4(d), p. 10, with the common list of primes and the nonzero-ideal hypotheses in the introduction to that example.
- Ben Lynn, [*Commutative Algebra: Ideal Quotients*](https://crypto.stanford.edu/pbc/notes/commalg/idealquotient.html), revision of 30 January 2026 (server Last-Modified), positive-integer example, for the specialization to the ideals of the integers.

## Related reading

- [Colon of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/colon-ideal.md)
