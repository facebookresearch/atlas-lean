# Lattice tests for primality and the radical of a Laurent binomial ideal

Let $k$ be algebraically closed, $S=k[x_1^{\pm1},\ldots,x_n^{\pm1}]$, and $I(\rho)=(x^u-\rho(u):u\in L)$ for a homomorphism $\rho:L\to k^\times$ on a subgroup of $\mathbb Z^n$. Its full saturation is

$$\operatorname{Sat}(L)=\{u\in\mathbb Z^n:du\in L\text{ for some integer }d\ge1\}.$$

The ideal $I(\rho)$ is prime exactly when $L$ is a direct summand of $\mathbb Z^n$, equivalently when $L=\operatorname{Sat}(L)$.

For the radical, put $p=\operatorname{char}k$. If $p>0$, let $\operatorname{Sat}_p(L)$ be the preimage in $\operatorname{Sat}(L)$ of the subgroup of $\operatorname{Sat}(L)/L$ consisting of elements of $p$-power order. In characteristic zero set $\operatorname{Sat}_0(L)=L$. There is a unique character $\sigma$ on $\operatorname{Sat}_p(L)$ extending $\rho$, and

$$\sqrt{I(\rho)}=I(\sigma).$$

In particular $I(\rho)$ is radical in characteristic zero; this does not require $L$ to be fully saturated.

## Depends on

- [The unique partial character of a proper Laurent binomial ideal](recovering-the-partial-character.md), for the partial character and the definition of its Laurent ideal.
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Multiplication-preserving maps and group homomorphisms](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Radical of an ideal](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)
- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [Smith normal form](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/smith-normal-form.md), applied to the inclusion of the exponent subgroup in the free abelian group.
- [The radical of an ideal is the intersection of the prime ideals containing it](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md), for the radical represented as an intersection of primes.

In diagonal coordinates the lattice inclusion has elementary divisors. Theorem 2.1(d) separates extension by roots of order prime to the characteristic from the unique extension along a $p$-power index; Corollary 2.2 identifies which extension gives the radical.

## Expansion

Formalize the direct-summand primeness test and the radical from the unprimed saturation in Eisenbud–Sturmfels, Theorem 2.1(c) and Corollary 2.2 (pp. 11–14).

## Related results

- [Primary ideals and their specified radicals](../primary-ideal.md)

## Sources

- David Eisenbud and Bernd Sturmfels, [*Binomial Ideals*](https://doi.org/10.1215/S0012-7094-96-08401-X), *Duke Mathematical Journal* 84 (1996), 1–45, §2, Theorem 2.1(c), pp. 11–12, and the saturation conventions and radical formula of Corollary 2.2, pp. 13–14.
