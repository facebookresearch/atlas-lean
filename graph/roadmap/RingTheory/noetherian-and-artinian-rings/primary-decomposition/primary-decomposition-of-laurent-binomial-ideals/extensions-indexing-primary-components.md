# Character extensions indexing the minimal primary components

Let $k$ be algebraically closed of characteristic $p\ge0$ and let $S=k[x_1^{\pm1},\ldots,x_n^{\pm1}]$. Fix a partial character $\rho:L\to k^\times$ and the Laurent binomial ideal $I(\rho)=(x^u-\rho(u):u\in L)$. Write $M=\operatorname{Sat}(L)$ for the full saturation of $L\subseteq\mathbb Z^n$.

For $p>0$, let $M'=\operatorname{Sat}'_p(L)$ be the intermediate lattice for which $M'/L$ is the subgroup of $M/L$ of elements of order prime to $p$. For $p=0$ take $M'=M$. Set $g=[M':L]$. There are exactly $g$ extensions $\rho_1,\ldots,\rho_g$ of $\rho$ to $M'$. Each $\rho_j$ extends uniquely to a character $\widetilde\rho_j$ on $M$.

A minimal primary decomposition and the associated primes of the quotient are

$$I(\rho)=\bigcap_{j=1}^g I(\rho_j),\qquad \operatorname{Ass}_S(S/I(\rho))=\{I(\widetilde\rho_j):1\le j\le g\}.$$

For each $j$, the component $I(\rho_j)$ is $I(\widetilde\rho_j)$-primary. All the displayed primes are minimal over $I(\rho)$. Thus the components are indexed at the **prime-to-$p$ saturation**, not at the $p$-power saturation used for the radical.

## Depends on

- [The unique partial character of a proper Laurent binomial ideal](recovering-the-partial-character.md), for the partial character and the definition of its Laurent ideal.
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Multiplication-preserving maps and group homomorphisms](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Primary ideals and their specified radicals](../primary-ideal.md)
- [Minimal primary decompositions of ideals](../minimal-decomposition.md)
- [Testing an associated prime by embedding a cyclic quotient](../../associated-primes-of-modules/cyclic-submodule-test.md)

## Proof depends on

- [Lattice tests for primality and the radical of a Laurent binomial ideal](primality-and-the-radical.md), for primality at full saturation and the radical of each component.
- [A finite subgroup of the units of an integral domain is cyclic](../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md), for cyclicity. For the extension count, Eisenbud–Sturmfels, proof of Corollary 2.2 (p. 14), use algebraic closedness: for a prime $\ell\ne p$ and $d\ge1$ there are exactly $\ell^d$ roots of $T^{\ell^d}=1$, whereas in characteristic $p>0$ the only $p$-power root of unity is $1$.
- [Associated primes of the middle term of an exact sequence](../../associated-primes-of-modules/associated-primes-in-an-exact-sequence.md), applied along the filtration in the proof of Corollary 2.2 (p. 14): its successive quotients are the same domain $S/I(\widetilde\rho_j)$, so no other associated prime occurs in the component.

Theorem 2.1(d) gives the intersection after extending along the prime-to-characteristic index and a filtration for the remaining $p$-power index. Corollary 2.2 uses the filtration to establish primaryness, not merely equality of radicals.

## Expansion

Formalize the two stages of character extension and the minimal primary decomposition in Eisenbud–Sturmfels, Corollary 2.2 (pp. 13–14).

## Related results

- [The least prime containing a primary ideal](../least-prime.md)

## Sources

- David Eisenbud and Bernd Sturmfels, [*Binomial Ideals*](https://doi.org/10.1215/S0012-7094-96-08401-X), *Duke Mathematical Journal* 84 (1996), 1–45, §2, Theorem 2.1(d), pp. 11–13, and Corollary 2.2, pp. 13–14.
