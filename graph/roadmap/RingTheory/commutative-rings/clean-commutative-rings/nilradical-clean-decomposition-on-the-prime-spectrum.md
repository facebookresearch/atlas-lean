# Testing a nilradical-clean decomposition on the prime spectrum

**Lemma.** Let $R$ be a commutative ring with identity, let $N$ be its nilradical, and take $a,e\in R$ with $e^2=e$. Write $V(a)$ for the set of prime ideals containing $a$ and $U(e)$ for the set of prime ideals not containing $e$. Then $a-e$ is a unit and $ae\in N$ if and only if $V(a)=U(e)$.

If $ae\in N$, every prime ideal contains at least one of $a$ and $e$. If $a-e$ is a unit, no prime ideal contains both. Conversely, the equality of the two sets says that each prime ideal contains exactly one of $a$ and $e$. Thus $ae$ lies in every prime ideal, and $a-e$ lies in none, so $ae\in N$ and $a-e$ is a unit.

## Depends on

- [Prime ideal of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Nilradical of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md)

## Proof depends on

- [The nilradical of a commutative ring is the intersection of its prime ideals](../ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical-intersection-of-primes.md)
- [Every maximal ideal of a commutative ring is prime](../ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal-is-prime.md)
- [Every proper ideal of a commutative ring lies in a maximal ideal](../ideals-and-ideal-operations/prime-ideals-and-radicals/proper-ideal-in-maximal-ideal.md)

## Sources

- Wolf Iberkleid and Warren Wm. McGovern, [*Classes of Commutative Clean Rings*](https://www.numdam.org/item/AFST_2010_6_19_S1_101_0.pdf), Annales de la Faculté des Sciences de Toulouse, série 6, 19, special issue (2010), §2, Definition 2.1, p. 105; Theorem 2.3, proof of (2) to (3), p. 107, using the sign in (1), and the prime-ideal argument at the end of the proof of (6) to (1), p. 108.
