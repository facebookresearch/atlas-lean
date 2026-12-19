# Dimitrov's lower bound for the house of an algebraic integer

Let $K$ be a number field
and let $\alpha \in K$ be a nonzero algebraic integer that is not a root of unity. Let $d'$ be
the number of distinct values of the argument $\arg \sigma(\alpha)$ as $\sigma$ ranges over the
ring homomorphisms $K \to \mathbb{C}$. Then the house of $\alpha$, the maximum of
$|\sigma(\alpha)|$ over these $\sigma$, is at least $2^{1/(4d')}$.

## Sources

- James McKee and Chris Smyth, *Around the Unit Circle*, Chapter 4, Theorem 4.1; V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*, arXiv:1912.12545v1 (28 December 2019), Theorem 1, which states that the house of a root of a monic irreducible non-cyclotomic $P \in \mathbb{Z}[X]$ of degree $n > 1$ is at least $2^{1/(4n)}$, and which the paper presents as its proof of the Schinzel–Zassenhaus conjecture; Theorem 1 states the bound with the degree $n$ in place of $d'$. Annals of Mathematics lists the paper, as *The Schinzel–Zassenhaus conjecture*, under "To appear in forthcoming issues" (listing read 11 December 2026). Problem `dimitrov` of the lean-eval benchmark.
