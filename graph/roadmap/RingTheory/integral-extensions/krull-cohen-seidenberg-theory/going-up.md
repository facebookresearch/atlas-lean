# Going up for integral ring maps

Let $R$ and $S$ be commutative rings with identity and let $S$ be an $R$-algebra, with structure map $\varphi \colon R \to S$, such that every element of $S$ is integral over $R$: a root of a monic polynomial with coefficients in $R$, mapped to $S$ by $\varphi$. The map $\varphi$ need not be injective. Let $\mathfrak p$ be a prime ideal of $R$ and $\mathfrak q$ a prime ideal of $S$ with $\varphi^{-1}(\mathfrak q) \subseteq \mathfrak p$. Then there is a prime ideal $\mathfrak q'$ of $S$ with $\mathfrak q \subseteq \mathfrak q'$ and $\varphi^{-1}(\mathfrak q') = \mathfrak p$.

## Sources

- The Stacks Project Authors, *The Stacks Project*, Lemma 10.36.22, Tag 00GU, https://stacks.math.columbia.edu/tag/00GU (version 58aa526; read 10 December 2026), stated for primes $\mathfrak p \subseteq \mathfrak p'$ of $R$ and a prime $\mathfrak q$ of $S$ mapping to $\mathfrak p$; this is the statement above with $\varphi^{-1}(\mathfrak q)$ in place of $\mathfrak p$ and $\mathfrak p$ in place of $\mathfrak p'$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingUp.lean#L329 "Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime").
