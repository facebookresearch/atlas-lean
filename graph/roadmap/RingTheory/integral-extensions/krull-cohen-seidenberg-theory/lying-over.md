# Lying over for injective integral ring maps

Let $R$ and $S$ be commutative rings with identity and let $S$ be an $R$-algebra, with structure map $\varphi \colon R \to S$, such that every element of $S$ is integral over $R$: a root of a monic polynomial with coefficients in $R$, mapped to $S$ by $\varphi$. Suppose that $R$ acts faithfully on $S$, that is, if $r_1, r_2 \in R$ satisfy $\varphi(r_1) s = \varphi(r_2) s$ for every $s \in S$ then $r_1 = r_2$; for an algebra this is the same as the injectivity of $\varphi$. Then for every prime ideal $\mathfrak p$ of $R$ there is a prime ideal $\mathfrak q$ of $S$ lying over $\mathfrak p$, meaning that $\varphi^{-1}(\mathfrak q) = \mathfrak p$.

## Sources

- The Stacks Project Authors, *The Stacks Project*, Lemma 10.36.17, Tag 00GQ, https://stacks.math.columbia.edu/tag/00GQ (version 58aa526; read 10 December 2026), for an integral extension $R \subseteq S$, stated as the surjectivity of $\operatorname{Spec}(S) \to \operatorname{Spec}(R)$.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf: Theorem (14.3)(3), pp. 84–85, for an integral extension $R \subseteq R'$; Definition (14.2), p. 84, for primes lying over a prime.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Ideal.nonempty_primesOver](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingUp.lean#L356 "Ideal.nonempty_primesOver"), which states that the set of prime ideals of $S$ lying over a prime $\mathfrak p$ of $R$ is nonempty when $S$ is integral over $R$ and $R$ acts faithfully on $S$.
