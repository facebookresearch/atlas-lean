# Kostka numbers: decomposition of the permutation modules into Specht modules

Let $n$ be a positive integer and let $\lambda$ be a [partition](young-diagrams-and-tableaux.md) of $n$, with [permutation module](permutation-module.md) $U_\lambda = \operatorname{Ind}_{P_\lambda}^{S_n} \mathbb{C}$. Order the partitions of $n$ lexicographically: $\lambda > \mu$ if $\lambda_i - \mu_i > 0$ for the first index $i$ with $\lambda_i \ne \mu_i$. For the [Specht modules](specht-module.md) $V_\mu$:

1. $\operatorname{Hom}_{S_n}(U_\lambda, V_\mu) = 0$ for every partition $\mu$ of $n$ with $\mu < \lambda$;
2. $\dim \operatorname{Hom}_{S_n}(U_\lambda, V_\lambda) = 1$.

Consequently

$$U_\lambda \cong \bigoplus_{\mu \ge \lambda} K_{\mu\lambda}\, V_\mu,$$

the sum running over the partitions $\mu$ of $n$ with $\mu \ge \lambda$, where $K_{\mu\lambda} V_\mu$ denotes the direct sum of $K_{\mu\lambda}$ copies of $V_\mu$, each $K_{\mu\lambda}$ is a nonnegative integer, and $K_{\lambda\lambda} = 1$. The integers $K_{\mu\lambda}$ are the *Kostka numbers*.

## Depends on

- [Partitions, Young diagrams and Young tableaux](young-diagrams-and-tableaux.md)
- [Permutation module $U_\lambda$](permutation-module.md)
- [Specht module $V_\lambda$](specht-module.md)

## Proof depends on

- [Sandwiching by the Young projectors](young-projector-sandwich.md)
- [Young projectors of lexicographically ordered partitions](young-projectors-lexicographic-vanishing.md)
- [The product of the Young projectors is proportional to an idempotent](young-symmetrizer-quasi-idempotent.md)
- [Specht modules are the irreducible representations of the symmetric group](classification-of-irreducible-representations.md)
- [Maschke's theorem](../maschke-decomposition.md)
- [Multiplicity equals the dimension of the intertwining space](../schur-s-lemma-and-multiplicities/multiplicity-eq-finrank-intertwining-map.md)

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, with historical interludes by S. Gerovitch, *Introduction to Representation Theory*, Student Mathematical Library 59, American Mathematical Society, 2011; read in the authors' copy, https://math.mit.edu/~etingof/reprbook.pdf (PDF of 3 June 2024), whose numbering and printed page numbers are used: §5.14, Proposition 5.14.1 and Definition 5.14.2, p. 116; §5.13, p. 115 (the lexicographic order).
- P. Etingof et al., *Introduction to Representation Theory*, arXiv:0901.0827v5, Proposition 4.44 and Definition 4.45, p. 60.
- Y. Zhao, [*Young Tableaux and the Representations of the Symmetric Group*](https://yufeizhao.com/research/youngtab-hcmr.pdf), Harvard College Mathematics Review 2.2, §4.6, Proposition 29, p. 43, and Proposition 32 and Theorem 33, p. 44 (the decomposition and its multiplicities, using dominance order).
- M. Wildon, [*A Combinatorial Introduction to the Representation Theory of $S_n$*](https://www.ma.rhul.ac.uk/~uvah099/Maths/SymComb.pdf), January 2001, §2, after Theorem 4, p. 5 (the Hom-space obstruction in dominance order and the single diagonal summand); §5, Corollary 17, p. 18 (Young’s rule).
