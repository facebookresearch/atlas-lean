# The Diophantine problem with all unknowns above any fixed natural-number bound is undecidable

For a natural number $k$, including $k=0$, the problem $\mathcal{DP}(\mathbb{N}_{>k})$ asks whether a finite system of polynomial equations over $\mathbb{N}$ has a solution assigning to every unknown a natural number greater than $k$. An assignment is empty when the system has no unknowns.

The problem $\mathcal{DP}(\mathbb{N})$ asks whether a finite system of polynomial equations over $\mathbb{N}$ has a solution in $\mathbb{N}$.

**Corollary.** For every natural number $k$ the problem $\mathcal{DP}(\mathbb{N}_{>k})$ is [undecidable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Diophantine solvability over the natural numbers reduces to solvability above any fixed bound](diophantine-reduction-to-solutions-above-k.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

- Define $\mathcal{DP}(\mathbb{N}_{>k})$ for natural $k$, including $k=0$ (Rybalov, Section 2, paragraph preceding Lemma 2.1).
- Define $\mathcal{DP}(\mathbb{N})$ (Rybalov, Section 2, paragraph preceding Lemma 2.1).
- Prove that no algorithm decides whether a given finite system of polynomial equations over $\mathbb{N}$ has a solution in $\mathbb{N}$ (used without proof in Rybalov, Section 2, Corollary 2.2).

## Sources

- Alexander Rybalov, *On the Diophantine problem related to power circuits*, J. Groups Complex. Cryptol. 18 (2026), no. 1, https://doi.org/10.46298/jgcc.2026.18.1.17270; Section 2, Corollary 2.2; post-publication version arXiv:2601.00835v4, Section 2, Corollary 2.2.
