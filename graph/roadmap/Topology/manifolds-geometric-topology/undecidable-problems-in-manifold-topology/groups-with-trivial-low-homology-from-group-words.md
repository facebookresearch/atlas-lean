# From a group word to a group with trivial first and second homology

Let $G$ be a [finitely presented group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) whose [word problem is undecidable](../../../GroupTheory/presentations-and-decision-problems/decision-problems-in-free-abelianized-extensions/word-problem-solvable.md). There is an [algorithm](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) sending each word $w$ over the generators of $G$ and their inverses to a finite presentation of a group $G_w$ with the following two properties: $G_w$ is the trivial group exactly when $w$ represents the identity of $G$, and the integral homology groups $H_1(G_w;\mathbb Z)$, the [abelianization](../../../GroupTheory/commutators-and-engel-conditions/abelianization.md) of $G_w$, and $H_2(G_w;\mathbb Z)$, its [Schur multiplier](../../../GroupTheory/finite-p-groups/schur-multipliers-of-p-groups/schur-multiplier.md), vanish.

## Depends on

- [Finitely presented group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Solvability of the word problem for a quotient of a free group](../../../GroupTheory/presentations-and-decision-problems/decision-problems-in-free-abelianized-extensions/word-problem-solvable.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Abelianization of a group](../../../GroupTheory/commutators-and-engel-conditions/abelianization.md)
- [The Schur multiplier of a group](../../../GroupTheory/finite-p-groups/schur-multipliers-of-p-groups/schur-multiplier.md)

## Proof depends on

Dependencies not recorded.

## Expansion

Poonen states this step without proof, in his sketch of the proof of S. P. Novikov's theorem that the $d$-sphere is not algorithmically recognizable for $d\ge5$. For a proof of that theorem he names the appendix by Novikov to the paper of Volodin, Kuznetsov and Fomenko, and for more details Weinberger's book (Chapter 2); both are listed under Sources (not read; unverified).

## Sources

- Bjorn Poonen, [*Undecidable problems: a sampler*](https://doi.org/10.1017/CBO9780511756306.015), in *Interpreting Gödel: Critical Essays*, Cambridge University Press, 2014, pp. 211–241 (not read; unverified); read in [arXiv:1204.0299v2](https://arxiv.org/pdf/1204.0299v2#page=10), whose numbering and pages are used: §7.1, p. 10.
- I. A. Volodin, V. E. Kuznetsov and A. T. Fomenko, [*The problem of discriminating algorithmically the standard three-dimensional sphere*](https://doi.org/10.1070/RM1974v029n05ABEH001296), Russian Mathematical Surveys 29 (1974), no. 5, pp. 71–172, appendix by S. P. Novikov (not read; unverified).
- Shmuel Weinberger, *Computers, rigidity, and moduli*, M. B. Porter Lectures, Princeton University Press, 2005, Chapter 2 (not read; unverified).
