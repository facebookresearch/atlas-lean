# Equations with abelian predicates are undecidable in non-abelian right-angled Artin groups

For every right-angled Artin group that is not abelian, in particular every free group of rank at least two, no algorithm decides whether a system of equations has a solution whose abelianization satisfies given linear constraints.

For a finite simple graph $\Gamma$ let $G\Gamma$ be the right-angled Artin group with the vertices of $\Gamma$ as generators and the commutation $uv = vu$ for each edge. If $G\Gamma$ is not abelian, that is, if $\Gamma$ is not a complete graph, then the Diophantine problem with abelian predicates $\mathcal{DP}(G\Gamma, \mathrm{ab})$ is undecidable (Theorem A, proved as Theorem 6.14, of the source). For a free group $F(\Sigma)$ with $|\Sigma| \ge 2$, both $\mathcal{DP}(F(\Sigma), \mathrm{ab})$ and the Diophantine problem with linear exponent-sum constraints are undecidable (Theorem 3.3).

## Depends on

- [Diophantine problem with abelian predicates](diophantine-problem-with-abelian-predicates.md)
- [Group](../../group-basics/group.md)
- [Artin group](../../presentations-and-decision-problems/braid-and-artin/artin-groups/artin-group.md)
- [Commutator subgroup of a group](../../commutators-and-engel-conditions/commutator-subgroup.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Abelianization of a group](../../commutators-and-engel-conditions/abelianization.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Centralizer test for exponent-sum equality on a weak module](raag-weak-module-exponent-sum-test.md)
- [Multiplication test from a family of power cosets](exponent-sum-multiplication-test.md)
- [Integer multiplication by exponent sums in a free group](free-group-exponent-sum-multiplication.md)

## Expansion

The weak-module test compares vertex exponent sums by matching images in the abelianization with a product of vertex centralizers, subject to the test’s stated centralizer hypotheses. For a directly indecomposable nonabelian right-angled Artin group, the argument needs two weak modules with no edges between them (Lemma 6.9). It then needs the diagonal subgroup and its two abelian-primitive diagonal generators, the identification of their exponent sums with the common vertex coordinates, and positive existential definitions of the subgroup and the same- and mixed-coordinate comparisons (Lemma 6.13). Here positive existential formulas use conjunction, disjunction, and existential quantification over group equations and abelian predicates. The multiplication test assumes a uniform family of fibers; verifying that assumption requires the centralizer calculation in the diagonal subgroup (Theorem 6.14, equation (6)), which gives a conjugate of the powers of $h_1h_2^k$ multiplied by the common zero-exponent kernel, where $h_1,h_2$ are the diagonal generators and $k$ is the second exponent sum of the parameter. The integer interpretation also needs its domain, equality, and addition, followed by the effective translation of integer polynomial solvability to equations with abelian predicates (Proposition 2.15); DPRM supplies the undecidability of the integer problem. The induction in the nontrivial direct-product case needs the reduction from a smaller nonabelian factor (Lemma 2.11). For the free-group case, which supplies the rank-two base case, the conditional multiplication test records the Büchi–Senger encoding. Applying it requires verifying its stated cyclic-centralizer hypotheses. The interpretation of addition and equality on powers of a basis element and the translation from linear exponent-sum constraints to abelian predicates (Lemma 3.2(a)) are separate steps.

## Sources

- L. Ciobanu and A. Garreta, "Group equations with abelian predicates", International Mathematics Research Notices 2024 (2024), no. 5, 4119–4159, https://doi.org/10.1093/imrn/rnad179; read in arXiv:2204.13946v1 (Theorem A in the introduction, Theorem 3.3, Lemma 5.3 and Theorem 6.14 of arXiv:2204.13946v1).
