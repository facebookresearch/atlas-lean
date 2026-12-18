# Thompson's group F has a subgroup with undecidable conjugacy problem and decidable membership

Thompson's group $F$ has a subgroup $H$, a closed subgroup in the sense of piecewise-$H$ functions, such that membership in $H$ is decidable while the conjugacy problem in $H$ is undecidable; $F$ itself has conjugacy problem decidable in linear time.

Thompson's group $F$ is the group of piecewise-linear homeomorphisms of $[0, 1]$ with finitely many breakpoints, all in $\mathbb{Z}[1/2]$, and all slopes integer powers of $2$; its elements are given as words in a finite generating set of $F$. There is a subgroup $H \le F$ such that (Theorem 1.1 of the source):

1. the membership problem in $H$ is decidable: some algorithm decides, for an element of $F$, whether it lies in $H$;
2. the conjugacy problem in $H$ is undecidable: no algorithm decides, for two elements of $H$, whether they are conjugate by an element of $H$.

The subgroup $H$ is closed: every element of $F$ that, on each of finitely many pieces with dyadic endpoints, coincides with a restriction of an element of $H$ lies in $H$ (Definitions 1.2 and 1.3). The source realizes $H$ as a diagram group of a finite tree rewriting system; such diagram groups need not be finitely generated.

## Depends on

- [Thompson's group $F$ by its standard presentation](thompson-f.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Membership problem for a subset of a finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/membership-and-equation-problems/submonoid-and-rational-subset-membership/membership-problem-for-a-subset.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Solvable conjugacy problem for a quotient of a free group](../../../../GroupTheory/presentations-and-decision-problems/decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on


- [Novikov–Boone theorem (unsolvability of the word problem)](../../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)
- [Diagram group of a string rewriting system](diagram-group.md)
- [Tree rewriting diagram groups embed in $DG(\langle x\mid xx\to x\rangle,x)$](tree-rewriting-diagram-embedding.md)
- [Edge-label criterion for membership in a tree rewriting diagram subgroup](tree-diagram-membership-labeling.md)
- [A finite tree rewriting presentation of a group with undecidable word problem](tree-rewriting-undecidable-word-problem.md)

## Expansion

The diagram-group definition and the edge-label erasing embedding into $DG(\langle x\mid xx\to x\rangle,x)$ are recorded. The identification of this ambient diagram group with Thompson's group $F$, including its piecewise-linear realization, remains a separate step (Definition 2.3 and Section 6.1.1). The closedness characterization also remains: a subgroup of $F$ contains every element of $F$ that agrees piecewise, on a finite partition with dyadic endpoints, with elements of that subgroup if and only if it is the image of $DG(\mathcal P,a)$ for some tree rewriting system $\mathcal P$ and base letter $a$ (Definition 2.7 and Lemma 2.8).

The existence of a finite tree rewriting system with undecidable word equality is recorded in the page for Lemma 3.1. Its construction uses the positive semigroup presentation of a group in Campbell, Mitchell and Ruškuc, Proposition 2.1, before breaking the relations into binary rules. The conjugacy reduction remains: obtain a nontrivial spherical diagram at the chosen base letter, use it to construct spherical diagrams effectively from input words, and prove that the resulting diagrams are conjugate exactly when the words are equal in the presented group. Lemma 3.2 uses absolutely reduced diagrams and the conjugacy criterion for their ordered components.

The edge-label criterion is recorded, but the full decision procedure of Theorem 2.13 remains: convert a word in the generators of $F$ into a reduced diagram, propagate labels from the base letter through both expanding halves, and compare the resulting labels along their common path. This decision procedure uses the finite rewriting system, not closedness alone.

## Sources

- G. Golan-Polak and M. Sapir, "On closed subgroups of the R. Thompson group F", Israel Journal of Mathematics 267 (2025), no. 1, 35–84, https://doi.org/10.1007/s11856-024-2692-z; read in arXiv:2105.00531v1 (Theorem 1.1, Definitions 1.2, 1.3 and 2.7, Theorem 2.13 and Lemma 3.1 of arXiv:2105.00531v1).
