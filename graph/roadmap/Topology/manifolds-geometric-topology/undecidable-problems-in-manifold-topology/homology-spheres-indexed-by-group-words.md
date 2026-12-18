# Homology spheres indexed by group words

Fix an integer $d\ge 5$. There is a finitely presented group $G$ with undecidable word problem and an algorithm taking each word $w$ in its generators and their inverses to a finite simplicial complex $X_w$ with the following properties.

The realization $|X_w|$ is a closed $d$-manifold with the integral singular homology of the sphere $S^d$. If $w$ represents the identity of $G$, then $|X_w|$ is homeomorphic to $S^d$. Otherwise its fundamental group is nontrivial. Homeomorphism here is topological, with no condition on the given triangulation.

## Depends on

- [Finitely presented group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Solvability of the word problem for a quotient of a free group](../../../GroupTheory/presentations-and-decision-problems/decision-problems-in-free-abelianized-extensions/word-problem-solvable.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Triangulable closed manifold](../triangulation-conjecture/triangulable.md)
- [Closed manifold, not required to be connected](../closed-topological-manifold.md)
- [Integral singular homology](../../algebraic-topology/homology-cohomology/hurewicz-theorem/integral-homology.md)
- [The fundamental groupoid](../../algebraic-topology/homotopy-theory/fundamental-groupoid.md)
- [Homeomorphism](../../topological-spaces/homeomorphism.md)

## Proof depends on

- [Novikov–Boone theorem (unsolvability of the word problem)](../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)
- [Hurewicz theorem for (n−1)-connected spaces, n ≥ 2](../../algebraic-topology/homology-cohomology/hurewicz-theorem/hurewicz-theorem.md)
- [Topological Poincaré conjecture in dimensions at least 5](../poincar-conjecture/poincare-high-dim-topological.md)

## Expansion

Separate the effective construction of a presentation for $G_w$ with $H_1(G_w;\mathbb Z)=H_2(G_w;\mathbb Z)=0$ and triviality equivalent to $w=1$ in $G$ from its realization as the fundamental group of a triangulated homology $d$-sphere. Supply the homotopy equivalence with $S^d$ in the simply connected case before applying the topological Poincaré theorem.

## Related topics

- [The n-sphere is algorithmically unrecognizable for n at least five](sphere-recognition-is-undecidable.md): the recognition problem takes a triangulation as input rather than a group word.

## Sources

- Bjorn Poonen, [*Undecidable problems: a sampler*](https://doi.org/10.1017/CBO9780511756306.015), in *Interpreting Gödel: Critical Essays*, Cambridge University Press, 2014, pp. 211–241, [§7.1, p. 10 of arXiv:1204.0299v2](https://arxiv.org/pdf/1204.0299v2#page=10) (the effective family and the two cases for a word; the historical reference to the appendix below is from this survey).
- I. A. Volodin, V. E. Kuznetsov and A. T. Fomenko, [*The problem of discriminating algorithmically the standard three-dimensional sphere*](https://doi.org/10.1070/RM1974v029n05ABEH001296), Russian Mathematical Surveys 29 (1974), no. 5, pp. 71–172, appendix (not read; unverified): named by Poonen, §7.1, p. 10, as containing a proof that recognizing $S^d$ is undecidable for each $d\ge5$. No clause of this page rests on it.
