# Some extensions of Thompson's group F by free groups have unsolvable conjugacy problem

There are groups $G$ with a normal subgroup isomorphic to Thompson's group $F$ and quotient a finitely generated free group whose conjugacy problem is unsolvable.

**Theorem (Burillo, Matucci and Ventura).** There are extensions of [Thompson's group $F$](thompson-f.md) by finitely generated free groups, that is, groups $G$ with a [normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md) $N \cong F$ and [quotient](../../../../GroupTheory/group-basics/quotient-group.md) $G/N$ a finitely generated free group, with unsolvable conjugacy problem: no algorithm decides, for two words in a finite generating set of $G$, whether they represent conjugate elements (Theorem 1.4 of the source).

The source also shows that $\mathrm{Aut}(F)$ contains orbit undecidable subgroups (finitely generated subgroups $A$ such that no algorithm decides, for $u, v \in F$, whether $v$ is conjugate to $u\alpha$ for some $\alpha \in A$), and that $F$ itself has solvable twisted conjugacy problem (Theorem 1.2).

## Depends on

- [Thompson's group F by its standard presentation](thompson-f.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Quotient group](../../../../GroupTheory/group-basics/quotient-group.md)
- [Solvable conjugacy problem for a quotient of a free group](../../../../GroupTheory/presentations-and-decision-problems/decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The membership problem for finitely generated subgroups of F₂ × F₂ is unsolvable](../../../../GroupTheory/presentations-and-decision-problems/membership-and-equation-problems/subgroup-membership-problem/membership-problem-in-f2-times-f2-unsolvable.md)
- [A free square of positive automorphisms of Thompson's group F with trivial conjugacy-class stabilizer](thompson-f-free-square-trivial-stabilizer.md)

## Expansion

The linked free-square page states the embedding and the trivial intersection with the stabilizer of the conjugacy class of $t\mapsto t+1$. Its Expansion and that of the half-line lifting lemma record the remaining prerequisites of the geometric construction.

The general extension criterion of Bogopolski, Martino and Ventura (Theorem 1.1) still needs a proof dependency. It applies to short exact sequences whose groups are given by explicit finite presentations and whose maps are specified on generators. If the kernel has solvable twisted conjugacy, the quotient $H$ has solvable conjugacy, and for every nonidentity $h\in H$ the subgroup $\langle h\rangle$ has finite index in $C_H(h)$ with coset representatives computable from $h$, then conjugacy in the middle group is decidable exactly when its conjugation action subgroup on the kernel is orbit decidable. The twisted-conjugacy algorithm for $F$ (Theorem 1.2) and the verification of the quotient hypotheses for torsion-free hyperbolic groups are still needed for the specialization in Theorem 1.3.

The general orbit-undecidability criterion (Theorem 3.1) also still needs a proof dependency. For a finitely generated group, a copy of $F_2\times F_2$ in its automorphism group with trivial intersection with the stabilizer of some conjugacy class implies that the automorphism group contains an orbit-undecidable subgroup. The graph links Mihailova's membership theorem, but not the reduction that uses it. The quoted criterion does not state that the resulting subgroup is finitely generated. The free-extension argument still needs to justify finite generation of the subgroup it realizes, show how a finite generating tuple defines the action of a finitely generated free quotient, and verify that the resulting algorithmic extension has an orbit-undecidable full action subgroup, including the inner automorphisms contributed by $F$.

## Sources

- José Burillo, Francesco Matucci and Enric Ventura, "The conjugacy problem in extensions of Thompson's group $F$", *Israel Journal of Mathematics* 216(1):15–59, 2016, doi:[10.1007/s11856-016-1403-9](https://doi.org/10.1007/s11856-016-1403-9). Numbering of the version read, arXiv:1307.6750v2: Theorems 1.1, 1.2, 1.3 and 1.4, Theorem 3.1, Corollary 3.3 and the proof of Theorem 1.4 in Section 3.
