# Triviality is undecidable for super-perfect groups with compact classifying space and no finite quotients

No algorithm decides, given a finite presentation of a super-perfect group that has a compact classifying space and no proper subgroups of finite index, whether the group is trivial.

Let $\mathcal{J}$ be the class of super-perfect groups ($H_1(G; \mathbb{Z}) = H_2(G; \mathbb{Z}) = 0$) that have a compact classifying space and no proper subgroups of finite index. There does not exist an algorithm that, given a finite presentation of a group $\Gamma$ and a guarantee that $\Gamma \in \mathcal{J}$, can determine whether or not $\Gamma \cong \{1\}$ (Theorem D of the source).

More precisely (Theorem 3.1), there are a finite set $X$ and a recursive sequence $(R_n)$ of finite sets of words of fixed cardinality such that the groups $Q_n = \langle X \mid R_n \rangle$ all lie in $\mathcal{J}$, no algorithm determines which $Q_n$ are trivial, and each non-trivial $Q_n$ has unsolvable word problem.

## Depends on

- [Group](../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Eilenberg–MacLane space](../../../Topology/algebraic-topology/homotopy-theory/is-eilenberg-maclane-space.md)

## Proof depends on


- [Novikov–Boone theorem (unsolvability of the word problem)](../../presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)
- [Presentation obtained by attaching a copy along each generator](attach-copies-along-generators.md)
- [Attaching copies along generators preserves and reflects triviality](attachment-preserves-triviality.md)
- [The attachment group has no nontrivial finite quotient](attachment-excludes-finite-quotients.md)
- [Universal central extensions preserve the absence of finite quotients](uce-preserves-no-finite-quotients.md)

## Expansion

The Collins–Miller input (Theorem 3.2) remains to be expanded: the algorithmically generated presentations use a common finite set of generators and a fixed, larger number of relators; their groups are torsion-free and triviality is undecidable. Asphericity of the presentation and nontriviality of every named generator are guaranteed only when the group is nontrivial. Bridson’s sketch relies on the aspherical Boone presentation and Miller’s version of Rabin’s construction.

The attachment pages cover Definition 3.3 and Lemma 3.4(1)–(2). The choice of a suitable marked group, such as Higman’s group, and the asphericity argument for the nontrivial branch still need support: the successive amalgamations identify infinite cyclic subgroups and preserve asphericity of the resulting presentation (Section 1.3 and Lemma 3.4(4)). The fixed relator count after attachment is recorded in Lemma 3.4(3).

The presentation formula and algorithm for the universal central extension remain to be expanded (Proposition 3.5 and Corollary 3.6), including why the attached groups are perfect, so the algorithm applies, and why the resulting relator count is fixed. The finite-quotient page covers Proposition 1.3(5); its proof uses perfection of the extension group. Super-perfectness of the extension (Proposition 1.3(4)) and the passage from the finite two-dimensional classifying space of a nontrivial attached group to a compact classifying space for its extension (Proposition 1.3(8)) remain separate steps. The final reduction must also account for the trivial branch, where the universal central extension of the trivial group is trivial, and for the unsolvable word problem of each nontrivial $Q_n$, starting from the embedded Boone group.

## Sources

- M. R. Bridson, "Decision problems and profinite completions of groups", Journal of Algebra 326 (2011), no. 1, 59–73, https://doi.org/10.1016/j.jalgebra.2010.06.019; read in arXiv:0810.0390v1 (Theorem D of the introduction, Proposition 1.3, Theorems 3.1 and 3.2, Definition 3.3, Lemma 3.4, Proposition 3.5 and Corollary 3.6 of arXiv:0810.0390v1).
