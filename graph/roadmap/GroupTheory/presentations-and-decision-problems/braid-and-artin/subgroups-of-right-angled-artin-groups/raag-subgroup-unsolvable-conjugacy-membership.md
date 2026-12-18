# Some right-angled Artin group has a finitely presented subgroup with unsolvable conjugacy and membership problems

There are a right-angled Artin group $A$ and a finitely presented subgroup $H$ of $A$ such that the conjugacy problem of $H$ and the membership problem of $H$ in $A$ are both unsolvable.

There exist a right-angled Artin group $A$ and a finitely presented subgroup $H < A$ such that (Theorem 1.2 of the source):

1. the conjugacy problem of $H$ is unsolvable;
2. the membership problem for $H$ in $A$ is unsolvable: no algorithm decides, given a word in the generators of $A$, whether the element it represents lies in $H$.

The statement concerns a finitely presented subgroup; for finitely generated subgroups the corresponding results are much easier.

## Depends on

- [Membership problem for a subset of a finitely generated group](../../membership-and-equation-problems/submonoid-and-rational-subset-membership/membership-problem-for-a-subset.md)
- [Group](../../../group-basics/group.md)
- [Artin group](../artin-groups/artin-group.md)
- [Solvable conjugacy problem for a quotient of a free group](../../decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Novikov–Boone theorem (unsolvability of the word problem)](../../word-problem-for-groups/novikov-unsolvable.md)
- [Fibre product of a group surjection with itself](fibre-product-of-group-surjection.md)
- [An unsolvable quotient word problem forces unsolvable fibre-product membership](fibre-product-membership-unsolvable.md)
- [A centralizer condition transfers unsolvable membership to conjugacy](membership-to-conjugacy-reduction.md)

## Expansion

For a short exact sequence $1\to N\to\Gamma\xrightarrow{p}Q\to1$, Lemma 3.3 gives unsolvable membership of the fibre product in $\Gamma\times\Gamma$ when $\Gamma$ is finitely generated and $Q$ has unsolvable word problem.

The construction in Theorem 3.4 requires a Collins–Miller group $Q$ with unsolvable word problem and a finite aspherical presentation, of type $F_3$ (having a classifying space with finite $3$-skeleton). Use the Haglund–Wise version of the Rips construction (Theorem 3.2) to obtain $p:\Gamma\to Q$ with $\Gamma$ hyperbolic and virtually special and $N=\ker p$ finitely generated. Take a finite-index subgroup $\Gamma_0$ that embeds in a right-angled Artin group $R$, and set $N_0=N\cap\Gamma_0$ and $Q_0=p(\Gamma_0)$. In the restricted exact sequence, $N_0$ is finitely generated, $\Gamma_0$ is finitely presented, and $Q_0$ retains type $F_3$ and an unsolvable word problem. The 1-2-3 theorem gives finite presentability of the associated fibre product $P_0$. Lemma 3.3 applies in $\Gamma_0\times\Gamma_0$; to transfer unsolvability to $A=R\times R$, use that the product is again a right-angled Artin group and that a membership algorithm in $A$ would restrict to one in $\Gamma_0\times\Gamma_0$ (Remark 2.1).

For Theorem 3.7, the finite aspherical presentation implies that $Q$, and hence $Q_0$, is torsion-free. Verify that $N_0$ contains a nonidentity element $a$. The group $\Gamma_0$ is hyperbolic because it has finite index in $\Gamma$. The proof leaves torsion-freeness of $\Gamma_0$ implicit: it follows from the embedding in $R$ because right-angled Artin groups are torsion-free. Thus the centralizer of $a$ in $\Gamma_0$ is cyclic. Lemma 3.5 uses this fact and torsion-freeness of $Q_0$ to place the centralizer of $(a,a)$ in $\Gamma_0\times\Gamma_0$ inside $P_0$. Now apply Lemma 3.6 with $N_0\times N_0$ as the finitely generated normal subgroup of $\Gamma_0\times\Gamma_0$, using unsolvable membership in that square. This yields unsolvable conjugacy in the same subgroup $H=P_0$ whose membership in $A$ is unsolvable.

## Sources

- M. R. Bridson, "On the subgroups of right-angled Artin groups and mapping class groups", Mathematical Research Letters 20 (2013), no. 2, 203–212, https://doi.org/10.4310/MRL.2013.v20.n2.a1; read in arXiv:1205.5416v1 (Theorem 1.2, Lemma 3.3, Theorem 3.4, Lemma 3.6 and Theorem 3.7 of arXiv:1205.5416v1).
