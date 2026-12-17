# A finitely presented group with solvable conjugacy problem and unsolvable twisted conjugacy problem

There is a finitely presented group whose conjugacy problem is solvable while its twisted conjugacy problem is not; consequently there are finitely presented groups $G$ with solvable conjugacy problem and automorphisms $\varphi$ for which $G \rtimes_\varphi \mathbb{Z}$ has unsolvable conjugacy problem.

1. There exists a finitely presented group $G$ with solvable conjugacy problem $\mathrm{CP}(G)$ and unsolvable twisted conjugacy problem $\mathrm{TCP}(G)$ (Corollary 4.9 of the source).
2. There exist a finitely presented group $G$ and $\varphi \in \mathrm{Aut}(G)$ such that $\mathrm{CP}(G)$ is solvable and $\mathrm{CP}(G \rtimes_\varphi \mathbb{Z})$ is unsolvable; conversely, there exist a finitely presented group $G$ and $\varphi \in \mathrm{Aut}(G)$ such that $\mathrm{CP}(G \rtimes_\varphi \mathbb{Z})$ is solvable and $\mathrm{CP}(G)$ is unsolvable (Corollary 4.10).

## Depends on

- [Uniform twisted conjugacy problem](uniform-twisted-conjugacy-problem.md)
- [Group](../../../group-basics/group.md)
- [Solvable conjugacy problem for a quotient of a free group](../../decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)

## Proof depends on


- [Finite-index subgroups of finitely presented groups are finitely presented](../../finite-generation-and-presentation/finite-index-subgroups-finitely-presented.md)
- [Conjugacy decidability from finitely many fixed twists](finite-family-twisted-conjugacy.md)
- [Twisted conjugacy in the stable-letter coset](twisted-conjugacy-in-stable-letter-coset.md)
- [Conjugacy decidability lifts from the split order-two extension](order-two-cyclic-conjugacy-lift.md)

## Expansion

The forward direction requires the index-two example attributed to Gorjaga–Kirkinskii and independently to Collins–Miller: a finitely presented group $F$ with undecidable conjugacy and an index-two subgroup $G$ with decidable conjugacy. This subgroup is normal and is finitely presented by the finite-index subgroup theorem. Applying the finite-family decidability transfer also requires the effective coset rewriting stated in Theorem 4.5: from a finite presentation of $F$ and generating words for $G$, compute coset representatives and rewrite ambient words using them and words in the subgroup generators. If every fixed twist induced by those representatives had a decider, conjugacy in $F$ would be decidable. Thus one of those fixed twists is undecidable, as is the uniform problem on $G$. For that twist $\varphi$, the stable-letter test gives undecidable conjugacy in $G\rtimes_\varphi\mathbb Z$.

The reverse direction requires the Collins–Miller construction with undecidable conjugacy in $G$ and decidable conjugacy in its index-two extension $F$, including the identification $F\cong G\rtimes_\varphi C_2$ for an automorphism $\varphi$ of order two. The order-two lifting step then gives decidable conjugacy in $G\rtimes_\varphi\mathbb Z$. The two index-two constructions and the effective coset-rewriting theorem remain separate prerequisites.

## Sources

- O. Bogopolski, A. Martino and E. Ventura, "Orbit decidability and the conjugacy problem for some extensions of groups", Transactions of the American Mathematical Society 362 (2010), no. 4, 2003–2036, https://doi.org/10.1090/S0002-9947-09-04817-X; read in arXiv:0712.3104v1 (Corollaries 4.9 and 4.10 of arXiv:0712.3104v1).
