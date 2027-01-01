# Conjugacy decidability from finitely many fixed twists

Let $F$ be given by a finite presentation, and let $K$ be a normal subgroup given by a finite list of generating words in the generators of $F$ and their inverses. Fix words $1=y_1,\ldots,y_s$, with $s\ge 1$, representing the distinct left cosets of $K$ in $F$. Suppose an algorithm takes any word $w$ in the generators of $F$ and their inverses and returns an index $1\le j\le s$ and a word $k$ in the given generators of $K$ and their inverses, such that $w=y_jk$ as an equality of represented elements in $F$. For each $1\le j\le s$, let $\gamma_j$ be the automorphism of $K$ given by $\gamma_j(x)=y_j^{-1}xy_j$. The fixed twisted conjugacy problem $\mathrm{TCP}_{\gamma_j}(K)$ takes two words $a,b$ in the given generators of $K$ and their inverses and asks whether $b=\gamma_j(x)^{-1}ax$ holds in $K$ for some $x\in K$. If $\mathrm{TCP}_{\gamma_j}(K)$ is decidable for every $1\le j\le s$, then conjugacy in $F$ is decidable on pairs of words in its generators and their inverses.

## Depends on

- [Group](../../../group-basics/group.md)
- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)
- [Solvable conjugacy problem for a quotient of a free group](../../decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Twisted conjugacy problem for a fixed automorphism](fixed-automorphism-twisted-conjugacy-problem.md)

## Proof depends on

- [Conjugacy via cosets of a finite-index normal subgroup](normal-subgroup-coset-conjugacy.md)

## Sources

- O. Bogopolski, A. Martino and E. Ventura, "Orbit decidability and the conjugacy problem for some extensions of groups", Transactions of the American Mathematical Society 362 (2010), 2003–2036, doi:10.1090/S0002-9947-09-04817-X; arXiv:0712.3104v1, proof of Proposition 4.7(ii), pp. 11–12.
