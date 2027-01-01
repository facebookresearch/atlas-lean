# An undecidable quotient word problem forces undecidable fibre-product conjugacy

Let $p\colon\Gamma\to Q$ be a surjective group homomorphism with $Q$ and the fibre product $P$ finitely generated. Suppose there is an $a\in\Gamma$ with $p(a)=1$ such that every element of $\Gamma\times\Gamma$ commuting with $(a,a)$ belongs to $P$. Fix a finite generating set of $Q$, choose a lift under $p$ of each generator, and fix a finite generating set of $P$. If no algorithm decides whether a word in the generators of $Q$ and their inverses represents the identity, then no algorithm decides conjugacy in $P$ even for input words promised to represent a pair of the form $(a,a)$ and $(w^{-1}aw,a)$, where $w$ is the value of a word in the chosen lifts and their inverses. The input words for this conjugacy test are written in the generators of $P$ and their inverses, and conjugacy is taken within $P$.

## Depends on

- [Group](../../group-basics/group.md)
- [Fibre product of a group surjection with itself](fibre-product-of-a-surjection.md)
- [Solvable conjugacy problem for a quotient of a free group](../../presentations-and-decision-problems/decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A fibre-product conjugacy test for quotient triviality](fibre-product-conjugacy-test.md)

## Sources

- M. R. Bridson, "Decision problems and profinite completions of groups", Journal of Algebra 326 (2011), no. 1, 59–73, doi:10.1016/j.jalgebra.2010.06.019; arXiv:0810.0390v1, proof of Theorem 2.1, reduction from the word problem, p. 9.
