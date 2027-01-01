# Profinite completions do not detect solvability of the conjugacy problem

There are finitely presented residually finite groups $P \hookrightarrow \Gamma$ such that the inclusion induces an isomorphism of profinite completions, the conjugacy problem in $P$ is unsolvable, and the conjugacy problem in $\Gamma$ is solvable in quadratic time.

For a group $G$ let $\hat G$ be its profinite completion, the inverse limit of its finite quotients. There exist pairs of finitely presented, residually finite groups $u\colon P \hookrightarrow \Gamma$ such that $\hat u\colon \hat P \to \hat \Gamma$ is an isomorphism, the conjugacy problem in $P$ is unsolvable, and the conjugacy problem in $\Gamma$ can be solved in quadratic time (Theorem A of the source; Theorem 2.1 sharpens the bound to RAM-linear time).

With $P$ only finitely generated, $\Gamma$ can moreover be taken conjugacy separable (Proposition 2.4).

## Depends on

- [Profinite completion](../profinite-rigidity/profinite-completion.md)
- [Group](../../group-basics/group.md)
- [Residually finite groups](../../../Geometry/geometric-group-theory/branch-and-thompson-groups/just-infinite-groups/is-residually-finite.md)
- [Solvable conjugacy problem for a quotient of a free group](../../presentations-and-decision-problems/decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Conjugacy separable groups](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/is-conjugacy-separable.md)

## Proof depends on

- [Novikov–Boone theorem (unsolvability of the word problem)](../../presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)
- [Fibre product of a group surjection with itself](fibre-product-of-a-surjection.md)
- [A diagonal kernel element has its centralizer in the fibre product](diagonal-kernel-centralizer.md)
- [A fibre-product conjugacy test for quotient triviality](fibre-product-conjugacy-test.md)
- [An undecidable quotient word problem forces undecidable fibre-product conjugacy](quotient-word-to-fibre-conjugacy.md)

## Expansion

The word-to-conjugacy reduction uses the fibre product of the surjection onto $Q$. Once a nonidentity kernel element has a cyclic centralizer contained in the kernel, the diagonal centralizer calculation and conjugacy criterion turn triviality of a word in $Q$ into a conjugacy test in the fibre product.

The remaining inputs are the Collins–Miller sequence with undecidable triviality and aspherical presentations in the nontrivial cases, and the single aspherical example with undecidable word problem used in Theorem 2.1; the embedding that removes nontrivial finite quotients and yields trivial centre; and the universal central extension step that supplies a torsion-free super-perfect quotient $Q$ with a compact classifying space, no nontrivial finite quotients, and undecidable word problem. The construction also needs the Rips–Wise surjection from a torsion-free residually finite hyperbolic group with finitely generated kernel, the existence of a suitable nonidentity kernel element and cyclicity of its centralizer, the Baumslag–Bridson–Miller–Short 1–2–3 theorem for finite presentability of the fibre product, and the Bridson–Grunewald argument that the inclusion into the ambient square induces an isomorphism of profinite completions.

The ambient running-time claim uses the hyperbolic-group conjugacy algorithms and their extension to a direct square. The finitely generated variant uses the fibre product of a free-group surjection onto $Q$; its finite generation, the induced profinite isomorphism, and conjugacy separability of the ambient free-group square are separate inputs.

## Sources

- M. R. Bridson, "Decision problems and profinite completions of groups", Journal of Algebra 326 (2011), no. 1, 59–73, https://doi.org/10.1016/j.jalgebra.2010.06.019; read in arXiv:0810.0390v1 (Theorem A of the introduction, Theorem 2.1 and Proposition 2.4 of arXiv:0810.0390v1).
