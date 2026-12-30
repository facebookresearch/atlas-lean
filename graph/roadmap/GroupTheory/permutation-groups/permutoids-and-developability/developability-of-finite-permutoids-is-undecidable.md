# Developability of finite permutoids is undecidable

No algorithm decides whether a finite permutoid is developable, that is, whether it extends, compatibly with its compositions, to permutations of a finite set.

**Theorem (Bridson–Wilton).** No algorithm decides, for every finite [permutoid](permutoid.md) $(\Pi; X)$ given as input, whether $(\Pi; X)$ is [developable](permutoid.md).

Here a finite permutoid is given with $X = \{1, \dots, n\}$ for some $n \ge 1$ and $\Pi$ as a finite list of its elements, each written as its list of pairs $(x, p(x))$ for $x \in \mathrm{dom}(p)$; no multi-stack machine decides, on such codes, whether the coded permutoid is developable.

## Remarks

The source's claims beyond the statement above. Finite permutoids can be listed recursively up to isomorphism, and a search through finite candidates eventually produces a finite complete extension whenever there is one; so the content of the theorem is that no algorithm lists, up to isomorphism, the finite permutoids that have no finite complete extension (Remark 4.2, p. 5).

## Depends on

- [Permutoids and their developments](permutoid.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A finitely presented group has a non-trivial finite quotient exactly when a non-trivial quotient of its Cameron permutoid is developable](non-trivial-finite-quotients-through-cameron-permutoids.md), for the reduction from finite quotients
- [Having a proper finite-index subgroup is undecidable for finitely presented groups](../../profinite-and-topological-groups/triviality-problem-for-profinite-completions/proper-finite-index-subgroup-undecidable.md), for its case of biautomatic groups
- [The word problem is uniformly solvable for finite presentations of automatic groups](uniform-word-problem-for-automatic-groups.md), for those biautomatic groups, which are automatic
- [Cameron permutoids and their quotients can be computed when the word problem is uniformly solvable](computing-cameron-permutoids-and-their-quotients.md), for building the finitely many permutoids to test
- [Multi-stack decidable predicates are exactly the computable predicates](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md), for passing between algorithms and multi-stack machines
- [Searching a computable list with a computable test is computable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/computable-list-any.md), for testing the listed permutoids one after another

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups" (with an appendix by B. Steinberg), *Forum of Mathematics, Sigma* 5 (2017), article e10, doi:[10.1017/fms.2017.6](https://doi.org/10.1017/fms.2017.6) (not read; unverified); read in arXiv:1405.4368v2 ([arXiv](https://arxiv.org/abs/1405.4368v2)), whose numbering is used: Theorem 4.1 (p. 5), with its proof through Proposition 4.3 (pp. 5–6); Remark 4.2 (p. 5). The theorem proves Cameron's conjecture, as stated in Remarks 2.2(1) (p. 3) and dated to 2004 in the introduction (p. 1).
- M. R. Bridson and H. Wilton, "The triviality problem for profinite completions", *Inventiones Mathematicae* 202 (2015), no. 2, 839–874, Theorem B, as cited in the paper above (not read; unverified).
- D. B. A. Epstein, J. W. Cannon, D. F. Holt, S. V. F. Levy, M. S. Paterson and W. P. Thurston, *Word Processing in Groups*, Jones and Bartlett, 1992, pp. 32 and 112, for solving the word problem uniformly, as cited in the paper above (not read; unverified).
