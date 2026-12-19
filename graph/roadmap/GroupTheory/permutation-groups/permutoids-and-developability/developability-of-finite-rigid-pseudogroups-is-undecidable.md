# Developability of finite rigid pseudogroups is undecidable

No algorithm determines whether a finite rigid pseudogroup has a finite development.

Let $X$ be a finite set. A pseudogroup on $X$ is a set $\mathcal{H}$ of bijections between subsets of $X$ that contains $\mathrm{id}_X$ and is closed under inverses, compositions (on the subset where they are defined), restrictions and unions that are bijections. It is rigid if $f \cup g \in \mathcal{H}$ whenever $f, g \in \mathcal{H}$ agree at some point, equivalently if every element has a unique maximal extension. A finite development of $\mathcal{H}$ is a finite set $Y \supseteq X$ with a free action of a finite group such that every element of $\mathcal{H}$ is a restriction of the action of a group element. There does not exist an algorithm that can determine whether or not a finite rigid pseudogroup has a finite development (Theorem 5.2 of the source).

The source's proof follows that of the undecidability of developability of finite permutoids: for presentations of biautomatic groups, list the quotients of their Cameron permutoids, keep those whose pseudogroups are rigid, and an algorithm for developability of rigid pseudogroups would decide which of the groups have a non-trivial finite quotient.

## Depends on

- [Group](../../group-basics/group.md)
- [Action of a monoid or a group on a set](../group-actions/group-action.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Having a proper finite-index subgroup is undecidable for finitely presented groups](../../profinite-and-topological-groups/triviality-problem-for-profinite-completions/proper-finite-index-subgroup-undecidable.md), in its form for biautomatic groups
- [Developable quotients of a Cameron permutoid detect the finite quotients of the group](developable-quotients-of-cameron-permutoids-detect-finite-quotients.md)

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups", Forum of Mathematics, Sigma 5 (2017), article e10, https://doi.org/10.1017/fms.2017.6; read in arXiv:1405.4368v2 (with an appendix by B. Steinberg) (the definition of pseudogroups at the start of Section 5, Definition 5.1 and the paragraphs after it, and Theorem 5.2 with its proof).
