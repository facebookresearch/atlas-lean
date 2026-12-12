# Factorization of two input SFTs is Σ⁰₃-hard

Fix $d\ge 2$. Given finite forbidden-pattern presentations of two subshifts of finite type $X$ and $Y$ on $\mathbb Z^d$, deciding whether a block code maps $X$ onto $Y$ is $\Sigma^0_3$-hard under computable many-one reductions.

## Depends on

- [Subshifts of finite type on the lattice](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [SFT presentations, conjugacies and factor maps](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)
- [Block codes and their local rules](../../../equivalence-of-models/cellular-automata/group-foundations/cellular-automata-on-groups.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Computable many-one reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Completeness of the cofiniteness index set](../../../degrees-and-hierarchies/arithmetical-hierarchy/cofiniteness-index-set-is-sigma03-complete.md)
- [A factor map moves the distinguished grid by at most its radius](factor-preimages-of-the-distinguished-grid.md)
- [Subshifts of finite type with T-structure](sfts-with-t-structure.md)
- [Lifting planar factorization instances to higher dimensions](lifting-planar-factorization-instances.md)

## Proof idea

For $d=2$, the reduction constructs planar SFTs $X_M$ and $Y_M$ from a Turing machine $M$. The source $X_M$ decorates the blue computation cells; the target $Y_M$ decorates its horizontal corner tile with $0$ or $1$. If $M$ fails to halt on only finitely many inputs, a sufficiently large window at the corner reads the decoration whenever a computation is present. The all-white source grid gives corner label $0$. The all-white target grid with corner label $1$ has a different preimage: the all-red grid in $X_M$. This works even when $M$ halts on every input and no computation occurs on a distinguished grid. If $M$ fails to halt on infinitely many inputs, the bound on grid displacement rules out a factor map.

The sparse-grid argument is planar. For $d>2$, the transfer of these factorization instances is a separate proof obligation.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type](https://doi.org/10.4230/LIPIcs.STACS.2013.490), *STACS 2013*, LIPIcs 20, abstract and Theorem 2, pp. 490–491 (scope in dimension $d>1$); §3.2, Theorem 15 and the planar construction, pp. 497–499 (in particular the all-red preimage on p. 499).
