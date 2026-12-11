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

## Proof idea

From a Turing machine $M$, the reduction constructs SFTs $X_M$ and $Y_M$ such that $X_M$ factors onto $Y_M$ exactly when $M$ runs forever on only finitely many inputs. The construction decorates the blue computation cells in $X_M$ but the horizontal corner tile in $Y_M$. The bound on the displacement of the grid constrains what the factor map can see at that corner.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type](https://doi.org/10.4230/LIPIcs.STACS.2013.490), *STACS 2013*, LIPIcs 20, §3.2, Theorem 15, pp. 497–499.
