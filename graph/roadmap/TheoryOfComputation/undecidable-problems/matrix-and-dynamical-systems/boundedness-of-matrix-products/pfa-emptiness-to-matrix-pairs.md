# Strict cut-point emptiness reduces to two rational matrices

Given a finite probabilistic automaton with rational row-stochastic transition matrices, rational initial distribution, a set of accepting states and a rational cut-point $0<\lambda<1$, there are effective reductions to each of the following questions about a pair of square rational matrices of a common size:

- Is the set of all nonempty products bounded?
- Is the joint spectral radius at most one?

In each reduction the answer is yes exactly when **no** word, including the empty word, is accepted with probability strictly greater than $\lambda$.

## Depends on

- [Probabilistic automata and cut-point languages](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/probabilistic-automata-and-cut-point-languages.md)
- [Row-stochastic matrices](../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Bounded matrix products](bounded-matrix-products.md)
- [Joint spectral radius](joint-spectral-radius.md)

## Proof depends on

- [A reset matrix encodes a strict cut-point language](cutpoint-reset-family.md)
- [Block-diagonal matrices](../../../../LinearAlgebra/not-yet-classified/block-diagonal/block-diagonal.md)

## Proof sketch

First adjoin the reset matrix. If the resulting set is $\Sigma=\{A_1,\ldots,A_m\}$ with $n\times n$ matrices, use two $nm\times nm$ matrices: $D=\operatorname{diag}(A_1,\ldots,A_m)$ and the cyclic block permutation $T$ taking $(x_1,\ldots,x_m)$ to $(x_2,\ldots,x_m,x_1)$ for $n$-component blocks $x_i$. The paper states that the joint spectral radius of $\{D,T\}$ is at most one exactly when the joint spectral radius of $\Sigma$ is at most one. It invokes the same two-generator construction for boundedness.

## Expansion

Spell out the block-product verification that the paper leaves implicit, for each of the two decision predicates. The spectral-radius comparison needed here is at the threshold one; the reduction does not require the two numerical radii to coincide.

## Sources

- V. D. Blondel and J. N. Tsitsiklis, [“The boundedness of all products of a pair of matrices is undecidable”](https://web.mit.edu/people/jnt/Papers/J081-00-vb-products.pdf), *Systems & Control Letters* 41 (2000), 135–140: §2, Theorem 1, p. 137; proof on pp. 137–138, especially the matrices $A$ and $T$ and the final boundedness paragraph on p. 138.
