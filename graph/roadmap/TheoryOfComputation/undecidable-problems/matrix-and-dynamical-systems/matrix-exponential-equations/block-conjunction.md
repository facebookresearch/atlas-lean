# Combining two matrix-exponential equations by blocks

Let $A_1,\ldots,A_k,C$ be square matrices of one size and $B_1,\ldots,B_k,D$ square matrices of another size, all with real algebraic entries. Put $F_i=\operatorname{diag}(A_i,B_i)$ and $G=\operatorname{diag}(C,D)$, where $\operatorname{diag}$ forms a block diagonal matrix. Then for every tuple of real times $t_1,\ldots,t_k$,

$$
\prod_{i=1}^k\exp(F_it_i)=G
\quad\Longleftrightarrow\quad
\left(\prod_{i=1}^k\exp(A_it_i)=C\right)\ \land\
\left(\prod_{i=1}^k\exp(B_it_i)=D\right).
$$

All three products use the same times in the same order. In the proof, the power series for the exponential acts separately on each diagonal block, and multiplying the block diagonal matrices preserves those two products.

## Depends on

- [The matrix-exponential problem](the-matrix-exponential-problem.md)

## Proof depends on

None.

## Sources

- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, [*Solvability of Matrix-Exponential Equations*](https://doi.org/10.1145/2933575.2934538), LICS 2016, pp. 798–806; [arXiv:1601.05002v2](https://arxiv.org/abs/1601.05002v2), §5.1, Proposition 2 and its proof.
