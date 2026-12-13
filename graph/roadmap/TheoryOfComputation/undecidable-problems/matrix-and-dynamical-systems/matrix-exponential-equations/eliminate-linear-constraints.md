# Eliminating linear constraints by shears

The matrix-exponential problem with linear equations on its nonnegative real times reduces to the ordinary matrix-exponential problem: the new matrix equation has a solution exactly when the original equation and all its linear constraints have a common solution.

For a linear constraint $\sum_{i=1}^k a_it_i=b$ with real algebraic $a_1,\ldots,a_k,b$, the proof adds one block with generators $B_i$ and target $D$:

$$
B_i=\begin{pmatrix}0&a_i\\0&0\end{pmatrix},
\qquad D=\begin{pmatrix}1&b\\0&1\end{pmatrix}.
$$

Each $\exp(B_it_i)$ is a shear with upper-right entry $a_it_i$. Their ordered product is again a shear, with upper-right entry $\sum_i a_it_i$. Equating it to $D$ imposes the linear constraint on the same times as the original matrix equation.

## Depends on

- [The matrix-exponential problem with constraints](constrained-matrix-exponential-problem.md)
- [The matrix-exponential problem](the-matrix-exponential-problem.md)

## Proof depends on

- [Combining two matrix-exponential equations by blocks](block-conjunction.md)

## Sources

- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, [*Solvability of Matrix-Exponential Equations*](https://doi.org/10.1145/2933575.2934538), LICS 2016, pp. 798–806; [arXiv:1601.05002v2](https://arxiv.org/abs/1601.05002v2), §5.1, Proposition 5.
