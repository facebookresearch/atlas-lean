# Eliminating periodic constraints by rotations

A matrix-exponential instance with periodic, linear and multiplication constraints reduces to one with only linear and multiplication constraints. The reduction keeps the nonnegative time variables and replaces each periodic condition by a two-dimensional rotation block.

For a constraint $t_j\in\alpha+\beta\pi\mathbb Z$, the constants $\beta\ne0$ and $\cos(2\alpha/\beta)$ are real algebraic. Write

$$
R(u)=\begin{pmatrix}\cos u&\sin u\\-\sin u&\cos u\end{pmatrix},
\qquad B=\begin{pmatrix}0&2/\beta\\-2/\beta&0\end{pmatrix}.
$$

The added equation is $\exp(Bt_j)=R(2\alpha/\beta)$. Its block data use $\beta$ and the algebraic entries of the target rotation, including the signed sine, not just the cosine. The left side is $R(2t_j/\beta)$, so equality means the two angles agree modulo $2\pi$. The block therefore selects exactly the times in the required coset. Taking block diagonals imposes it alongside the original equation.

## Depends on

- [The matrix-exponential problem with constraints](constrained-matrix-exponential-problem.md)

## Proof depends on

- [Combining two matrix-exponential equations by blocks](block-conjunction.md)

## Sources

- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, [*Solvability of Matrix-Exponential Equations*](https://doi.org/10.1145/2933575.2934538), LICS 2016, pp. 798–806; [arXiv:1601.05002v2](https://arxiv.org/abs/1601.05002v2), §5.1, Definition 8 and Proposition 3.
