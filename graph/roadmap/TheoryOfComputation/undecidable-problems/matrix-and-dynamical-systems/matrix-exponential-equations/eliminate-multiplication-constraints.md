# Eliminating multiplication constraints on times

Every matrix-exponential instance with linear equations and multiplication constraints on its nonnegative real times can be transformed into an instance with only linear equations. The transformed instance has a solution if and only if the original instance does. It may use more times and larger matrices.

For each constraint $t_\ell=t_it_j$, the proof introduces fresh nonnegative times $x,x',y,y',z$ and keeps the linear equalities $x=t_i$, $y=t_j$, $z=t_\ell$. A five-factor upper unitriangular block is used to test $xy=z$. Its times are fresh, so the factors of the block can be put in their required order without permuting the original factors.

## Depends on

- [The matrix-exponential problem with constraints](constrained-matrix-exponential-problem.md)

## Proof depends on

- [The five-factor multiplication block](five-factor-multiplication-block.md)
- [Combining two matrix-exponential equations by blocks](block-conjunction.md)

## Sources

- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, [*Solvability of Matrix-Exponential Equations*](https://doi.org/10.1145/2933575.2934538), LICS 2016, pp. 798–806; [arXiv:1601.05002v2](https://arxiv.org/abs/1601.05002v2), §5.1, Proposition 4 and its proof.
