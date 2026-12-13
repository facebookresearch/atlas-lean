# Eliminating all three classes of time constraints

From a matrix-exponential instance with any finite set of periodic, linear and multiplication constraints on its nonnegative real times, one can effectively construct an ordinary matrix-exponential instance with the same yes-or-no answer. Both instances use ordered products of exponentials of square matrices with real algebraic entries. The output has no time constraints other than nonnegativity.

The proof eliminates the periodic constraints first. Eliminating multiplication can introduce new linear equations, so the linear constraints are eliminated last.

## Depends on

- [The matrix-exponential problem with constraints](constrained-matrix-exponential-problem.md)
- [The matrix-exponential problem](the-matrix-exponential-problem.md)

## Proof depends on

- [Eliminating periodic constraints by rotations](eliminate-periodic-constraints.md)
- [Eliminating multiplication constraints on times](eliminate-multiplication-constraints.md)
- [Eliminating linear constraints by shears](eliminate-linear-constraints.md)

## Sources

- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, [*Solvability of Matrix-Exponential Equations*](https://doi.org/10.1145/2933575.2934538), LICS 2016, pp. 798–806; [arXiv:1601.05002v2](https://arxiv.org/abs/1601.05002v2), §5.1, Proposition 6 (composition of Propositions 3–5).
