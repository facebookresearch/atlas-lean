# The five-factor multiplication block

The multiplication step in the matrix-exponential reduction uses an ordered product of five $3\times3$ upper unitriangular matrices. The intended test is for $xy=z$ with $x,y,z\ge0$; two further nonnegative times $x',y'$ are existentially quantified. Each factor has the form $\exp(tB_i)$, where the fixed generator $B_i$ has exactly one nonzero off-diagonal entry.

To specify the block, identify the generator and time in each of the five positions, compute the three off-diagonal entries in order, and verify in both directions when the product is the identity. The required equivalence is about existence of the two auxiliary times, not about all their values.

## Depends on

- [Arithmetic constraints on exponential times](arithmetic-constraints-on-times.md)

## Proof depends on

None.

## Sources

- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, [*Solvability of Matrix-Exponential Equations*](https://doi.org/10.1145/2933575.2934538), LICS 2016, pp. 798–806; [arXiv:1601.05002v2](https://arxiv.org/abs/1601.05002v2), §5.1, proof of Proposition 4, five displayed generators and equation (8).
