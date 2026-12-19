# Straight-line constraints with length and character tests are in EXPSPACE

Satisfiability of extended straight-line constraints $\mathrm{SL}_e$ is in EXPSPACE. The input consists of straight-line concatenation and transducer assignments with regular constraints, Boolean combinations of linear integer constraints involving lengths and letter counts, and Boolean combinations of character comparisons with formula-wide position validity. The space bound is measured in the size of the originally written constraint, before copying variables.

The reduction guesses a concatenation-free branch of size at most exponential in a polynomial in the original size. The decision for that branch uses space polynomial in its size. Thus the branch construction and check fit in nondeterministic exponential space, and the deterministic exponential-space bound follows.

## Depends on

- [Straight-line constraints extended with integer and character tests](extended-straight-line-string-constraints.md)
- [The class EXPSPACE](../../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Removing concatenation from extended straight-line constraints](remove-concatenation-from-extended-straight-line-constraints.md)
- [The concatenation-free extended straight-line core is in PSPACE](extended-straight-line-core-is-in-pspace.md)
- [Savitch's theorem](../../../complexity-classes/savitch.md)

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §5.1 Theorem 12 (upper bound), §§5.1.1 and 5.1.3 (reduction and space analysis).
