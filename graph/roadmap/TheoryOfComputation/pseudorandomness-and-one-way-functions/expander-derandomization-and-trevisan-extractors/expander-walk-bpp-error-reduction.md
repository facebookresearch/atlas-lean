# Randomness-efficient $\mathrm{BPP}$ error reduction via expander walks

**Majority on a spectral walk reduces the error from one third to an inverse power of two.** There is a positive integer `c` such that for all nonnegative integers `b,r` and every rotation map on `r`-bit vertices with `b`-bit edge labels and normalized nontrivial spectral norm at most `1/10`, the following holds. Let `X` be an input type, `L` a Boolean function on `X`, and `A(x;u)` a Boolean function of the input and an `r`-bit seed. Suppose that on every input at most one third of the `r`-bit seeds give an answer different from `L(x)`. For every input `x` and nonnegative integer `k`, at most a `2⁻ᵏ` fraction of the `r + b(c k)`-bit seeds give a majority different from `L(x)` on the `c k + 1` visits, counting repeated visits and resolving ties to true. The initial `r` bits select the first vertex and the remaining `c k` blocks select successive edge labels.

## Expansion

Statement prerequisites:

- [The zig-zag expander family consists of expanders](../../../GraphTheory/graph-families-and-operations/zig-zag-product-and-explicit-expanders/is-ndlambda-graph-zigzag-family.md)

Proof prerequisites:

- [Chernoff bound for expander walks](../../../GraphTheory/graph-families-and-operations/expander-graphs/chernoff-bound-expander-walk.md)
- [The zig-zag expander family consists of expanders](../../../GraphTheory/graph-families-and-operations/zig-zag-product-and-explicit-expanders/is-ndlambda-graph-zigzag-family.md)

## Background

- [Hitting property of expander walks](../../../GraphTheory/graph-families-and-operations/expander-graphs/hitting-property-of-expander-walks.md): One-sided $\mathrm{RP}$ error reduction uses the expander-walk hitting property.

## Sources

- R. Impagliazzo and D. Zuckerman, "How to recycle random bits", *Proceedings of the 30th Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 248–253, 1989, [https://doi.org/10.1109/SFCS.1989.63486](https://doi.org/10.1109/SFCS.1989.63486).
- S. Hoory, N. Linial, and A. Wigderson, "Expander graphs and their applications", *Bulletin of the American Mathematical Society* 43(4):439–561, 2006, Section 3.3.1, [https://doi.org/10.1090/S0273-0979-06-01126-8](https://doi.org/10.1090/S0273-0979-06-01126-8).
