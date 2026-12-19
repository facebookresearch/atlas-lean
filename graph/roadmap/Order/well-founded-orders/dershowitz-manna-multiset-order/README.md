# Dershowitz–Manna multiset order

For multisets on a preorder, $M$ is strictly below $N$ in the multiset extension if there exist multisets $X,Y,Z$ with $Z$ nonempty, $M=X+Y$ and $N=X+Z$, such that each member of $Y$ is strictly below some member of $Z$.

## Idea

The size can increase during a descent: one removed entry may be replaced by several smaller ones. No matching of occurrences one-to-one is required. See also [The Dershowitz–Manna multiset ordering is well-founded](../../../Logic/first-order-logic/term-rewriting/termination/the-multiset-extension-preserves-well-foundedness.md).

## Statements

- [Dershowitz–Manna multiset order (`Multiset.IsDershowitzMannaLT`)](dershowitz-manna-multiset-order.md).
