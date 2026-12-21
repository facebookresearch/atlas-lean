# Successor limits

Let $P$ be a preorder. A point $a\in P$ is a successor limit if it is not minimal and it covers no point: there is no $b<a$ for which the open interval $\{x:b<x<a\}$ is empty. Minimal means having no strictly smaller point.

## Idea

Excluding minimal elements separates a genuine limit from a starting point that also lacks a predecessor.

## Statements

- [Successor limits in a preorder (`Order.IsSuccLimit`)](successor-limits-in-a-preorder.md).
- [Recovering a successor limit from its strict lower ray (`Order.IsSuccLimit.sSup_Iio`)](recovering-a-successor-limit-from-its-strict-low.md). This recovers a successor limit as a supremum when the lattice is conditionally complete.
