# Directed-complete partial orders

A directed-complete partial order (Mathlib’s `CompletePartialOrder`) consists of a partial order, a least element and an operation assigning an element to every subset. On any directed subset, the assigned element must be its least upper bound. Directed means that each pair has an upper bound within the subset; the empty subset satisfies this condition as well.

## Idea

The least upper bound of the empty subset is the least element. No supremum law is imposed on a pair of incomparable points that has no upper bound in the pair itself.

## Statements

- [Directed-complete partial orders (`CompletePartialOrder`)](directed-complete-partial-orders.md).
