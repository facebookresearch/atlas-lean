# Directed-complete partial orders

A directed-complete partial order (Mathlib’s `CompletePartialOrder`) consists of a partial order, a least element and an operation assigning an element to every subset. On any directed subset, the assigned element must be its least upper bound. Directed means that each pair has an upper bound within the subset; the empty subset satisfies this condition as well.

## Sources

- Mathlib, [`CompletePartialOrder`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/CompletePartialOrder.lean#L46 "CompletePartialOrder").
