# Well-quasi-orders and partially well-ordered sets

A relation on a type is well-quasi-ordered if every sequence of its elements has positions $m<n$ with the earlier value related to the later one. Reflexivity and transitivity are not hypotheses in this definition.

## Idea

On the natural numbers, a strictly decreasing sequence could never supply a forward comparison for the usual weak order. Avoiding forward comparisons is the obstruction tested here, even for relations that are not orders.

## Statements

- [Well-quasi-ordered relations (`WellQuasiOrdered`)](well-quasi-orders-and-partially-well-ordered-set.md).
- [Finite multisets over a well-quasi-order are well-quasi-ordered](finite-multisets-over-a-well-quasi-order.md)
- [Labelled forests of bounded depth are well-quasi-ordered](labelled-forests-of-bounded-depth.md)

## In Mathlib

- [Restricting the well-quasi-order condition to members of a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/WellFoundedSet.lean#L252 "Set.PartiallyWellOrderedOn").
