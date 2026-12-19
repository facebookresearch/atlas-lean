# Well-quasi-orders and partially well-ordered sets

A relation on a type is well-quasi-ordered if every sequence of its elements has positions $m<n$ with the earlier value related to the later one. Applied to the relation restricted to the members of a subset, this is the partially well-ordered condition on that subset. Reflexivity and transitivity are not hypotheses in this definition.

## Idea

On the natural numbers, a strictly decreasing sequence could never supply a forward comparison for the usual weak order. Avoiding forward comparisons is the obstruction tested here, even for relations that are not orders.

## Statements

- [Well-quasi-orders and partially well-ordered sets (`WellQuasiOrdered`)](well-quasi-orders-and-partially-well-ordered-set.md).

## In Mathlib

- [Restricting the well-quasi-order condition to members of a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/WellFoundedSet.lean#L252 "Set.PartiallyWellOrderedOn").
