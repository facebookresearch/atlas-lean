# Sequencing a list of filters is monotone

For two lists of filters on the same type, suppose the lists match position by position and each filter in the first is at most its partner in the filter order. Then the filter on lists obtained by sequencing the first list is at most that obtained by sequencing the second.

## Sources

- Mathlib, [`Filter.sequence_mono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/ListTraverse.lean#L31 "Filter.sequence_mono").
