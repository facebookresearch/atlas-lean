# Sequencing a list of filters is monotone

For two lists of filters on the same type, suppose the lists match position by position and each filter in the first is at most its partner in the filter order. Then the filter on lists obtained by sequencing the first list is at most that obtained by sequencing the second.

## Idea

Refining any coordinate restricts its possible outputs; it cannot weaken a restriction already valid for the whole list.

## Statements

- [Sequencing a list of filters is monotone (`Filter.sequence_mono`)](sequencing-a-list-of-filters-is-monotone.md).
