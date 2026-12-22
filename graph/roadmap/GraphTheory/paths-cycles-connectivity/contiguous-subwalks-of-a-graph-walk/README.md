# Contiguous subwalks of a graph walk

Let $p$ and $q$ be walks in the same simple graph. The walk $p$ is a contiguous subwalk of $q$ if $q$ is the concatenation of a prefix, then $p$, then a suffix, with matching endpoints. Either the prefix or the suffix may have length zero, so a walk is a subwalk of itself. A length-zero walk at a vertex $v$ is a subwalk of $q$ precisely when $q$ visits $v$.

## Idea

The order of the steps alone does not suffice: none may be skipped between the start and end of the chosen segment. In particular, the zero-length case remembers a vertex, even though it contributes no edges.

## Statements

- [A walk occurring between a prefix and a suffix](a-walk-occurring-between-a-prefix-and-a-suffix.md)
