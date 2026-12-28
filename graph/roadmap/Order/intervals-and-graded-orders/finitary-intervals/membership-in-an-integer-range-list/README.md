# Membership in an integer range list

Let $m,n,r$ be integers. The range list starts at $m$, takes unit steps, and stops before $n$ (it is empty if $n\le m$). The integer $r$ occurs in this list exactly when $m\le r<n$.

## Idea

The upper endpoint is excluded, so the list from an integer to itself is empty.

## Statements

- [Membership in an integer range list (`Int.mem_range_iff`)](membership-in-an-integer-range-list.md).
