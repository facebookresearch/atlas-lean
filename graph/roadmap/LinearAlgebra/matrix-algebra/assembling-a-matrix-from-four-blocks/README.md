# Assembling a matrix from four blocks

Given four matrices over the same entry type, with the top pair sharing row indices, the bottom pair sharing row indices, and each vertical pair sharing column indices, one matrix on the two disjoint unions is formed by using the corresponding block in each of the four cases.

## Idea

No arithmetic on entries is involved. The block is selected by the two index tags, so the construction works even if the entries cannot be added.

## Statements

- [Block matrix on disjoint unions of row and column indices](row-and-column-sums-of-index-types.md) (`Matrix.fromBlocks`)

## In Mathlib

- [`Matrix.fromRows`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/ColumnRowPartitioned.lean#L34 "Matrix.fromRows"): stacking matrices with a common column index type.
- [`Matrix.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Composition.lean#L43 "Matrix.comp"): flattening a matrix whose entries are matrices by pairing the indices.
