# Encoding of a list of blocks

A list of subsets of `{0, …, ℓ - 1}` is encoded block by
block, in list order: each block becomes the symbol `bra`, then its `ℓ` membership bits (bit `i`
is `true` when `i` belongs to the block), then the symbol `ket`. Every block thus takes `ℓ + 2`
symbols, so the delimiters keep the block boundaries even when `ℓ = 0`: the empty list encodes
to no symbol and a list with one block to `ℓ + 2` symbols.
