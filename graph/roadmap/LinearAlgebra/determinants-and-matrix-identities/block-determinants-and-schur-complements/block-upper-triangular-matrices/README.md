# Block upper triangular matrices

Given a square matrix with zero entries available and a function assigning its indices labels in a type with a strict comparison, block triangularity means that entry $(i,j)$ vanishes whenever the block label of column $j$ is strictly below the block label of row $i$.

## Idea

For ordinary ordered block labels, indices with the same label can interact freely. It is only crossing from a lower column block to a higher row block that forces a zero.

## Statements

- [Zeros across strictly lower block labels](zeros-across-strictly-lower-block-labels.md) (`Matrix.BlockTriangular`)
