# Grid reduction for a row-one entry

For every natural number $k$, the entry in row one
and column $k+2$ of the one-variable circuit array is the right-edge reduction of triangles
$t$, $u$, $v$ in the grid after $k+1$ reductions. Their (grid row, diagonal) indices are
$(2k+3,k+1)$, $(2k+3,k+2)$ and $(2k+4,k+2)$, respectively. The result is $Y$ applied to the
bottom-left arm of $u$, the bottom-right arm of $t$ and the top arm of $v$, in that order.
