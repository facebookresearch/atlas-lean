# Crosses

The edge $e$ belongs to the machine, has source $p$, the state at position $p$ exists, and $e$
moves the head from cut $i$ to cut $j$ across the symbol it reads in the marked word of $w$. If that
state reads right, then $j = i + 1$ and position $i$ of the marked word holds the edge's `symbol`;
otherwise $i = j + 1$ and position $j$ holds it. There is no stay move and no vector test.
