# Simulating visible blocks of a branching program

A finite-width binary branching
program starts in one of $w$ states. Each layer selects an input variable using the current
state, then updates the state from that state and the queried bit. Partition its layers into
$t$ consecutive blocks; each block is assigned to a forehead player who sees all variables
queried at any state in that block. If $w\le2^b$, those players can broadcast one $b$-bit
word per block, in order. Their final decoded state is exactly the program's terminal state,
so the simulation uses $tb$ bits. Each sender uses only the previous word and its visible
inputs, and may be assigned more than one block.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
