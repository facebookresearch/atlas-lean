# One word-RAM instruction

For a state with $S$ cells of width $w$, a successful
instruction returns the new state. A literal writes its value modulo $2^w$ to the destination
register. A computation applies its word operation to both source register values from the
old state and writes the result to the destination register. A load copies a cell to a
register and a store copies a register to a cell. Both use the old unsigned address register
value, even when the data register is the same. An address at least $S$ gives no result;
this is the only failure. A branch sets the counter to its first target if the tested register
is zero and to its second target otherwise. Every other successful instruction advances the
counter by one. Registers and cells other than the destination are unchanged.
