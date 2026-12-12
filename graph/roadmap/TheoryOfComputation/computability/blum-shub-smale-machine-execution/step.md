# Step

Execute one instruction. All operands are read in the old state, and every write changes
only its destination register. An undefined instruction returns `stuck`, never `halted`.
