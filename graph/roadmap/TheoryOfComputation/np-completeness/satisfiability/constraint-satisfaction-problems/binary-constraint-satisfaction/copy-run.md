# Copying a table entry

From `cpRd e` with $A$ holding the frame of the register contents
of $u$ followed by a rest, and $S_3$, $S_4$ and the value register of $e$ empty, the machine
reaches `tblRs e` in exactly $3|rc(u)| + 3$ steps, with $A$ holding the rest, the frame pushed
reversed onto $T$, the register holding the contents of $u$, and every other stack kept.
