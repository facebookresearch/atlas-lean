# Big-step semantics

`Exec p mem mem' c`: started on memory `mem`, the program `p` ends
on memory `mem'` after executing `c` instructions. An instruction `op i` executes when
`Instruction.apply` gives it a result, so never when `i` is a branch or `halt`, and costs one.
The test of a conditional or loop costs one each time it runs, and so does the jump at the end of
the first part of a conditional and at the end of each iteration of a loop.
