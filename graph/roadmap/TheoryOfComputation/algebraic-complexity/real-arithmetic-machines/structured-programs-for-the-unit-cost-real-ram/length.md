# Length of a compiled program

The number of instructions that `Prog.compile` emits for a
program: none for `skip`, one for an instruction, the sum of the parts for a sequence, and the
parts plus two for a conditional or a loop.
