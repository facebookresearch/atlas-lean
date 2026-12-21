# Compiled program

The instruction list of `p` placed at address `o`. A conditional
branches into its first or second part and its first part jumps over the second; a loop tests
its condition at its first instruction and its body jumps back to it. Unconditional jumps are
`branchLE 0 0 t t`, which compares word `0` with itself.
