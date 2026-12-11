# Ancillas return to `0`:

When the control list is nonempty, the ancilla list has
`ctrls.length - 2` entries, with none for one or two controls, the controls, target and ancillas
are pairwise distinct and below `N`, and the input state vanishes wherever some ancilla reads
`1`, the output state also vanishes wherever some ancilla reads `1`, by the action theorem
`applyCircuit_mcnotGates`.
