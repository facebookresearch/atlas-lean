# Multiply-controlled NOT gate list

**Multiply-controlled NOT gate list** with controls `ctrls`, target `t` and clean ancillas
`ws`: a CNOT for one control, `mcnotLadder` for two or more (the five-gate Toffoli list for
exactly two), and `[]` for none. It is meant for `ws.length = ctrls.length - 2` with the
controls, the target and the ancillas pairwise distinct and below `N`.
