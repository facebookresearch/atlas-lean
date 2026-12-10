# Path

The **path of the jump–hold chain** with jump rates `κ`: at time `s`, the state reached from
the initial state `ω.1` by the steps `ω.2`, holding at each state `x` for its clock divided by
`holdRate κ x` (`JumpHold.path`). If no jump time exceeds `s`, the path takes the junk value
`ω.1` of `JumpHold.path`.
