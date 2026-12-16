# Step Value

The value of the action `a` at position `vals.length` of `S` under `V`, given the values
`vals` of the earlier positions: a write of transaction `t` is the function of its step index
in `t` applied to the values `t` read earlier; a read takes the value of the write `V` assigns,
or the original value.
