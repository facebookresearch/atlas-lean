# Gad good

Structural invariant of the gadget list, for labels starting at `c` with `n ≤ c` and both
endpoints of every source edge below `n`: no repeated entry, every pair has an endpoint at least
`c`, both endpoints are allocated and distinct, and no reversed pair occurs. Without these bounds
the labels need not be fresh: `gad 0 [(0, 1)]` starts with `(0, 0), (0, 1), (0, 1)`.
