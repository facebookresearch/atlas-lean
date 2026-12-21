# Saturate Edges length le

For rules pushing at most two symbols, the returned list has length at most the input
edge-list length plus the number of rules times the number of automaton states. Each rule can
contribute at most one edge per destination. Operationally the agenda removes each discovered edge
once; the inequality states the bound on the returned list, not a runtime or space theorem.
