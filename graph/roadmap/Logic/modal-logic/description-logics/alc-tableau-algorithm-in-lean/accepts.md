# Accepts

Holds when some branch in the set is open (clash-free). This syntactic check can hold before
expansion on an unsatisfiable branch that has no atomic clash yet (such as a branch containing
`(P ⊓ ¬P)(0)`); it represents the algorithm's satisfiable answer only on a terminal branch set
reached from an NNF input.
