# Expansion

The four expansion rules. An ABox A expands to the listed branches when the rule's condition
holds: (⊓) (C ⊓ D)(x) is in A but not both C(x) and D(x) are: one branch, A with C(x) and D(x)
added; (⊔) (C ⊔ D)(x) is in A and neither C(x) nor D(x) is: two branches, A with C(x) added and A
with D(x) added; (∃) (∃r.C)(x) is in A, no z has both C(z) and r(x, z) in A, and y is a fresh name
of A: one branch, A with C(y) and r(x, y) added; (∀) (∀r.C)(x) and r(x, y) are in A but C(y) is
not: one branch, A with C(y) added. Individual names are natural numbers. Lists represent
assertion sets through membership; their order and repetitions have no semantic significance.
