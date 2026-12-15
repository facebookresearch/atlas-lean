# Quantitative multi-register determinization over nested equality atoms

Given concrete
complementary NRAs `A` (`r₁` registers) and `B` (`r₂` registers) over `(Atom₁ × Atom₂, =₁, =)`
with `Atom₁` and `Atom₂` infinite, `S` finite, and finite state types `Q₁` and `Q₂`, some syntactic
deterministic register automaton on states `Fin n` recognizes `L`, using
`nestedDetRegisterBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂` registers and
`n ≤ nestedDetStateBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂` control states.
