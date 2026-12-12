# Nested equality atoms form a `DclSystem`

For infinite types `Atom₁` and `Atom₂` with
decidable equality, `RelAut (nestedEqStructure Atom₁ Atom₂)` acting on
`NestedImag Atom₁ Atom₂ = Atom₁ ⊕ (Atom₁ × Atom₂)` is a `DclSystem` with closure
`dcl (inl a) = {inl a}`, `dcl (inr (a, b)) = {inl a, inr (a, b)}` and universal-container bound
`univBound N = N + N * N`.
