# Nested Pool

Finite pool of input pairs constructed from `F : Finset (ℕ × ℕ)`: every pair in `F`, one fresh
element `(a, freshNat (nestedFib F a))` in each existing `=₁`-class `a ∈ F.image Prod.fst`, and one
pair `(freshNat (F.image Prod.fst), 0)` in a fresh `=₁`-class.
