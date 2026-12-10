# Monoidal Unit Axiom Witness

For selected model and monoidal structures, a cofibrant source `Q` and trivial fibration `q
: Q ⟶ 𝟙_ C` with the one-sided condition `weakEquivalences C (q ▷ X)` for every cofibrant
`X`. The ordinary unit is not assumed cofibrant. In a braided category the companion theorem
`MonoidalUnitAxiomWitness.tensorLeft_weak` gives `X ◁ q`; without braiding,
`WeakUnitWitness` expressly stores that additional condition.
