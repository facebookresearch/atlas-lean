# Functional-consistency constraint of two terms

For two applications `f(s₁, …, sₙ)`
and `f(t₁, …, tₙ)` of the same function symbol, the implication from the conjunction of the
equalities between the flattened arguments `Term.flat sᵢ` and `Term.flat tᵢ` to the equality
of the fresh variables of the two applications; `none` for any other pair of terms.
