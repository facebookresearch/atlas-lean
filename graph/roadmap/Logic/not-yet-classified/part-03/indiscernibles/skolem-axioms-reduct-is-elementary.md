# Tarski–Vaught for Skolem hulls

In a model of the Skolem axioms, every substructure in the
Skolem expansion `L.sum L.skolem₁` is an elementary `L`-substructure (Ramsey, Def. 5.2, defines
the Skolem hull; Ramsey, Thm. 1.3, is the Tarski–Vaught test). Mathlib's
`FirstOrder.Language.Substructure.skolem₁_reduct_isElementary` is the special case of the Skolem
functions chosen by `Classical.epsilon`; here they are any interpretation satisfying the Skolem
axioms.
