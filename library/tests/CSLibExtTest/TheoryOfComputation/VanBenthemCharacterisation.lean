/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.VanBenthemCharacterisation

/-!
# Consumer tests for Van Benthem's characterization theorem

A characterization witness distinguishes the two worlds of a chain for the
standard translation of `□p → p`: it holds at the successor and fails at the root.

Source: J. van Benthem, "Modal Correspondence Theory", PhD thesis, University of
Amsterdam, 1976, and "Modal Logic and Classical Logic", Bibliopolis, 1983; see also
P. Blackburn, M. de Rijke, Y. Venema, Modal Logic, Cambridge University Press, 2001,
§2.7.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language Cslib.Modal

namespace CSLibExtTest.TheoryOfComputation.VanBenthemCharacterisation

private def chain : KripkeModel Bool Unit where
  nonempty_world := ⟨false⟩
  rel w v := w = false ∧ v = true
  valuation w _ := w = true

private theorem witness_distinguishes_worlds :
    ∃ φ : Cslib.Modal.Formula Unit, chain.Satisfies true φ ∧ ¬ chain.Satisfies false φ := by
  let ψ : Cslib.Modal.Formula Unit := .imp (.box (.atom ())) (.atom ())
  let α := standardTranslation 1 (.var (Sum.inr (0 : Fin 1))) ψ
  obtain ⟨φ, hφ⟩ := Cslib.Logic.VanBenthemWanted.van_benthem_characterisation.{0, 0} α
    (bisimulationInvariant_standardTranslation ψ)
  have hequiv : ∀ w, chain.Satisfies w ψ ↔ chain.Satisfies w φ := fun w =>
    (realize_standardTranslation chain 1 (.var (Sum.inr 0)) ψ Empty.elim
      (fun _ => w)).symm.trans ((hφ chain w).trans
        (realize_standardTranslation chain 1 (.var (Sum.inr 0)) φ Empty.elim
          (fun _ => w)))
  refine ⟨φ, (hequiv true).mp (fun _ => rfl), ?_⟩
  intro h
  have hroot := (hequiv false).mpr h
  exact Bool.false_ne_true (hroot (fun _ hv => hv.2))

end CSLibExtTest.TheoryOfComputation.VanBenthemCharacterisation
