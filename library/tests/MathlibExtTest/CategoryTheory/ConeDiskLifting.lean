/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.CategoryTheory.ConeDiskLifting

/-!
# Lift a null-homotopy of a trivial fibration to a contraction of its source
-/

open CategoryTheory Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.RelativeModuleShifts
open MathlibExt.CategoryTheory.ConeDiskLifting
open CochainComplex.HomComplex

universe u

example {k : Type u} [Field k] {C : DGCat k} {E F : RightModule k C}
    (hE : IsCofibrantModule E) (q : E ⟶ F) (hq : IsModuleTrivialFibration q)
    (b : ∀ x, Cochain (E.toEnrichedFunctor.obj x) (F.toEnrichedFunctor.obj x) (-1))
    (hb : Compatible E F (-1) b)
    (hδ : ∀ x, δ (-1) 0 (b x) = Cochain.ofHom (moduleComponent q x)) :
    ∃ c : ∀ x, Cochain (E.toEnrichedFunctor.obj x) (E.toEnrichedFunctor.obj x) (-1),
      Compatible E E (-1) c ∧ ∀ x, δ (-1) 0 (c x) = Cochain.ofHom (𝟙 _) := by
  have h (x : Cᵒᵖ) : moduleComponent (𝟙 E) x = 𝟙 _ := (moduleEvaluationFunctor x).map_id E
  obtain ⟨c, hc, hd, _⟩ := liftPrimitive hE q hq (𝟙 E) b hb (by simp [h, hδ])
  exact ⟨c, hc, fun x => by rw [hd, h]⟩
