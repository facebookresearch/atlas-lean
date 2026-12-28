/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ConeSquare

/-! # Recovering a prescribed primitive from a closed lift to the identity cone -/

public section

open CategoryTheory CochainComplex.HomComplex

namespace CochainComplex.mappingCone

variable {k : Type*} [Ring k] {P A B A' B' : CochainComplex (ModuleCat k) ℤ}

private theorem map_fst_cochain (f : A ⟶ B) (g : A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B')
    (h : f ≫ v = u ≫ g) : (Cochain.ofHom (map f g u v h)).comp (fst g).1 (zero_add 1) =
      (fst f).1.comp (Cochain.ofHom u) (add_zero 1) := by
  apply Cochain.ext
  rintro i _ rfl
  simpa only [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v] using!
    map_f_fst f g u v h i

private theorem map_snd_cochain (f : A ⟶ B) (g : A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B')
    (h : f ≫ v = u ≫ g) : (Cochain.ofHom (map f g u v h)).comp (snd g) (zero_add 0) =
      (snd f).comp (Cochain.ofHom v) (add_zero 0) := by
  apply Cochain.ext₀
  intro i
  simpa only [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v] using!
    map_f_snd f g u v h i

/-- For the square `(1,q)` from an identity to `q`, a closed lift of the pair `(-z,b)` has
second coordinate with differential `z` and with image `b`. -/
theorem primitive_of_cone_lift (e : A ⟶ A) (he : e = 𝟙 A) (q : A ⟶ B) (h : e ≫ q = e ≫ q)
    {n : ℤ} (w : Cochain P (mappingCone e) n) (hw : δ n (n + 1) w = 0)
    (z : Cochain P A (n + 1)) (b : Cochain P B n)
    (hpair : w.comp (Cochain.ofHom (map e q e q h)) (add_zero n) =
      liftCochain q (-z) b rfl) :
    δ n (n + 1) (w.comp (snd e) (add_zero n)) = z ∧
      (w.comp (snd e) (add_zero n)).comp (Cochain.ofHom q) (add_zero n) = b := by
  subst e
  have h₁ := congrArg (fun a : Cochain P (mappingCone q) n ↦ a.comp (fst q).1 rfl) hpair
  have h₂ := congrArg (fun a : Cochain P (mappingCone q) n ↦ a.comp (snd q) (add_zero n)) hpair
  rw [Cochain.comp_assoc_of_second_is_zero_cochain, map_fst_cochain, Cochain.comp_id,
    liftCochain_fst] at h₁
  rw [Cochain.comp_assoc_of_second_is_zero_cochain, map_snd_cochain, liftCochain_snd] at h₂
  constructor
  · rw [δ_comp_zero_cochain _ _ (n + 1) rfl, δ_snd, Cochain.comp_id, Cochain.comp_neg,
      hw, Cochain.zero_comp, add_zero, h₁, neg_neg]
  · rw [Cochain.comp_assoc_of_third_is_zero_cochain]
    exact h₂

end CochainComplex.mappingCone
