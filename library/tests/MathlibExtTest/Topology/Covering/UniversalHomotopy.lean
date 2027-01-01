/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.LiftDeckHom
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Normalizations, deck corrections and fibers on the real cover of a circle -/

open Function Set ContinuousMap
open scoped unitInterval

noncomputable section
namespace UniversalHomotopyTest

private abbrev T := AddCircle (1 : ℝ)
private abbrev proj : ℝ → T := (↑)
private abbrev cov : IsCoveringMap proj := AddCircle.isCoveringMap_coe 1
private lemma whole (n : ℤ) : proj n = 0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨n, by simp⟩
private lemma proj_add (a b : ℝ) : proj (a + b) = proj a + proj b := rfl
private def shift (n : ℤ) : deck proj := ⟨Homeomorph.addRight (n : ℝ), funext fun x => by
  change proj (x + n) = proj x; rw [proj_add, whole, add_zero]⟩
private lemma shift_apply (n : ℤ) (x : ℝ) : shift n • x = x + n := rfl

-- A homotopy from the identity back to itself need not lift back to the identity:
-- translating the circle through one turn lifts the track of 0 from 0 to 1.
private def turn : (ContinuousMap.id T).Homotopy (.id T) where
  toFun z := z.2 + proj z.1.val
  continuous_toFun := continuous_snd.add (cov.continuous.comp (continuous_subtype_val.comp
    continuous_fst))
  map_zero_left x := by change x + (0 : T) = x; simp
  map_one_left x := by
    change x + proj 1 = x; rw [show proj 1 = 0 from AddCircle.coe_period (1 : ℝ), add_zero]

example : ∃ d : deck proj, d ≠ 1 ∧ ∃ K : (ContinuousMap.id ℝ).Homotopy
    (ContinuousMap.ofClass (d : ℝ ≃ₜ ℝ)), ∀ t z, proj (K (t, z)) = turn (t, proj z) := by
  obtain ⟨d, K, hK⟩ := cov.exists_deck_homotopy turn (ContinuousMap.id ℝ) (fun _ => rfl)
  refine ⟨d, ?_, K, hK⟩
  have h : (fun t : I => K (t, 0)) = fun t => t.val := by
    apply cov.eq_of_comp_eq (K.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_subtype_val _ 0 (K.apply_zero 0)
    funext t; exact (hK t 0).trans (zero_add _)
  have e := congrFun h 1
  change K (1, 0) = (1 : ℝ) at e; rw [K.apply_one] at e
  rintro rfl; norm_num at e

-- Reflection lifts to −x+3; its prescribed lift of the inverse, −x+1, does not undo it.
private abbrev negBase : T ≃ₕ T := (Homeomorph.neg T).toHomotopyEquiv
private def reflect (n : ℤ) : C(ℝ, ℝ) := ⟨fun x => -x + n, by fun_prop⟩
private lemma reflect_over (n : ℤ) (x : ℝ) : proj (reflect n x) = negBase (proj x) := by
  change proj (-x + n) = -proj x; rw [proj_add, whole, add_zero]; rfl

example : reflect 1 (reflect 3 0) = -2 ∧ reflect 3 (reflect 1 0) = 2 ∧
    cov.liftDeckHom (reflect 3) (reflect_over 3) (shift 2) = shift (-2) := by
  refine ⟨by norm_num [reflect], by norm_num [reflect], ?_⟩
  apply cov.deck_eq_of_smul_eq (e := reflect 3 0)
  rw [cov.liftDeckHom_smul, shift_apply, shift_apply]; norm_num [reflect]

-- Specifying the other point above zero selects a genuinely different lift, not merely
-- a homotopy class. All its point values are forced by that single normalization.
example : ∃ T' : ℝ ≃ₕ ℝ, (∀ z, T' z = -z - 2) ∧ ∀ z, proj (T'.symm z) = -proj z := by
  let : LocallyPathConnectedSpace T :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).locallyPathConnectedSpace
  obtain ⟨T', h₀, hf, hg⟩ := cov.exists_based_lift_homotopyEquiv cov negBase 0 (-2)
    (by change proj (-2) = -(0 : T); simpa using whole (-2))
  have eq : (fun z => T' z) = reflect (-2) := cov.eq_of_comp_eq T'.continuous
    (reflect (-2)).continuous (funext fun z => (hf z).trans (reflect_over (-2) z).symm) 0
    (by change T' 0 = -(0 : ℝ) + ((-2 : ℤ) : ℝ); rw [h₀]; norm_num)
  refine ⟨T', fun z => ?_, hg⟩
  simpa [reflect, sub_eq_add_neg] using congrFun eq z

-- Doubling gives a homeomorphism of the total real lines but no deck group isomorphism.
-- The positive unit translation cannot occur in its deck image.
private def twice : C(ℝ, ℝ) := ⟨fun x => 2 * x, by fun_prop⟩
private lemma twice_over (x : ℝ) : proj (twice x) = (fun z : T => z + z) (proj x) := by
  change proj (2 * x) = _; rw [two_mul, proj_add]

example : IsHomeomorph twice ∧
    ¬ Surjective (cov.liftDeckHom (p := proj) (f := fun z : T => z + z) twice twice_over) := by
  refine ⟨(Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isHomeomorph, fun h => ?_⟩
  obtain ⟨g, hg⟩ := h (shift 1)
  have eq := cov.liftDeckHom_smul (p := proj) (f := fun z : T => z + z) twice twice_over g 0
  rw [hg, shift_apply] at eq
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (deck.proj_smul g (0 : ℝ))
  change 2 * 0 + (1 : ℤ) = 2 * (g • (0 : ℝ)) at eq
  have hr : (n : ℝ) = g • (0 : ℝ) := by simpa using hn
  rw [← hr] at eq
  norm_num at eq
  have hz : 2 * n = 1 := by exact_mod_cast (show (2 : ℝ) * n = 1 by linarith)
  omega

private abbrev baseSlice : T ≃ₕ (T × ℝ) where
  toFun := (ContinuousMap.id T).prodMk (ContinuousMap.const T 0)
  invFun := ContinuousMap.fst
  left_inv := .refl _
  right_inv := ⟨{
    toFun := fun w => (w.2.1, w.1.val * w.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := by intro x; refine Prod.ext rfl ?_; change (0 : ℝ) * x.2 = 0; ring
    map_one_left := by intro x; refine Prod.ext rfl ?_; change (1 : ℝ) * x.2 = x.2; ring }⟩
private abbrev cylinder : ℝ × ℝ → T × ℝ := Prod.map proj _root_.id
private abbrev cylinderCover : IsCoveringMap cylinder :=
  cov.prodMap (Homeomorph.refl ℝ).isCoveringMap
private def shiftedSlice : C(ℝ, ℝ × ℝ) := ⟨fun z => (z + 3, 0), by fun_prop⟩
private lemma slice_over (x : ℝ) : cylinder (shiftedSlice x) = baseSlice (proj x) := by
  refine Prod.ext ?_ rfl; change proj (x + 3) = proj x
  rw [proj_add, show proj 3 = 0 by simpa using whole 3, add_zero]

-- This lift misses the entire line of height one, but hits every sheet over (0,0).
example : ¬ Surjective shiftedSlice ∧ (∃ T' : ℝ ≃ₕ (ℝ × ℝ), T'.toFun = shiftedSlice ∧
    ∀ w, proj (T'.symm w) = (cylinder w).1) ∧
    ∃ a : proj ⁻¹' {(0 : T)}, shiftedSlice a.val = ((-4 : ℝ), (0 : ℝ)) := by
  refine ⟨fun hs => ?_,
    cov.homotopyEquiv_of_lift cylinderCover baseSlice shiftedSlice slice_over, ?_⟩
  · obtain ⟨x, hx⟩ := hs (0, 1); have := congrArg Prod.snd hx; norm_num [shiftedSlice] at this
  · let h := cov.liftFiberHomeomorph cylinderCover baseSlice shiftedSlice slice_over (0 : T)
    let w : cylinder ⁻¹' {baseSlice (0 : T)} := ⟨(-4, 0), by
      exact Prod.ext (show proj (-4) = 0 by simpa using whole (-4)) rfl⟩
    exact ⟨h.symm w, (cov.liftFiberHomeomorph_apply cylinderCover baseSlice shiftedSlice
      slice_over _ _).symm.trans (congrArg Subtype.val (h.apply_symm_apply w))⟩

-- The conjugation is in the target deck group, not equality of the homomorphisms.
-- In particular a noncentral change of normalization over the identity changes a value.
example {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    (a c : deck p) (hne : c * a ≠ a * c) :
    hp.liftDeckHom (p := p) (f := _root_.id) (ContinuousMap.ofClass (c : E ≃ₜ E))
      (fun z => deck.proj_smul c z) a ≠ a := by
  have self : hp.liftDeckHom (p := p) (f := _root_.id) (ContinuousMap.id E)
      (fun _ => rfl) a = a :=
    hp.deck_eq_of_smul_eq (hp.liftDeckHom_smul (p := p) (f := _root_.id) (ContinuousMap.id E)
      (fun _ => rfl) a (Classical.arbitrary E))
  have eq := hp.liftDeckHom_translate (p := p) (f := _root_.id) (ContinuousMap.id E)
    (fun _ => rfl) c a
  rw [self] at eq
  intro h; apply hne
  have hc : c * a * c⁻¹ = a := eq.symm.trans h
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (· * c) hc

end UniversalHomotopyTest
