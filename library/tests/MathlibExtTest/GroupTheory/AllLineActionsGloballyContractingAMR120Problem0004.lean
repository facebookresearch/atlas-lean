/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AllLineActionsGloballyContractingAMR120Problem0004
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Tests for groups all of whose actions on the line are globally contracting

* The tautological action of the group of all order isomorphisms of the line is of type (iii).
* An action by integer translations is never of type (iii), so the property is not automatic.
* The group given by the main theorem has no nontrivial homomorphism to the integers, although it is
  infinite, finitely generated and acts on the line without a global fixed point.
-/

open Filter Topology
open MathlibExt.GroupTheory.AllLineActionsGloballyContractingAMR120Problem0004Wanted

namespace MathlibExtTest.GroupTheory.AllLineActionsGloballyContractingAMR120Problem0004

/-- The tautological action of the order isomorphisms of the line. -/
private noncomputable def tautological : (ℝ ≃o ℝ) →* (ℝ ≃ₜ ℝ) :=
  MonoidHom.mk' (fun f => f.toHomeomorph) fun _ _ => Homeomorph.ext fun _ => rfl

/-- Translations give dense orbits and homotheties contract intervals to the origin. -/
example : IsTypeIII tautological := by
  refine ⟨tautological, id, fun f => f.monotone, continuous_id, monotone_id, tendsto_id,
    tendsto_id, fun _ _ => rfl, fun x => ?_, fun a b => ⟨0, fun ε hε => ?_⟩⟩
  · have h : Set.range (fun g => tautological g x) = Set.univ :=
      Set.eq_univ_of_forall fun y => ⟨OrderIso.addRight (y - x), add_sub_cancel x y⟩
    rw [h]
    exact dense_univ
  · have hM : 0 < |a| + |b| + 1 := by positivity
    have hd : 0 < ε / (|a| + |b| + 1) := by positivity
    have he : ε / (|a| + |b| + 1) * (|a| + |b| + 1) = ε := by field_simp
    refine ⟨OrderIso.mulLeft₀ _ hd, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ε / (|a| + |b| + 1) * z ∈ _
    have h1 : -(|a| + |b| + 1) < z := by linarith [hz.1, neg_abs_le a, abs_nonneg b]
    have h2 : z < |a| + |b| + 1 := by linarith [hz.2, le_abs_self b, abs_nonneg a]
    constructor <;> nlinarith

/-- The action by the integer translations given by a homomorphism to the integers. -/
private noncomputable def shift {G : Type*} [Group G] (f : G →* Multiplicative ℤ) :
    G →* (ℝ ≃ₜ ℝ) :=
  MonoidHom.mk' (fun g => Homeomorph.addRight (((f g).toAdd : ℤ) : ℝ)) fun g h =>
    Homeomorph.ext fun x => by
      change x + (((f (g * h)).toAdd : ℤ) : ℝ) = x + ((f h).toAdd : ℤ) + ((f g).toAdd : ℤ)
      rw [map_mul, toAdd_mul]
      push_cast
      ring

/-- An action by integer translations is not of type (iii). -/
private theorem shift_not_typeIII {G : Type*} [Group G] (f : G →* Multiplicative ℤ) :
    ¬ IsTypeIII (shift f) := by
  rintro ⟨ψ, φ, hψ, -, -, ht, hb, heq, -, hcon⟩
  obtain ⟨N, hN⟩ := (ht.eventually_gt_atTop (φ 0)).exists
  obtain ⟨x, hx⟩ := hcon (φ 0) (φ N)
  obtain ⟨A, hA⟩ := eventually_atTop.1 (ht.eventually_ge_atTop (x + 1))
  obtain ⟨B, hB⟩ := eventually_atBot.1 (hb.eventually_le_atBot (x - 1))
  -- the translation lengths of the elements that send the interval close to `x`
  let K : Set ℤ := {k | k ∈ Set.Icc ⌊B⌋ ⌈A⌉ ∧ φ (0 + k) < φ (N + k)}
  have hfit : ∀ ε > 0, ε ≤ 1 → ∃ k ∈ K, x - ε < φ (0 + k) ∧ φ (N + k) < x + ε := by
    intro ε hε h1
    obtain ⟨g, hg⟩ := hx ε hε
    have h0 := hg ⟨φ 0, ⟨le_rfl, hN.le⟩, rfl⟩
    have h2 := hg ⟨φ N, ⟨hN.le, le_rfl⟩, rfl⟩
    have h3 := (hψ g).strictMono_of_injective (ψ g).injective hN
    rw [← heq] at h0 h2
    rw [← heq, ← heq] at h3
    refine ⟨(f g).toAdd, ⟨⟨?_, ?_⟩, h3⟩, h0.1, h2.2⟩
    · by_contra h
      have h4 : (((f g).toAdd : ℤ) : ℝ) < ⌊B⌋ := by exact_mod_cast not_le.1 h
      have h5 := hB (0 + ((f g).toAdd : ℤ)) (by linarith [Int.floor_le B])
      have h6 : x - ε < φ (0 + ((f g).toAdd : ℤ)) := h0.1
      linarith
    · by_contra h
      have h4 : ((⌈A⌉ : ℤ) : ℝ) < (((f g).toAdd : ℤ) : ℝ) := by exact_mod_cast not_le.1 h
      have h5 := hA (0 + ((f g).toAdd : ℤ)) (by linarith [Int.le_ceil A])
      have h6 : φ (0 + ((f g).toAdd : ℤ)) < x + ε := h0.2
      linarith
  have hK : K.Finite := (Set.finite_Icc ⌊B⌋ ⌈A⌉).subset fun _ h => h.1
  obtain ⟨k₀, hk₀, -⟩ := hfit 1 one_pos le_rfl
  obtain ⟨k, hk, hmin⟩ := K.exists_min_image (fun k => φ (N + k) - φ (0 + k)) hK ⟨k₀, hk₀⟩
  have hpos : 0 < φ (N + k) - φ (0 + k) := sub_pos.2 hk.2
  obtain ⟨j, hj, h1, h2⟩ := hfit (min 1 ((φ (N + k) - φ (0 + k)) / 2))
    (lt_min one_pos (half_pos hpos)) (min_le_left _ _)
  have h3 := hmin j hj
  have h4 := min_le_right 1 ((φ (N + k) - φ (0 + k)) / 2)
  linarith

/-- The unit translation action of the integers has no global fixed point and is not of
type (iii). -/
example : (∀ x : ℝ, ∃ g, shift (MonoidHom.id (Multiplicative ℤ)) g x ≠ x) ∧
    ¬ IsTypeIII (shift (MonoidHom.id (Multiplicative ℤ))) := by
  refine ⟨fun x => ⟨Multiplicative.ofAdd 1, ?_⟩, shift_not_typeIII _⟩
  change x + ((1 : ℤ) : ℝ) ≠ x
  simp

/-- The group of the main theorem acts on the line without a global fixed point, but every
homomorphism from it to the integers is trivial. -/
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧
    (∃ ρ : G →* (ℝ ≃ₜ ℝ), (∀ x, ∃ g, ρ g x ≠ x) ∧ IsTypeIII ρ) ∧
    ∀ f : G →* Multiplicative ℤ, f = 1 := by
  obtain ⟨G, _, hfg, hinf, ⟨ρ, hρ, hfix⟩, hall⟩ := existsGroupAllLineActionsTypeIII_holds
  refine ⟨G, _, hfg, hinf, ⟨ρ, hfix, hall ρ hρ hfix⟩, fun f => ?_⟩
  by_contra hf
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hf
  refine shift_not_typeIII f (hall (shift f) (fun g x y hxy => ?_) fun x => ⟨g, ?_⟩)
  · change x + (((f g).toAdd : ℤ) : ℝ) ≤ y + (((f g).toAdd : ℤ) : ℝ)
    linarith
  · change x + (((f g).toAdd : ℤ) : ℝ) ≠ x
    simpa using hg

end MathlibExtTest.GroupTheory.AllLineActionsGloballyContractingAMR120Problem0004
