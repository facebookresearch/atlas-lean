/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/OAI/Analysis/ForestSpace/Norm.lean` (OpenAI, `openai/math` at `3344da59`):
Copyright (c): no holder is named in the upstream source or license files.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (no individual authors are named in the source).
Adapted portion: the squared-test supremum (`rho`) and the nonempty-segment proof
(`testBound_from_source_sup`, `rho_eq_source_sup`).
-/

module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Preorder.Chain

/-!
# The disjoint-segment norm

On finitely supported real vectors on a partial order, take the square root of the supremum of
squared tests over all finite indexed families of pairwise disjoint, finite order-convex chains.
Empty segments and the empty family are allowed. Singletons bound coordinate evaluation, which
therefore extends to the completion. No forest-order hypothesis is needed.

## References

* OpenAI, *math*, `lean/OAI/Analysis/ForestSpace/Segments.lean`, lines 17–29:
  <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/ForestSpace/Segments.lean#L17-L29>.
* OpenAI, *math*, `lean/OAI/Analysis/ForestSpace/Norm.lean`, lines 16–28 and 252–259:
  <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/ForestSpace/Norm.lean#L16-L28>.
* OpenAI, *math*, `lean/OAI/Analysis/ForestSpace/Completion.lean`, lines 132–155, and
  `lean/OAI/Analysis/ForestSpace/Polar.lean`, lines 174–182:
  <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/ForestSpace/Completion.lean#L132-L155>.
-/

public section

open Finset
open UniformSpace

namespace MathlibExt.Analysis.ForestSegmentSpace

noncomputable section

variable {V : Type*} [PartialOrder V]

private structure Family (V : Type*) [PartialOrder V] where
  size : ℕ
  segments : Fin size → Finset V
  valid : ∀ i, IsChain (· ≤ ·) (segments i : Set V) ∧ (segments i : Set V).OrdConnected
  disjoint : Pairwise (fun i j => Disjoint (segments i) (segments j))

private def emptyFamily : Family V := ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

private def singletonFamily (v : V) : Family V where
  size := 1
  segments _ := {v}
  valid _ := by simpa only [coe_singleton] using ⟨IsChain.singleton, Set.ordConnected_singleton⟩
  disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim

private def energy (u : V →₀ ℝ) (F : Family V) : ℝ := ∑ i, (∑ v ∈ F.segments i, u v) ^ 2

private def testMap (F : Family V) : (V →₀ ℝ) →ₗ[ℝ] PiLp 2 (fun _ : Fin F.size => ℝ) where
  toFun u := WithLp.toLp 2 fun i => ∑ v ∈ F.segments i, u v
  map_add' u w := by ext i; simp [sum_add_distrib]
  map_smul' a u := by ext i; simp [mul_sum]

private theorem testMap_norm (F : Family V) (u : V →₀ ℝ) :
    ‖testMap F u‖ = Real.sqrt (energy u F) := by
  rw [PiLp.norm_eq_of_L2]
  simp [testMap, energy, Real.norm_eq_abs, sq_abs]

private theorem energy_le (u : V →₀ ℝ) (F : Family V) :
    energy u F ≤ (∑ v ∈ u.support, |u v|) ^ 2 := by
  classical
  let f (i : Fin F.size) := |∑ v ∈ F.segments i, u v|
  have hsum : ∑ i, f i ≤ ∑ v ∈ u.support, |u v| := calc
    _ ≤ ∑ i, ∑ v ∈ (F.segments i).filter (· ∈ u.support), |u v| := by
      apply sum_le_sum
      intro i _
      have h : ∑ v ∈ (F.segments i).filter (· ∈ u.support), u v = ∑ v ∈ F.segments i, u v := by
        apply sum_filter_of_ne
        intro v _ hv
        exact Finsupp.mem_support_iff.mpr hv
      rw [show f i = |∑ v ∈ (F.segments i).filter (· ∈ u.support), u v| by rw [h]]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ v ∈ univ.biUnion (fun i => (F.segments i).filter (· ∈ u.support)), |u v| := by
      rw [sum_biUnion]
      intro i _ j _ hij
      exact (F.disjoint hij).mono (filter_subset _ _) (filter_subset _ _)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
      intro v hv
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hi).2
  calc
    energy u F = ∑ i, f i ^ 2 := by simp [energy, f, sq_abs]
    _ ≤ (∑ i, f i) ^ 2 := sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)
    _ ≤ _ := by gcongr; exact sum_nonneg (fun i _ => abs_nonneg _)

private theorem bddAbove_energy (u : V →₀ ℝ) : BddAbove (Set.range (energy u)) :=
  ⟨_, Set.forall_mem_range.mpr (energy_le u)⟩

private def rho (u : V →₀ ℝ) : ℝ := Real.sqrt (⨆ F : Family V, energy u F)

private theorem test_le_rho (u : V →₀ ℝ) (F : Family V) : ‖testMap F u‖ ≤ rho u := by
  rw [testMap_norm, rho]
  exact Real.sqrt_le_sqrt (le_ciSup (bddAbove_energy u) F)

private theorem rho_le_iff (u : V →₀ ℝ) {r : ℝ} (hr : 0 ≤ r) :
    rho u ≤ r ↔ ∀ F : Family V, energy u F ≤ r ^ 2 := by
  have : Nonempty (Family V) := ⟨emptyFamily⟩
  rw [rho, Real.sqrt_le_iff]; simp only [hr, true_and]
  exact ciSup_le_iff (bddAbove_energy u)

private theorem rho_le_of_tests (u : V →₀ ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ F : Family V, ‖testMap F u‖ ≤ r) : rho u ≤ r := by
  apply (rho_le_iff u hr).mpr
  intro F
  simpa only [testMap_norm, Real.sqrt_le_iff, hr, true_and] using h F

private theorem abs_apply_le_rho (u : V →₀ ℝ) (v : V) : |u v| ≤ rho u := by
  have h := test_le_rho u (singletonFamily v)
  rw [testMap_norm] at h
  change Real.sqrt (∑ _i : Fin 1, (∑ w ∈ ({v} : Finset V), u w) ^ 2) ≤ rho u at h
  simpa only [Fin.sum_univ_one, sum_singleton, Real.sqrt_sq_eq_abs] using h

/-- **Finitely supported segment vectors.** Real finitely supported vectors on `V`, endowed,
when `V` is partially ordered, with the disjoint-segment norm rather than a default norm. -/
def SegmentVector (V : Type*) := V →₀ ℝ

namespace SegmentVector

/-- **Additive structure of segment vectors.** Use the addition and negation of finitely
supported real vectors. -/
instance : AddCommGroup (SegmentVector V) := inferInstanceAs (AddCommGroup (V →₀ ℝ))

/-- **Scalar multiplication of segment vectors.** Use the usual real scalar multiplication
of finitely supported real vectors. -/
instance : Module ℝ (SegmentVector V) := inferInstanceAs (Module ℝ (V →₀ ℝ))

omit [PartialOrder V] in
/-- **Finitely supported coordinates.** Copy a finitely supported real vector into
`SegmentVector V` without changing its linear operations. -/
def ofFinsupp : (V →₀ ℝ) ≃ₗ[ℝ] SegmentVector V := LinearEquiv.refl ℝ _

/-- **Segment norm data.** The norm function is the square root of the supremum of squared
disjoint-segment tests for the underlying finitely supported vector. -/
@[instance_reducible] def normData : Norm (SegmentVector V) := ⟨fun u => rho u⟩

private theorem rho_smul_le (a : ℝ) (u : V →₀ ℝ) : rho (a • u) ≤ ‖a‖ * rho u := by
  apply rho_le_of_tests _ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  intro F
  rw [map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (test_le_rho u F) (norm_nonneg _)

/-- **Norm axioms for segment vectors.** The disjoint-segment norm on finitely supported real
vectors on a partial order is nonnegative, subadditive, homogeneous, and definite. -/
theorem normCore :
    letI : Norm (SegmentVector V) := normData
    NormedSpace.Core ℝ (SegmentVector V) := by
  let : Norm (SegmentVector V) := normData
  refine
    { norm_nonneg := fun _ => Real.sqrt_nonneg _
      norm_triangle := ?triangle
      norm_smul := ?homogeneous
      norm_eq_zero_iff := ?definite }
  case triangle =>
    intro u w
    let x : V →₀ ℝ := u
    let y : V →₀ ℝ := w
    change rho (x + y) ≤ rho x + rho y
    apply rho_le_of_tests _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    intro F
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (test_le_rho x F) (test_le_rho y F))
  case homogeneous =>
    intro a u
    let x : V →₀ ℝ := u
    change rho (a • x) = ‖a‖ * rho x
    refine (rho_smul_le a x).antisymm ?_
    rcases eq_or_ne a 0 with rfl | ha
    · rw [norm_zero, zero_mul]; exact Real.sqrt_nonneg _
    · have h := rho_smul_le a⁻¹ (a • x)
      rw [inv_smul_smul₀ ha, norm_inv] at h
      exact (le_inv_mul_iff₀ (norm_pos_iff.mpr ha)).mp h
  case definite =>
    intro u
    let x : V →₀ ℝ := u
    change rho x = 0 ↔ x = 0
    constructor
    · intro h
      apply Finsupp.ext
      intro v
      have hv := abs_apply_le_rho x v
      rw [h, abs_le, neg_zero] at hv
      change x v = 0
      exact le_antisymm hv.2 hv.1
    · rintro rfl
      exact le_antisymm ((rho_le_iff 0 le_rfl).mpr (fun F => by simp [energy]))
        (Real.sqrt_nonneg _)

/-- **Normed additive group of segment vectors.** Use the disjoint-segment norm. -/
instance : NormedAddCommGroup (SegmentVector V) := by
  letI : Norm (SegmentVector V) := normData
  exact NormedAddCommGroup.ofCore normCore

/-- **Real normed space of segment vectors.** Real scalar multiplication scales the
segment norm by the absolute value of the scalar. -/
instance : NormedSpace ℝ (SegmentVector V) := by
  letI : Norm (SegmentVector V) := normData
  exact NormedSpace.ofCore normCore

/-- **Upper bounds for the disjoint-segment norm.** For a finitely supported real vector on a
partial order and a nonnegative `r`, its segment norm is at most `r` exactly when every finite
indexed family of pairwise disjoint, finite order-convex chains has squared test at most `r ^ 2`.
The empty family and empty segments are allowed. -/
theorem norm_le_iff (u : V →₀ ℝ) {r : ℝ} (hr : 0 ≤ r) : ‖ofFinsupp u‖ ≤ r ↔
    ∀ (n : ℕ) (S : Fin n → Finset V),
      (∀ i, IsChain (· ≤ ·) (S i : Set V) ∧ (S i : Set V).OrdConnected) →
      Pairwise (fun i j => Disjoint (S i) (S j)) → ∑ i, (∑ v ∈ S i, u v) ^ 2 ≤ r ^ 2 := by
  change rho u ≤ r ↔ _
  rw [rho_le_iff u hr]
  exact ⟨fun h n S hS hD => h ⟨n, S, hS, hD⟩, fun h F => h F.size F.segments F.valid F.disjoint⟩

/-- **Absolute-coordinate bound.** The disjoint-segment norm of a finitely supported real vector
on a partial order is at most the sum of the absolute values of its supported coordinates. -/
theorem norm_le_sum_abs (u : V →₀ ℝ) :
    ‖ofFinsupp u‖ ≤ ∑ v ∈ u.support, |u v| :=
  (norm_le_iff u (sum_nonneg fun _ _ => abs_nonneg _)).mpr
    fun n S hS hD => energy_le u ⟨n, S, hS, hD⟩

/-- **Singleton coordinate bound.** The absolute value of any coordinate is at most the
segment norm, by testing the family consisting of that singleton. -/
theorem abs_apply_le_norm (u : V →₀ ℝ) (v : V) : |u v| ≤ ‖ofFinsupp u‖ := abs_apply_le_rho u v

private theorem energy_trim [Nonempty V] (u : V →₀ ℝ) (F : Family V) :
    ∃ G : Family V, 0 < G.size ∧ (∀ i, (G.segments i).Nonempty) ∧ energy u F ≤ energy u G := by
  classical
  let I := {i : Fin F.size // (F.segments i).Nonempty}
  by_cases hI : Nonempty I
  · let e := Fintype.equivFin I
    let G : Family V :=
      ⟨Fintype.card I, fun i => F.segments (e.symm i), fun i => F.valid (e.symm i),
        fun i j hij => F.disjoint (fun he => hij (e.symm.injective (Subtype.ext he)))⟩
    refine ⟨G, Fintype.card_pos_iff.mpr hI, fun i => (e.symm i).property, le_of_eq ?_⟩
    change (∑ i, (∑ v ∈ F.segments i, u v) ^ 2) = ∑ i, (∑ v ∈ F.segments (e.symm i), u v) ^ 2
    rw [← Fintype.sum_equiv e (fun i => (∑ v ∈ F.segments i.val, u v) ^ 2) _ (by simp)]
    let f (i : Fin F.size) := (∑ v ∈ F.segments i, u v) ^ 2
    change (∑ i, f i) = ∑ i : I, f i
    rw [← Finset.sum_subtype (p := fun i => (F.segments i).Nonempty)
      (univ.filter (fun i => (F.segments i).Nonempty)) (by simp) f]
    symm
    apply sum_filter_of_ne
    intro i _ hi
    by_contra hn
    exact hi (by simp [f, not_nonempty_iff_eq_empty.mp hn])
  · have hzero : energy u F = 0 := by
      apply sum_eq_zero
      intro i _
      have h : F.segments i = ∅ :=
        not_nonempty_iff_eq_empty.mp (fun hi => hI ⟨⟨i, hi⟩⟩)
      simp [h]
    let v : V := Classical.choice ‹Nonempty V›
    exact ⟨singletonFamily v, Nat.zero_lt_one, fun _ => singleton_nonempty _, by
      rw [hzero]; exact sum_nonneg (fun _ _ => sq_nonneg _)⟩

/-- **Nonempty-segment formula.** On a nonempty partial order, the disjoint-segment norm
of a finitely supported real vector is the supremum of the square roots of the squared tests
from positive-size families of pairwise disjoint, nonempty finite order-convex chains. -/
theorem norm_eq_sSup_nonempty [Nonempty V] (u : V →₀ ℝ) :
    ‖ofFinsupp u‖ = sSup {r : ℝ | ∃ (n : ℕ) (S : Fin n → Finset V),
      0 < n ∧ (∀ i, (S i).Nonempty) ∧
      (∀ i, IsChain (· ≤ ·) (S i : Set V) ∧ (S i : Set V).OrdConnected) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧ r = √(∑ i, (∑ v ∈ S i, u v) ^ 2)} := by
  change rho u = _
  let A := {r : ℝ | ∃ (n : ℕ) (S : Fin n → Finset V),
    0 < n ∧ (∀ i, (S i).Nonempty) ∧
    (∀ i, IsChain (· ≤ ·) (S i : Set V) ∧ (S i : Set V).OrdConnected) ∧
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧ r = √(∑ i, (∑ v ∈ S i, u v) ^ 2)}
  change rho u = sSup A
  have hupper : rho u ∈ upperBounds A := by
    rintro r ⟨n, S, _, _, hS, hD, rfl⟩
    let F : Family V := ⟨n, S, hS, hD⟩
    change √(energy u F) ≤ rho u
    rw [← testMap_norm]
    exact test_le_rho u F
  have hmem (G : Family V) (hG : 0 < G.size) (hGn : ∀ i, (G.segments i).Nonempty) :
      √(energy u G) ∈ A := ⟨G.size, G.segments, hG, hGn, G.valid, G.disjoint, rfl⟩
  obtain ⟨G, hG, hGn, _⟩ := energy_trim u (emptyFamily : Family V)
  have hA : BddAbove A := ⟨_, hupper⟩
  refine (rho_le_of_tests u ((Real.sqrt_nonneg _).trans (le_csSup hA (hmem G hG hGn))) ?_).antisymm
    (csSup_le ⟨_, hmem G hG hGn⟩ hupper)
  intro F
  obtain ⟨G, hG, hGn, hFG⟩ := energy_trim u F
  rw [testMap_norm]
  exact (Real.sqrt_le_sqrt hFG).trans (le_csSup hA (hmem G hG hGn))

private def eval (v : V) : SegmentVector V →ₗ[ℝ] ℝ :=
  (Finsupp.lapply v).comp (ofFinsupp (V := V)).symm.toLinearMap

private theorem norm_eval_le (v : V) (u : SegmentVector V) :
    ‖eval v u‖ ≤ 1 * ‖(u : Completion (SegmentVector V))‖ := by
  obtain ⟨w, rfl⟩ := (ofFinsupp (V := V)).surjective u
  simpa [eval, Finsupp.lapply_apply, Real.norm_eq_abs, Completion.norm_coe] using
    abs_apply_le_norm w v

/-- **Extended coordinate evaluation.** For a partially ordered type, the continuous
real-linear functional on the disjoint-segment norm completion extending evaluation at `v`. -/
def coordinate (v : V) : StrongDual ℝ (Completion (SegmentVector V)) :=
  (eval v).extendOfNorm (Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap

/-- **Evaluation on finitely supported vectors.** An extended coordinate applied to an embedded
finitely supported real vector gives its original value at that coordinate. -/
@[simp] theorem coordinate_apply (v : V) (u : V →₀ ℝ) :
    coordinate v (ofFinsupp u : Completion (SegmentVector V)) = u v := by
  simpa [coordinate, eval, Finsupp.lapply_apply] using LinearMap.extendOfNorm_eq
    (f := eval v) (e := (Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap)
    Completion.denseRange_coe ⟨1, norm_eval_le v⟩ (ofFinsupp u)

/-- **Bound on extended evaluation.** The operator norm of each extended coordinate is at most
one, the same bound as for evaluation on the finitely supported vectors. -/
theorem norm_coordinate_le (v : V) : ‖coordinate v‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le Completion.denseRange_coe zero_le_one (norm_eval_le v)

end SegmentVector

end

end MathlibExt.Analysis.ForestSegmentSpace
