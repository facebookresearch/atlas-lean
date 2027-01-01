/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LinearGroupFreePair.Limits
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-!
# Normalized powers in a subfield with compact unit ball

We assume only that each finite set of coefficients lies in a subfield
whose closed unit ball is compact in the ambient field. Rescale each
nonzero matrix by the reciprocal of an entry of maximal norm. In positive
dimension a sequence of natural powers of a fixed invertible matrix then
has a subsequence converging after rescaling to a nonzero matrix.
-/

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

namespace MathlibExt.GroupTheory.LinearGroupFreePair

variable {K : Type*} [NormedField K] {n : ℕ}

/-- Each finite set lies in a subfield whose closed unit ball is compact
in the topology of the ambient field. -/
@[expose] public def CompactSubfields (K : Type*) [NormedField K] : Prop :=
  ∀ s : Set K, s.Finite →
    ∃ F : Subfield K, s ⊆ F ∧ IsCompact {a : K | a ∈ F ∧ ‖a‖ ≤ 1}

private theorem normalize [NeZero n] (F : Subfield K) (A : Mat n K)
    (ha : ∀ i j, A i j ∈ F) (h : A ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ (∀ i j, (a • A) i j ∈ F ∧ ‖(a • A) i j‖ ≤ 1) ∧
      ∃ i j, (a • A) i j = 1 := by
  obtain ⟨⟨i, j⟩, hm⟩ := Finite.exists_max (fun p : Fin n × Fin n ↦ ‖A p.1 p.2‖)
  have he : A i j ≠ 0 := by
    intro he
    apply h
    ext u v
    exact norm_le_zero_iff.mp ((hm (u, v)).trans (by simp [he]))
  refine ⟨(A i j)⁻¹, inv_ne_zero he, fun u v ↦ ?_, i, j, inv_mul_cancel₀ he⟩
  refine ⟨F.mul_mem (F.inv_mem (ha i j)) (ha u v), ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr he),
    mul_one]
  exact hm (u, v)

private theorem powers_mem (F : Subfield K) (A : Mat n K)
    (ha : ∀ i j, A i j ∈ F) (k : ℕ) (i j : Fin n) : (A ^ k) i j ∈ F := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split
    · exact F.one_mem
    · exact F.zero_mem
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact F.sum_mem fun l _ ↦ F.mul_mem (ih i l) (ha l j)

/-- In positive dimension over a field satisfying `CompactSubfields`,
any sequence of invertible matrix powers of one fixed unit has a
subsequence that converges after nonzero rescalings to a nonzero limit.
The exponents may be arbitrary natural numbers. -/
public theorem CompactSubfields.powers [NeZero n] (hc : CompactSubfields K)
    (A : Mat n K) (hA : IsUnit A) (e : ℕ → ℕ) :
    ∃ (B : Mat n K) (φ : ℕ → ℕ) (a : ℕ → K), B ≠ 0 ∧ StrictMono φ ∧
      (∀ k, a k ≠ 0) ∧ Tendsto (fun k ↦ a k • A ^ e (φ k)) atTop (𝓝 B) := by
  obtain ⟨F, hF, hcomp⟩ := hc _ (Set.finite_range (fun p : Fin n × Fin n ↦ A p.1 p.2))
  have he (i j : Fin n) : A i j ∈ F := hF ⟨(i, j), rfl⟩
  choose b hb hm ho using fun k ↦ normalize F (A ^ e k) (powers_mem F A he (e k))
    (hA.pow (e k)).ne_zero
  let S := {M : Mat n K | ∀ i j, M i j ∈ F ∧ ‖M i j‖ ≤ 1}
  have hs : IsCompact S := isCompact_pi_infinite (fun _ ↦
    isCompact_pi_infinite (fun _ ↦ hcomp))
  have : FirstCountableTopology (Mat n K) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → K))
  obtain ⟨B, _, φ, hφ, ht⟩ := hs.tendsto_subseq
    (x := fun k ↦ b k • A ^ e k) hm
  refine ⟨B, φ, fun k ↦ b (φ k), ?_, hφ, fun k ↦ hb _, ht⟩
  let U := ⋃ i : Fin n, ⋃ j : Fin n, {M : Mat n K | M i j = 1}
  have hu : IsClosed U := isClosed_iUnion_of_finite fun i ↦
    isClosed_iUnion_of_finite fun j ↦ isClosed_eq (continuous_id.matrix_elem i j) continuous_const
  have hu' : B ∈ U := hu.mem_of_tendsto ht (Eventually.of_forall fun k ↦ by
    simpa only [U, Set.mem_iUnion, Set.mem_ofPred_eq, Function.comp_apply] using ho (φ k))
  intro h
  simp [U, h] at hu'

variable {G : Type*} [Group G] {ρ : G →* Mat n K}

/-- When the first matrix of a joint limit is singular in positive
dimension, the two limit matrices annihilate each other in both orders. -/
public theorem JointLimit.zero_products [NeZero n] {A B : Mat n K} (h : JointLimit ρ A B)
    (ha : A.det = 0) : A * B = 0 ∧ B * A = 0 := by
  obtain ⟨g, a, b, _, _, h₁, h₂⟩ := h
  have ht : Tendsto (fun k ↦ (a k * b k) • (1 : Mat n K)) atTop (𝓝 (A * B)) := by
    simpa only [smul_mul_smul_comm, ← map_mul, mul_inv_cancel, map_one] using h₁.mul h₂
  have hu : Tendsto (fun k ↦ (a k * b k) • (1 : Mat n K)) atTop (𝓝 (B * A)) := by
    simpa only [smul_mul_smul_comm, mul_comm (b _) (a _), ← map_mul, inv_mul_cancel, map_one]
      using h₂.mul h₁
  let z := (A * B) 0 0
  have hz : Tendsto (fun k ↦ a k * b k) atTop (𝓝 z) := by
    have he : Continuous (fun X : Mat n K ↦ X 0 0) := continuous_id.matrix_elem _ _
    simpa [Function.comp_def, z] using (he.tendsto _).comp ht
  have he : A * B = z • (1 : Mat n K) := tendsto_nhds_unique ht (hz.smul tendsto_const_nhds)
  have hz' : z = 0 := by
    have hd := congrArg Matrix.det he
    rw [det_mul, ha, zero_mul, det_smul, det_one, mul_one] at hd
    exact eq_zero_of_pow_eq_zero hd.symm
  rw [hz', zero_smul] at he
  exact ⟨he, (tendsto_nhds_unique hu ht).trans he⟩

private theorem singular [NeZero n] {A B : Mat n K} (h : A.det = 1)
    {r : K} (hr : 1 < ‖r‖) {v : Fin n → K} (hv : v ≠ 0) (he : A *ᵥ v = r • v)
    {a : ℕ → K} {e : ℕ → ℕ} (he' : StrictMono e)
    (ht : Tendsto (fun k ↦ a k • A ^ e k) atTop (𝓝 B)) : B.det = 0 := by
  have hr' : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hr)
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := not_forall.mp fun h ↦ hv (funext h)
  have hv' (k : ℕ) : (A ^ k) *ᵥ v = r ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, he, smul_smul, pow_succ]
  have hc : Continuous (fun X : Mat n K ↦ (X *ᵥ v) i) :=
    (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)
  have h₁ := (hc.tendsto _).comp ht
  have h₂ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖r⁻¹‖ < 1 by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hr)).comp he'.tendsto_atTop
  have ha : Tendsto a atTop (𝓝 0) := by
    have hs := (h₁.mul h₂).div_const (v i)
    rw [mul_zero, zero_div] at hs
    refine hs.congr' (Eventually.of_forall fun k ↦ ?_)
    simp only [Function.comp_apply, smul_mulVec, hv', Pi.smul_apply, smul_eq_mul, inv_pow]
    field_simp
  have hd : Tendsto (fun k ↦ (a k • A ^ e k).det) atTop (𝓝 B.det) :=
    (continuous_id.matrix_det.tendsto _).comp ht
  have hd' := ha.pow (Fintype.card (Fin n))
  rw [zero_pow Fintype.card_ne_zero] at hd'
  exact tendsto_nhds_unique hd (by simpa only [det_smul, det_pow, h, one_pow, mul_one] using hd')

/-- If a nonzero scalar multiple of a group matrix has determinant one
and an eigenvalue of norm greater than one, in positive dimension
over a field satisfying `CompactSubfields`, there is a pair of nonzero
joint limits annihilating one another in both orders. -/
public theorem CompactSubfields.expanding [NeZero n] (hc : CompactSubfields K)
    (g : G) {u r : K} (hu : u ≠ 0) (hd : (u • ρ g).det = 1)
    (hr : 1 < ‖r‖) {v : Fin n → K} (hv : v ≠ 0) (he : (u • ρ g) *ᵥ v = r • v) :
    ∃ A B, AnnihilatingPair ρ A B := by
  have hi : IsUnit (u • ρ g) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hd]; exact isUnit_one)
  obtain ⟨A, φ, a, ha, hφ, ha', h₁⟩ := hc.powers _ hi id
  obtain ⟨B, ψ, b, hb, hψ, hb', h₂⟩ := hc.powers _ ((Group.isUnit g⁻¹).map ρ) φ
  have ht : JointLimit ρ A B := by
    refine ⟨fun k ↦ g ^ φ (ψ k), fun k ↦ a (ψ k) * u ^ φ (ψ k), b,
      fun k ↦ mul_ne_zero (ha' _) (pow_ne_zero _ hu), hb', ?_, ?_⟩
    · simpa only [Function.comp_def, id_eq, map_pow, smul_pow, smul_smul]
        using h₁.comp hψ.tendsto_atTop
    · simpa only [← inv_pow, map_pow] using h₂
  have hs := singular hd hr hv he hφ h₁
  exact ⟨A, B, ht, ha, hb, (ht.zero_products hs).1, (ht.zero_products hs).2⟩

end MathlibExt.GroupTheory.LinearGroupFreePair
