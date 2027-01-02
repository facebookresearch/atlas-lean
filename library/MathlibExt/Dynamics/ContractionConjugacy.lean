/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Conjugacy of contracting homeomorphisms at bounded distance

## Main results

* `MathlibExt.Dynamics.ContractionConjugacy.exists_homeomorph_conj_of_contracting`: two
  homeomorphisms of a complete normed abelian group, such as a Banach space, which are contractions
  with a common constant and are at bounded distance from each other are conjugate by a
  homeomorphism.
-/

@[expose] public section

open scoped NNReal BoundedContinuousFunction

namespace MathlibExt.Dynamics.ContractionConjugacy

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- If `Q` is a contraction of a complete normed abelian group at bounded distance from the
homeomorphism `P`, there is a continuous map `k` at bounded distance from the identity with
`k ∘ P = Q ∘ k`. -/
theorem exists_semiconj_of_contracting (P : E ≃ₜ E) {Q : E → E} {K : ℝ≥0} (hK : K < 1)
    (hQ : LipschitzWith K Q) {C : ℝ} (hC : ∀ x, ‖Q x - P x‖ ≤ C) :
    ∃ k : E → E, Continuous k ∧ (∀ x, k (P x) = Q (k x)) ∧ ∃ B, ∀ x, ‖k x - x‖ ≤ B := by
  have hb (u : E →ᵇ E) (y : E) : ‖Q (P.symm y + u (P.symm y)) - y‖ ≤ K * ‖u‖ + C := by
    have h₁ : Q (P.symm y + u (P.symm y)) - y =
        (Q (P.symm y + u (P.symm y)) - Q (P.symm y)) + (Q (P.symm y) - P (P.symm y)) := by
      rw [P.apply_symm_apply]; abel
    rw [h₁]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hC _))
    have h₂ := hQ.dist_le_mul (P.symm y + u (P.symm y)) (P.symm y)
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) K.2)
  let Φ : (E →ᵇ E) → (E →ᵇ E) := fun u =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y => Q (P.symm y + u (P.symm y)) - y)
      (by
        have := hQ.continuous
        have := u.continuous
        have := P.symm.continuous
        fun_prop) (K * ‖u‖ + C) (hb u)
  have hΦ : ContractingWith K Φ := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    refine (BoundedContinuousFunction.dist_le (mul_nonneg K.2 dist_nonneg)).2 fun y => ?_
    change dist (Q (P.symm y + u (P.symm y)) - y) (Q (P.symm y + v (P.symm y)) - y) ≤ _
    rw [dist_sub_right]
    refine (hQ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    rw [dist_add_left]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  let u := hΦ.fixedPoint
  have hu : Φ u = u := hΦ.fixedPoint_isFixedPt
  refine ⟨fun x => x + u x, continuous_id.add u.continuous, fun x => ?_, ‖u‖, fun x => ?_⟩
  · have h := DFunLike.congr_fun hu (P x)
    change Q (P.symm (P x) + u (P.symm (P x))) - P x = u (P x) at h
    rw [P.symm_apply_apply] at h
    change P x + u (P x) = Q (x + u x)
    rw [← h]
    abel
  · rw [add_sub_cancel_left]
    exact u.norm_coe_le_norm x

omit [CompleteSpace E] in
/-- A map from a normed abelian group to itself which is at bounded distance from the identity and
commutes with a homeomorphism that is a contraction is the identity. -/
theorem eq_id_of_commute_contracting (P : E ≃ₜ E) {K : ℝ≥0} (hK : K < 1) (hP : LipschitzWith K P)
    {g : E → E} (hg : ∀ x, g (P x) = P (g x)) {B : ℝ} (hB : ∀ x, ‖g x - x‖ ≤ B) (x : E) :
    g x = x := by
  have h (n : ℕ) : ∀ x, ‖g x - x‖ ≤ (K : ℝ) ^ n * B := by
    induction n with
    | zero => simpa using hB
    | succ n ih =>
      intro x
      have h₁ : g x = P (g (P.symm x)) := by rw [← hg, P.apply_symm_apply]
      have h₂ := hP.dist_le_mul (g (P.symm x)) (P.symm x)
      rw [P.apply_symm_apply, ← h₁, dist_eq_norm, dist_eq_norm] at h₂
      refine h₂.trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih _) K.2
  have hlim : Filter.Tendsto (fun n : ℕ => (K : ℝ) ^ n * B) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one K.2 (by exact_mod_cast hK)).mul_const B
  have h₀ : ‖g x - x‖ ≤ 0 := ge_of_tendsto' hlim fun n => h n x
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h₀)

/-- Two homeomorphisms `P` and `Q` of a complete normed abelian group which are contractions with a
common constant `K < 1` and are at bounded distance from each other are conjugate: there is a
homeomorphism `k` with `k ∘ P = Q ∘ k`. -/
theorem exists_homeomorph_conj_of_contracting (P Q : E ≃ₜ E) {K : ℝ≥0} (hK : K < 1)
    (hP : LipschitzWith K P) (hQ : LipschitzWith K Q) {C : ℝ} (hC : ∀ x, ‖Q x - P x‖ ≤ C) :
    ∃ k : E ≃ₜ E, ∀ x, k (P x) = Q (k x) := by
  obtain ⟨k, hk, hkP, B, hB⟩ := exists_semiconj_of_contracting P hK hQ hC
  obtain ⟨l, hl, hlQ, B', hB'⟩ := exists_semiconj_of_contracting Q hK hP (C := C)
    (fun x => by rw [← norm_neg, neg_sub]; exact hC x)
  have h₁ : ∀ x, l (k x) = x := eq_id_of_commute_contracting P hK hP
    (g := fun x => l (k x)) (fun x => by rw [hkP, hlQ]) (B := B' + B) fun x => by
      rw [← sub_add_sub_cancel (l (k x)) (k x) x]
      exact (norm_add_le _ _).trans (add_le_add (hB' _) (hB _))
  have h₂ : ∀ x, k (l x) = x := eq_id_of_commute_contracting Q hK hQ
    (g := fun x => k (l x)) (fun x => by rw [hlQ, hkP]) (B := B + B') fun x => by
      rw [← sub_add_sub_cancel (k (l x)) (l x) x]
      exact (norm_add_le _ _).trans (add_le_add (hB _) (hB' _))
  let e : E ≃ₜ E :=
    { toFun := k
      invFun := l
      left_inv := h₁
      right_inv := h₂
      continuous_toFun := hk
      continuous_invFun := hl }
  exact ⟨e, hkP⟩

end MathlibExt.Dynamics.ContractionConjugacy
