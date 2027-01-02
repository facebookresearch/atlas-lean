/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.DiagonalForm
public import MathlibExt.NumberTheory.TernaryShear.IsolatedForms
import Mathlib.Tactic.Linarith

/-!
# Excluding the diagonal form from the gap set

Along a convergent sequence with fixed positive absolute determinant
and a common positive gap, the forms stabilize. For the diagonal form
with irrational positive coefficient this would give a convergent
subsequence of the shears of a fixed column of positive value.
-/

@[expose] public noncomputable section

open Matrix Set Filter Topology
open scoped Matrix.Norms.Elementwise

namespace MathlibExt.NumberTheory.TernaryShear

private local instance instFirstCountableTopologyMat : FirstCountableTopology Mat :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

private theorem axis_of_sign {t : ℕ → ℝ} {v : ℕ → Vec} {x z : Vec}
    (ht : Tendsto t atTop atTop) (hv : Tendsto v atTop (𝓝 z))
    (he : ∀ᶠ i in atTop, v i = U (t i) *ᵥ x ∨ v i = -(U (t i) *ᵥ x)) :
    x 1 = 0 ∧ x 2 = 0 := by
  rcases frequently_or_distrib.mp he.frequently with h | h
  · obtain ⟨φ, hφ, heq⟩ := frequently_iff_seq_forall.mp h
    apply axis_of_convergence (ht.comp hφ) (z := z)
    exact (hv.comp hφ).congr' (.of_forall heq)
  · obtain ⟨φ, hφ, heq⟩ := frequently_iff_seq_forall.mp h
    apply axis_of_convergence (ht.comp hφ) (z := -z)
    exact (hv.neg.comp hφ).congr' (.of_forall fun i => neg_eq_iff_eq_neg.mpr (heq i))

private theorem compare_columns {α : ℝ} (ha : Irrational α) {x : Mat}
    (hx : form x = diagonalForm α) {t s : ℝ} {γ η : Change}
    (h : form (move t γ x) = form (move s η x)) :
    let e : Vec := ![0, 0, 1]
    let v := move t γ x *ᵥ basis η⁻¹ *ᵥ e
    v = U t *ᵥ x *ᵥ e ∨ v = -(U t *ᵥ x *ᵥ e) := by
  rw [form_move, form_move, hx] at h
  have hp : pull (diagonalForm α) (basis (γ * η⁻¹)) = diagonalForm α := by
    rw [map_mul, pull_mul, h, ← pull_mul, basis_mul_inv, pull_one]
  dsimp only [move]
  rw [mulVec_mulVec, mul_assoc, ← map_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  rcases last_column ha hp with h1 | h1
  · exact Or.inl (by rw [h1])
  · exact Or.inr (by rw [h1, mulVec_neg, mulVec_neg])

/-- No frame of fixed positive absolute determinant with a positive gap
can have the diagonal form with an irrational positive last coefficient. -/
theorem form_ne_diagonal {Δ ε α : ℝ} (hd : 0 < Δ) (he : 0 < ε) (ha : Irrational α)
    (hp : 0 < α) {x : Mat} (hx : x ∈ frames Δ ε) : form x ≠ diagonalForm α := by
  intro hf
  obtain ⟨K, hk, hr⟩ := compact_frames hd he
  have h (n : ℕ) : ∃ γ, move n γ x ∈ K := by
    have hm : U n * x ∈ frames Δ ε := by
      simpa [move] using frames_stable Δ ε hx n 1
    exact hr hm
  choose γ hγ using h
  obtain ⟨y, _, φ, hφ, hy⟩ := hk.tendsto_subseq hγ
  have hm (i) := frames_stable Δ ε hx (φ i) (γ (φ i))
  have hy' := (frames_closed Δ ε).mem_of_tendsto hy (.of_forall hm)
  have hstab : ∀ᶠ i in atTop, form (move (φ i) (γ (φ i)) x) = form y :=
    (hy.eventually (isolated hd he hy')).mono fun i hi => hi (hm i)
  obtain ⟨j, hj⟩ := hstab.exists
  let e : Vec := ![0, 0, 1]
  have ht : Tendsto (fun i => (φ i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hlim := tendsto_vec hy (tendsto_const_nhds (x := basis (γ (φ j))⁻¹ *ᵥ e))
  obtain ⟨_, h2⟩ := axis_of_sign (x := x *ᵥ e) ht hlim
    (hstab.mono fun i hi => compare_columns ha hf (hi.trans hj.symm))
  have hval : value J (x *ᵥ e) = α := by
    rw [← value_pull, show pull J x = _ from hf, value_diagonal]
    simp [e]
  rw [value_J, h2] at hval
  nlinarith [sq_nonneg ((x *ᵥ e) 1)]

end MathlibExt.NumberTheory.TernaryShear
