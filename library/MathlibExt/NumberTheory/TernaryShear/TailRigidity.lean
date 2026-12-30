/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.ReferenceFrames
import Mathlib.Tactic.FinCases

/-!
# Transferring a gap back to the original frame

For a reduced tail with positive absolute determinant and a reference
sequence with positive gap, undo the reductions along one convergent
subsequence after the reference form in the original coordinates stabilizes.
The difference of the two forms then tends to zero under shear. Reading
the entries in triangular order shows that the original difference vanishes.
-/

@[expose] public noncomputable section

open Matrix Set Filter Topology
open scoped Matrix.Norms.Elementwise

namespace MathlibExt.NumberTheory.TernaryShear

private local instance instFirstCountableTopologyMat : FirstCountableTopology Mat :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

/-- A fixed matrix whose congruences by a sequence of shears tend to
zero must itself vanish. -/
theorem zero_of_shears {D : Mat} {t : ℕ → ℝ}
    (h : Tendsto (fun i => pull D (U (t i))) atTop (𝓝 0)) : D = 0 := by
  have vanish (i j : Fin 3) (he : ∀ s, pull D (U s) i j = D i j) : D i j = 0 := by
    have hc : Continuous (fun B : Mat => B i j) := continuous_id.matrix_elem i j
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ((hc.tendsto _).comp h)
    exact .of_forall fun n => (he (t n)).symm
  have a := vanish 0 0 (by simp [pull, U, Matrix.mul_apply, Fin.sum_univ_three])
  have b := vanish 0 1 (by simp [pull, U, Matrix.mul_apply, Fin.sum_univ_three, a])
  have c := vanish 0 2 (by simp [pull, U, Matrix.mul_apply, Fin.sum_univ_three, a, b])
  have d := vanish 1 0 (by simp [pull, U, Matrix.mul_apply, Fin.sum_univ_three, a])
  have e := vanish 1 1 (by simp [pull, U, Matrix.mul_apply, Fin.sum_univ_three, a, b, d])
  have f := vanish 1 2 (by simp [pull, U, Matrix.mul_apply, Fin.sum_univ_three, a, b, c, d, e])
  have g := vanish 2 0 (by simp [pull, U, Matrix.mul_apply, Fin.sum_univ_three, a, d])
  have k := vanish 2 1 (by simp [pull, U, Matrix.mul_apply, Fin.sum_univ_three, a, b, d, e, g])
  have m := vanish 2 2 (by
    simp [pull, U, Matrix.mul_apply, Fin.sum_univ_three, a, b, c, d, e, f, g, k])
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

variable {A : Mat} {Δ ε : ℝ}

private theorem undo_basis (D : Mat) (t : ℝ) (γ : Change) :
    pull (pull D (basis γ)) (move t γ A)⁻¹ = pull (pull D A⁻¹) (U (-t)) := by
  rw [← pull_mul, move, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_basis, inv_U,
    ← mul_assoc, basis_mul_inv, one_mul, pull_mul]

/-- For a reduced tail with positive absolute determinant and positive
gap, any reference sequence forces the original frame to have the full gap. -/
theorem ReducedTail.Reference.original {d : ReducedTail A Δ} {r : ℕ → Mat}
    (h : d.Reference ε r) (hd : 0 < Δ) (he : 0 < ε) : Gap ε (form A) := by
  obtain ⟨y, hy, hfix⟩ := h.fixed hd he
  obtain ⟨x, hx, φ, hφ, hlim⟩ := d.compact.tendsto_subseq d.mem
  have hu := unit_of_det hd (d.det x hx)
  have h1 : Tendsto (d.frame ∘ φ) atTop (𝓝 x) := hlim
  have h2 := h.shadow hφ.tendsto_atTop h1
  have hc : Continuous form := continuous_form continuous_id
  have ht := tendsto_pull (((hc.tendsto _).comp h2).sub ((hc.tendsto _).comp h1))
    ((continuousAt_inv hu).tendsto.comp h1)
  rw [sub_self, show pull 0 x⁻¹ = 0 by simp [pull]] at ht
  have hz : pull (form y - form A) A⁻¹ = 0 := by
    apply zero_of_shears (t := fun i => -d.time (φ i))
    apply ht.congr'
    filter_upwards [hφ.tendsto_atTop.eventually hfix] with i hi
    change pull (form (r (φ i)) - form (d.frame (φ i))) (d.frame (φ i))⁻¹ = _
    rw [hi, ReducedTail.frame, form_move, ← pull_sub, undo_basis]
  have hA : |A.det| = Δ := (det_move A _ _).symm.trans (d.det _ (d.mem 0))
  have heq : form y - form A = 0 := by
    have hz' := congrArg (pull · A) hz
    simpa only [← pull_mul, nonsing_inv_mul A (unit_of_det hd hA), pull_one,
      show pull 0 A = 0 by simp [pull]] using hz'
  rw [← sub_eq_zero.mp heq]
  exact hy.2

/-- On a transverse frame with nonzero determinant a positive gap on
integral columns with no zero coordinate gives the same gap on every
nonzero integral column. -/
theorem unrestricted (hu : IsUnit A.det) (ha : Transverse A) (he : 0 < ε)
    (hg : RestrictedGap ε A) : Gap ε (form A) := by
  have hd := abs_pos.mpr hu.ne_zero
  obtain ⟨d⟩ := reduce_tail hd rfl ha he hg
  obtain ⟨_, h⟩ := d.reference_exists ha hg
  exact h.original hd he

end MathlibExt.NumberTheory.TernaryShear
