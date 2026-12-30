/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.NullCone
public import MathlibExt.Dynamics.IndefiniteValues.CompactRepresentatives
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Expanding all integer null columns

For an invertible frame admitting an independent image of its Gram matrix,
choose as first axis a null direction on which the second form is nonzero.
The unit vectors common to the two null cones have last
coordinate bounded away from zero. A diagonal isometry can thus make every
nontrivial integer null column simultaneously large.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- Every invertible real frame has a positive lower bound on the sup norms
of images of nonzero integer columns. -/
theorem frame_separated {g : M3} (hg : g.det ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ Separated η g := by
  have hc : Continuous (fun v => ‖g⁻¹.mulVec v‖) := by fun_prop
  have hn : {v | ‖g⁻¹.mulVec v‖ < 1} ∈ nhds (0 : V3) :=
    (isOpen_lt hc continuous_const).mem_nhds (by simp)
  obtain ⟨η, hη, he⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨η, hη, fun z hz => le_of_not_gt fun h => ?_⟩
  have h' : ‖g⁻¹.mulVec (g.mulVec (realCol z))‖ < 1 :=
    he (by simpa [Metric.mem_ball] using h)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg),
    Matrix.one_mulVec] at h'
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  have hh := (norm_le_pi_norm (realCol z) i).trans_lt h'
  rw [Real.norm_eq_abs] at hh
  exact hh.not_ge (by unfold realCol; exact_mod_cast Int.one_le_abs hi)

private theorem common_unit {B : M3} (hB : quadForm B ![1, 0, 0] ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ v : V3, ‖v‖ = 1 → quadForm J v = 0 → quadForm B v = 0 → d ≤ |v 2| := by
  let S := {v : V3 | quadForm J v = 0 ∧ quadForm B v = 0}
  let K := Metric.sphere (0 : V3) 1 ∩ S
  have hc : IsCompact K := by
    have h (A : M3) : Continuous (quadForm A) := by unfold quadForm; fun_prop
    exact (isCompact_sphere _ _).inter_right
      ((isClosed_eq (h J) continuous_const).inter (isClosed_eq (h B) continuous_const))
  have hm (v : V3) (hn : ‖v‖ = 1) (hj : quadForm J v = 0) (hb : quadForm B v = 0) :
      v ∈ K := ⟨by simpa [Metric.mem_sphere] using hn, hj, hb⟩
  by_cases h : K.Nonempty
  · obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn h
      (show Continuous (fun x : V3 => |x 2|) by fun_prop).continuousOn
    refine ⟨|v 2|, abs_pos.mpr ?_, fun w hw hj hb => hmin (hm w hw hj hb)⟩
    intro hz
    have hj := hv.2.1
    rw [standard_value, hz] at hj
    have hy : v 1 = 0 := by nlinarith
    have he : v = v 0 • (![1, 0, 0] : V3) := by
      funext i
      fin_cases i <;> simp [hy, hz]
    have hb := hv.2.2
    rw [he, value_smul] at hb
    have hx : v 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hb).resolve_right hB)
    rw [hx, zero_smul] at he
    have hv' := hv.1
    simp [he] at hv'
  exact ⟨1, one_pos, fun v hv hj hb => (h ⟨v, hm v hv hj hb⟩).elim⟩

private theorem common_height {B g : M3} (hB : quadForm B ![1, 0, 0] ≠ 0) (hg : g.det ≠ 0)
    (hn : ∀ z : Z3, quadForm (gram g) (realCol z) = 0 → quadForm B (g.mulVec (realCol z)) = 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : Z3, z ≠ 0 → quadForm (gram g) (realCol z) = 0 →
      d ≤ |g.mulVec (realCol z) 2| := by
  obtain ⟨d, hd, h⟩ := common_unit hB
  obtain ⟨η, hη, hsep⟩ := frame_separated hg
  refine ⟨d * η, by positivity, fun z hz h0 => ?_⟩
  have hb := hn z h0
  rw [gram, quadForm_congr] at h0
  let v := g.mulVec (realCol z)
  have hv : 0 < ‖v‖ := hη.trans_le (hsep z hz)
  have he := h (‖v‖⁻¹ • v)
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hv.ne'])
    (by rw [value_smul, show quadForm J v = 0 from h0, mul_zero])
    (by rw [value_smul, show quadForm B v = 0 from hb, mul_zero])
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity), ← div_eq_inv_mul] at he
  exact (mul_le_mul_of_nonneg_left (hsep z hz) hd.le).trans ((le_div_iff₀ hv).mp he)

private def swapEnds : M3 := !![0,0,1; 0,1,0; 1,0,0]

private theorem swap_gram : gram swapEnds = J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, pull, swapEnds, J, pencil, Matrix.mul_apply, Fin.sum_univ_three]

private theorem align {g : M3} (hg : g.det ≠ 0) (hi : IndependentImage (gram g)) :
    ∃ f : M3, gram f = gram g ∧ f.det ≠ 0 ∧ ∃ d : ℝ, 0 < d ∧
      ∀ z : Z3, z ≠ 0 → quadForm (gram f) (realCol z) = 0 → d ≤ |f.mulVec (realCol z) 2| := by
  obtain ⟨B, hs, hb, hn, -⟩ := independent_form hg hi
  obtain ⟨t, ht⟩ := cone_ne_zero hs hb
  let h := shear (-t) * swapEnds
  have hh : gram h = J := by
    dsimp [gram, h]
    rw [pull_mul, J, pencil_shear]
    exact swap_gram
  have hdet : h.det ≠ 0 := by
    have he := gram_det h
    rw [hh, J, pencil_det] at he
    intro hz
    simp [hz] at he
  have he : gram (h⁻¹ * g) = gram g := by
    have hy := pull_cancel J hdet
    rw [show pull J h = J from hh] at hy
    rw [gram, pull_mul, hy]
    rfl
  have hd : (h⁻¹ * g).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (inv_ne_zero hdet) hg
  have hv : h.mulVec ![1, 0, 0] = cone t := by
    dsimp [h]
    rw [← Matrix.mulVec_mulVec]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, shear, swapEnds, cone]
  refine ⟨_, he, hd, common_height (B := pull B h) (by rwa [quadForm_congr, hv]) hd ?_⟩
  intro z hz
  rw [quadForm_congr, Matrix.mulVec_mulVec, ← mul_assoc, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hdet), one_mul]
  exact hn z (by rwa [he] at hz)

/-- For an invertible frame with an independent image of its Gram matrix,
there is a frame with the same Gram matrix in which every nonzero integer
null column has sup norm at least a prescribed positive real `R`. -/
theorem null_escape {g : M3} (hg : g.det ≠ 0) (hi : IndependentImage (gram g))
    {R : ℝ} (hR : 0 < R) :
    ∃ f : M3, gram f = gram g ∧
      ∀ z : Z3, z ≠ 0 → quadForm (gram f) (realCol z) = 0 → R ≤ ‖f.mulVec (realCol z)‖ := by
  obtain ⟨f, hf, -, d, hd, h⟩ := align hg hi
  let r := R / d
  have hr : 0 < r := div_pos hR hd
  let k : M3 := !![r⁻¹,0,0; 0,1,0; 0,0,r]
  have hk : gram k = J := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gram, pull, k, J, pencil, Matrix.mul_apply, Fin.sum_univ_three, hr.ne']
  have he : gram (k * f) = gram f := by
    rw [gram, pull_mul, show pull J k = J from hk]
    rfl
  refine ⟨k * f, he.trans hf, fun z hz h0 => ?_⟩
  have hh := h z hz (by rwa [he] at h0)
  rw [← Matrix.mulVec_mulVec]
  apply le_trans _ (norm_le_pi_norm _ 2)
  have hx (v : V3) : k.mulVec v 2 = r * v 2 := by
    simp [k, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [Real.norm_eq_abs, hx, abs_mul, abs_of_pos hr]
  exact (div_mul_cancel₀ R hd.ne').symm.le.trans (mul_le_mul_of_nonneg_left hh hr.le)

end MathlibExt.Dynamics.IndefiniteValues
