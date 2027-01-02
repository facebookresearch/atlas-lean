/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.BoundedLifts
public import MathlibExt.Dynamics.IndefiniteValues.AnisotropicCore
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Passing to a frame with a null column

Choose primitive columns with small nonzero value. The sign restriction on
the values gives a common bound on adapted representatives. In a convergent
subsequence the first column tends to the first coordinate vector, while
the covolume stays fixed.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- The frame `f` is the limit of frames of the same absolute determinant
with nonzero first Gram entry and integer values scaled by `τ` avoiding
`(0,1)`. -/
def Approached (τ : ℝ) (f : M3) : Prop :=
  ∃ g : ℕ → M3, Filter.Tendsto g Filter.atTop (nhds f) ∧
    ∀ n, |(g n).det| = |f.det| ∧ gram (g n) 0 0 ≠ 0 ∧ Omits τ (gram (g n))

/-- The omission property passes to the limiting frame. -/
theorem Approached.omits {τ : ℝ} {f : M3} (h : Approached τ f) : Omits τ (gram f) := by
  obtain ⟨g, hg, hh⟩ := h
  have hc : Continuous gram := by unfold gram pull; fun_prop
  exact (isClosed_omits τ).mem_of_tendsto ((hc.tendsto f).comp hg)
    (Filter.Eventually.of_forall fun n => (hh n).2.2)

private theorem primitive_small {g : M3} (hg : g.det ≠ 0) (hi : IndependentImage (gram g))
    {τ : ℝ} (hτ : τ ≠ 0) (ho : Omits τ (gram g)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M3, |f.det| = |g.det| ∧ Omits τ (gram f) ∧
      gram f 0 0 ≠ 0 ∧ |gram f 0 0| < ε := by
  obtain ⟨z, hz, h⟩ := small_nonzero hg hi hτ ho hε
  have hn : z ≠ 0 := by rintro rfl; simp [quadForm, realCol, dotProduct] at hz
  obtain ⟨d, γ, hd, hγ, he⟩ := extend_column hn
  have hv : quadForm (gram g) (realCol z) = (d : ℝ) ^ 2 * gram (g * γ) 0 0 := by
    rw [gram, quadForm_congr, he, Matrix.mulVec_smul, value_smul, gram_first,
      Matrix.col_mul_eq_mulVec_col]
  rw [hv] at hz h
  rw [abs_mul, abs_pow] at h
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  refine ⟨g * γ, by rw [Matrix.det_mul, hγ.det, mul_one], ?_, right_ne_zero_of_mul hz, ?_⟩
  · rw [gram, pull_mul]
    exact ho.change hγ
  · exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ h1)) h

private theorem bounded_small {g : M3} (hg : g.det ≠ 0) (hi : IndependentImage (gram g))
    {τ : ℝ} (hτ : τ ≠ 0) (ho : Omits τ (gram g)) :
    ∃ C : Set M3, IsCompact C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ f ∈ C, |f.det| = |g.det| ∧ Omits τ (gram f) ∧ f 0 0 = 1 ∧ f 1 0 = 0 ∧
        gram f 0 0 ≠ 0 ∧ |f 2 0| ≤ ε := by
  have hc : Continuous (fun δ : ℝ => |τ| * (6 * δ ^ 2)) := by fun_prop
  have hd : Continuous (fun δ : ℝ => δ ^ 2) := by fun_prop
  have hs := (hc.tendsto 0).eventually_lt_const (show |τ| * (6 * (0 : ℝ) ^ 2) < 1 by simp)
  have ht := (hd.tendsto 0).eventually_lt_const (show (0 : ℝ) ^ 2 < |g.det| by simp [hg])
  have hu : ∀ᶠ δ in nhds (0 : ℝ), δ < 1 := gt_mem_nhds zero_lt_one
  have hh := ((hu.and (hs.and ht)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and self_mem_nhdsWithin
  obtain ⟨δ, ⟨h1, hs', ht'⟩, hδ⟩ := hh.exists
  change 0 < δ at hδ
  let B := 2 * |g.det| / δ + 1
  refine ⟨(Set.Icc (-B) B).matrix, isCompact_Icc.matrix, fun ε hε => ?_⟩
  obtain ⟨f, hf, hfo, hn, hq⟩ := primitive_small hg hi hτ ho (lt_min (sq_pos_of_pos hδ) hε)
  obtain ⟨y, γ, hγ, he, hy, hb⟩ := bounded_lift hτ hfo hδ h1.le hs' (ht'.trans_eq hf.symm)
    hn (le_of_lt (lt_min_iff.mp hq).1)
  have he' := congrArg Matrix.det he
  rw [gram_det, det_pull, hγ.det, one_pow, mul_one, gram_det, sq_eq_sq_iff_abs_eq_abs] at he'
  have hy0 : y 0 0 = 1 := congrFun hy 0
  have hy1 : y 1 0 = 0 := congrFun hy 1
  have hy2 : y 2 0 = gram f 0 0 / 2 := congrFun hy 2
  refine ⟨y, Set.mem_matrix.mpr (fun i j => abs_le.mp (by simpa [B, hf] using hb i j)),
    he'.trans hf, by rw [he]; exact hfo.change hγ, hy0, hy1, ?_, ?_⟩
  · rw [gram_first, standard_value, hy]
    simpa using hn
  · rw [hy2, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    linarith [(lt_min_iff.mp hq).2]

/-- For an invertible frame with an independent image of its Gram matrix,
if the integer values scaled by a nonzero `τ` avoid `(0,1)`, then there is
an invertible frame with first column `(1,0,0)` approached with this omission
and fixed absolute determinant from frames of nonzero first Gram entry. -/
theorem null_limit {g : M3} (hg : g.det ≠ 0) (hi : IndependentImage (gram g))
    {τ : ℝ} (hτ : τ ≠ 0) (ho : Omits τ (gram g)) :
    ∃ f : M3, f.det ≠ 0 ∧ f.col 0 = ![1, 0, 0] ∧ Approached τ f := by
  have : FirstCountableTopology M3 := inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))
  obtain ⟨C, hc, h⟩ := bounded_small hg hi hτ ho
  choose y hy hd hs h0 h1 hne h2 using fun n : ℕ =>
    h (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨f, -, φ, hφ, hf⟩ := hc.tendsto_subseq hy
  have he : |f.det| = |g.det| := tendsto_nhds_unique
    (((continuous_id.matrix_det.abs).tendsto f).comp hf)
    (tendsto_const_nhds.congr fun n => (hd (φ n)).symm)
  refine ⟨f, abs_pos.mp ((abs_pos.mpr hg).trans_eq he.symm), ?_, y ∘ φ, hf,
    fun n => ⟨(hd _).trans he.symm, hne _, hs _⟩⟩
  have hx : f 0 0 = 1 := tendsto_nhds_unique ((hf.apply_nhds 0).apply_nhds 0)
    (tendsto_const_nhds.congr fun n => (h0 (φ n)).symm)
  have hu : f 1 0 = 0 := tendsto_nhds_unique ((hf.apply_nhds 1).apply_nhds 0)
    (tendsto_const_nhds.congr fun n => (h1 (φ n)).symm)
  have hv : |f 2 0| ≤ 0 := le_of_tendsto_of_tendsto'
    ((hf.apply_nhds 2).apply_nhds 0).abs
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) (fun n => h2 (φ n))
  funext i
  fin_cases i <;> simp [hx, hu, abs_nonpos_iff.mp hv]

end MathlibExt.Dynamics.IndefiniteValues
