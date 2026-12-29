/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.Solution
import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.Barrier
import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.MaximumPoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A doubling estimate for the Laplacian of a solution of the sigma-2 equation

A bound for the Laplacian of a solution on a small ball centred at distance at most $1/4$ from the
origin gives a bound for its Laplacian at the origin (`exists_doubling_bound`).
-/

@[expose] public section

open Set Metric Filter ContDiff Laplacian
open scoped Topology RealInnerProductSpace

namespace MathlibExt.Analysis.PDE.SigmaTwo.Internal

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

local notation "𝔹" => ball (0 : ℝ⁴) 1

private lemma line_coord (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (y x : ℝ⁴) (i k : Fin 4) :
    HasDerivAt (fun s : ℝ => ⟪x + s • e i - y, e k⟫) (if i = k then 1 else 0) 0 := by
  have h1 : (fun s : ℝ => ⟪x + s • e i - y, e k⟫)
      = fun s : ℝ => ⟪x - y, e k⟫ + s * (if i = k then 1 else 0) := by
    funext s
    rw [show x + s • e i - y = (x - y) + s • e i by abel, inner_add_left, real_inner_smul_left,
      e.inner_eq_ite]
  rw [h1]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = k then (1 : ℝ) else 0)).const_add
    ⟪x - y, e k⟫

private lemma sum_coord_sq (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (z : ℝ⁴) :
    ∑ k, ⟪z, e k⟫ ^ 2 = ‖z‖ ^ 2 := by
  rw [← e.sum_sq_norm_inner_left z]
  exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]

private lemma line_cutoff (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (y x : ℝ⁴) (i : Fin 4) :
    HasDerivAt (fun s : ℝ => 1 / 4 - ∑ k, ⟪x + s • e i - y, e k⟫ ^ 2)
      (-(2 * ⟪x - y, e i⟫)) 0 := by
  have h1 := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
    (line_coord e y x i k).pow 2).const_sub (1 / 4)
  simp only [zero_smul, add_zero] at h1
  convert h1 using 1
  simp

namespace IsSolution

variable {u : ℝ⁴ → ℝ} {Λ : ℝ} {x : ℝ⁴}

private lemma line_radial (h : IsSolution u Λ) (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (y : ℝ⁴)
    (hx : x ∈ 𝔹) (i : Fin 4) :
    HasDerivAt (fun s : ℝ => ∑ k, ⟪x + s • e i - y, e k⟫ * pd (e k) u (x + s • e i)
      - u (x + s • e i)) (∑ k, ⟪x - y, e k⟫ * pd (e i) (pd (e k) u) x) 0 := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have s1 : ∀ v, ContDiffOn ℝ ∞ (pd v u) 𝔹 := fun v => contDiffOn_pd hU h.smooth v
  have h1 := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
    (line_coord e y x i k).fun_mul (hasDerivAt_line hU (s1 (e k)) hx (e i))).fun_sub
      (hasDerivAt_line hU h.smooth hx (e i))
  simp only [zero_smul, add_zero] at h1
  convert h1 using 1
  rw [Finset.sum_add_distrib]
  simp

private lemma line_radial_two (h : IsSolution u Λ) (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (y : ℝ⁴)
    (hx : x ∈ 𝔹) (i : Fin 4) :
    HasDerivAt (fun s : ℝ => ∑ k, ⟪x + s • e i - y, e k⟫ * pd (e i) (pd (e k) u) (x + s • e i))
      (pd (e i) (pd (e i) u) x + ∑ k, ⟪x - y, e k⟫ * pd (e i) (pd (e i) (pd (e k) u)) x) 0 := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have s2 : ∀ v w, ContDiffOn ℝ ∞ (pd v (pd w u)) 𝔹 :=
    fun v w => contDiffOn_pd hU (contDiffOn_pd hU h.smooth w) v
  have h1 := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
    (line_coord e y x i k).fun_mul (hasDerivAt_line hU (s2 (e i) (e k)) hx (e i))
  simp only [zero_smul, add_zero] at h1
  convert h1 using 1
  rw [Finset.sum_add_distrib]
  simp

-- The inequality at an interior maximum point of the test function
-- `2 log (1/4 - |z - y|²) + α |Du|² / 2 + β ((z - y) · Du - u) + log log (Δ u)`,
-- which is of the type used by P. Guan and G. Qiu.
private lemma doubling_max (h : IsSolution u Λ) (hx : x ∈ 𝔹) {y : ℝ⁴} {α β ρ φ : ℝ}
    (hφdef : φ = 1 / 4 - ‖x - y‖ ^ 2) (hφ : 0 < φ)
    (hΛ : 0 < Λ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : 0 < α) (hβ : 0 < β)
    (hp1 : α * Λ ≤ β * ρ / 4) (hp2 : 36 * (α * Λ + β) ^ 2 < α * ρ ^ 2)
    (hb : 6 ≤ Real.log (Δ u x)) (hxρ : ρ ≤ ‖x - y‖)
    {e : OrthonormalBasis (Fin 4) ℝ ℝ⁴} {l : Fin 4 → ℝ}
    (hl : ∀ i j, pd (e j) (pd (e i) u) x = if i = j then l i else 0)
    (hmax : IsLocalMax (fun z => 2 * Real.log (1 / 4 - ∑ k, ⟪z - y, e k⟫ ^ 2)
      + α * ((∑ k, pd (e k) u z ^ 2) / 2) + β * (∑ k, ⟪z - y, e k⟫ * pd (e k) u z - u z)
      + Real.log (Real.log (Δ u z))) x) :
    φ ^ 2 * Real.log (Δ u x) ≤
      1000 / α + 200000 / (β * ρ) ^ 2 + 64 / (β * ρ) + 216 / ρ ^ 2 := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have hT := h.pos x hx
  have hb0 : 0 < Real.log (Δ u x) := by linarith
  have hφ' : φ = 1 / 4 - ∑ k, ⟪x - y, e k⟫ ^ 2 := by rw [hφdef, sum_coord_sq]
  have hpos : ∀ᶠ z in 𝓝 x,
      z ∈ 𝔹 ∧ 0 < 1 / 4 - ∑ k, ⟪z - y, e k⟫ ^ 2 ∧ 0 < Real.log (Δ u z) := by
    refine Eventually.and (hU.mem_nhds hx) (Eventually.and ?_ ?_)
    · have h1 : Continuous fun z : ℝ⁴ => 1 / 4 - ∑ k, ⟪z - y, e k⟫ ^ 2 := by fun_prop
      exact h1.continuousAt.eventually (lt_mem_nhds (by
        change (0 : ℝ) < 1 / 4 - ∑ k, ⟪x - y, e k⟫ ^ 2
        rw [← hφ']
        exact hφ))
    · have h1 : ContinuousAt (fun z => Real.log (Δ u z)) x :=
        (h.smooth_lap.continuousOn.continuousAt (hU.mem_nhds hx)).log hT.ne'
      exact h1.eventually (lt_mem_nhds hb0)
  have key : ∀ i, (-(4 * ⟪x - y, e i⟫ / φ) + α * (pd (e i) u x * l i)
      + β * (⟪x - y, e i⟫ * l i)
      + (∑ j, pd (e i) (pd (e j) (pd (e j) u)) x) / Δ u x / Real.log (Δ u x) = 0)
      ∧ 2 * (-(2 / φ) - 4 * ⟪x - y, e i⟫ ^ 2 / φ ^ 2)
        + α * (l i ^ 2 + ∑ k, pd (e k) u x * pd (e i) (pd (e i) (pd (e k) u)) x)
        + β * (l i + ∑ k, ⟪x - y, e k⟫ * pd (e i) (pd (e i) (pd (e k) u)) x)
        + ((pd (e i) (pd (e i) (Δ u)) x / Δ u x
            - ((∑ j, pd (e i) (pd (e j) (pd (e j) u)) x) / Δ u x) ^ 2) / Real.log (Δ u x)
          - ((∑ j, pd (e i) (pd (e j) (pd (e j) u)) x) / Δ u x / Real.log (Δ u x)) ^ 2)
          ≤ 0 := by
    intro i
    have h1 : ∀ᶠ z in 𝓝 x, HasDerivAt (fun s : ℝ =>
        2 * Real.log (1 / 4 - ∑ k, ⟪z + s • e i - y, e k⟫ ^ 2)
          + α * ((∑ k, pd (e k) u (z + s • e i) ^ 2) / 2)
          + β * (∑ k, ⟪z + s • e i - y, e k⟫ * pd (e k) u (z + s • e i) - u (z + s • e i))
          + Real.log (Real.log (Δ u (z + s • e i))))
        (2 * (-(2 * ⟪z - y, e i⟫) / (1 / 4 - ∑ k, ⟪z - y, e k⟫ ^ 2))
          + α * (∑ k, pd (e k) u z * pd (e i) (pd (e k) u) z)
          + β * (∑ k, ⟪z - y, e k⟫ * pd (e i) (pd (e k) u) z)
          + pd (e i) (Δ u) z / Δ u z / Real.log (Δ u z)) 0 := by
      filter_upwards [hpos] with z hz
      have a1 := (line_cutoff e y z i).log (by simpa using hz.2.1.ne')
      have a2 := ((hasDerivAt_line hU h.smooth_lap hz.1 (e i)).log
        (by simpa using (h.pos z hz.1).ne')).log (by simpa using hz.2.2.ne')
      have a3 := (((a1.const_mul 2).fun_add
        ((h.line_grad e hz.1 (e i)).const_mul α)).fun_add
        ((h.line_radial e y hz.1 i).const_mul β)).fun_add a2
      simpa only [zero_smul, add_zero] using a3
    have h2 : HasDerivAt (fun s : ℝ =>
        2 * (-(2 * ⟪x + s • e i - y, e i⟫) / (1 / 4 - ∑ k, ⟪x + s • e i - y, e k⟫ ^ 2))
          + α * (∑ k, pd (e k) u (x + s • e i) * pd (e i) (pd (e k) u) (x + s • e i))
          + β * (∑ k, ⟪x + s • e i - y, e k⟫ * pd (e i) (pd (e k) u) (x + s • e i))
          + pd (e i) (Δ u) (x + s • e i) / Δ u (x + s • e i)
            / Real.log (Δ u (x + s • e i)))
        (2 * ((-(2 * 1) * (1 / 4 - ∑ k, ⟪x - y, e k⟫ ^ 2)
            - -(2 * ⟪x - y, e i⟫) * -(2 * ⟪x - y, e i⟫)) / (1 / 4 - ∑ k, ⟪x - y, e k⟫ ^ 2) ^ 2)
          + α * (∑ k, (pd (e i) (pd (e k) u) x ^ 2
            + pd (e k) u x * pd (e i) (pd (e i) (pd (e k) u)) x))
          + β * (pd (e i) (pd (e i) u) x
            + ∑ k, ⟪x - y, e k⟫ * pd (e i) (pd (e i) (pd (e k) u)) x)
          + (((pd (e i) (pd (e i) (Δ u)) x * Δ u x
              - pd (e i) (Δ u) x * pd (e i) (Δ u) x) / Δ u x ^ 2) * Real.log (Δ u x)
            - pd (e i) (Δ u) x / Δ u x * (pd (e i) (Δ u) x / Δ u x))
              / Real.log (Δ u x) ^ 2) 0 := by
      have b1 : HasDerivAt (fun s : ℝ => ⟪x + s • e i - y, e i⟫) 1 0 := by
        simpa using line_coord e y x i i
      have a1 := ((b1.const_mul 2).fun_neg).fun_div (line_cutoff e y x i)
        (by simp only [zero_smul, add_zero]; rw [← hφ']; exact hφ.ne')
      have a2 := ((hasDerivAt_line hU (contDiffOn_pd hU h.smooth_lap (e i)) hx (e i)).fun_div
        (hasDerivAt_line hU h.smooth_lap hx (e i)) (by simpa using hT.ne')).fun_div
        ((hasDerivAt_line hU h.smooth_lap hx (e i)).log (by simpa using hT.ne'))
        (by simpa using hb0.ne')
      have a3 := (((a1.const_mul 2).fun_add
        ((h.line_grad_two e hx (e i)).const_mul α)).fun_add
        ((h.line_radial_two e y hx i).const_mul β)).fun_add a2
      simpa only [zero_smul, add_zero] using a3
    obtain ⟨h3, h4⟩ := max_test hmax h1 h2
    rw [h.pd_lap e hx, ← hφ'] at h3 h4
    simp only [hl, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h3
    refine ⟨?_, le_of_eq_of_le ?_ h4⟩
    · rw [← h3]
      ring
    have h5 : ∑ k, (pd (e i) (pd (e k) u) x ^ 2
        + pd (e k) u x * pd (e i) (pd (e i) (pd (e k) u)) x)
        = l i ^ 2 + ∑ k, pd (e k) u x * pd (e i) (pd (e i) (pd (e k) u)) x := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [hl]
    rw [h5]
    simp only [hl, ite_true]
    have := hb0.ne'
    have := hT.ne'
    have := hφ.ne'
    field_simp
    ring
  have hlapT : Real.log (Δ u x) ≤ Δ u x :=
    (Real.log_le_sub_one_of_pos hT).trans (by linarith)
  have hpar : HessianJet.DoublingData α β Λ ρ φ (Real.log (Δ u x)) (Δ u x)
      (fun k => pd (e k) u x) (fun k => ⟪x - y, e k⟫) := by
    have h1 : ∑ i, ⟪x - y, e i⟫ ^ 2 = ‖x - y‖ ^ 2 := sum_coord_sq e _
    refine ⟨hφ, ?_, hΛ, hρ, hρ1, hα, hβ, hp1, hp2, hb, hlapT,
      fun k => ((fderiv ℝ u x).unit_le_opNorm _ (e.norm_eq_one k).le).trans (h.grad_le x hx),
      ?_, ?_⟩
    · rw [hφdef]; nlinarith [sq_nonneg ‖x - y‖]
    · rw [h1]; linarith
    · rw [h1]; gcongr
  exact (h.jet hx hl).doubling_point hpar (fun i => (key i).1) (fun i => (key i).2)

end IsSolution

/-! ### The parameters -/

private noncomputable def doublingAlpha (Λ ρ : ℝ) : ℝ := ρ ^ 4 / (1024 * Λ ^ 2)

private noncomputable def doublingBeta (Λ ρ : ℝ) : ℝ := ρ ^ 3 / (256 * Λ)

private noncomputable def doublingMax (Λ ρ K : ℝ) : ℝ :=
  6 + |Real.log K| + (1000 / doublingAlpha Λ ρ + 200000 / (doublingBeta Λ ρ * ρ) ^ 2
    + 64 / (doublingBeta Λ ρ * ρ) + 216 / ρ ^ 2)

private noncomputable def doublingConst (Λ ρ K : ℝ) : ℝ :=
  29 * doublingMax Λ ρ K * Real.exp (doublingAlpha Λ ρ * Λ ^ 2 + 4 * doublingBeta Λ ρ * Λ)

private lemma doublingAlpha_pos {Λ ρ : ℝ} (hΛ : 0 < Λ) (hρ : 0 < ρ) : 0 < doublingAlpha Λ ρ := by
  rw [doublingAlpha]; positivity

private lemma doublingBeta_pos {Λ ρ : ℝ} (hΛ : 0 < Λ) (hρ : 0 < ρ) : 0 < doublingBeta Λ ρ := by
  rw [doublingBeta]; positivity

private lemma par_one {Λ ρ : ℝ} (hΛ : 0 < Λ) :
    doublingAlpha Λ ρ * Λ ≤ doublingBeta Λ ρ * ρ / 4 := by
  apply le_of_eq
  rw [doublingAlpha, doublingBeta]
  field_simp
  ring

private lemma par_two {Λ ρ : ℝ} (hΛ : 0 < Λ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    36 * (doublingAlpha Λ ρ * Λ + doublingBeta Λ ρ) ^ 2 < doublingAlpha Λ ρ * ρ ^ 2 := by
  have h1 : doublingAlpha Λ ρ * Λ + doublingBeta Λ ρ ≤ 5 * (ρ ^ 3 / (1024 * Λ)) := by
    have h2 : doublingAlpha Λ ρ * Λ + doublingBeta Λ ρ = (ρ + 4) * (ρ ^ 3 / (1024 * Λ)) := by
      rw [doublingAlpha, doublingBeta]
      field_simp
      ring
    rw [h2]
    gcongr
    linarith
  have h3 : 0 ≤ doublingAlpha Λ ρ * Λ + doublingBeta Λ ρ := by
    have := doublingAlpha_pos hΛ hρ
    have := doublingBeta_pos hΛ hρ
    positivity
  calc 36 * (doublingAlpha Λ ρ * Λ + doublingBeta Λ ρ) ^ 2
      ≤ 36 * (5 * (ρ ^ 3 / (1024 * Λ))) ^ 2 := by gcongr
    _ = 900 / 1024 * (ρ ^ 6 / (1024 * Λ ^ 2)) := by ring
    _ < 1 * (ρ ^ 6 / (1024 * Λ ^ 2)) := by gcongr; norm_num
    _ = doublingAlpha Λ ρ * ρ ^ 2 := by rw [doublingAlpha]; ring

private lemma doublingMax_pos {Λ ρ : ℝ} (hΛ : 0 < Λ) (hρ : 0 < ρ) (K : ℝ) :
    0 < doublingMax Λ ρ K := by
  have := doublingAlpha_pos hΛ hρ
  have := doublingBeta_pos hΛ hρ
  rw [doublingMax]
  positivity

/-! ### The test function -/

private noncomputable def doublingWeight (u : ℝ⁴ → ℝ) (y : ℝ⁴) (α β : ℝ) (z : ℝ⁴) : ℝ :=
  Real.exp (α * (‖fderiv ℝ u z‖ ^ 2 / 2) + β * (fderiv ℝ u z (z - y) - u z))

private noncomputable def doublingTest (u : ℝ⁴ → ℝ) (y : ℝ⁴) (α β : ℝ) (z : ℝ⁴) : ℝ :=
  (1 / 4 - ‖z - y‖ ^ 2) ^ 2 * doublingWeight u y α β z * Real.log (Δ u z)

private lemma doublingWeight_pos (u : ℝ⁴ → ℝ) (y : ℝ⁴) (α β : ℝ) (z : ℝ⁴) :
    0 < doublingWeight u y α β z := Real.exp_pos _

namespace IsSolution

variable {u : ℝ⁴ → ℝ} {Λ : ℝ}

private lemma radial_bound (h : IsSolution u Λ) {y z : ℝ⁴} (hz : z ∈ 𝔹) (hzy : ‖z - y‖ ≤ 1) :
    |fderiv ℝ u z (z - y) - u z| ≤ 2 * Λ := by
  have h2 := h.grad_le z hz
  have h0 : 0 ≤ Λ := (norm_nonneg _).trans h2
  have h1 : ‖fderiv ℝ u z (z - y)‖ ≤ Λ * 1 := by
    refine ((fderiv ℝ u z).le_opNorm _).trans ?_
    gcongr
  calc |fderiv ℝ u z (z - y) - u z| ≤ |fderiv ℝ u z (z - y)| + |u z| := abs_sub _ _
    _ ≤ Λ * 1 + Λ := add_le_add h1 (h.abs_le z hz)
    _ = 2 * Λ := by ring

private lemma doublingWeight_low (h : IsSolution u Λ) {y z : ℝ⁴} (hz : z ∈ 𝔹)
    (hzy : ‖z - y‖ ≤ 1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Real.exp (-(2 * β * Λ)) ≤ doublingWeight u y α β z := by
  refine Real.exp_le_exp.mpr ?_
  have h1 := (_root_.abs_le.mp (h.radial_bound hz hzy)).1
  have h2 : β * (-(2 * Λ)) ≤ β * (fderiv ℝ u z (z - y) - u z) := by gcongr
  have h3 : 0 ≤ α * (‖fderiv ℝ u z‖ ^ 2 / 2) := by positivity
  linarith

private lemma doublingWeight_up (h : IsSolution u Λ) {y z : ℝ⁴} (hz : z ∈ 𝔹)
    (hzy : ‖z - y‖ ≤ 1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    doublingWeight u y α β z ≤ Real.exp (α * Λ ^ 2 + 2 * β * Λ) := by
  refine Real.exp_le_exp.mpr ?_
  have h1 := (_root_.abs_le.mp (h.radial_bound hz hzy)).2
  have h2 : β * (fderiv ℝ u z (z - y) - u z) ≤ β * (2 * Λ) := by gcongr
  have h3 : α * (‖fderiv ℝ u z‖ ^ 2 / 2) ≤ α * (Λ ^ 2 / 2) := by
    have := h.grad_le z hz
    gcongr
  have h4 : 0 ≤ α * Λ ^ 2 := by positivity
  linarith

private lemma continuousOn_doublingTest (h : IsSolution u Λ) (y : ℝ⁴) (α β : ℝ) :
    ContinuousOn (doublingTest u y α β) 𝔹 := by
  have h1 : ContinuousOn (fderiv ℝ u) 𝔹 :=
    (h.smooth.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).continuousOn
  have h2 : ContinuousOn u 𝔹 := h.smooth.continuousOn
  have h3 : ContinuousOn (fun z => fderiv ℝ u z (z - y) - u z) 𝔹 :=
    (h1.clm_apply (continuousOn_id.sub continuousOn_const)).sub h2
  have h4 : ContinuousOn (doublingWeight u y α β) 𝔹 :=
    ((continuousOn_const.mul ((h1.norm.pow 2).div_const 2)).add (continuousOn_const.mul h3)).rexp
  have h5 : ContinuousOn (fun z => Real.log (Δ u z)) 𝔹 :=
    h.smooth_lap.continuousOn.log fun z hz => (h.pos z hz).ne'
  have h6 : Continuous fun z : ℝ⁴ => 1 / 4 - ‖z - y‖ ^ 2 := by fun_prop
  exact ((h6.pow 2).continuousOn.mul h4).mul h5

private lemma log_doublingTest {y z : ℝ⁴} {α β : ℝ} (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴)
    (h1 : 0 < 1 / 4 - ‖z - y‖ ^ 2) (h2 : 0 < Real.log (Δ u z)) :
    Real.log (doublingTest u y α β z) = 2 * Real.log (1 / 4 - ∑ k, ⟪z - y, e k⟫ ^ 2)
      + α * ((∑ k, pd (e k) u z ^ 2) / 2)
      + β * (∑ k, ⟪z - y, e k⟫ * pd (e k) u z - u z) + Real.log (Real.log (Δ u z)) := by
  have h3 : ∑ k, ⟪z - y, e k⟫ * pd (e k) u z = fderiv ℝ u z (z - y) := by
    conv_rhs => rw [← e.sum_repr (z - y), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, e.repr_apply_apply, real_inner_comm]
    rfl
  have h4 : ∑ k, pd (e k) u z ^ 2 = ‖fderiv ℝ u z‖ ^ 2 := (e.norm_dual (fderiv ℝ u z)).symm
  rw [h3, sum_coord_sq, h4, doublingTest, doublingWeight]
  rw [Real.log_mul (by positivity) h2.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow]
  push_cast
  ring

private lemma doublingTest_max (h : IsSolution u Λ) (hΛ : 0 < Λ) {y x₀ : ℝ⁴} {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hx₀ : x₀ ∈ 𝔹) (hφ : 0 < 1 / 4 - ‖x₀ - y‖ ^ 2) (hb6 : 6 ≤ Real.log (Δ u x₀))
    (hnear : ρ ≤ ‖x₀ - y‖)
    (hmax : IsLocalMax (doublingTest u y (doublingAlpha Λ ρ) (doublingBeta Λ ρ)) x₀) :
    (1 / 4 - ‖x₀ - y‖ ^ 2) ^ 2 * Real.log (Δ u x₀) ≤
      1000 / doublingAlpha Λ ρ + 200000 / (doublingBeta Λ ρ * ρ) ^ 2
        + 64 / (doublingBeta Λ ρ * ρ) + 216 / ρ ^ 2 := by
  have hU : IsOpen 𝔹 := isOpen_ball
  obtain ⟨e, l, hl⟩ := h.exists_eigenbasis hx₀
  have hloglt : 0 < Real.log (Δ u x₀) := by linarith
  refine h.doubling_max hx₀ rfl hφ hΛ hρ hρ1 (doublingAlpha_pos hΛ hρ) (doublingBeta_pos hΛ hρ)
    (par_one hΛ) (par_two hΛ hρ hρ1) hb6 hnear hl ?_
  have h1 : ∀ᶠ z in 𝓝 x₀, 0 < 1 / 4 - ‖z - y‖ ^ 2 := by
    have h2 : Continuous fun z : ℝ⁴ => 1 / 4 - ‖z - y‖ ^ 2 := by fun_prop
    exact h2.continuousAt.eventually (lt_mem_nhds hφ)
  have h3 : ∀ᶠ z in 𝓝 x₀, 0 < Real.log (Δ u z) := by
    have h4 : ContinuousAt (fun z => Real.log (Δ u z)) x₀ :=
      (h.smooth_lap.continuousOn.continuousAt (hU.mem_nhds hx₀)).log (h.pos x₀ hx₀).ne'
    exact h4.eventually (lt_mem_nhds hloglt)
  filter_upwards [h1, h3, hmax] with z hz1 hz2 hz3
  rw [← log_doublingTest e hz1 hz2, ← log_doublingTest e hφ hloglt]
  refine Real.log_le_log ?_ hz3
  have := doublingWeight_pos u y (doublingAlpha Λ ρ) (doublingBeta Λ ρ) z
  rw [doublingTest]
  positivity

private lemma doubling_aux (h : IsSolution u Λ) (hΛ : 0 < Λ) {y : ℝ⁴} (hy : ‖y‖ ≤ 1 / 4)
    {ρ K : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : ∀ z ∈ 𝔹, z ∈ ball y ρ → Δ u z ≤ K) :
    Real.log (Δ u 0) ≤ doublingConst Λ ρ K := by
  have hsub : closedBall y (1 / 2) ⊆ 𝔹 := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    calc ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ < 1 := by linarith
  have hα := doublingAlpha_pos hΛ hρ
  have hβ := doublingBeta_pos hΛ hρ
  have hM0 := doublingMax_pos hΛ hρ K
  have h0B : (0 : ℝ⁴) ∈ closedBall y (1 / 2) := by
    rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg]
    linarith
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall y (1 / 2)).exists_isMaxOn ⟨0, h0B⟩
    ((h.continuousOn_doublingTest y (doublingAlpha Λ ρ) (doublingBeta Λ ρ)).mono hsub)
  have hx₀B := hsub hx₀
  have hx₀n : ‖x₀ - y‖ ≤ 1 / 2 := by rwa [mem_closedBall, dist_eq_norm] at hx₀
  have hn0 := norm_nonneg (x₀ - y)
  have hφ0 : 0 ≤ 1 / 4 - ‖x₀ - y‖ ^ 2 := by nlinarith
  have hφ1 : (1 / 4 - ‖x₀ - y‖ ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖x₀ - y‖]
  have hlog0 : 0 ≤ Real.log (Δ u x₀) := Real.log_nonneg (h.one_le_lap hx₀B)
  -- the bound at the maximum point
  have hbound : (1 / 4 - ‖x₀ - y‖ ^ 2) ^ 2 * Real.log (Δ u x₀) ≤ doublingMax Λ ρ K := by
    have hK0 := abs_nonneg (Real.log K)
    have hc : 0 ≤ 1000 / doublingAlpha Λ ρ + 200000 / (doublingBeta Λ ρ * ρ) ^ 2
      + 64 / (doublingBeta Λ ρ * ρ) + 216 / ρ ^ 2 := by positivity
    rw [doublingMax]
    by_cases hb6 : Real.log (Δ u x₀) < 6
    · have h1 : (1 / 4 - ‖x₀ - y‖ ^ 2) ^ 2 * Real.log (Δ u x₀) ≤ 1 * 6 := by gcongr
      linarith
    push Not at hb6
    by_cases hnear : ‖x₀ - y‖ < ρ
    · have h1 : Real.log (Δ u x₀) ≤ |Real.log K| :=
        (Real.log_le_log (h.pos x₀ hx₀B)
          (hK x₀ hx₀B (by rwa [mem_ball, dist_eq_norm]))).trans (le_abs_self _)
      have h2 : (1 / 4 - ‖x₀ - y‖ ^ 2) ^ 2 * Real.log (Δ u x₀) ≤ 1 * |Real.log K| := by gcongr
      linarith
    push Not at hnear
    rcases hφ0.eq_or_lt with hφz | hφpos
    · rw [← hφz]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      linarith
    have hx₀b : x₀ ∈ ball y (1 / 2) := by
      rw [mem_ball, dist_eq_norm]
      nlinarith
    have h1 := h.doublingTest_max hΛ hρ hρ1 hx₀B hφpos hb6 hnear
      ((hmax.of_subset ball_subset_closedBall).isLocalMax (isOpen_ball.mem_nhds hx₀b))
    linarith
  -- conclusion at the origin
  have h0T : 0 ≤ Real.log (Δ u 0) := Real.log_nonneg (h.one_le_lap (hsub h0B))
  have hφy : 3 / 16 ≤ 1 / 4 - ‖(0 : ℝ⁴) - y‖ ^ 2 := by
    rw [zero_sub, norm_neg]
    nlinarith [norm_nonneg y]
  have hy1 : ‖(0 : ℝ⁴) - y‖ ≤ 1 := by
    rw [zero_sub, norm_neg]
    linarith
  have h1 : (3 / 16) ^ 2 * Real.exp (-(2 * doublingBeta Λ ρ * Λ)) * Real.log (Δ u 0)
      ≤ doublingTest u y (doublingAlpha Λ ρ) (doublingBeta Λ ρ) 0 := by
    rw [doublingTest]
    have := h.doublingWeight_low (hsub h0B) hy1 hα hβ
    gcongr
  have h2 : doublingTest u y (doublingAlpha Λ ρ) (doublingBeta Λ ρ) x₀
      ≤ doublingMax Λ ρ K * Real.exp (doublingAlpha Λ ρ * Λ ^ 2 + 2 * doublingBeta Λ ρ * Λ) := by
    calc doublingTest u y (doublingAlpha Λ ρ) (doublingBeta Λ ρ) x₀
        = ((1 / 4 - ‖x₀ - y‖ ^ 2) ^ 2 * Real.log (Δ u x₀))
            * doublingWeight u y (doublingAlpha Λ ρ) (doublingBeta Λ ρ) x₀ := by
          rw [doublingTest]; ring
      _ ≤ _ := by
          have := h.doublingWeight_up hx₀B (hx₀n.trans (by norm_num)) hα hβ
          have := (doublingWeight_pos u y (doublingAlpha Λ ρ) (doublingBeta Λ ρ) x₀).le
          gcongr
  have h3 : doublingTest u y (doublingAlpha Λ ρ) (doublingBeta Λ ρ) 0
      ≤ doublingTest u y (doublingAlpha Λ ρ) (doublingBeta Λ ρ) x₀ := hmax h0B
  have h4 : Real.log (Δ u 0) = 256 / 9 * ((3 / 16) ^ 2 * Real.exp (-(2 * doublingBeta Λ ρ * Λ))
      * Real.log (Δ u 0)) * Real.exp (2 * doublingBeta Λ ρ * Λ) := by
    rw [Real.exp_neg]
    field_simp
    ring
  calc Real.log (Δ u 0) = 256 / 9 * ((3 / 16) ^ 2 * Real.exp (-(2 * doublingBeta Λ ρ * Λ))
      * Real.log (Δ u 0)) * Real.exp (2 * doublingBeta Λ ρ * Λ) := h4
    _ ≤ 256 / 9 * (doublingMax Λ ρ K
          * Real.exp (doublingAlpha Λ ρ * Λ ^ 2 + 2 * doublingBeta Λ ρ * Λ))
        * Real.exp (2 * doublingBeta Λ ρ * Λ) := by
        have := (h1.trans h3).trans h2
        gcongr
    _ = 256 / 9 * doublingMax Λ ρ K
        * Real.exp (doublingAlpha Λ ρ * Λ ^ 2 + 4 * doublingBeta Λ ρ * Λ) := by
        rw [show doublingAlpha Λ ρ * Λ ^ 2 + 4 * doublingBeta Λ ρ * Λ
          = (doublingAlpha Λ ρ * Λ ^ 2 + 2 * doublingBeta Λ ρ * Λ) + 2 * doublingBeta Λ ρ * Λ by
            ring,
          Real.exp_add (doublingAlpha Λ ρ * Λ ^ 2 + 2 * doublingBeta Λ ρ * Λ)]
        ring
    _ ≤ 29 * doublingMax Λ ρ K
        * Real.exp (doublingAlpha Λ ρ * Λ ^ 2 + 4 * doublingBeta Λ ρ * Λ) := by gcongr; norm_num
    _ = doublingConst Λ ρ K := by rw [doublingConst]

end IsSolution

/-- Let `Λ > 0`, `0 < ρ ≤ 1` and `‖y‖ ≤ 1 / 4`. If `IsSolution u Λ` and `Δ u ≤ K` at the points of
`ball y ρ` in the unit ball, then `log (Δ u 0) ≤ C(Λ, ρ, K)`. -/
lemma exists_doubling_bound {Λ ρ : ℝ} (hΛ : 0 < Λ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (K : ℝ) :
    ∃ C : ℝ, ∀ (u : ℝ⁴ → ℝ) (y : ℝ⁴), IsSolution u Λ → ‖y‖ ≤ 1 / 4 →
      (∀ z ∈ 𝔹, z ∈ ball y ρ → Δ u z ≤ K) → Real.log (Δ u 0) ≤ C :=
  ⟨doublingConst Λ ρ K, fun _ _ h hy hK => h.doubling_aux hΛ hy hρ hρ1 hK⟩

end MathlibExt.Analysis.PDE.SigmaTwo.Internal
