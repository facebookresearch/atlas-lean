/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StratifiedCellSampling
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Tests for stratified sampling with one point in each cell

* `err_const`: for a constant function the error is zero.
* `err_linear`: for a linear form the bound of item 1 holds for every `m` and is the limit of
  item 2, so its constant `1 / 12` is sharp.
* `err_id_one`: in dimension one, for `f(x) = x`, `m³ e_m ≤ 1 / 12` and `m³ e_m → 1 / 12`.
* `stratified_cell_sampling_infinitePi`: the hypotheses are not vacuous. On the product space
  `Measure.infinitePi` over the pairs `(m, k)`, the coordinates are independent points for all
  `m ≥ 1` at once, the point `(m, k)` uniform on cell `k` of the grid of side `1 / m`, and both
  items hold for them and every continuously differentiable `f`.
-/

namespace MathlibExtTest.Probability.StratifiedCellSampling

open MeasureTheory ProbabilityTheory Set Filter
open MathlibExt.Probability.StratifiedCellSampling

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {U : (m : ℕ) → (Fin d → Fin m) → Ω → Fin d → ℝ}

-- The mean squared error with one point in each of the `m ^ d` cells.
noncomputable def err (P : Measure Ω) (U : (m : ℕ) → (Fin d → Fin m) → Ω → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (m : ℕ) : ℝ :=
  ∫ ω, ((∑ k, f (U m k ω)) / (m : ℝ) ^ d - ∫ x in Icc 0 1, f x) ^ 2 ∂P

-- For a constant function the error is zero.
theorem err_const (c : ℝ) (hindep : ∀ m, 0 < m → iIndepFun (U m) P)
    (hlaw : ∀ m, 0 < m → ∀ k, HasLaw (U m k) volume[|cell m k] P) {m : ℕ} (hm : 0 < m) :
    err P U (fun _ => c) m = 0 := by
  have h := (stratified_cell_sampling (f := fun _ => c) contDiff_const hindep hlaw).1 m hm 0
    (by simp)
  have h0 : (∑ i : Fin d, (0 : Fin d → ℝ) i ^ 2) / (12 * (m : ℝ) ^ (d + 2)) = 0 := by simp
  exact le_antisymm (h.trans_eq h0) (integral_nonneg fun _ => sq_nonneg _)

-- The integral over the unit cube of a constant is the constant.
theorem setIntegral_Icc_const (c : ℝ) : ∫ _ in Icc (0 : Fin d → ℝ) 1, c = c := by
  rw [setIntegral_const, measureReal_def, Real.volume_Icc_pi]
  simp

-- For a linear form `L`, item 1 with `G i = |L eᵢ|` gives `m ^ (d + 2) e_m ≤ ∑ i, (L eᵢ)² / 12`
-- for every `m`, and this is the limit of item 2: the constant `1 / 12` of item 1 is sharp.
theorem err_linear (L : (Fin d → ℝ) →L[ℝ] ℝ) (hindep : ∀ m, 0 < m → iIndepFun (U m) P)
    (hlaw : ∀ m, 0 < m → ∀ k, HasLaw (U m k) volume[|cell m k] P) :
    (∀ m : ℕ, 0 < m → (m : ℝ) ^ (d + 2) * err P U L m ≤ (∑ i, L (Pi.single i 1) ^ 2) / 12) ∧
      Tendsto (fun m : ℕ => (m : ℝ) ^ (d + 2) * err P U L m) atTop
        (nhds ((∑ i, L (Pi.single i 1) ^ 2) / 12)) := by
  obtain ⟨h1, h2⟩ := stratified_cell_sampling L.contDiff hindep hlaw
  refine ⟨fun m hm => ?_, ?_⟩
  · have h := h1 m hm (fun i => |L (Pi.single i 1)|) (fun x _ i => by simp)
    simp only [sq_abs] at h
    have hpos : (0 : ℝ) < (m : ℝ) ^ (d + 2) := by positivity
    rw [le_div_iff₀ (by positivity)] at h
    unfold err
    linarith
  · convert h2 using 2
    · rfl
    · simp only [ContinuousLinearMap.fderiv]
      rw [setIntegral_Icc_const]

-- In dimension one, for `f(x) = x`, the error is at most `1 / (12 m³)` and `m³ e_m → 1 / 12`.
theorem err_id_one {U : (m : ℕ) → (Fin 1 → Fin m) → Ω → Fin 1 → ℝ}
    (hindep : ∀ m, 0 < m → iIndepFun (U m) P)
    (hlaw : ∀ m, 0 < m → ∀ k, HasLaw (U m k) volume[|cell m k] P) :
    (∀ m : ℕ, 0 < m → (m : ℝ) ^ 3 * err P U (fun x => x 0) m ≤ 1 / 12) ∧
      Tendsto (fun m : ℕ => (m : ℝ) ^ 3 * err P U (fun x => x 0) m) atTop (nhds (1 / 12)) := by
  set p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  rw [show (fun x : Fin 1 → ℝ => x 0) = ⇑p from rfl]
  have h := err_linear p hindep hlaw
  have hc : (∑ i : Fin 1, p (Pi.single i 1) ^ 2) / 12 = 1 / 12 := by simp [p]
  rw [hc] at h
  exact h

/-! ### The hypotheses are not vacuous -/

section InfinitePi

-- The cells of the grids have positive and finite volume.
theorem volume_cell_ne_zero {m : ℕ} (hm : 0 < m) (k : Fin d → Fin m) :
    volume (cell m k) ≠ 0 ∧ volume (cell m k) ≠ ⊤ := by
  have h : volume (cell m k) = ∏ _i : Fin d, ENNReal.ofReal (1 / m) := by
    rw [cell, volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.volume_Ico]
    congr 1
    ring
  rw [h, Finset.prod_const]
  exact ⟨pow_ne_zero _ (by simp [hm.ne']), ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩

-- The law of the point with index `(m, k)`: uniform on cell `k` of the grid of side `1 / m`, and
-- a Dirac mass for `m = 0`, where no law is required.
noncomputable def law (i : Σ m : ℕ, (Fin d → Fin m)) : Measure (Fin d → ℝ) :=
  if 0 < i.1 then volume[|cell i.1 i.2] else Measure.dirac 0

instance isProbabilityMeasure_law (i : Σ m : ℕ, (Fin d → Fin m)) :
    IsProbabilityMeasure (law i) := by
  unfold law
  split_ifs with h
  · exact cond_isProbabilityMeasure_of_finite (volume_cell_ne_zero h i.2).1
      (volume_cell_ne_zero h i.2).2
  · infer_instance

-- The coordinates of the product space are independent points, uniform on the cells.
theorem stratified_cell_sampling_infinitePi {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    let P := Measure.infinitePi (law (d := d))
    let U : (m : ℕ) → (Fin d → Fin m) → ((Σ m : ℕ, (Fin d → Fin m)) → Fin d → ℝ) → Fin d → ℝ :=
      fun m k ω => ω ⟨m, k⟩
    (∀ m : ℕ, 0 < m → ∀ G : Fin d → ℝ,
      (∀ x ∈ Icc (0 : Fin d → ℝ) 1, ∀ i, |fderiv ℝ f x (Pi.single i 1)| ≤ G i) →
      err P U f m ≤ (∑ i, G i ^ 2) / (12 * (m : ℝ) ^ (d + 2))) ∧
    Tendsto (fun m : ℕ => (m : ℝ) ^ (d + 2) * err P U f m) atTop
      (nhds ((∫ x in Icc 0 1, ∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2) / 12)) := by
  intro P U
  have hall : iIndepFun (fun (i : Σ m : ℕ, (Fin d → Fin m)) (ω : (Σ m : ℕ, (Fin d → Fin m)) →
      Fin d → ℝ) => ω i) P :=
    iIndepFun_infinitePi (P := law (d := d)) (X := fun _ x => x) fun _ => measurable_id
  have hindep : ∀ m, 0 < m → iIndepFun (U m) P := fun m _ =>
    hall.precomp (g := fun k : Fin d → Fin m => (⟨m, k⟩ : Σ m : ℕ, (Fin d → Fin m)))
      fun a b h => by simpa using h
  have hlaw : ∀ m, 0 < m → ∀ k, HasLaw (U m k) volume[|cell m k] P := by
    intro m hm k
    have h := (measurePreserving_eval_infinitePi (law (d := d)) ⟨m, k⟩).hasLaw
    simp only [law, hm, ite_true] at h
    exact h
  exact stratified_cell_sampling hf hindep hlaw

end InfinitePi

end MathlibExtTest.Probability.StratifiedCellSampling
