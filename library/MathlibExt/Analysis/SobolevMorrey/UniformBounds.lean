/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SobolevMorrey.SpatialBounds
import MathlibExt.Analysis.SobolevMorrey.TimeWindow
import Mathlib.Tactic.Linarith

/-! # A space-time bound from pure fourth derivatives

At scale `h` sample a good slice within time `h⁴` of the slice in question. The time
modulus bounds the approximation error by a multiple of `h²`, while the fourth spatial
derivatives cost at most a multiple of `h⁻²`. The same bound works at both endpoints.
-/

namespace MathlibExt.Analysis.BoxKernel

open MeasureTheory Set Filter
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn)

variable {n : ℕ} {Ω : Set (E n)} {ρ : E n → ℝ} {u : ℝ → E n → ℝ} {T M D : ℝ}
  {g : Fin n → ℝ → E n → ℝ}

private lemma fourth_approx {t : ℝ} (ht : t ∈ Icc 0 T) (hD : 0 ≤ D)
    (hu : ∀ s ∈ Icc 0 T, MemLp (u s) 2 (volume.restrict Ω))
    (hd : ∀ s ∈ Icc 0 T, (eLpNorm (u t - u s) 2 (volume.restrict Ω)).toReal ≤
      D * Real.sqrt |t - s|)
    (hw : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ∀ i, MemLp (g i s) 2 (volume.restrict Ω) ∧
      IsWeakDerivOn Ω (Pi.single i 4) (u s) (g i s))
    (hg : MemLp (fun s => mass Ω (fun i => g i s)) 2 (volume.restrict (Ioo 0 T)))
    (hM : 0 ≤ M) : Approximable Ω 4 (min 1 T)
      (M + D + Real.sqrt (∫ s in Ioo 0 T, mass Ω (fun i => g i s) ^ 2)) (u t) := by
  intro h hh
  have h0 := hh.1
  obtain ⟨h1, hT⟩ := le_min_iff.mp hh.2
  have hδ : h ^ 4 ∈ Ioc 0 T :=
    ⟨by positivity, (pow_le_of_le_one h0.le h1 (by decide : 4 ≠ 0)).trans hT⟩
  obtain ⟨s, hs, hs', hdist, hsq⟩ := nearby_time ht hδ hg.integrable_sq hw
  have hst := Ioo_subset_Icc_self hs
  let A := ∫ s in Ioo 0 T, mass Ω (fun i => g i s) ^ 2
  have ha : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hroot : Real.sqrt (h ^ 4) = h ^ 2 := by
    rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  refine ⟨u s, fun i => g i s, hu s hst, fun i => (hs' i).1, fun i => (hs' i).2, ?_, ?_⟩
  · refine (hd s hst).trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdist) hD).trans ?_)
    rw [hroot, mul_comm D]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg A]) (sq_nonneg _)
  · have hg' : h ^ 2 * mass Ω (fun i => g i s) ≤ Real.sqrt A := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [mul_pow, ← pow_mul, Real.sq_sqrt ha]
      exact hsq
    rw [show h ^ 4 = h ^ 2 * h ^ 2 by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg'.trans (le_add_of_nonneg_left (add_nonneg hM hD)))
      (sq_nonneg _)

/-- In dimension at most three let `Ω` be a bounded negative sublevel set of a `C¹`
function with nonzero derivative on its zero set. On `[0,T]` with `T > 0`, suppose `u`
is bounded by `M ≥ 0` in `L²(Ω)` and has `L²` time modulus `D √|t-s|` with `D ≥ 0`.
Assume that almost every slice has square-integrable pure weak fourth derivatives `g i`
and that the sum of their spatial `L²` norms lies in `L²(0,T)`. A single nonnegative
constant then bounds `|u t|` almost everywhere in `Ω` for each `t ∈ [0,T]`. -/
public theorem uniform_bound (hn : n ≤ 3) (hρ : ContDiff ℝ 1 ρ) (hΩ : Ω = {z | ρ z < 0})
    (hreg : ∀ z, ρ z = 0 → fderiv ℝ ρ z ≠ 0) (hb : Bornology.IsBounded Ω)
    (hT : 0 < T) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hu : ∀ t ∈ Icc 0 T, MemLp (u t) 2 (volume.restrict Ω))
    (hbnd : ∀ t ∈ Icc 0 T, (eLpNorm (u t) 2 (volume.restrict Ω)).toReal ≤ M)
    (hd : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, (eLpNorm (u t - u s) 2 (volume.restrict Ω)).toReal ≤
      D * Real.sqrt |t - s|)
    (hw : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ∀ i, MemLp (g i s) 2 (volume.restrict Ω) ∧
      IsWeakDerivOn Ω (Pi.single i 4) (u s) (g i s))
    (hg : MemLp (fun s => mass Ω (fun i => g i s)) 2 (volume.restrict (Ioo 0 T))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω), |u t x| ≤ C := by
  obtain ⟨C, hc, h⟩ := approx_bound hn hρ hΩ hreg hb (lt_min one_pos hT) (by decide : 0 < 4)
  let A := Real.sqrt (∫ s in Ioo 0 T, mass Ω (fun i => g i s) ^ 2)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨C * (M + D + A), by positivity, fun t ht => ?_⟩
  exact h (u t) _ (hu t ht) ((hbnd t ht).trans (by linarith))
    (fourth_approx ht hD hu (hd t ht) hw hg hM)

end MathlibExt.Analysis.BoxKernel
