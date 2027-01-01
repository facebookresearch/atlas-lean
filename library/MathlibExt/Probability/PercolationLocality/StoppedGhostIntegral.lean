/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.GhostStoppingSum
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The square-moment estimate for ghost-weighted stopped processes -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory Filter ProbabilityTheory

/-- **Stopped exploration inequality.** Let $Z_m$ be square integrable, with
$\mathbb E Z_m^2\le\sigma^2m$. On each of a disjoint family of measurable events $C_j$ let
$Z$ stay fixed from time $j+1$ onwards. The expected terminal absolute value, multiplied on
$C_j$ by $(1-e^{-h(j+1)})/(j+1)$ and integrated over finite stops, is at most $4\sigma\sqrt h$.
Only the stopped moment bound is needed; increments need not be independent.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem stopped_ghost_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ) (C : ℕ → Set Ω) (hm : ∀ j, MeasurableSet (C j))
    (hd : Pairwise (fun j k => Disjoint (C j) (C k))) (hZ : ∀ m, MemLp (Z m) 2 μ)
    {σ h : ℝ} (hσ : 0 ≤ σ) (hh : 0 < h) (hvar : ∀ m : ℕ, ∫ ω, (Z m ω) ^ 2 ∂μ ≤ σ^2*m)
    (hstop : ∀ j m, j < m → ∀ ω ∈ C j, Z m ω = Z (j + 1) ω)
    (Y : Ω → ℝ) (hint : IntegrableOn Y (⋃ j, C j) μ)
    (hY : ∀ j, ∀ ω ∈ C j, Y ω = |Z (j+1) ω| * ((1 - Real.exp (-h * (j+1 : ℕ))) / (j+1 : ℕ))) :
    ∫ ω in ⋃ j, C j, Y ω ∂μ ≤ 4*σ*Real.sqrt h := by
  let b (j : ℕ) := ∫ ω in C j, |Z (j+1) ω| ∂μ
  have hb (j : ℕ) : 0 ≤ b j := integral_nonneg fun _ => abs_nonneg _
  have hcum (m : ℕ) : ∑ j ∈ Finset.range m, b j ≤ σ * Real.sqrt m := by
    have hL : MemLp (fun ω => |Z m ω|) 2 μ := (hZ m).norm
    have hI := hL.integrable (by norm_num : (1 : ENNReal) ≤ 2)
    have hle (j : ℕ) (hj : j ∈ Finset.range m) : b j = ∫ ω in C j, |Z m ω| ∂μ :=
      setIntegral_congr_fun (hm j)
        (fun ω hω => congrArg abs (hstop j m (Finset.mem_range.mp hj) ω hω).symm)
    rw [Finset.sum_congr rfl hle, ← integral_biUnion_finset (Finset.range m) (fun j _ => hm j)
      (fun j _ k _ hjk => hd hjk) (fun _ _ => hI.integrableOn)]
    apply (setIntegral_le_integral hI (Eventually.of_forall fun _ => abs_nonneg _)).trans
    have hv := variance_nonneg (fun ω => |Z m ω|) μ
    rw [variance_eq_sub hL] at hv
    change 0 ≤ (∫ ω, |Z m ω| ^ 2 ∂μ) - (∫ ω, |Z m ω| ∂μ) ^ 2 at hv
    simp only [sq_abs] at hv
    have htarget : (σ * Real.sqrt m) ^ 2 = σ ^ 2 * m := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact le_of_sq_le_sq ((sub_nonneg.mp hv).trans ((hvar m).trans_eq htarget.symm))
      (mul_nonneg hσ (Real.sqrt_nonneg _))
  rw [integral_iUnion hm hd hint]
  have heq (j : ℕ) : (∫ ω in C j, Y ω ∂μ) = b j *
      ((1 - Real.exp (-h * (j+1 : ℕ))) / (j+1 : ℕ)) := by
    rw [setIntegral_congr_fun (hm j) (hY j), integral_mul_const]
  simp_rw [heq]
  exact ghost_stopping_sum_le b hb hσ hh hcum

end MathlibExt.Probability.PercolationLocality
