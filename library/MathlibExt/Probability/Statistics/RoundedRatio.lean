/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Slutsky
public import Mathlib.Algebra.Order.Round

/-! # Consistency of the rounded ratio of two statistics converging in probability -/

@[expose] public section

open Filter Topology

namespace MeasureTheory

/-- On a probability space let $D_m > 0$ be the deterministic single-copy depth. Let $d_m$ and
$B_m$ be measurable real statistics (contig median depth and estimated baseline, respectively).
For any positive integer $k$, if $d_m / D_m \to k$ and $B_m / D_m \to 1$ in probability, then
the probability that $|d_m / B_m - k| < 1/2$ tends to one, as does the probability that
$\operatorname{round}(d_m / B_m) = k$.
Division is totalized at zero; no separate positivity hypothesis on $B_m$ is needed. Half-integer
ties round upward and are excluded from the first event. Wick et al. (2017), “Multiplicity”,
motivate the depth ratio, not these convergence hypotheses or conclusions; the consistency of
the rounded depth-only rule is derived here. -/
theorem roundedRatio_consistent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k : ℕ+) (D : ℕ → ℝ) (hD : ∀ m, 0 < D m)
    (d B : ℕ → Ω → ℝ) (hd : ∀ m, Measurable (d m)) (hB : ∀ m, Measurable (B m))
    (hx : TendstoInMeasure μ (fun m ω => d m ω / D m) atTop (fun _ => ((k : ℕ) : ℝ)))
    (hy : TendstoInMeasure μ (fun m ω => B m ω / D m) atTop (fun _ => (1 : ℝ))) :
    Tendsto (fun m => μ.real {ω | |d m ω / B m ω - (k : ℕ)| < 1 / 2}) atTop (𝓝 1) ∧
      Tendsto (fun m => μ.real {ω | round (d m ω / B m ω) = (k : ℕ)}) atTop (𝓝 1) := by
  let q (m : ℕ) (ω : Ω) := d m ω / B m ω
  have cancel (m : ℕ) (x y : ℝ) : (x / D m) / (y / D m) = x / y := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · field_simp [(hD m).ne', hy0]
  have hpair : TendstoInMeasure μ (fun m ω => (d m ω / D m, B m ω / D m)) atTop
      (fun _ => (((k : ℕ) : ℝ), (1 : ℝ))) := by
    rw [tendstoInMeasure_iff_dist] at hx hy ⊢
    intro ε hε
    have h := (hx ε hε).add (hy ε hε)
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun m => ?_
    simpa only [Prod.dist_eq, le_max_iff, Set.ofPred_or] using
      (measure_union_le (μ := μ) {ω | ε ≤ dist (d m ω / D m) ((k : ℕ) : ℝ)}
        {ω | ε ≤ dist (B m ω / D m) (1 : ℝ)})
  have hdiv : ContinuousAt (fun z : ℝ × ℝ => z.1 / z.2) (((k : ℕ) : ℝ), (1 : ℝ)) :=
    continuousAt_fst.div continuousAt_snd one_ne_zero
  have hq : TendstoInMeasure μ q atTop (fun _ => ((k : ℕ) : ℝ)) := by
    simpa only [q, cancel, div_one] using hpair.comp_const_of_continuousAt hdiv
  have hbad := tendstoInMeasure_iff_dist.1 hq (1 / 2) (by norm_num)
  have hreal : Tendsto (fun m => μ.real {ω | 1 / 2 ≤ |q m ω - (k : ℕ)|}) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, Real.dist_eq, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hbad
  have hgood : Tendsto (fun m => μ.real {ω | |q m ω - (k : ℕ)| < 1 / 2}) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hreal
    rw [sub_zero] at h
    refine h.congr fun m => ?_
    have hm : Measurable (q m) := (hd m).div (hB m)
    have hmeas : MeasurableSet {ω | 1 / 2 ≤ |q m ω - (k : ℕ)|} :=
      measurableSet_le measurable_const (by fun_prop)
    rw [← probReal_compl_eq_one_sub hmeas]
    congr 1
    ext ω
    simp
  refine ⟨hgood, tendsto_of_tendsto_of_tendsto_of_le_of_le hgood tendsto_const_nhds ?_ ?_⟩
  · intro m
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro ω hω
    have h := abs_lt.mp (show |q m ω - (k : ℕ)| < 1 / 2 from hω)
    change round (q m ω) = ((k : ℕ) : ℤ)
    rw [round_eq_iff, Set.mem_Ico, Int.cast_natCast]
    constructor <;> linarith [h.1, h.2]
  · intro m
    rw [← probReal_univ (μ := μ)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))

end MeasureTheory
