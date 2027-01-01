/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Classification

/-!
# Extinction in the negative case

The balanced score is constant on all axis mixtures. Thus the weighted log slope has a
limit even when the occupations do not. The least abundance inherits its strict upper bound.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

variable {d : KolmogorovData} {P : Kernel State Trajectory} {μ : Fin 3 → ProbabilityMeasure State}
  {ν : ProbabilityMeasure State} {w : Ambient} {G : Set Trajectory} {l : Lyapunov d}
  {ω : Trajectory}

private theorem attained (h : Good l P Finset.univ G) (hω : ω ∈ G)
    {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => occupationMeasure ω (t n)) atTop (𝓝 ν)) :
    Attained d P Finset.univ total ν := by
  have : Nonempty (↥(Finset.univ : Finset (Fin 3))) := ⟨⟨0, Finset.mem_univ _⟩⟩
  exact ⟨l, G, fun _ => ω, t, total (ω 0), h, fun _ => hω, ht, hv,
    total_pos (h.face _ hω 0), fun _ => le_rfl⟩

private theorem slope (h : Good l P Finset.univ G) (hω : ω ∈ G) (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (ha : IsRockPaperScissorsTypeA d P μ)
    (hs : dichotomyProd d μ < 0) (hw : ∀ i, 0 < w i)
    (he : ∀ i, score d w (μ i) = dichotomyProd d μ) :
    Tendsto (fun t : ℝ≥0 => log (product w (ω t)) / (t : ℝ)) atTop (𝓝 (dichotomyProd d μ)) := by
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨η, hi, _, k, hk, hv⟩ := h.extract hd (ω := fun _ => ω) (fun _ => hω) ht
  have ht' := ht.comp hk.tendsto_atTop
  have hb := attained h hω ht' hv
  have e := boundary_score hd hp ha he hb (hi.no_interior hd hp ha hs)
  have hw' : Supported Finset.univ w := ⟨fun i => (hw i).le, by simp⟩
  have h₁ := h.score_limit hd hw' (ω := fun _ => ω) (fun _ => hω) ht' hv
  have h₂ := (NNReal.tendsto_coe_atTop.mpr ht').const_div_atTop (log (product w (ω 0)))
  refine ⟨k, ?_⟩
  simpa only [e, sub_div, sub_add_cancel, add_zero, Function.comp_apply] using h₁.add h₂

private theorem rare (h : Good l P Finset.univ G) (hω : ω ∈ G)
    {D : ℝ} (hd : D < 0) (hw : ∀ i, 0 < w i)
    (hs : Tendsto (fun t : ℝ≥0 => log (product w (ω t)) / (t : ℝ)) atTop (𝓝 D)) :
    rareSpeciesRate ω < 0 := by
  let A := ∑ i, w i
  have hA : 0 < A := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hD : D / 2 < 0 := by linarith
  have hδ := div_neg_of_neg_of_pos hD hA
  have hδ' : ((D / 2 / A : ℝ) : EReal) < 0 := by exact_mod_cast hδ
  refine lt_of_le_of_lt (limsup_le_of_le (h := ?_)) hδ'
  filter_upwards [hs.eventually (gt_mem_nhds (show D < D / 2 by linarith))] with t ht
  let m := min (ω t 0 : ℝ) (min (ω t 1 : ℝ) (ω t 2 : ℝ))
  have hx (i) : 0 < (ω t i : ℝ) := NNReal.coe_pos.mpr ((h.face ω hω t i).mpr (Finset.mem_univ i))
  have hm : 0 < m := lt_min (hx 0) (lt_min (hx 1) (hx 2))
  have hmi (i : Fin 3) : m ≤ (ω t i : ℝ) := by fin_cases i <;> simp [m]
  have hsupp : Supported Finset.univ w := ⟨fun i => (hw i).le, by simp⟩
  have e : log m * A ≤ log (product w (ω t)) := by
    rw [hsupp.log_eq (h.face _ hω t), mul_comm, show A = ∑ i, w i from rfl, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (log_le_log hm (hmi i)) (hw i).le
  apply EReal.coe_le_coe_iff.mpr
  rw [le_div_iff₀ hA, div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right e t.coe_nonneg).trans ht.le

/-- Under the standing, diffusion, and type (a) hypotheses, a negative product sum
implies that from every interior start, almost surely all occupation cluster points are
axis mixtures and the least abundance has a strictly negative upper exponential rate. -/
public theorem negative (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (ha : IsRockPaperScissorsTypeA d P μ) (hs : dichotomyProd d μ < 0) :
    ∀ y ∈ interiorStates, ∀ᵐ ω ∂P y,
      (∀ ν : ProbabilityMeasure State,
        MapClusterPt ν atTop (occupationMeasure ω) → InAxisConvexHull μ ν) ∧
      rareSpeciesRate ω < 0 := by
  obtain ⟨l⟩ := lyapunov hd
  obtain ⟨w, hw, he⟩ := balanced ha
  intro y hy
  filter_upwards [good_interior hd hp l hy] with ω hω
  obtain ⟨G, h, hω⟩ := hω
  refine ⟨?_, rare h hω hs hw (slope h hω hd hp ha hs hw he)⟩
  intro ν hν
  obtain ⟨t, hv, ht⟩ := hν.exists_seq_tendsto
  have hb := attained h hω ht hv
  have hi := (hb.law hd).1
  have hz := hi.no_interior hd hp ha hs
  exact hi.hull hd hp ha hz (hb.no_origin hd hp ha hz)

end WantedExt.Biology.StochasticRockPaperScissorsWanted
