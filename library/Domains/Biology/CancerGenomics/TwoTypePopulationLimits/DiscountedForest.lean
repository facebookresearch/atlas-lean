/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Tolls
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Discounted errors on a forest

Summability of the birth discounts gives local finiteness and an integrable dominating
function for each fixed horizon. Pass from finite truncations to first absolute moments and
then integrate with respect to time or sum on a lattice. Only these measurable conditions
are needed to transfer the estimates to a random schedule.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

open BirthDeathTumourTree

local notation "Ω" => BirthDeathTumourTree.Noise
local notation "P" => BirthDeathTumourTree.noiseLaw 0

variable {b d q r t : ℝ} {s : ℕ → ℝ≥0∞}

/-- Sum of the cell errors for one mark at a fixed time, zero if not summable. -/
@[expose] public def err (s : ℕ → ℝ≥0∞) (b d : ℝ) (k : Bool) (w : Ω) (t : ℝ) : ℝ :=
  ∑' c, toll s b d k t c w

/-- A sufficient event for the pathwise count estimates: summability of birth weights at `q`
and integrability of both errors discounted at `r`, in continuous time and on each grid. -/
@[expose] public def Good (b d q r : ℝ) (s : ℕ → ℝ≥0∞) (w : Ω) : Prop :=
  (Summable fun c ↦ weight s b d q c w) ∧ ∀ k : Bool,
    IntegrableOn (fun t ↦ exp (-r * t) * err s b d k w t) (Ioi 0) ∧
    ∀ j : ℕ, Summable fun n : ℕ ↦ exp (-r * (n / ((j : ℝ) + 1))) *
      err s b d k w (n / ((j : ℝ) + 1))

private theorem measurable_series {X ι : Type} [MeasurableSpace X] [Countable ι]
    {f : X → ι → ℝ} (hm : ∀ i, Measurable fun x ↦ f x i) : Measurable fun x ↦ Summable (f x) := by
  let : MeasurableSpace ι := ⊤
  have hj : Measurable (Function.uncurry f) := measurable_from_prod_countable_left hm
  have h := _root_.measurableSet_integrable (μ := Measure.count) hj.stronglyMeasurable
  simp only [integrable_count_iff, summable_norm_iff] at h
  exact measurableSet_setOfPred.mp h

private theorem series_ae {ι : Type} [Countable ι] {f : ι → Ω → ℝ}
    (hm : ∀ i, Measurable (f i)) (hi : ∀ i, Integrable (f i) P)
    (hs : Summable fun i ↦ ∫ w, ‖f i w‖ ∂P) :
    (∀ᵐ w ∂P, Summable fun i ↦ f i w) ∧ Integrable (fun w ↦ ∑' i, f i w) P := by
  let : MeasurableSpace ι := ⊤
  let F := fun z : Ω × ι ↦ f z.2 z.1
  have hm' : Measurable F := measurable_from_prod_countable_left hm
  have h : Integrable F ((P).prod Measure.count) := by
    refine (integrable_prod_iff' hm'.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hi, integrable_count_iff.mpr (summable_norm_iff.mpr hs)⟩
  constructor
  · filter_upwards [h.prod_right_ae] with w hw
    exact summable_norm_iff.mp (integrable_count_iff.mp hw)
  · apply h.integral_prod_left.congr
    filter_upwards [h.prod_right_ae] with w hw
    simpa [F, measureReal_def] using integral_countable hw

private theorem weight_measurable (b d q : ℝ) (c : Cell) :
    Measurable fun z : (ℕ → ℝ≥0∞) × Ω ↦ weight z.1 b d q c z.2 := by
  unfold weight Born start
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (Measurable.and (by fun_prop) ((measurable_born _ _ _ _ _).comp measurable_snd)).setOf
  · have ht := measurable_birth b d c.1 c.2
    fun_prop

private theorem weight_nonneg (c : Cell) (w : Ω) : 0 ≤ weight s b d q c w := by
  unfold weight
  split <;> positivity

private theorem finite_mass (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (hq : 0 < q)
    (hl : b - d < q) (hs : Summable (rootWeight s q)) :
    (∀ᵐ w ∂P, Summable fun c ↦ weight s b d q c w) ∧
    Integrable (fun w ↦ ∑' c, weight s b d q c w) P := by
  refine series_ae (fun c ↦ (weight_measurable b d q c).comp measurable_prodMk_left)
    (weight_integrable s hg hq) ?_
  simp only [norm_eq_abs, abs_of_nonneg (weight_nonneg _ _)]
  exact summable_weight hb hd hg hq hl hs

/-- On the sufficient event with positive discount there are only finitely many actual cells
born by any fixed real time, simultaneously for all horizons. -/
public theorem Good.finite {w : Ω} (h : Good b d q r s w) (hq : 0 < q) (t : ℝ) :
    {c | eligible s b d t c w}.Finite := by
  have ht := h.1.tendsto_cofinite_zero.eventually (gt_mem_nhds (exp_pos (-(q * t))))
  refine (mem_cofinite.mp ht).subset fun c hc he ↦ ?_
  change weight s b d q c w < exp (-(q * t)) at he
  rw [weight, ite_eq_left hc.1] at he
  exact he.not_ge (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hc.2 hq.le)))

/-- Joint measurability of the count error in the schedule, forest and horizon. -/
public theorem err_measurable (b d : ℝ) (k : Bool) :
    Measurable fun z : ((ℕ → ℝ≥0∞) × Ω) × ℝ ↦ err z.1.1 b d k z.1.2 z.2 := by
  exact Measurable.tsum (toll_measurable b d k)

/-- The sufficient event is jointly measurable in the schedule and the forest. -/
public theorem good_measurable (b d q r : ℝ) : Measurable (Function.uncurry (Good b d q r)) := by
  unfold Function.uncurry Good
  refine (measurable_series (weight_measurable b d q)).and (Measurable.forall fun k ↦ ?_)
  have hm : Measurable fun z : ((ℕ → ℝ≥0∞) × Ω) × ℝ ↦
      exp (-r * z.2) * err z.1.1 b d k z.1.2 z.2 := (by fun_prop :
        Measurable fun z : ((ℕ → ℝ≥0∞) × Ω) × ℝ ↦ exp (-r * z.2)) |>.mul (err_measurable b d k)
  refine Measurable.and ?_ (Measurable.forall fun j ↦ measurable_series fun n ↦ ?_)
  · exact measurableSet_setOfPred.mp (_root_.measurableSet_integrable hm.stronglyMeasurable)
  · exact hm.comp (f := fun z ↦ (z, n / ((j : ℝ) + 1))) (by fun_prop)

private theorem error_limit (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (hq : 0 < q)
    (hl : b - d < q) (hs : Summable (rootWeight s q)) (k : Bool) (ht : 0 ≤ t) :
    Integrable (fun w ↦ err s b d k w t) P ∧ (∫ w, err s b d k w t ∂P) = 0 ∧
    Tendsto (fun F : Finset Cell ↦ ∫ w, ‖∑ c ∈ F, toll s b d k t c w‖ ∂P) atTop
      (𝓝 (∫ w, ‖err s b d k w t‖ ∂P)) := by
  let T := toll s b d k t
  let W := weight s b d q
  let K := (1 + |rate b d k| * t) * exp (q * t)
  have hi (c : Cell) : Integrable (T c) P := (toll_memLp s hg k ht c).integrable (by norm_num)
  have hm (c : Cell) : Measurable (T c) :=
    (toll_measurable b d k c).comp (f := fun w ↦ ((s, w), t)) (by fun_prop)
  have hK : Summable fun c ↦ ∫ w, ‖T c w‖ ∂P := by
    apply Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      _ ((summable_weight hb hd hg hq hl hs).mul_left K)
    intro c
    rw [← integral_const_mul]
    exact integral_mono (hi c).norm ((weight_integrable s hg hq c).const_mul K)
      (toll_bound s hg hq k ht c)
  obtain ⟨hl₁, hl₂⟩ := series_ae hm hi hK
  refine ⟨hl₂, ?_, ?_⟩
  · unfold err
    rw [← integral_tsum_of_summable_integral_norm hi hK]
    simp only [T, toll_mean s hb hd hg k ht, tsum_zero]
  · obtain ⟨hw, hiw⟩ := finite_mass hb hd hg hq hl hs
    refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ K * ∑' c, W c w)
      (Eventually.of_forall fun F ↦
        (integrable_finsetSum F fun c _ ↦ hi c).norm.aestronglyMeasurable)
      (Eventually.of_forall fun F ↦ ?_) (hiw.const_mul K) ?_
    · filter_upwards [hw] with w hw'
      rw [norm_norm]
      apply (norm_sum_le _ _).trans
      apply (Finset.sum_le_sum (fun c _ ↦ toll_bound s hg hq k ht c w)).trans
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hw'.sum_le_tsum F fun c _ ↦ weight_nonneg c w)
        (by positivity)
    · filter_upwards [hl₁] with w hw'
      exact hw'.hasSum.norm

private theorem mean_bound (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (hq : 0 < q)
    (hl : b - d < q) (hs : Summable (rootWeight s q)) (k : Bool) (r : ℝ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      (∫ w, ‖exp (-r * t) * err s b d k w t‖ ∂P) ≤ C * exp ((q / 2 - r) * t) := by
  obtain ⟨C, hc, he⟩ := uniform_second hb hd hg hq hl hs k
  refine ⟨√C, fun t ht ↦ ?_⟩
  simp only [norm_mul, norm_eq_abs (exp _), abs_of_pos (exp_pos _), integral_const_mul]
  rw [show (q / 2 - r) * t = q * t / 2 + -r * t by ring, exp_add, ← mul_assoc,
    mul_comm (exp (-r * t))]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  refine le_of_tendsto (error_limit hb hd hg hq hl hs k ht).2.2
    (Eventually.of_forall fun F ↦ ?_)
  let f := fun w ↦ ∑ c ∈ F, toll s b d k t c w
  have hf : MemLp f 2 P := memLp_finsetSum F fun c _ ↦ toll_memLp s hg k ht c
  have hi := (hf.integrable (by norm_num)).norm
  have hi' : Integrable ((fun u : ℝ ↦ u ^ 2) ∘ fun w ↦ ‖f w‖) P := by
    simpa only [Function.comp_def, norm_eq_abs, sq_abs] using hf.integrable_sq
  have hj := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (by fun_prop) isClosed_Ici
    (Eventually.of_forall fun w ↦ norm_nonneg (f w)) hi hi'
  simp only [norm_eq_abs, sq_abs] at hj
  rw [exp_half, ← sqrt_mul hc]
  exact le_sqrt_of_sq_le (hj.trans (he t ht F))

/-- For nonnegative rates of positive sum and positive discount `q` above growth and below
`2r`, summable root weights give an integrable discounted error on the product of forest and
positive time, with zero mean at every nonnegative time. -/
public theorem error_integrable (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (hq : 0 < q)
    (hl : b - d < q) (hs : Summable (rootWeight s q)) (k : Bool) (hr : q < 2 * r) :
    Integrable (fun z : Ω × ℝ ↦ exp (-r * z.2) * err s b d k z.1 z.2)
      ((P).prod (volume.restrict (Ioi 0))) ∧ ∀ t : ℝ, 0 ≤ t → (∫ w, err s b d k w t ∂P) = 0 := by
  refine ⟨?_, fun t ht ↦ (error_limit hb hd hg hq hl hs k ht).2.1⟩
  have hm : Measurable fun z : Ω × ℝ ↦ exp (-r * z.2) * err s b d k z.1 z.2 :=
    Measurable.mul (by fun_prop) ((err_measurable b d k).comp
      (f := fun z : Ω × ℝ ↦ ((s, z.1), z.2)) (by fun_prop))
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (error_limit hb hd hg hq hl hs k (le_of_lt ht)).1.const_mul _
  · obtain ⟨C, hc⟩ := mean_bound hb hd hg hq hl hs k r
    apply ((integrableOn_exp_mul_Ioi (show q / 2 - r < 0 by linarith) 0).const_mul C).mono'
    · exact hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hc t (le_of_lt ht)

private theorem grid_ae (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (hq : 0 < q)
    (hl : b - d < q) (hs : Summable (rootWeight s q)) (k : Bool) (hr : q < 2 * r) (j : ℕ) :
    ∀ᵐ w ∂P, Summable fun n : ℕ ↦ exp (-r * (n / ((j : ℝ) + 1))) *
      err s b d k w (n / ((j : ℝ) + 1)) := by
  let T := fun n : ℕ ↦ (n : ℝ) / (j + 1 : ℝ)
  have ht (n : ℕ) : 0 ≤ T n := by unfold T; positivity
  let f := fun n w ↦ exp (-r * T n) * err s b d k w (T n)
  have hm (n : ℕ) : Measurable (f n) := measurable_const.mul ((err_measurable b d k).comp
    (f := fun w ↦ ((s, w), T n)) (by fun_prop))
  refine (series_ae hm (fun n ↦ (error_limit hb hd hg hq hl hs k (ht n)).1.const_mul _) ?_).1
  obtain ⟨C, hc⟩ := mean_bound hb hd hg hq hl hs k r
  have hn : (q / 2 - r) / (j + 1 : ℝ) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hsum := summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr hn)
  apply Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) _ (hsum.mul_left C)
  intro n
  refine (hc (T n) (ht n)).trans_eq ?_
  rw [← exp_nat_mul]
  unfold T
  congr 2
  ring

/-- With nonnegative rates of positive sum, a positive `q` between growth and `2r`, and
summable root weights at `q`, the sufficient count estimates hold almost surely. -/
public theorem good_ae (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (hq : 0 < q)
    (hl : b - d < q) (hs : Summable (rootWeight s q)) (hr : q < 2 * r) :
    ∀ᵐ w ∂P, Good b d q r s w := by
  refine (finite_mass hb hd hg hq hl hs).1.and (ae_all_iff.mpr fun k ↦ ?_)
  exact (error_integrable hb hd hg hq hl hs k hr).1.prod_right_ae.and
    (ae_all_iff.mpr fun j ↦ grid_ae hb hd hg hq hl hs k hr j)

/-- For nonnegative clone rates with positive sum, positive `q` above clone growth and below
`2r`, and almost surely summable immigration discounts, the model's scheduled forest satisfies
the count estimates almost surely. -/
public theorem good_schedule {n : ℕ} {a e ν : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hg : 0 < b + d) (hq : 0 < q) (hl : b - d < q) (hr : q < 2 * r)
    (hs : ∀ᵐ x ∂environmentLaw, Summable (rootWeight (schedule n a e ν x) q)) :
    ∀ᵐ ω ∂TwoTypeBirthDeath.noiseLaw,
      Good b d q r (schedule n a e ν (ω.1, ω.2.1)) (rows ω.2.2) :=
  ae_schedule (good_measurable b d q r) (hs.mono fun _ hx ↦ good_ae hb hd hg hq hl hx hr)

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
