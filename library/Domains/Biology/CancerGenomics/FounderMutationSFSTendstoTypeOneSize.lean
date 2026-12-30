/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FounderMutationSFS
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.ContinuousMap.Weierstrass
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Renewal.CountCLT

/-!
# Founder mutations in the two-type tumour model: limit of the type-1 population

The limit theorem of Tung and Durrett for the type-1 population of the two-type model of
`Domains.Biology.CancerGenomics.FounderMutationSFS`: type-0 cells idealised as `V₀ e^{λ₀ t}`
for a fixed `V₀ > 0`, type-1 mutations at the points of a Poisson process of intensity
`u₁ V₀ e^{λ₀ s}` (`mutationTime`), and type-1 families that are birth–death processes with birth
rate `1` and death rate `1 - λ₁` (`typeOneSize`), with `0 < λ₀ < λ₁ ≤ 1`, `α = λ₀ / λ₁` and
`λ₀`, `λ₁` written `l₀`, `l₁`.

* `tendsto_typeOneSize` (Theorem 1): `e^{-λ₁ (t - s_{1/2})} Z₁*(t)` converges in distribution to
  the sum `V̄₁` of the points of a Poisson process on `(0, ∞)` with `ρ̄(x, ∞) = c_α V₀ x^{-α}`,
  encoded as `founderSum (c_α V₀) α` under `arrivalLaw`.

The constants and the algebra of Theorem 1 are proved in
`Domains.Biology.CancerGenomics.FounderMutationSFS`.

## References

* H.-R. Tung, R. Durrett, *Signatures of neutral evolution in exponentially growing tumors: A
  theoretical perspective*, PLoS Comput. Biol. 17 (2021) e1008701,
  <https://doi.org/10.1371/journal.pcbi.1008701>, PMCID PMC7904140: Limit theorems (Eq. (3),
  Theorem 1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction unitInterval

namespace WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted

open Domains.Biology.CancerGenomics.BirthDeathTumourTree
open Domains.Biology.CancerGenomics.FounderMutationSFS

/-! ### Continuity theorem for Laplace transforms -/

section Laplace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integrable_comp_exp_neg {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun ω => f (exp (-Z ω))) P := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hf.continuousOn
  refine Integrable.of_bound (hf.measurable.comp_aemeasurable
    (measurable_exp.comp_aemeasurable hZ.neg)).aestronglyMeasurable C ?_
  filter_upwards [hZ0] with ω hω
  exact hC _ ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 hω)⟩

private theorem abs_integral_comp_exp_neg_sub_le {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) {ε : ℝ}
    (hfh : ∀ x ∈ Icc (0 : ℝ) 1, |f x - h x| ≤ ε) :
    |∫ ω, f (exp (-Z ω)) ∂P - ∫ ω, h (exp (-Z ω)) ∂P| ≤ ε := by
  rw [← integral_sub (integrable_comp_exp_neg hZ hZ0 hf) (integrable_comp_exp_neg hZ hZ0 hh)]
  have := norm_integral_le_of_norm_le_const (μ := P) (C := ε)
    (f := fun ω => f (exp (-Z ω)) - h (exp (-Z ω))) (by
      filter_upwards [hZ0] with ω hω
      exact hfh _ ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 hω)⟩)
  simpa using this

private theorem integral_eval_exp_neg {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) (p : Polynomial ℝ) :
    ∫ ω, p.eval (exp (-Z ω)) ∂P =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∫ ω, exp (-((k : ℝ) * Z ω)) ∂P := by
  have he : ∀ (k : ℕ) (x : ℝ), exp (-((k : ℝ) * x)) = exp (-x) ^ k := fun k x => by
    rw [← exp_nat_mul, mul_neg]
  simp_rw [Polynomial.eval_eq_sum_range, he]
  rw [integral_finsetSum _ fun k _ =>
    (integrable_comp_exp_neg hZ hZ0 (continuous_pow k)).const_mul _]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

variable {ι Ω' : Type*} {L : Filter ι} [MeasurableSpace Ω'] {Q : Measure Ω'}
  [IsProbabilityMeasure Q] {X : ι → Ω → ℝ} {Y : Ω' → ℝ}

/-- Convergence of the Laplace transforms gives convergence of `E f(e^{-X i})` for every
continuous `f`. -/
private theorem tendsto_integral_comp_exp_neg (hX : ∀ i, AEMeasurable (X i) P)
    (hX0 : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) (hY : AEMeasurable Y Q) (hY0 : ∀ᵐ ω ∂Q, 0 ≤ Y ω)
    (h : ∀ θ : ℝ, 0 < θ → Tendsto (fun i => ∫ ω, exp (-(θ * X i ω)) ∂P) L
      (𝓝 (∫ ω, exp (-(θ * Y ω)) ∂Q))) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun i => ∫ ω, f (exp (-X i ω)) ∂P) L (𝓝 (∫ ω, f (exp (-Y ω)) ∂Q)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn (ε / 3)
    (by positivity)
  have hpoly : Tendsto (fun i => ∫ ω, p.eval (exp (-X i ω)) ∂P) L
      (𝓝 (∫ ω, p.eval (exp (-Y ω)) ∂Q)) := by
    simp_rw [integral_eval_exp_neg (hX _) (hX0 _), integral_eval_exp_neg hY hY0]
    refine tendsto_finsetSum _ fun k _ => Tendsto.const_mul _ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using tendsto_const_nhds
    · exact h k (by exact_mod_cast hk)
  filter_upwards [Metric.tendsto_nhds.1 hpoly (ε / 3) (by positivity)] with i hi
  have h1 := abs_le.1 (abs_integral_comp_exp_neg_sub_le (hX i) (hX0 i) p.continuous hf
    fun x hx => (hp x hx).le)
  have h2 := abs_le.1 (abs_integral_comp_exp_neg_sub_le hY hY0 p.continuous hf
    fun x hx => (hp x hx).le)
  rw [Real.dist_eq, abs_lt] at hi ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hi.1, hi.2]

/-- The cutoff `min 1 (n |y|)`, which removes the points `y` near `0`. -/
private noncomputable def cutoff (n : ℕ) (y : ℝ) : ℝ := min 1 ((n : ℝ) * |y|)

private theorem continuous_cutoff (n : ℕ) : Continuous (cutoff n) :=
  continuous_const.min (continuous_const.mul continuous_abs)

private theorem cutoff_nonneg (n : ℕ) (y : ℝ) : 0 ≤ cutoff n y :=
  le_min zero_le_one (by positivity)

private theorem cutoff_le_one (n : ℕ) (y : ℝ) : cutoff n y ≤ 1 := min_le_left _ _

private theorem continuous_comp_neg_log_mul_cutoff (g : ℝ →ᵇ ℝ) (n : ℕ) :
    Continuous fun y => g (-log y) * cutoff n y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    have h0 : g (-log 0) * cutoff n 0 = 0 := by simp [cutoff]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun y => ‖g‖ * ((n : ℝ) * |y|)) (fun y => ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (cutoff_nonneg n y)]
      exact mul_le_mul (g.norm_coe_le_norm _) (min_le_right _ _) (cutoff_nonneg n y)
        (norm_nonneg _)
    · have : Continuous fun y : ℝ => ‖g‖ * ((n : ℝ) * |y|) := by fun_prop
      simpa using this.tendsto 0
  · exact (g.continuous.continuousAt.comp (continuousAt_log hy).neg).mul
      (continuous_cutoff n).continuousAt

/-- The error made by inserting the cutoff into `E g(Z)`. -/
private theorem abs_integral_sub_integral_cutoff_le {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) (g : ℝ →ᵇ ℝ) (n : ℕ) :
    |∫ ω, g (Z ω) ∂P - ∫ ω, g (-log (exp (-Z ω))) * cutoff n (exp (-Z ω)) ∂P| ≤
      ‖g‖ * (1 - ∫ ω, cutoff n (exp (-Z ω)) ∂P) := by
  have hgi : Integrable (fun ω => g (Z ω)) P :=
    Integrable.of_bound (g.continuous.measurable.comp_aemeasurable hZ).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun ω => g.norm_coe_le_norm _)
  have hχi := integrable_comp_exp_neg hZ hZ0 (continuous_cutoff n)
  rw [← integral_sub hgi
    (integrable_comp_exp_neg hZ hZ0 (continuous_comp_neg_log_mul_cutoff g n))]
  calc |∫ ω, (g (Z ω) - g (-log (exp (-Z ω))) * cutoff n (exp (-Z ω))) ∂P|
      ≤ ∫ ω, ‖g‖ * (1 - cutoff n (exp (-Z ω))) ∂P := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (((integrable_const (1 : ℝ)).sub hχi).const_mul _)
          (ae_of_all _ fun ω => ?_)
        rw [log_exp, neg_neg, show g (Z ω) - g (Z ω) * cutoff n (exp (-Z ω)) =
          g (Z ω) * (1 - cutoff n (exp (-Z ω))) by ring, norm_mul,
          Real.norm_of_nonneg (sub_nonneg.2 (cutoff_le_one n (exp (-Z ω))))]
        exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _)
          (sub_nonneg.2 (cutoff_le_one _ _))
    _ = ‖g‖ * (1 - ∫ ω, cutoff n (exp (-Z ω)) ∂P) := by
        rw [integral_const_mul, integral_sub (integrable_const 1) hχi]
        simp

private theorem tendsto_integral_cutoff {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) :
    Tendsto (fun n : ℕ => ∫ ω, cutoff n (exp (-Z ω)) ∂P) atTop (𝓝 1) := by
  have h1 : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by simp
  rw [← h1]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (integrable_comp_exp_neg hZ hZ0 (continuous_cutoff n)).aestronglyMeasurable)
    (integrable_const 1) (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · rw [Real.norm_of_nonneg (cutoff_nonneg n (exp (-Z ω)))]
    exact cutoff_le_one _ _
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / exp (-Z ω))
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (min_eq_left ?_).symm
    rw [abs_of_pos (exp_pos _), ← div_le_iff₀ (exp_pos _)]
    exact hN.trans (by exact_mod_cast hn)

/-- **Continuity theorem for Laplace transforms.** If `X i` and `Y` are almost surely
nonnegative and `E e^{-θ X i} → E e^{-θ Y}` for every `θ > 0`, then `X i` converges in
distribution to `Y`. -/
private theorem tendsto_integral_of_tendsto_laplace (hX : ∀ i, AEMeasurable (X i) P)
    (hX0 : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) (hY : AEMeasurable Y Q) (hY0 : ∀ᵐ ω ∂Q, 0 ≤ Y ω)
    (h : ∀ θ : ℝ, 0 < θ → Tendsto (fun i => ∫ ω, exp (-(θ * X i ω)) ∂P) L
      (𝓝 (∫ ω, exp (-(θ * Y ω)) ∂Q))) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, g (X i ω) ∂P) L (𝓝 (∫ ω, g (Y ω) ∂Q)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ : ℝ := ε / (4 * (‖g‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hgδ : ‖g‖ * δ ≤ ε / 4 := by
    rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg g]
  obtain ⟨n, hn⟩ := ((tendsto_integral_cutoff hY hY0).eventually
    (lt_mem_nhds (show 1 - δ < 1 by linarith))).exists
  have h1 := tendsto_integral_comp_exp_neg hX hX0 hY hY0 h (continuous_cutoff n)
  have h2 := tendsto_integral_comp_exp_neg hX hX0 hY hY0 h
    (continuous_comp_neg_log_mul_cutoff g n)
  filter_upwards [h1.eventually (lt_mem_nhds hn),
    Metric.tendsto_nhds.1 h2 (ε / 4) (by positivity)] with i hi1 hi2
  have h3 := abs_le.1 ((abs_integral_sub_integral_cutoff_le (hX i) (hX0 i) g n).trans
    ((mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg g)).trans hgδ))
  have h4 := abs_le.1 ((abs_integral_sub_integral_cutoff_le hY hY0 g n).trans
    ((mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg g)).trans hgδ))
  rw [Real.dist_eq, abs_lt] at hi2 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, hi2.1, hi2.2]

end Laplace

/-! ### The first event of a clone -/

/-- The cells alive at age `r` in the one-founder tree. -/
private def living (b d r : ℝ) (ω : Noise) : Set Cell := {c | IsAlive 1 b d ω r c}

/-- The cell `c` of the subtree of the founder's daughter `x`, as a cell of the whole tree. -/
private def graft (x : Bool) (c : Cell) : Cell := (c.1, c.2 ++ [x])

private theorem graft_injective (x : Bool) : Function.Injective (graft x) := fun _ _ h =>
  Prod.ext (Prod.ext_iff.1 h).1 (List.append_cancel_right (Prod.ext_iff.1 h).2)

private theorem graft_false_ne_graft_true (c c' : Cell) : graft false c ≠ graft true c' := by
  intro h
  simpa [graft] using congrArg (fun c : Cell => c.2.getLast?) h

/-- The noise of the subtree of the daughter `x` of the founder. -/
private def branch (x : Bool) (ω : Noise) : Noise := fun c => ω (graft x c)

private theorem isBorn_append (b d : ℝ) (ω : Noise) (i : ℕ) (x : Bool) :
    ∀ p : List Bool, IsBorn 1 b d ω i (p ++ [x]) ↔
      Divides b d ω (i, []) ∧ IsBorn 1 b d (branch x ω) i p
  | [] => and_comm
  | _ :: p => (and_congr_left' (isBorn_append b d ω i x p)).trans and_assoc

private theorem birthTime_append (b d : ℝ) (ω : Noise) (i : ℕ) (x : Bool) :
    ∀ p : List Bool, birthTime b d ω i (p ++ [x]) =
      lifetime b d ω (i, []) + birthTime b d (branch x ω) i p
  | [] => add_comm _ _
  | y :: p => by
    change birthTime b d ω i (p ++ [x]) + lifetime b d ω (i, p ++ [x]) = _
    rw [birthTime_append b d ω i x p, add_assoc]
    rfl

private theorem mem_living_append (b d r : ℝ) (ω : Noise) (i : ℕ) (p : List Bool) (x : Bool) :
    (i, p ++ [x]) ∈ living b d r ω ↔
      Divides b d ω (i, []) ∧ (i, p) ∈ living b d (r - lifetime b d ω (i, [])) (branch x ω) := by
  have hl : lifetime b d ω (i, p ++ [x]) = lifetime b d (branch x ω) (i, p) := rfl
  simp only [living, mem_ofPred_eq, IsAlive, BornBy, isBorn_append, birthTime_append, hl]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, ⟨h2, by linarith⟩, by linarith⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨⟨⟨h1, h2⟩, by linarith⟩, by linarith⟩

private theorem mem_living_nil {b d r : ℝ} (hr : 0 ≤ r) (ω : Noise) (i : ℕ) :
    (i, []) ∈ living b d r ω ↔ i = 0 ∧ r < lifetime b d ω (i, []) := by
  simp only [living, mem_ofPred_eq, IsAlive, BornBy, IsBorn, birthTime, zero_add,
    Nat.lt_one_iff, hr, and_true]

private theorem fst_eq_zero_of_mem_living {b d r : ℝ} {ω : Noise} {c : Cell}
    (hc : c ∈ living b d r ω) : c.1 = 0 :=
  Nat.lt_one_iff.1 (isBorn_lt hc.1.1)

private theorem living_eq_empty {b d r : ℝ} (hbd : 0 < b + d) (hr : r < 0) (ω : Noise) :
    living b d r ω = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun c hc =>
    (hr.trans_le (birthTime_nonneg hbd ω c.1 c.2)).not_ge hc.1.2

/-- Before the founder's first event it is the only living cell. -/
private theorem encard_living_of_lt {b d r : ℝ} (hbd : 0 < b + d) (hr : 0 ≤ r) {ω : Noise}
    (h : r < lifetime b d ω (0, [])) : (living b d r ω).encard = 1 := by
  rw [Set.encard_eq_one]
  refine ⟨(0, []), Set.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · obtain ⟨i, p⟩ := c
    obtain rfl : i = 0 := fst_eq_zero_of_mem_living hc
    rcases List.eq_nil_or_concat' p with rfl | ⟨q, x, rfl⟩
    · rfl
    · rw [mem_living_append, living_eq_empty hbd (sub_neg.2 h)] at hc
      exact hc.2.elim
  · rw [mem_singleton_iff.1 hc]
    exact (mem_living_nil hr ω 0).2 ⟨rfl, h⟩

/-- After the founder's first event the living cells are those of its daughters' subtrees, if it
divided, and there are none if it died. -/
private theorem encard_living_of_le {b d r : ℝ} {ω : Noise}
    (h : lifetime b d ω (0, []) ≤ r) (hr : 0 ≤ r) :
    (living b d r ω).encard = open scoped Classical in if Divides b d ω (0, []) then
      (living b d (r - lifetime b d ω (0, [])) (branch false ω)).encard +
        (living b d (r - lifetime b d ω (0, [])) (branch true ω)).encard else 0 := by
  classical
  split_ifs with hd
  · have hU : living b d r ω =
        graft false '' living b d (r - lifetime b d ω (0, [])) (branch false ω) ∪
          graft true '' living b d (r - lifetime b d ω (0, [])) (branch true ω) := by
      ext ⟨i, p⟩
      constructor
      · intro hc
        obtain rfl : i = 0 := fst_eq_zero_of_mem_living hc
        rcases List.eq_nil_or_concat' p with rfl | ⟨q, x, rfl⟩
        · exact absurd ((mem_living_nil hr ω 0).1 hc).2 (not_lt.2 h)
        · have := ((mem_living_append b d r ω 0 q x).1 hc).2
          cases x
          · exact Or.inl ⟨(0, q), this, rfl⟩
          · exact Or.inr ⟨(0, q), this, rfl⟩
      · rintro (⟨⟨j, q⟩, hq, hj⟩ | ⟨⟨j, q⟩, hq, hj⟩) <;>
        · obtain rfl : j = 0 := fst_eq_zero_of_mem_living hq
          rw [← hj]
          exact (mem_living_append b d r ω 0 q _).2 ⟨hd, hq⟩
    have hdisj : Disjoint
        (graft false '' living b d (r - lifetime b d ω (0, [])) (branch false ω))
        (graft true '' living b d (r - lifetime b d ω (0, [])) (branch true ω)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨c, _, rfl⟩ ⟨c', _, hc'⟩
      exact graft_false_ne_graft_true c c' hc'.symm
    rw [hU, Set.encard_union_eq hdisj, (graft_injective false).encard_image,
      (graft_injective true).encard_image]
  · rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro ⟨i, p⟩ hc
    obtain rfl : i = 0 := fst_eq_zero_of_mem_living hc
    rcases List.eq_nil_or_concat' p with rfl | ⟨q, x, rfl⟩
    · exact absurd ((mem_living_nil hr ω 0).1 hc).2 (not_lt.2 h)
    · exact hd ((mem_living_append b d r ω 0 q x).1 hc).1

/-! ### Law of the first event -/

/-- Two disjoint blocks of coordinates of an i.i.d. family are independent i.i.d. families. -/
private theorem measurePreserving_blocks {ι J K A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {f : J → ι} {g : K → ι} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ j k, f j ≠ g k) :
    MeasurePreserving (fun ω : ι → A => (fun j => ω (f j), fun k => ω (g k)))
      (Measure.infinitePi fun _ : ι => μ)
      ((Measure.infinitePi fun _ : J => μ).prod (Measure.infinitePi fun _ : K => μ)) := by
  have hdisj : Disjoint (range f) (range g) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨k, hk⟩
    exact hfg j k hk.symm
  have hind := (iIndepFun_infinitePi (P := fun _ : ι => μ) (X := fun _ x => x)
    fun _ => measurable_id).indepFun_set _ _ hdisj fun i => measurable_pi_apply i
  have hind' : IndepFun (fun (ω : ι → A) j => ω (f j)) (fun ω k => ω (g k))
      (Measure.infinitePi fun _ : ι => μ) :=
    hind.comp (φ := fun (x : range f → A) j => x ⟨f j, mem_range_self j⟩)
      (ψ := fun (x : range g → A) k => x ⟨g k, mem_range_self k⟩) (by fun_prop) (by fun_prop)
  refine ⟨by fun_prop, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop : Measurable _).aemeasurable
      (by fun_prop : Measurable _).aemeasurable).1 hind',
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => μ) hf,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => μ) hg]

/-- The noise of the founder and the noises of its two daughters' subtrees are independent. -/
private theorem measurePreserving_root_branches :
    MeasurePreserving (fun ω : Noise => (ω (0, []), branch false ω, branch true ω)) (noiseLaw 0)
      ((cellLaw 0).prod ((noiseLaw 0).prod (noiseLaw 0))) := by
  have hroot : ∀ x c, ((0, []) : Cell) ≠ graft x c := fun x c h => by
    simpa [graft] using congrArg Prod.snd h
  let e : Option Cell → Cell := fun c => c.elim (0, []) (graft false)
  have he : Function.Injective e := by
    rintro (_ | c) (_ | c') h
    · rfl
    · exact (hroot _ _ h).elim
    · exact (hroot _ _ h.symm).elim
    · exact congrArg some (graft_injective false h)
  have h1 := measurePreserving_blocks (cellLaw 0) he (graft_injective true) (by
    rintro (_ | c) c'
    · exact hroot _ _
    · exact graft_false_ne_graft_true c c')
  have h2 := measurePreserving_blocks (cellLaw 0) (f := fun _ : Unit => (none : Option Cell))
    (g := some) (Function.injective_of_subsingleton _) (Option.some_injective _)
    (fun _ _ => Option.some_ne_none _ |>.symm)
  have h3 := (measurePreserving_eval_infinitePi (fun _ : Unit => cellLaw 0) ()).prod
    (MeasurePreserving.id (noiseLaw 0))
  exact (measurePreserving_prodAssoc _ _ _).comp
    (((h3.comp h2).prod (MeasurePreserving.id (noiseLaw 0))).comp h1)

/-! ### Generating function of one clone -/

/-- `z ^ n` for a finite count `n`, and `0` for an infinite one. -/
private noncomputable def powCount (z : ℝ≥0∞) (n : ℕ∞) : ℝ≥0∞ :=
  if n = ⊤ then 0 else z ^ n.toNat

private theorem powCount_add (z : ℝ≥0∞) (m n : ℕ∞) :
    powCount z (m + n) = powCount z m * powCount z n := by
  by_cases hm : m = ⊤ <;> by_cases hn : n = ⊤ <;> simp [powCount, hm, hn, ENat.toNat_add, pow_add]

private theorem measurable_birth (b d : ℝ) (i : ℕ) (p : List Bool) :
    (Measurable fun ω : Noise => birthTime b d ω i p) ∧
      Measurable fun ω : Noise => IsBorn 1 b d ω i p := by
  induction p with
  | nil => exact ⟨measurable_const, measurable_const⟩
  | cons x p ih =>
    refine ⟨ih.1.add (by unfold lifetime; fun_prop), ih.2.and ?_⟩
    exact measurableSet_setOfPred.1 (measurableSet_lt (by fun_prop) measurable_const)

private theorem measurable_encard_living (b d : ℝ) :
    Measurable fun x : ℝ × Noise => (living b d x.1 x.2).encard := by
  refine measurable_encard.comp (measurable_set_iff.2 fun c => ?_)
  obtain ⟨ht, hb⟩ := measurable_birth b d c.1 c.2
  have hl : Measurable fun ω : Noise => lifetime b d ω c := by unfold lifetime; fun_prop
  exact ((hb.comp measurable_snd).and (measurableSet_setOfPred.1
    (measurableSet_le (ht.comp measurable_snd) measurable_fst))).and (measurableSet_setOfPred.1
      (measurableSet_lt measurable_fst ((ht.add hl).comp measurable_snd)))

private theorem measurable_powCount_living (b d : ℝ) (z : ℝ≥0∞) :
    Measurable fun x : ℝ × Noise => powCount z (living b d x.1 x.2).encard :=
  (Measurable.of_discrete (f := powCount z)).comp (measurable_encard_living b d)

/-- The generating function `E[z ^ Z]` of the number `Z` of cells alive at age `r` in the
one-founder tree. -/
private noncomputable def cloneGen (b d : ℝ) (z : ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, powCount z (living b d r ω).encard ∂noiseLaw 0

private theorem measurable_cloneGen (b d : ℝ) (z : ℝ≥0∞) : Measurable (cloneGen b d z) :=
  (measurable_powCount_living b d z).lintegral_prod_right'

/-- **First-event equation.** Either the founder is still alive at age `r`, or it divided into
two independent clones or died at some age `s ≤ r`. -/
private theorem cloneGen_eq {b d r : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d) (z : ℝ≥0∞)
    (hr : 0 ≤ r) :
    cloneGen b d z r = ∫⁻ s, (if r < s then z else ENNReal.ofReal (b / (b + d)) *
      cloneGen b d z (r - s) ^ 2 + ENNReal.ofReal (1 - b / (b + d))) ∂expMeasure (b + d) := by
  classical
  set ℓ : I → ℝ := fun x => -Real.log (x : ℝ) / (b + d) with hℓ
  have hℓm : Measurable ℓ := measurable_negLog (b + d)
  let Φ : CellNoise × Noise × Noise → ℝ≥0∞ := fun x =>
    if r < ℓ x.1.1 then z else if (x.1.2.1 : ℝ) < b / (b + d) then
      powCount z (living b d (r - ℓ x.1.1) x.2.1).encard *
        powCount z (living b d (r - ℓ x.1.1) x.2.2).encard else 1
  have hΦ : ∀ ω, powCount z (living b d r ω).encard =
      Φ (ω (0, []), branch false ω, branch true ω) := by
    intro ω
    by_cases h : r < lifetime b d ω (0, [])
    · have h' : r < ℓ (ω (0, [])).1 := h
      simp only [Φ, h', ↓reduceIte, encard_living_of_lt hbd hr h]
      simp [powCount]
    · have h' : ¬ r < ℓ (ω (0, [])).1 := h
      rw [encard_living_of_le (not_lt.1 h) hr]
      simp only [Φ, h', ↓reduceIte]
      split_ifs with hD hD' hD'
      · exact powCount_add _ _ _
      · exact absurd hD hD'
      · exact absurd hD' hD
      · simp [powCount]
  have hΦm : Measurable Φ := by
    refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
      (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) ?_ measurable_const)
    exact ((measurable_powCount_living b d z).comp
      (f := fun x : CellNoise × Noise × Noise => (r - ℓ x.1.1, x.2.1)) (by fun_prop)).mul
      ((measurable_powCount_living b d z).comp
      (f := fun x : CellNoise × Noise × Noise => (r - ℓ x.1.1, x.2.2)) (by fun_prop))
  have hinner : ∀ u : CellNoise, ∫⁻ y, Φ (u, y) ∂((noiseLaw 0).prod (noiseLaw 0)) =
      if r < ℓ u.1 then z else if (u.2.1 : ℝ) < b / (b + d) then
        cloneGen b d z (r - ℓ u.1) ^ 2 else 1 := by
    intro u
    simp only [Φ]
    split_ifs
    · simp
    · have hm : AEMeasurable (fun ω => powCount z (living b d (r - ℓ u.1) ω).encard) (noiseLaw 0) :=
        ((measurable_powCount_living b d z).comp measurable_prodMk_left).aemeasurable
      rw [sq]
      exact lintegral_prod_mul hm hm
    · simp
  have hmid : ∀ x : I, ∫⁻ w, (if r < ℓ x then z else if (w.1 : ℝ) < b / (b + d) then
      cloneGen b d z (r - ℓ x) ^ 2 else 1) ∂((volume : Measure I).prod (poissonMeasure 0)) =
      if r < ℓ x then z else ENNReal.ofReal (b / (b + d)) * cloneGen b d z (r - ℓ x) ^ 2 +
        ENNReal.ofReal (1 - b / (b + d)) := by
    intro x
    split_ifs with h
    · simp
    · have hp0 : 0 ≤ b / (b + d) := div_nonneg hb hbd.le
      have hp1 : b / (b + d) ≤ 1 := (div_le_one hbd).2 (by linarith)
      let q : I := ⟨b / (b + d), hp0, hp1⟩
      set A := cloneGen b d z (r - ℓ x) ^ 2
      have h1 : ∫⁻ w : I × ℕ, (if (w.1 : ℝ) < b / (b + d) then A else 1)
          ∂((volume : Measure I).prod (poissonMeasure 0)) = ∫⁻ v : I, if v ∈ Iio q then A else 1 :=
        measurePreserving_fst.lintegral_comp (f := fun v : I => if v ∈ Iio q then A else 1)
          (Measurable.ite measurableSet_Iio measurable_const measurable_const)
      rw [h1, ← lintegral_add_compl _ (measurableSet_Iio (a := q)),
        setLIntegral_congr_fun measurableSet_Iio (g := fun _ => A) fun v hv => ite_eq_left hv,
        setLIntegral_congr_fun measurableSet_Iio.compl (g := fun _ => 1)
          fun v hv => ite_eq_right hv,
        setLIntegral_const, setLIntegral_const, compl_Iio, unitInterval.volume_Iio,
        unitInterval.volume_Ici, one_mul, mul_comm]
  calc cloneGen b d z r
      = ∫⁻ ω, Φ (ω (0, []), branch false ω, branch true ω) ∂noiseLaw 0 := lintegral_congr hΦ
    _ = ∫⁻ u, ∫⁻ y, Φ (u, y) ∂((noiseLaw 0).prod (noiseLaw 0)) ∂cellLaw 0 := by
        rw [measurePreserving_root_branches.lintegral_comp hΦm, lintegral_prod _ hΦm.aemeasurable]
    _ = ∫⁻ x : I, (if r < ℓ x then z else ENNReal.ofReal (b / (b + d)) *
          cloneGen b d z (r - ℓ x) ^ 2 + ENNReal.ofReal (1 - b / (b + d))) := by
        have hm : Measurable fun u : CellNoise => if r < ℓ u.1 then z else
            if (u.2.1 : ℝ) < b / (b + d) then cloneGen b d z (r - ℓ u.1) ^ 2 else 1 :=
          Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
            (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
              (((measurable_cloneGen b d z).comp
                (f := fun u : CellNoise => r - ℓ u.1) (by fun_prop)).pow_const 2) measurable_const)
        rw [lintegral_congr hinner, cellLaw, lintegral_prod _ hm.aemeasurable]
        exact lintegral_congr hmid
    _ = _ := by
        have hm : Measurable fun s : ℝ => if r < s then z else ENNReal.ofReal (b / (b + d)) *
            cloneGen b d z (r - s) ^ 2 + ENNReal.ofReal (1 - b / (b + d)) :=
          Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
            ((((measurable_cloneGen b d z).comp (f := fun s : ℝ => r - s)
              (by fun_prop)).pow_const 2).const_mul _ |>.add_const _)
        exact (hasLaw_negLog hbd).lintegral_comp hm.aemeasurable

private theorem integrable_exp_neg_expMeasure {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c) :
    Integrable (fun s => exp (-(c * s))) (expMeasure ρ) := by
  simpa only [expMeasure, neg_mul] using
    integrable_exp_mul_gammaMeasure one_pos hρ (show -c < ρ by linarith)

private theorem integral_exp_neg_expMeasure {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c) :
    ∫ s, exp (-(c * s)) ∂expMeasure ρ = ρ / (ρ + c) := by
  simpa only [mgf, id_eq, expMeasure, neg_mul, sub_neg_eq_add, Real.rpow_one] using
    mgf_gammaMeasure_of_lt one_pos hρ (show -c < ρ by linarith)

/-- **Uniqueness for the first-event equation.** Two measurable functions with values in `[0, 1]`
which solve `φ r = E[z; r < S] + E[p φ(r - S)² + 1 - p; S ≤ r]` for `r ≥ 0`, with `S` exponential,
agree on `[0, ∞)`. -/
private theorem eq_of_firstEvent {ρ p z : ℝ} (hρ : 0 < ρ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φ ψ : ℝ → ℝ} (hφm : Measurable φ) (hψm : Measurable ψ)
    (hφ : ∀ r, 0 ≤ r → φ r ∈ Icc (0 : ℝ) 1) (hψ : ∀ r, 0 ≤ r → ψ r ∈ Icc (0 : ℝ) 1)
    (hφe : ∀ r, 0 ≤ r → φ r =
      ∫ s, (if r < s then z else p * φ (r - s) ^ 2 + (1 - p)) ∂expMeasure ρ)
    (hψe : ∀ r, 0 ≤ r → ψ r =
      ∫ s, (if r < s then z else p * ψ (r - s) ^ 2 + (1 - p)) ∂expMeasure ρ)
    {r : ℝ} (hr : 0 ≤ r) : φ r = ψ r := by
  have := isProbabilityMeasure_expMeasure hρ
  have hint : ∀ {χ : ℝ → ℝ}, Measurable χ → (∀ r, 0 ≤ r → χ r ∈ Icc (0 : ℝ) 1) → ∀ r,
      Integrable (fun s => if r < s then z else p * χ (r - s) ^ 2 + (1 - p)) (expMeasure ρ) := by
    intro χ hχm hχ r
    refine Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const (((hχm.comp (measurable_const.sub measurable_id)).pow_const 2).const_mul p
        |>.add_const _)).aestronglyMeasurable (|z| + 1) (ae_of_all _ fun s => ?_)
    split_ifs with h
    · rw [Real.norm_eq_abs]
      linarith
    · have h1 := hχ (r - s) (by linarith)
      have h2 : χ (r - s) ^ 2 ≤ 1 := pow_le_one₀ h1.1 h1.2
      have h3 : 0 ≤ χ (r - s) ^ 2 := by positivity
      rw [Real.norm_of_nonneg (by nlinarith)]
      nlinarith [abs_nonneg z]
  have key : ∀ (n : ℕ) (r : ℝ), 0 ≤ r →
      |φ r - ψ r| ≤ (1 / 2) ^ n * exp (3 * ρ * r) := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have h1 := hφ r hr
      have h2 := hψ r hr
      have h3 : 1 ≤ exp (3 * ρ * r) := one_le_exp (by positivity)
      rw [pow_zero, one_mul, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    | succ n ih =>
      intro r hr
      rw [hφe r hr, hψe r hr, ← integral_sub (hint hφm hφ r) (hint hψm hψ r)]
      calc |∫ s, ((if r < s then z else p * φ (r - s) ^ 2 + (1 - p)) -
              (if r < s then z else p * ψ (r - s) ^ 2 + (1 - p))) ∂expMeasure ρ|
          ≤ ∫ s, 2 * (1 / 2) ^ n * exp (3 * ρ * r) * exp (-(3 * ρ * s)) ∂expMeasure ρ := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le
              ((integrable_exp_neg_expMeasure hρ (by positivity)).const_mul _)
              (ae_of_all _ fun s => ?_)
            rw [Real.norm_eq_abs]
            split_ifs with h
            · rw [sub_self, abs_zero]
              positivity
            · have hrs : 0 ≤ r - s := by linarith
              have h1 := hφ _ hrs
              have h2 := hψ _ hrs
              have h3 := ih _ hrs
              have he : exp (3 * ρ * (r - s)) = exp (3 * ρ * r) * exp (-(3 * ρ * s)) := by
                rw [← exp_add]
                ring_nf
              rw [he] at h3
              have h4 : |p * φ (r - s) ^ 2 + (1 - p) - (p * ψ (r - s) ^ 2 + (1 - p))| =
                  p * (φ (r - s) + ψ (r - s)) * |φ (r - s) - ψ (r - s)| := by
                rw [show p * φ (r - s) ^ 2 + (1 - p) - (p * ψ (r - s) ^ 2 + (1 - p)) =
                    p * (φ (r - s) + ψ (r - s)) * (φ (r - s) - ψ (r - s)) by ring, abs_mul,
                  abs_of_nonneg (mul_nonneg hp0 (add_nonneg h1.1 h2.1))]
              rw [h4]
              have h5 : p * (φ (r - s) + ψ (r - s)) ≤ 2 := by
                nlinarith [h1.1, h1.2, h2.1, h2.2]
              calc p * (φ (r - s) + ψ (r - s)) * |φ (r - s) - ψ (r - s)|
                  ≤ 2 * ((1 / 2) ^ n * (exp (3 * ρ * r) * exp (-(3 * ρ * s)))) :=
                    mul_le_mul h5 h3 (abs_nonneg _) zero_le_two
                _ = _ := by ring
        _ = (1 / 2) ^ (n + 1) * exp (3 * ρ * r) := by
            rw [integral_const_mul, integral_exp_neg_expMeasure hρ (by positivity)]
            have : ρ / (ρ + 3 * ρ) = 1 / 4 := by
              field_simp
              norm_num
            rw [this, pow_succ]
            ring
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * exp (3 * ρ * r)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (exp (3 * ρ * r))
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hlim fun n => key n r hr))

/-- **Kendall's generating function** of the size at age `r` of a clone with birth rate `1` and
death rate `1 - l`. -/
private noncomputable def kendall (l z r : ℝ) : ℝ :=
  1 - l * (1 - z) * exp (l * r) / ((1 - z) * (exp (l * r) - 1) + l)

private theorem kendall_denom_pos {l z r : ℝ} (hl : 0 < l) (hz : z ≤ 1) (hr : 0 ≤ r) :
    0 < (1 - z) * (exp (l * r) - 1) + l := by
  have h : 1 ≤ exp (l * r) := one_le_exp (by positivity)
  have := mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 h)
  linarith

private theorem kendall_zero {l : ℝ} (hl : 0 < l) (z : ℝ) : kendall l z 0 = z := by
  unfold kendall
  simp only [mul_zero, exp_zero, sub_self, zero_add, mul_one]
  field_simp
  ring

private theorem kendall_mem_Icc {l z r : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hr : 0 ≤ r) : kendall l z r ∈ Icc (0 : ℝ) 1 := by
  have hD := kendall_denom_pos hl hz1 hr
  have h : 1 ≤ exp (l * r) := one_le_exp (by positivity)
  unfold kendall
  constructor
  · rw [sub_nonneg, div_le_one hD]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hl1)) (sub_nonneg.2 h),
      mul_nonneg hl.le hz0]
  · rw [sub_le_self_iff]
    exact div_nonneg (mul_nonneg (mul_nonneg hl.le (sub_nonneg.2 hz1)) (exp_pos _).le) hD.le

private theorem hasDerivAt_kendall {l z r : ℝ} (hl : 0 < l) (hz : z ≤ 1) (hr : 0 ≤ r) :
    HasDerivAt (kendall l z)
      (kendall l z r ^ 2 - (1 + (1 - l)) * kendall l z r + (1 - l)) r := by
  have hD := (kendall_denom_pos hl hz hr).ne'
  have hE : HasDerivAt (fun r => exp (l * r)) (exp (l * r) * l) r := by
    simpa using ((hasDerivAt_id r).const_mul l).exp
  refine HasDerivAt.congr_deriv (f := kendall l z) (((hE.const_mul (l * (1 - z))).div
    (((hE.sub_const 1).const_mul (1 - z)).add_const l) hD).const_sub 1) ?_
  unfold kendall
  field_simp
  ring

private theorem continuousOn_kendall {l z : ℝ} (hl : 0 < l) (hz : z ≤ 1) :
    ContinuousOn (kendall l z) (Ici 0) := fun _ hr =>
  (hasDerivAt_kendall hl hz hr).continuousAt.continuousWithinAt

/-- Kendall's generating function solves the first-event equation. -/
private theorem kendall_eq {l z r : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hz1 : z ≤ 1) (hr : 0 ≤ r) :
    kendall l z r = ∫ s, (if r < s then z else 1 / (1 + (1 - l)) * kendall l z (r - s) ^ 2 +
      (1 - 1 / (1 + (1 - l)))) ∂expMeasure (1 + (1 - l)) := by
  set ρ : ℝ := 1 + (1 - l) with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  set f : ℝ → ℝ := fun s => ρ * exp (-(ρ * s)) *
    (if r < s then z else 1 / ρ * kendall l z (r - s) ^ 2 + (1 - 1 / ρ)) with hf
  have hleft : ∀ s ∈ uIcc 0 r, HasDerivAt (fun s => -(exp (-(ρ * s)) * kendall l z (r - s)))
      (exp (-(ρ * s)) * (kendall l z (r - s) ^ 2 + (1 - l))) s := by
    intro s hs
    rw [uIcc_of_le hr] at hs
    have h1 : HasDerivAt (fun s => exp (-(ρ * s))) (exp (-(ρ * s)) * -ρ) s := by
      simpa using ((hasDerivAt_id s).const_mul ρ).neg.exp
    have h2 := (hasDerivAt_kendall hl hz1 (sub_nonneg.2 hs.2)).comp_const_sub r s
    refine (h1.mul h2).neg.congr_deriv ?_
    rw [hρ]
    ring
  have hcont : ContinuousOn (fun s => exp (-(ρ * s)) * (kendall l z (r - s) ^ 2 + (1 - l)))
      (uIcc 0 r) := by
    rw [uIcc_of_le hr]
    exact (by fun_prop : Continuous fun s => exp (-(ρ * s))).continuousOn.mul
      ((((continuousOn_kendall hl hz1).comp (s := Icc 0 r) (f := fun s => r - s) (by fun_prop)
        fun s hs => sub_nonneg.2 hs.2).pow 2).add continuousOn_const)
  have hleft' : EqOn f (fun s => exp (-(ρ * s)) * (kendall l z (r - s) ^ 2 + (1 - l)))
      (uIcc 0 r) := by
    intro s hs
    rw [uIcc_of_le hr] at hs
    simp only [hf, not_lt.2 hs.2, ↓reduceIte]
    field_simp
    rw [hρ]
    ring
  have hright : EqOn f (fun s => z * ρ * exp (-ρ * s)) (Ioi r) := by
    intro s hs
    simp only [hf, mem_Ioi.1 hs, ↓reduceIte, neg_mul]
    ring
  have hi1 : IntervalIntegrable f volume 0 r :=
    (hcont.congr hleft').intervalIntegrable
  have hi2 : IntegrableOn f (Ioi r) :=
    IntegrableOn.congr_fun (Integrable.const_mul (exp_neg_integrableOn_Ioi r hρ0) (z * ρ))
      hright.symm measurableSet_Ioi
  rw [integral_expMeasure_eq_setIntegral hρ0, ← intervalIntegral.integral_interval_add_Ioi' hi1 hi2,
    intervalIntegral.integral_congr hleft', setIntegral_congr_fun measurableSet_Ioi hright,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hleft hcont.intervalIntegrable,
    integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  simp only [sub_self, kendall_zero hl, mul_zero, neg_zero, exp_zero, sub_zero, one_mul, neg_mul]
  field_simp
  ring

private theorem powCount_le_one {z : ℝ≥0∞} (hz : z ≤ 1) (n : ℕ∞) : powCount z n ≤ 1 :=
  ite_le_one zero_le_one (pow_le_one' hz _)

/-- The generating function of the one-founder tree is Kendall's. -/
private theorem cloneGen_eq_kendall {l z r : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) (hr : 0 ≤ r) :
    cloneGen 1 (1 - l) (ENNReal.ofReal z) r = ENNReal.ofReal (kendall l z r) := by
  have hρ : 0 < 1 + (1 - l) := by linarith
  have hp0 : 0 ≤ 1 / (1 + (1 - l)) := by positivity
  have hp1 : 1 / (1 + (1 - l)) ≤ 1 := (div_le_one hρ).2 (by linarith)
  set G := cloneGen 1 (1 - l) (ENNReal.ofReal z) with hG
  have hGm : Measurable G := measurable_cloneGen _ _ _
  have hG1 : ∀ r, G r ≤ 1 := fun r =>
    (lintegral_mono fun ω => powCount_le_one (ENNReal.ofReal_le_one.2 hz1) _).trans (by simp)
  have hGt : ∀ r, G r ≠ ⊤ := fun r => ((hG1 r).trans_lt ENNReal.one_lt_top).ne
  have hkm : Measurable (kendall l z) := by unfold kendall; fun_prop
  have hstep : ∀ r s, (if r < s then ENNReal.ofReal z else ENNReal.ofReal (1 / (1 + (1 - l))) *
      G (r - s) ^ 2 + ENNReal.ofReal (1 - 1 / (1 + (1 - l)))).toReal =
      if r < s then z else 1 / (1 + (1 - l)) * (G (r - s)).toReal ^ 2 +
        (1 - 1 / (1 + (1 - l))) := by
    intro r s
    split_ifs
    · exact ENNReal.toReal_ofReal hz0
    · rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top (hGt _))) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.2 hp1)]
  have hGe : ∀ r, 0 ≤ r → (G r).toReal = ∫ s, (if r < s then z else
      1 / (1 + (1 - l)) * (G (r - s)).toReal ^ 2 + (1 - 1 / (1 + (1 - l))))
        ∂expMeasure (1 + (1 - l)) := by
    intro r hr
    have hm : Measurable fun s => if r < s then ENNReal.ofReal z else
        ENNReal.ofReal (1 / (1 + (1 - l))) * G (r - s) ^ 2 +
          ENNReal.ofReal (1 - 1 / (1 + (1 - l))) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        (((hGm.comp (f := fun s : ℝ => r - s) (by fun_prop)).pow_const 2).const_mul _
          |>.add_const _)
    rw [hG, cloneGen_eq zero_le_one (sub_nonneg.2 hl1) hρ _ hr, ← hG,
      ← integral_toReal hm.aemeasurable (ae_of_all _ fun s => ?_)]
    · exact integral_congr_ae (ae_of_all _ fun s => hstep r s)
    · split_ifs
      · exact ENNReal.ofReal_lt_top
      · exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.pow_lt_top (hGt _).lt_top), ENNReal.ofReal_lt_top⟩
  have h := eq_of_firstEvent hρ hp0 hp1 (z := z) hGm.ennreal_toReal hkm
    (fun r _ => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using hG1 r)⟩) (fun r hr => kendall_mem_Icc hl hl1 hz0 hz1 hr) hGe
    (fun r hr => kendall_eq hl hl1 hz1 hr) hr
  rw [← h, ENNReal.ofReal_toReal (hGt r)]

/-- The one-founder tree has almost surely finitely many cells alive at age `r`. -/
private theorem ae_encard_living_ne_top {l r : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hr : 0 ≤ r) :
    ∀ᵐ ω ∂noiseLaw 0, (living 1 (1 - l) r ω).encard ≠ ⊤ := by
  have hm : MeasurableSet {ω : Noise | (living 1 (1 - l) r ω).encard ≠ ⊤} :=
    ((measurable_encard_living 1 (1 - l)).comp measurable_prodMk_left)
      (MeasurableSet.of_discrete (s := {n : ℕ∞ | n ≠ ⊤}))
  have hle : ∀ z ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (kendall l z r) ≤
      noiseLaw 0 {ω : Noise | (living 1 (1 - l) r ω).encard ≠ ⊤} := by
    intro z hz
    rw [← cloneGen_eq_kendall hl hl1 hz.1 hz.2 hr, ← lintegral_indicator_one hm]
    refine lintegral_mono fun ω => ?_
    by_cases h : (living 1 (1 - l) r ω).encard = ⊤
    · simp [powCount, h]
    · simpa [Set.indicator, h] using powCount_le_one (ENNReal.ofReal_le_one.2 hz.2) _
  have h1 := hle 1 ⟨zero_le_one, le_rfl⟩
  have hk : kendall l 1 r = 1 := by simp [kendall]
  rw [hk, ENNReal.ofReal_one] at h1
  exact (prob_compl_eq_zero_iff hm).2 (le_antisymm prob_le_one h1)

/-! ### Arrivals of the unit-rate Poisson process -/

/-- The `j`-th arrival time `e 0 + ⋯ + e (j - 1)`. -/
private noncomputable abbrev arrival (j : ℕ) (e : ℕ → ℝ) : ℝ :=
  PoissonProcess.arrivalTime (fun k (e : ℕ → ℝ) => e k) j e

/-- The number of arrivals by time `T`. -/
private noncomputable abbrev arrivalCount (T : ℝ≥0) (e : ℕ → ℝ) : ℕ :=
  PoissonProcess.count (fun k (e : ℕ → ℝ) => e k) T e

private instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

private theorem hasLaw_gap (k : ℕ) :
    HasLaw (fun e : ℕ → ℝ => e k) (expMeasure ((1 : ℝ≥0) : ℝ)) arrivalLaw :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) k).hasLaw

private theorem iIndepFun_gap : iIndepFun (fun k (e : ℕ → ℝ) => e k) arrivalLaw :=
  iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

private theorem measurable_arrival (j : ℕ) : Measurable (arrival j) := by
  unfold arrival PoissonProcess.arrivalTime
  fun_prop

private theorem measurable_arrivalCount (T : ℝ≥0) : Measurable (arrivalCount T) :=
  measurable_ncard.comp (measurable_set_iff.2 fun n => measurableSet_setOfPred.1
    (measurableSet_le (measurable_arrival (n + 1)) measurable_const))

/-- **Product functional of the arrivals.** For continuous `g ≥ 0` the product of `g` over the
arrival times in `[0, T]` has mean `exp (∫_0^T g - T)`. -/
private theorem lintegral_prod_arrival {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (T : ℝ≥0) :
    ∫⁻ e, ∏ j ∈ Finset.range (arrivalCount T e), ENNReal.ofReal (g (arrival (j + 1) e))
      ∂arrivalLaw = ENNReal.ofReal (exp ((∫ x in (0 : ℝ)..T, g x) - T)) := by
  set A := ∫ x in (0 : ℝ)..T, g x with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg T.coe_nonneg fun x _ => hg0 x
  have hms : ∀ n, MeasurableSet {e | arrivalCount T e = n} := fun n =>
    measurable_arrivalCount T (measurableSet_singleton n)
  have hU : ⋃ n, {e | arrivalCount T e = n} = univ := by
    ext e
    simp
  have hterm : ∀ n, ∫⁻ e in {e | arrivalCount T e = n}, ∏ j ∈ Finset.range (arrivalCount T e),
      ENNReal.ofReal (g (arrival (j + 1) e)) ∂arrivalLaw =
        ENNReal.ofReal (exp (-T) * (A ^ n / n.factorial)) := by
    intro n
    have h := PoissonProcess.setLIntegral_prod_arrivalTime one_pos hasLaw_gap iIndepFun_gap
      hg hg0 T n
    simp only [NNReal.coe_one, one_mul, one_pow, mul_one] at h
    rw [← mul_div_assoc, ← h]
    refine setLIntegral_congr_fun (hms n) fun e he => ?_
    rw [mem_ofPred_eq] at he
    simp only [he]
    exact (Fin.prod_univ_eq_prod_range (fun j => ENNReal.ofReal (g (arrival (j + 1) e))) n).symm
  have hdisj : Pairwise (Function.onFun Disjoint fun n => {e | arrivalCount T e = n}) := by
    intro m n hmn
    exact Set.disjoint_left.2 fun e hm hn => hmn (hm.symm.trans hn)
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hms hdisj]
  simp_rw [hterm]
  have hs : HasSum (fun n : ℕ => exp (-T) * (A ^ n / n.factorial)) (exp (-T) * exp A) := by
    refine HasSum.mul_left _ ?_
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp A
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq,
    ← exp_add]
  ring_nf

/-! ### Almost sure behaviour of the arrivals -/

/-- Almost surely the arrival times are positive, `S_n / n → 1` and `S_n → ∞`. -/
private theorem ae_arrival :
    ∀ᵐ e ∂arrivalLaw, (∀ k, 0 < e k) ∧ Tendsto (fun n : ℕ => arrival n e / n) atTop (𝓝 1) ∧
      Tendsto (fun n => arrival n e) atTop atTop := by
  have hm : ∫ e : ℕ → ℝ, e 0 ∂arrivalLaw = 1 := by
    simpa [integral_id_expMeasure] using (hasLaw_gap 0).integral_comp
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
  have hlln := strong_law_ae_real (fun k (e : ℕ → ℝ) => e k)
    ((hasLaw_gap 0).integrable_comp (f := id) (by simpa using integrable_id_expMeasure one_pos))
    (fun i j hij => iIndepFun_gap.indepFun hij)
    (fun i => (hasLaw_gap i).identDistrib (hasLaw_gap 0))
  filter_upwards [PoissonProcess.ae_interarrival_pos one_pos hasLaw_gap, hlln] with e hpos hlim
  rw [hm] at hlim
  refine ⟨hpos, hlim, ?_⟩
  refine (Tendsto.pos_mul_atTop one_pos hlim tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')

private theorem arrival_succ_pos {e : ℕ → ℝ} (he : ∀ k, 0 < e k) (j : ℕ) : 0 < arrival (j + 1) e :=
  Finset.sum_pos (fun k _ => he k) Finset.nonempty_range_add_one

private theorem lt_arrivalCount_iff {e : ℕ → ℝ} (he : ∀ k, 0 < e k)
    (hlim : Tendsto (fun n => arrival n e) atTop atTop) (T : ℝ≥0) (j : ℕ) :
    j < arrivalCount T e ↔ arrival (j + 1) e ≤ T := by
  rw [← not_lt, ← PoissonProcess.count_lt_iff_lt_arrivalTime _ e (fun k => (he k).le) hlim T,
    Nat.lt_succ_iff, not_le]

private theorem tendsto_arrivalCount {e : ℕ → ℝ} (he : ∀ k, 0 < e k)
    (hlim : Tendsto (fun n => arrival n e) atTop atTop) :
    Tendsto (fun n : ℕ => arrivalCount n e) atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (arrival (j + 1) e)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ((lt_arrivalCount_iff he hlim n j).2 (hN.trans ?_)).le
  exact_mod_cast hn

/-! ### Laplace transform of the founder sum -/

/-- For `0 < α < 1` the founder points are almost surely summable. -/
private theorem summable_founderPoint {C α : ℝ} (hC : 0 < C) (hα0 : 0 < α) (hα1 : α < 1)
    {e : ℕ → ℝ} (he : ∀ k, 0 < e k) (hlim : Tendsto (fun n : ℕ => arrival n e / n) atTop (𝓝 1)) :
    Summable (founderPoint C α e) := by
  have hp : 1 < 1 / α := (one_lt_div hα0).2 hα1
  have hs : Summable fun j : ℕ => (2 * C) ^ (1 / α) * ((j + 1 : ℕ) : ℝ) ^ (-(1 / α)) :=
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  have h1 := (hlim.comp (tendsto_add_atTop_nat 1)).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [h1] with j hj
  have hS := arrival_succ_pos he j
  have hj0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  simp only [Function.comp_apply] at hj
  rw [lt_div_iff₀ hj0] at hj
  unfold founderPoint
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_pos hS hC).le _), Real.rpow_neg hj0.le,
    ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hj0.le, Real.rpow_neg (div_pos hS hC).le,
    ← Real.inv_rpow (div_pos hS hC).le, inv_div]
  refine Real.rpow_le_rpow (div_pos hC hS).le ?_ (by positivity)
  rw [div_le_div_iff₀ hS hj0]
  nlinarith

/-- `min 1 (c x^{-p})` is integrable on `(0, ∞)` for `p > 1`. -/
private theorem integrableOn_min_one_rpow {c p : ℝ} (hc : 0 ≤ c) (hp : 1 < p) :
    IntegrableOn (fun x : ℝ => min 1 (c * x ^ (-p))) (Ioi 0) := by
  have hm : Measurable fun x : ℝ => min 1 (c * x ^ (-p)) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := 1) (by simp) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (le_min zero_le_one
      (mul_nonneg hc (Real.rpow_nonneg hx.1.le _)))]
    exact min_le_left _ _
  · refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1)
      one_pos).const_mul c) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (le_min zero_le_one
      (mul_nonneg hc (Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.1 hx).le) _)))]
    exact min_le_right _ _

/-- The factor `e^{-θ (x / C)^{-p}}` of an arrival at `x > 0`, extended by `0` to `x ≤ 0`. -/
private noncomputable def founderFactor (C p θ x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else exp (-(θ * (x / C) ^ (-p)))

private theorem founderFactor_of_pos (C p θ : ℝ) {x : ℝ} (hx : 0 < x) :
    founderFactor C p θ x = exp (-(θ * (x / C) ^ (-p))) := ite_eq_right hx.not_ge

private theorem founderFactor_nonneg (C p θ x : ℝ) : 0 ≤ founderFactor C p θ x := by
  unfold founderFactor
  split_ifs
  · exact le_rfl
  · exact (exp_pos _).le

private theorem continuous_founderFactor {C p θ : ℝ} (hC : 0 < C) (hp : 0 < p) (hθ : 0 < θ) :
    Continuous (founderFactor C p θ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (ite_eq_left (mem_Iio.1 hy).le).symm
  · have h0 : founderFactor C p θ 0 = 0 := ite_eq_left le_rfl
    rw [ContinuousAt, h0]
    refine squeeze_zero (g := fun y => (|y| / C) ^ p / θ) (founderFactor_nonneg C p θ)
      (fun y => ?_) ?_
    · unfold founderFactor
      split_ifs with hy
      · positivity
      · have hy' := not_le.1 hy
        have hu : 0 < θ * (y / C) ^ (-p) := by positivity
        rw [abs_of_pos hy', exp_neg]
        calc (exp (θ * (y / C) ^ (-p)))⁻¹ ≤ (θ * (y / C) ^ (-p))⁻¹ :=
              inv_anti₀ hu ((lt_add_one _).le.trans (add_one_le_exp _))
          _ = (y / C) ^ p / θ := by
              rw [Real.rpow_neg (by positivity), mul_inv, inv_inv]
              field_simp
    · have hc : Continuous fun y : ℝ => (|y| / C) ^ p / θ :=
        ((Real.continuous_rpow_const hp.le).comp (by fun_prop)).div_const θ
      simpa [hp.ne'] using hc.tendsto 0
  · have hc : ContinuousAt (fun y : ℝ => exp (-(θ * (y / C) ^ (-p)))) x :=
      ((((continuousAt_id.div_const C).rpow_const (Or.inl (div_pos hx hC).ne')).const_mul
        θ).neg).rexp
    refine hc.congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (founderFactor_of_pos C p θ hy).symm

private theorem integrableOn_one_sub_exp_rpow {C p θ : ℝ} (hC : 0 < C) (hp : 1 < p)
    (hθ : 0 < θ) :
    IntegrableOn (fun x : ℝ => 1 - exp (-(θ * (x / C) ^ (-p)))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_min_one_rpow (c := θ * C ^ p) (by positivity) hp)
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  have h0 : 0 ≤ θ * (x / C) ^ (-p) := by positivity
  have he : θ * C ^ p * x ^ (-p) = θ * (x / C) ^ (-p) := by
    rw [Real.div_rpow hx'.le hC.le, Real.rpow_neg hC.le]
    field_simp
  rw [he, Real.norm_of_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 h0)))]
  exact le_min (sub_le_self _ (exp_pos _).le)
    (by linarith [one_sub_le_exp_neg (θ * (x / C) ^ (-p))])

/-- The product of the factors of the arrivals by time `n`. -/
private noncomputable def founderProd (C p θ : ℝ) (n : ℕ) (e : ℕ → ℝ) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range (arrivalCount n e), ENNReal.ofReal (founderFactor C p θ (arrival (j + 1) e))

private theorem measurable_prod_range {f : ℝ → ℝ≥0∞} (hf : Measurable f) {N : (ℕ → ℝ) → ℕ}
    (hN : Measurable N) :
    Measurable fun e => ∏ j ∈ Finset.range (N e), f (arrival (j + 1) e) := by
  have hG : ∀ m, Measurable fun e => ∏ j ∈ Finset.range m, f (arrival (j + 1) e) := fun m =>
    Finset.measurable_fun_prod _ fun j _ => hf.comp (measurable_arrival (j + 1))
  exact (measurable_from_prod_countable_right (f := fun x : ℕ × (ℕ → ℝ) =>
    ∏ j ∈ Finset.range x.1, f (arrival (j + 1) x.2)) hG).comp (hN.prodMk measurable_id)

private theorem measurable_founderProd {C p θ : ℝ} (hC : 0 < C) (hp : 0 < p) (hθ : 0 < θ) (n : ℕ) :
    Measurable (founderProd C p θ n) :=
  measurable_prod_range (continuous_founderFactor hC hp hθ).measurable.ennreal_ofReal
    (measurable_arrivalCount n)

private theorem founderProd_eq (C α θ : ℝ) {e : ℕ → ℝ} (he : ∀ k, 0 < e k) (n : ℕ) :
    founderProd C (1 / α) θ n e = ENNReal.ofReal
      (exp (-(θ * ∑ j ∈ Finset.range (arrivalCount n e), founderPoint C α e j))) := by
  unfold founderProd
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => founderFactor_nonneg _ _ _ _, Finset.mul_sum,
    ← Finset.sum_neg_distrib, exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun j _ => founderFactor_of_pos C _ θ (arrival_succ_pos he j)

private theorem lintegral_founderProd {C p θ : ℝ} (hC : 0 < C) (hp : 0 < p) (hθ : 0 < θ) (n : ℕ) :
    ∫⁻ e, founderProd C p θ n e ∂arrivalLaw = ENNReal.ofReal
      (exp (-∫ x in (0 : ℝ)..n, (1 - exp (-(θ * (x / C) ^ (-p)))))) := by
  have hgc := continuous_founderFactor hC hp hθ
  have h := lintegral_prod_arrival hgc (founderFactor_nonneg C p θ) (n : ℝ≥0)
  rw [NNReal.coe_natCast] at h
  refine h.trans ?_
  congr 2
  have hcongr : ∫ x in (0 : ℝ)..n, (1 - exp (-(θ * (x / C) ^ (-p)))) =
      ∫ x in (0 : ℝ)..n, (1 - founderFactor C p θ x) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le n.cast_nonneg] at hx
    rw [founderFactor_of_pos C p θ hx.1]
  rw [hcongr, intervalIntegral.integral_sub (by simp) (hgc.intervalIntegrable _ _),
    intervalIntegral.integral_const]
  simp

/-- **Laplace transform of the founder sum.** For `0 < C`, `0 < α < 1` and `0 < θ`, the sum `V` of
the founder points has `E e^{-θ V} = exp (-∫_0^∞ (1 - e^{-θ (x / C)^{-1/α}}) dx)`. -/
private theorem lintegral_exp_neg_founderSum {C α θ : ℝ} (hC : 0 < C) (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) :
    ∫⁻ e, ENNReal.ofReal (exp (-(θ * founderSum C α e))) ∂arrivalLaw =
      ENNReal.ofReal (exp (-∫ x in Ioi (0 : ℝ), (1 - exp (-(θ * (x / C) ^ (-(1 / α))))))) := by
  have hp : 1 < 1 / α := (one_lt_div hα0).2 hα1
  have hp0 : 0 < 1 / α := one_pos.trans hp
  have h1 : Tendsto (fun n => ∫⁻ e, founderProd C (1 / α) θ n e ∂arrivalLaw) atTop
      (𝓝 (∫⁻ e, ENNReal.ofReal (exp (-(θ * founderSum C α e))) ∂arrivalLaw)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (measurable_founderProd hC hp0 hθ) (fun n => ?_) (by simp) ?_
    · filter_upwards [ae_arrival] with e he
      rw [founderProd_eq C α θ he.1 n, ENNReal.ofReal_le_one, exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hθ.le (Finset.sum_nonneg fun j _ =>
        Real.rpow_nonneg (div_pos (arrival_succ_pos he.1 j) hC).le _)
    · filter_upwards [ae_arrival] with e he
      simp only [founderProd_eq C α θ he.1]
      have h3 := (summable_founderPoint hC hα0 hα1 he.1 he.2.1).hasSum.tendsto_sum_nat.comp
        (tendsto_arrivalCount he.1 he.2.2)
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_exp.tendsto _).comp
        (h3.const_mul θ).neg)
  refine tendsto_nhds_unique h1 ?_
  simp_rw [lintegral_founderProd hC hp0 hθ]
  exact (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_exp.tendsto _).comp
    (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_one_sub_exp_rpow hC hp hθ)
      tendsto_natCast_atTop_atTop).neg)

/-! ### The exponent of the limit -/

private theorem expMeasure_Iic {θ : ℝ} (hθ : 0 < θ) {v : ℝ} (hv : 0 ≤ v) :
    expMeasure θ (Iic v) = ENNReal.ofReal (1 - exp (-(θ * v))) := by
  have := isProbabilityMeasure_expMeasure hθ
  rw [← measureReal_le_of_hasLaw_expMeasure hθ HasLaw.id hv, ofReal_measureReal]
  rfl

private theorem ae_expMeasure_pos {θ : ℝ} (hθ : 0 < θ) : ∀ᵐ y ∂expMeasure θ, 0 < y := by
  rw [ae_iff]
  simpa [Iic] using expMeasure_Iic hθ (le_refl (0 : ℝ))

private theorem le_div_rpow_neg_iff {C α x y : ℝ} (hC : 0 < C) (hα : 0 < α) (hx : 0 < x)
    (hy : 0 < y) : y ≤ (x / C) ^ (-(1 / α)) ↔ x ≤ C * y ^ (-α) := by
  have hxC : 0 < x / C := div_pos hx hC
  rw [Real.rpow_neg hxC.le, le_inv_comm₀ hy (Real.rpow_pos_of_pos hxC _),
    ← Real.le_rpow_inv_iff_of_pos hxC.le (inv_pos.2 hy).le (by positivity), one_div, inv_inv,
    Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, div_le_iff₀ hC, mul_comm]

/-- The founder exponent as an integral against an exponential law. -/
private theorem lintegral_one_sub_exp_rpow {C α θ : ℝ} (hC : 0 < C) (hα : 0 < α) (hθ : 0 < θ) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 - exp (-(θ * (x / C) ^ (-(1 / α))))) =
      ∫⁻ y, ENNReal.ofReal (C * y ^ (-α)) ∂expMeasure θ := by
  have := isProbabilityMeasure_expMeasure hθ
  let S : Set (ℝ × ℝ) := {q | q.2 ≤ (q.1 / C) ^ (-(1 / α))}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 - exp (-(θ * (x / C) ^ (-(1 / α)))))
      = ∫⁻ x in Ioi (0 : ℝ), expMeasure θ (Prod.mk x ⁻¹' S) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        exact (expMeasure_Iic hθ (Real.rpow_nonneg (div_pos hx hC).le _)).symm
    _ = ∫⁻ y, (volume.restrict (Ioi (0 : ℝ))) ((fun x => (x, y)) ⁻¹' S) ∂expMeasure θ := by
        rw [← Measure.prod_apply hS, Measure.prod_apply_symm hS]
    _ = ∫⁻ y, ENNReal.ofReal (C * y ^ (-α)) ∂expMeasure θ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_expMeasure_pos hθ] with y hy
        have hset : (fun x => (x, y)) ⁻¹' S ∩ Ioi 0 = Ioc 0 (C * y ^ (-α)) := by
          ext x
          simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioc, S, mem_ofPred_eq]
          rw [and_comm]
          exact and_congr_right fun hx => le_div_rpow_neg_iff hC hα hx hy
        rw [Measure.restrict_apply (measurable_prodMk_right hS), hset, Real.volume_Ioc, sub_zero]

/-- The clone exponent as an integral against an exponential law. -/
private theorem lintegral_clone_exponent {l B α θ : ℝ} (hl : 0 < l) (hB : 0 < B) (hα : 0 < α)
    (hθ : 0 < θ) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (l * θ / (θ + l * (x / B) ^ (1 / α))) =
      ∫⁻ y, ENNReal.ofReal (l * (l ^ (-α) * B * Gamma (α + 1)) * y ^ (-α)) ∂expMeasure θ := by
  have := isProbabilityMeasure_expMeasure hθ
  let K : ℝ → ℝ → ℝ≥0∞ := fun x y => ENNReal.ofReal (l * exp (-(l * (x / B) ^ (1 / α) * y)))
  have hK : Measurable (Function.uncurry K) := by
    unfold Function.uncurry K
    fun_prop
  calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (l * θ / (θ + l * (x / B) ^ (1 / α)))
      = ∫⁻ x in Ioi (0 : ℝ), (∫⁻ y, K x y ∂expMeasure θ) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hc : 0 ≤ l * (x / B) ^ (1 / α) :=
          mul_nonneg hl.le (Real.rpow_nonneg (div_pos hx hB).le _)
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrable_exp_neg_expMeasure hθ hc).const_mul l)
          (ae_of_all _ fun y => by positivity), integral_const_mul,
          integral_exp_neg_expMeasure hθ hc, mul_div_assoc]
    _ = ∫⁻ y, (∫⁻ x in Ioi (0 : ℝ), K x y) ∂expMeasure θ :=
        lintegral_lintegral_swap hK.aemeasurable
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_expMeasure_pos hθ] with y hy
        have hp : 0 < 1 / α := by positivity
        have hb : 0 < l * y * B ^ (-(1 / α)) := by positivity
        have hval := integral_exp_neg_mul_rpow hp hb
        have hcongr : ∀ x ∈ Ioi (0 : ℝ), exp (-(l * (x / B) ^ (1 / α) * y)) =
            exp (-(l * y * B ^ (-(1 / α))) * x ^ (1 / α)) := by
          intro x hx
          rw [Real.div_rpow (mem_Ioi.1 hx).le hB.le, Real.rpow_neg hB.le]
          congr 1
          ring
        have hint : IntegrableOn (fun x => exp (-(l * (x / B) ^ (1 / α) * y))) (Ioi 0) := by
          refine Integrable.of_integral_ne_zero ?_
          rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hval]
          have := Gamma_pos_of_pos (show 0 < 1 / (1 / α) + 1 by positivity)
          positivity
        simp only [K]
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul l)
          (ae_of_all _ fun x => by positivity), integral_const_mul,
          setIntegral_congr_fun measurableSet_Ioi hcongr, hval]
        congr 1
        rw [one_div_one_div, show -1 / (1 / α) = -α by field_simp, Real.mul_rpow (by positivity)
          (by positivity), Real.mul_rpow hl.le hy.le, ← Real.rpow_mul hB.le,
          show -(1 / α) * -α = 1 by field_simp, Real.rpow_one]
        ring

/-- The limit of the exponent of the type-1 population is the exponent of the founder sum with
scale `c_α V₀`. -/
private theorem integral_clone_exponent {l₀ l₁ V₀ θ : ℝ} (hl₀ : 0 < l₀) (hl₁ : 0 < l₁)
    (hV₀ : 0 < V₀) (hθ : 0 < θ) :
    ∫ x in Ioi (0 : ℝ), l₁ * θ / (θ + l₁ * (x / (l₀ / l₁ * V₀)) ^ (1 / (l₀ / l₁))) =
      ∫ x in Ioi (0 : ℝ),
        (1 - exp (-(θ * (x / (founderTailConst l₀ l₁ * V₀)) ^ (-(1 / (l₀ / l₁)))))) := by
  have hα : 0 < l₀ / l₁ := div_pos hl₀ hl₁
  have hΓ := Gamma_pos_of_pos hα
  have hC : 0 < founderTailConst l₀ l₁ * V₀ := by unfold founderTailConst; positivity
  have hconst : l₁ * (l₁ ^ (-(l₀ / l₁)) * (l₀ / l₁ * V₀) * Gamma (l₀ / l₁ + 1)) =
      founderTailConst l₀ l₁ * V₀ := by
    rw [Gamma_add_one hα.ne', founderTailConst]
    field_simp
  have h := (lintegral_clone_exponent hl₁ (mul_pos hα hV₀) hα hθ).trans
    ((congrArg (fun c : ℝ => ∫⁻ y, ENNReal.ofReal (c * y ^ (-(l₀ / l₁))) ∂expMeasure θ)
      hconst).trans (lintegral_one_sub_exp_rpow hC hα hθ).symm)
  rw [integral_eq_lintegral_of_nonneg_ae ?_ (by fun_prop : Measurable _).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae ?_ (by fun_prop : Measurable _).aestronglyMeasurable, h]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have := Real.rpow_nonneg (div_pos (mem_Ioi.1 hx) hC).le (-(1 / (l₀ / l₁)))
    simp only [Pi.zero_apply, sub_nonneg, exp_le_one_iff, neg_nonpos]
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have := Real.rpow_nonneg (div_pos (mem_Ioi.1 hx) (mul_pos hα hV₀)).le (1 / (l₀ / l₁))
    simp only [Pi.zero_apply]
    positivity

/-! ### The exponent at a finite time -/

/-- `1 - F` for Kendall's generating function `F` at `1 - w`, in terms of `q = e^{-l r}`. -/
private noncomputable def cloneRatio (l w q : ℝ) : ℝ := l * w / (w * (1 - q) + l * q)

private theorem cloneRatio_denom_pos {l w q : ℝ} (hl : 0 < l) (hw : 0 < w) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : 0 < w * (1 - q) + l * q := by
  rcases hq1.lt_or_eq with h | rfl
  · have := mul_pos hw (sub_pos.2 h)
    have := mul_nonneg hl.le hq0
    linarith
  · simpa using hl

private theorem cloneRatio_nonneg {l w q : ℝ} (hl : 0 < l) (hw : 0 < w) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : 0 ≤ cloneRatio l w q :=
  div_nonneg (mul_pos hl hw).le (cloneRatio_denom_pos hl hw hq0 hq1).le

private theorem cloneRatio_le_one {l w q : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hw : 0 < w)
    (hw1 : w ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : cloneRatio l w q ≤ 1 := by
  rw [cloneRatio, div_le_one (cloneRatio_denom_pos hl hw hq0 hq1)]
  nlinarith [mul_nonneg (mul_nonneg hw.le (sub_nonneg.2 hl1)) (sub_nonneg.2 hq1),
    mul_nonneg (mul_nonneg hl.le hq0) (sub_nonneg.2 hw1)]

private theorem cloneRatio_le_div {l w q : ℝ} (hl : 0 < l) (hw : 0 < w) (hq0 : 0 < q)
    (hq1 : q ≤ 1) : cloneRatio l w q ≤ w / q := by
  rw [cloneRatio, div_le_div_iff₀ (cloneRatio_denom_pos hl hw hq0.le hq1) hq0]
  nlinarith [mul_nonneg (mul_nonneg hw.le hw.le) (sub_nonneg.2 hq1)]

/-- As `q → 0`, `cloneRatio l (1 - e^{-m q}) q → l m / (m + l)`. -/
private theorem tendsto_cloneRatio {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    Tendsto (fun q => cloneRatio l (1 - exp (-(m * q))) q) (𝓝[>] 0) (𝓝 (l * m / (m + l))) := by
  have hd : HasDerivAt (fun q : ℝ => 1 - exp (-(m * q))) m 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul m).neg.exp).const_sub 1
    simpa using this
  have hs : Tendsto (fun q : ℝ => (1 - exp (-(m * q))) / q) (𝓝[>] 0) (𝓝 m) := by
    refine ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono _ fun q hq => (mem_Ioi.1 hq).ne')).congr fun q => ?_
    simp [slope_def_field]
  have hq : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (hs.const_mul l).div ((hs.mul (hq.const_sub 1)).add_const l)
    (by simp only [sub_zero, mul_one]; positivity)
  rw [sub_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : q ≠ 0 := (mem_Ioi.1 hq).ne'
  simp only [Pi.div_apply, cloneRatio]
  field_simp

/-- **Limit of the exponent.** With `w_T = 1 - e^{-θ (T / B)^{-p}}`, the integral of
`cloneRatio l w_T ((x / T)^p)` over `[0, T]` tends to `∫_0^∞ l θ / (θ + l (x / B)^p) dx` as
`T → ∞`. -/
private theorem tendsto_exponent {l p B θ : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hp : 1 < p)
    (hB : 0 < B) (hθ : 0 < θ) :
    Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..T,
        cloneRatio l (1 - exp (-(θ * (T / B) ^ (-p)))) ((x / T) ^ p)) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), l * θ / (θ + l * (x / B) ^ p))) := by
  have hp0 : 0 < p := one_pos.trans hp
  -- in terms of `m = θ (x / B)^{-p}` and `q = (x / T)^p` one has `θ (T / B)^{-p} = m q`
  have hmq : ∀ {x T : ℝ}, 0 < x → 0 < T →
      θ * (T / B) ^ (-p) = θ * (x / B) ^ (-p) * (x / T) ^ p := by
    intro x T hx hT
    rw [Real.div_rpow hT.le hB.le, Real.div_rpow hx.le hB.le, Real.div_rpow hx.le hT.le,
      Real.rpow_neg hT.le, Real.rpow_neg hx.le]
    have := Real.rpow_pos_of_pos hx p
    field_simp
  let F : ℝ → ℝ → ℝ := fun T x => (Ioc 0 T).indicator
    (fun x => cloneRatio l (1 - exp (-(θ * (T / B) ^ (-p)))) ((x / T) ^ p)) x
  have hF : ∀ᶠ T : ℝ in atTop, ∫ x in Ioi (0 : ℝ), F T x = ∫ x in (0 : ℝ)..T,
      cloneRatio l (1 - exp (-(θ * (T / B) ^ (-p)))) ((x / T) ^ p) := by
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
      intervalIntegral.integral_of_le hT]
  refine Tendsto.congr' hF (tendsto_integral_filter_of_dominated_convergence
    (fun x => min 1 (θ * B ^ p * x ^ (-p))) ?_ ?_
    (integrableOn_min_one_rpow (by positivity) hp) ?_)
  · refine Eventually.of_forall fun T => Measurable.aestronglyMeasurable ?_
    refine Measurable.indicator ?_ measurableSet_Ioc
    unfold cloneRatio
    fun_prop
  · filter_upwards [eventually_gt_atTop 0] with T hT
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have hbound : 0 ≤ min 1 (θ * B ^ p * x ^ (-p)) := le_min zero_le_one (by positivity)
    by_cases hxT : x ∈ Ioc 0 T
    · have hq0 : 0 < (x / T) ^ p := by positivity
      have hq1 : (x / T) ^ p ≤ 1 :=
        Real.rpow_le_one (by positivity) ((div_le_one hT).2 hxT.2) hp0.le
      have hu : 0 < θ * (T / B) ^ (-p) := by positivity
      have hw0 : 0 < 1 - exp (-(θ * (T / B) ^ (-p))) :=
        sub_pos.2 (exp_lt_one_iff.2 (neg_lt_zero.2 hu))
      have hw1 : 1 - exp (-(θ * (T / B) ^ (-p))) ≤ 1 := sub_le_self _ (exp_pos _).le
      simp only [F, indicator_of_mem hxT]
      rw [Real.norm_of_nonneg (cloneRatio_nonneg hl hw0 hq0.le hq1)]
      refine le_min (cloneRatio_le_one hl hl1 hw0 hw1 hq0.le hq1)
        ((cloneRatio_le_div hl hw0 hq0 hq1).trans ?_)
      rw [div_le_iff₀ hq0]
      have h1 := one_sub_le_exp_neg (θ * (T / B) ^ (-p))
      have h2 := hmq hx0 hT
      have h3 : θ * B ^ p * x ^ (-p) = θ * (x / B) ^ (-p) := by
        rw [Real.div_rpow hx0.le hB.le, Real.rpow_neg hB.le]
        field_simp
      rw [h3, ← h2]
      linarith
    · simp only [F, indicator_of_notMem hxT, norm_zero]
      exact hbound
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have hm : 0 < θ * (x / B) ^ (-p) := by positivity
    have hq : Tendsto (fun T : ℝ => (x / T) ^ p) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Tendsto (fun T : ℝ => x / T) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa [hp0.ne'] using h1.rpow_const (Or.inr hp0.le)
      · filter_upwards [eventually_gt_atTop 0] with T hT
        exact Real.rpow_pos_of_pos (div_pos hx0 hT) _
    have hlim := (tendsto_cloneRatio hl hm).comp hq
    have hval : l * (θ * (x / B) ^ (-p)) / (θ * (x / B) ^ (-p) + l) =
        l * θ / (θ + l * (x / B) ^ p) := by
      have := Real.rpow_pos_of_pos (div_pos hx0 hB) p
      rw [Real.rpow_neg (div_pos hx0 hB).le]
      field_simp
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop x] with T hT
    simp only [F, Function.comp_apply, indicator_of_mem (show x ∈ Ioc 0 T from ⟨hx0, hT⟩)]
    rw [← hmq hx0 (hx0.trans_le hT)]

/-! ### The two-type model at a finite time -/

private theorem measurable_popSize (b d : ℝ) :
    Measurable fun x : ℝ × Noise => popSize 1 b d x.1 x.2 :=
  (Measurable.of_discrete (f := ENat.toNat)).comp (measurable_encard_living b d)

/-- The Laplace transform of the size of one clone is Kendall's generating function at `e^{-θ}`. -/
private theorem lintegral_exp_neg_popSize {l θ r : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hθ : 0 ≤ θ)
    (hr : 0 ≤ r) :
    ∫⁻ ω, ENNReal.ofReal (exp (-(θ * (popSize 1 1 (1 - l) r ω : ℝ)))) ∂noiseLaw 0 =
      ENNReal.ofReal (kendall l (exp (-θ)) r) := by
  rw [← cloneGen_eq_kendall hl hl1 (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 hθ)) hr]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_encard_living_ne_top hl hl1 hr] with ω hω
  simp only [powCount, hω, ↓reduceIte]
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
  change ENNReal.ofReal (exp (-(θ * ((living 1 (1 - l) r ω).encard.toNat : ℝ)))) = _
  congr 2
  ring

/-- The arrival times up to `horizon l₀ u₁ V₀ t` are those of the families founded by time `t`. -/
private noncomputable def horizon (l₀ u₁ V₀ t : ℝ) : ℝ := u₁ * V₀ * exp (l₀ * t) / l₀

private theorem horizon_pos {l₀ u₁ V₀ : ℝ} (hl₀ : 0 < l₀) (hu₁ : 0 < u₁) (hV₀ : 0 < V₀) (t : ℝ) :
    0 < horizon l₀ u₁ V₀ t := div_pos (mul_pos (mul_pos hu₁ hV₀) (exp_pos _)) hl₀

private theorem mutationTime_le_iff {l₀ u₁ V₀ : ℝ} (hl₀ : 0 < l₀) (hu₁ : 0 < u₁) (hV₀ : 0 < V₀)
    {e : ℕ → ℝ} {i : ℕ} (hS : 0 < arrival (i + 1) e) (t : ℝ) :
    mutationTime l₀ u₁ V₀ e i ≤ t ↔ arrival (i + 1) e ≤ horizon l₀ u₁ V₀ t := by
  have huV : 0 < u₁ * V₀ := mul_pos hu₁ hV₀
  unfold mutationTime horizon
  rw [inv_mul_le_iff₀ hl₀, Real.log_le_iff_le_exp (div_pos (mul_pos hl₀ hS) huV),
    div_le_iff₀ huV, le_div_iff₀ hl₀, mul_comm l₀ (arrival (i + 1) e), mul_comm (exp (l₀ * t))]

/-- The factor `e^{-l₁ a}` for the age `a` at time `t` of the family founded at an arrival. -/
private theorem exp_neg_age {l₀ l₁ u₁ V₀ : ℝ} (hl₀ : 0 < l₀) (hl₁ : 0 < l₁) (hu₁ : 0 < u₁)
    (hV₀ : 0 < V₀) {e : ℕ → ℝ} {i : ℕ} (hS : 0 < arrival (i + 1) e) (t : ℝ) :
    exp (-(l₁ * (t - mutationTime l₀ u₁ V₀ e i))) =
      (arrival (i + 1) e / horizon l₀ u₁ V₀ t) ^ (1 / (l₀ / l₁)) := by
  have huV : 0 < u₁ * V₀ := mul_pos hu₁ hV₀
  have hq : 0 < l₀ * arrival (i + 1) e / (u₁ * V₀) := div_pos (mul_pos hl₀ hS) huV
  have h : arrival (i + 1) e / horizon l₀ u₁ V₀ t =
      l₀ * arrival (i + 1) e / (u₁ * V₀) * exp (-(l₀ * t)) := by
    unfold horizon
    rw [exp_neg]
    field_simp
  rw [h, Real.rpow_def_of_pos (mul_pos hq (exp_pos _)), Real.log_mul hq.ne' (exp_pos _).ne',
    Real.log_exp]
  congr 1
  unfold mutationTime
  field_simp
  ring

/-- The scaling factor `e^{-l₁ (t - s_{1/2})}` in terms of the arrival clock. -/
private theorem exp_neg_shift {l₀ l₁ u₁ V₀ : ℝ} (hl₀ : 0 < l₀) (hl₁ : 0 < l₁) (hu₁ : 0 < u₁)
    (hV₀ : 0 < V₀) (t : ℝ) :
    exp (-(l₁ * (t - medianSuccessTime l₀ l₁ u₁))) =
      (horizon l₀ u₁ V₀ t / (l₀ / l₁ * V₀)) ^ (-(1 / (l₀ / l₁))) := by
  have hq : 0 < l₀ ^ 2 / (u₁ * l₁) := by positivity
  have h : horizon l₀ u₁ V₀ t / (l₀ / l₁ * V₀) = (l₀ ^ 2 / (u₁ * l₁))⁻¹ * exp (l₀ * t) := by
    unfold horizon
    field_simp
  rw [h, Real.rpow_def_of_pos (mul_pos (inv_pos.2 hq) (exp_pos _)),
    Real.log_mul (inv_pos.2 hq).ne' (exp_pos _).ne', Real.log_exp, Real.log_inv]
  congr 1
  unfold medianSuccessTime
  field_simp
  ring

/-- Kendall's generating function in terms of `cloneRatio`. -/
private theorem kendall_eq_cloneRatio (l z r : ℝ) :
    kendall l z r = 1 - cloneRatio l (1 - z) (exp (-(l * r))) := by
  have hE := (exp_pos (l * r)).ne'
  unfold kendall cloneRatio
  rw [exp_neg]
  congr 1
  rw [show (1 - z) * (1 - (exp (l * r))⁻¹) + l * (exp (l * r))⁻¹ =
    ((1 - z) * (exp (l * r) - 1) + l) / exp (l * r) by field_simp, div_div_eq_mul_div]

/-- The factor of an arrival at `x` in the conditional Laplace transform, extended continuously to
all real `x`. -/
private noncomputable def cloneFactor (l w p T x : ℝ) : ℝ :=
  1 - cloneRatio l w (min (max x 0 / T) 1 ^ p)

private theorem clip_mem_Icc {p T : ℝ} (hp : 0 < p) (hT : 0 < T) (x : ℝ) :
    min (max x 0 / T) 1 ^ p ∈ Icc (0 : ℝ) 1 := by
  have h : 0 ≤ min (max x 0 / T) 1 := le_min (div_nonneg (le_max_right _ _) hT.le) zero_le_one
  exact ⟨Real.rpow_nonneg h _, Real.rpow_le_one h (min_le_right _ _) hp.le⟩

private theorem continuous_cloneFactor {l w p T : ℝ} (hl : 0 < l) (hw : 0 < w) (hp : 0 < p)
    (hT : 0 < T) : Continuous (cloneFactor l w p T) := by
  have hq : Continuous fun x : ℝ => min (max x 0 / T) 1 ^ p :=
    (by fun_prop : Continuous fun x : ℝ => min (max x 0 / T) 1).rpow_const fun _ => Or.inr hp.le
  unfold cloneFactor cloneRatio
  refine continuous_const.sub (continuous_const.div (by fun_prop) fun x => ?_)
  exact (cloneRatio_denom_pos hl hw (clip_mem_Icc hp hT x).1 (clip_mem_Icc hp hT x).2).ne'

private theorem cloneFactor_nonneg {l w p T : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hw : 0 < w)
    (hw1 : w ≤ 1) (hp : 0 < p) (hT : 0 < T) (x : ℝ) : 0 ≤ cloneFactor l w p T x :=
  sub_nonneg.2 (cloneRatio_le_one hl hl1 hw hw1 (clip_mem_Icc hp hT x).1 (clip_mem_Icc hp hT x).2)

private theorem cloneFactor_of_mem {l w p T x : ℝ} (hx : x ∈ Ioc 0 T) :
    cloneFactor l w p T x = 1 - cloneRatio l w ((x / T) ^ p) := by
  unfold cloneFactor
  rw [max_eq_left hx.1.le, min_eq_left ((div_le_one (hx.1.trans_le hx.2)).2 hx.2)]

private theorem measurable_typeOneSize (l₀ l₁ u₁ V₀ t : ℝ) :
    Measurable (typeOneSize l₀ l₁ u₁ V₀ t) := by
  refine Measurable.tsum fun i => ?_
  have h : Measurable fun p : (ℕ → ℝ) × (ℕ → Noise) => arrival (i + 1) p.1 :=
    (measurable_arrival (i + 1)).comp measurable_fst
  have hs : Measurable fun p : (ℕ → ℝ) × (ℕ → Noise) => mutationTime l₀ u₁ V₀ p.1 i :=
    ((h.const_mul l₀).div_const (u₁ * V₀)).log.const_mul l₀⁻¹
  exact Measurable.ite (measurableSet_le hs measurable_const)
    ((Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp ((measurable_popSize 1 (1 - l₁)).comp
      ((measurable_const.sub hs).prodMk ((measurable_pi_apply i).comp measurable_snd))))
    measurable_const

private theorem measurable_founderSum (C α : ℝ) : Measurable (founderSum C α) :=
  Measurable.tsum fun j => ((measurable_arrival (j + 1)).div_const C).pow_const _

private theorem measurable_exp_neg_popSize (b d θ r : ℝ) :
    Measurable fun ω : Noise => ENNReal.ofReal (exp (-(θ * (popSize 1 b d r ω : ℝ)))) := by
  have h : Measurable fun ω : Noise => popSize 1 b d r ω :=
    (measurable_popSize b d).comp measurable_prodMk_left
  exact (Measurable.of_discrete (f := fun n : ℕ => ENNReal.ofReal (exp (-(θ * (n : ℝ)))))).comp h

/-- The integral of a product of functions of distinct coordinates of an i.i.d. sequence. -/
private theorem lintegral_prod_range_infinitePi {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {X : ℕ → A → ℝ≥0∞} (hX : ∀ j, Measurable (X j)) (n : ℕ) :
    ∫⁻ ω, ∏ j ∈ Finset.range n, X j (ω j) ∂(Measure.infinitePi fun _ : ℕ => μ) =
      ∏ j ∈ Finset.range n, ∫⁻ x, X j x ∂μ := by
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n)
    (fun j (ω : ℕ → A) => X j (ω j)) (iIndepFun_infinitePi hX) fun j =>
      (hX j).comp (measurable_pi_apply j)).trans ?_
  exact Finset.prod_congr rfl fun j _ =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).lintegral_comp (hX j)

/-- Laplace transform of the type-1 population given the founding times, when exactly the first
`n` families are founded by time `t`. -/
private theorem lintegral_exp_neg_typeOneSize_of_arrival {l₀ l₁ u₁ V₀ θ : ℝ} (hl₀ : 0 < l₀)
    (hl₁ : 0 < l₁) (hl₁1 : l₁ ≤ 1) (hu₁ : 0 < u₁) (hV₀ : 0 < V₀) (hθ : 0 < θ) (t : ℝ)
    {e : ℕ → ℝ} (he : ∀ k, 0 < e k) {n : ℕ}
    (hn : ∀ j, j < n ↔ arrival (j + 1) e ≤ horizon l₀ u₁ V₀ t) :
    ∫⁻ ω, ENNReal.ofReal (exp (-(θ * typeOneSize l₀ l₁ u₁ V₀ t (e, ω))))
        ∂(Measure.infinitePi fun _ : ℕ => noiseLaw 0) =
      ∏ j ∈ Finset.range n, ENNReal.ofReal (cloneFactor l₁ (1 - exp (-θ)) (1 / (l₀ / l₁))
        (horizon l₀ u₁ V₀ t) (arrival (j + 1) e)) := by
  let s : ℕ → ℝ := mutationTime l₀ u₁ V₀ e
  have hmem : ∀ j, s j ≤ t ↔ j ∈ Finset.range n := fun j =>
    (mutationTime_le_iff hl₀ hu₁ hV₀ (arrival_succ_pos he j) t).trans
      ((hn j).symm.trans Finset.mem_range.symm)
  have hsum : ∀ ω : ℕ → Noise, typeOneSize l₀ l₁ u₁ V₀ t (e, ω) =
      ∑ j ∈ Finset.range n, (popSize 1 1 (1 - l₁) (t - s j) (ω j) : ℝ) := by
    intro ω
    unfold typeOneSize
    rw [tsum_eq_sum (s := Finset.range n) fun j hj => ite_eq_right (mt (hmem j).1 hj)]
    exact Finset.sum_congr rfl fun j hj => ite_eq_left ((hmem j).2 hj)
  let X : ℕ → Noise → ℝ≥0∞ := fun j x =>
    ENNReal.ofReal (exp (-(θ * (popSize 1 1 (1 - l₁) (t - s j) x : ℝ))))
  have hX : ∀ j, Measurable (X j) := fun j => measurable_exp_neg_popSize _ _ _ _
  have hprod : ∀ ω : ℕ → Noise, ENNReal.ofReal (exp (-(θ * typeOneSize l₀ l₁ u₁ V₀ t (e, ω)))) =
      ∏ j ∈ Finset.range n, X j (ω j) := by
    intro ω
    rw [hsum, Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun j _ => (exp_pos _).le]
  rw [lintegral_congr hprod, lintegral_prod_range_infinitePi (noiseLaw 0) hX]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hS : arrival (j + 1) e ∈ Ioc 0 (horizon l₀ u₁ V₀ t) :=
    ⟨arrival_succ_pos he j, (hn j).1 (Finset.mem_range.1 hj)⟩
  rw [lintegral_exp_neg_popSize hl₁ hl₁1 hθ.le (sub_nonneg.2 ((hmem j).2 hj)),
    kendall_eq_cloneRatio, cloneFactor_of_mem hS, exp_neg_age hl₀ hl₁ hu₁ hV₀ hS.1]

/-- **Laplace transform of the type-1 population at time `t`.** With `T = horizon l₀ u₁ V₀ t` and
`α = l₀ / l₁`, `E e^{-θ Z₁*(t)} = exp (-∫_0^T cloneRatio l₁ (1 - e^{-θ}) ((x / T)^{1/α}) dx)`. -/
private theorem lintegral_exp_neg_typeOneSize {l₀ l₁ u₁ V₀ θ : ℝ} (hl₀ : 0 < l₀) (hl₁ : 0 < l₁)
    (hl₁1 : l₁ ≤ 1) (hu₁ : 0 < u₁) (hV₀ : 0 < V₀) (hθ : 0 < θ) (t : ℝ) :
    ∫⁻ p, ENNReal.ofReal (exp (-(θ * typeOneSize l₀ l₁ u₁ V₀ t p))) ∂twoTypeLaw =
      ENNReal.ofReal (exp (-∫ x in (0 : ℝ)..horizon l₀ u₁ V₀ t,
        cloneRatio l₁ (1 - exp (-θ)) ((x / horizon l₀ u₁ V₀ t) ^ (1 / (l₀ / l₁))))) := by
  have hT0 := horizon_pos hl₀ hu₁ hV₀ t
  have hw0 : 0 < 1 - exp (-θ) := sub_pos.2 (exp_lt_one_iff.2 (neg_lt_zero.2 hθ))
  have hw1 : 1 - exp (-θ) ≤ 1 := sub_le_self _ (exp_pos _).le
  have hp : 0 < 1 / (l₀ / l₁) := by positivity
  have hc := continuous_cloneFactor hl₁ hw0 hp hT0
  have hT := Real.coe_toNNReal _ hT0.le
  have hm : Measurable fun p => ENNReal.ofReal (exp (-(θ * typeOneSize l₀ l₁ u₁ V₀ t p))) :=
    ((measurable_typeOneSize l₀ l₁ u₁ V₀ t).const_mul θ).neg.exp.ennreal_ofReal
  have hae : ∀ᵐ e ∂arrivalLaw, ∫⁻ ω, ENNReal.ofReal (exp (-(θ * typeOneSize l₀ l₁ u₁ V₀ t (e, ω))))
      ∂(Measure.infinitePi fun _ : ℕ => noiseLaw 0) =
        ∏ j ∈ Finset.range (arrivalCount (horizon l₀ u₁ V₀ t).toNNReal e),
          ENNReal.ofReal (cloneFactor l₁ (1 - exp (-θ)) (1 / (l₀ / l₁)) (horizon l₀ u₁ V₀ t)
            (arrival (j + 1) e)) := by
    filter_upwards [ae_arrival] with e he
    refine lintegral_exp_neg_typeOneSize_of_arrival hl₀ hl₁ hl₁1 hu₁ hV₀ hθ t he.1 fun j => ?_
    rw [lt_arrivalCount_iff he.1 he.2.2, hT]
  have hcongr : ∫ x in (0 : ℝ)..horizon l₀ u₁ V₀ t,
      cloneRatio l₁ (1 - exp (-θ)) ((x / horizon l₀ u₁ V₀ t) ^ (1 / (l₀ / l₁))) =
        ∫ x in (0 : ℝ)..horizon l₀ u₁ V₀ t,
          (1 - cloneFactor l₁ (1 - exp (-θ)) (1 / (l₀ / l₁)) (horizon l₀ u₁ V₀ t) x) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le hT0.le] at hx
    rw [cloneFactor_of_mem hx, sub_sub_cancel]
  rw [twoTypeLaw, lintegral_prod _ hm.aemeasurable, lintegral_congr_ae hae,
    lintegral_prod_arrival hc (cloneFactor_nonneg hl₁ hl₁1 hw0 hw1 hp hT0), hT, hcongr,
    intervalIntegral.integral_sub (by simp) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, neg_sub]

/-- **Limit of the type-1 population (Theorem 1).** Let `0 < l₀ < l₁ ≤ 1`, `0 < u₁` and
`0 < V₀`, let `s_{1/2} = medianSuccessTime l₀ l₁ u₁` and `α = l₀ / l₁`. Under `twoTypeLaw`, the
scaled type-1 population `e^{-l₁ (t - s_{1/2})} Z₁*(t)` (`typeOneSize l₀ l₁ u₁ V₀ t`) converges
in distribution, as `t → ∞`, to `founderSum (c_α V₀) α` under `arrivalLaw`, the sum of the points
of a Poisson process on `(0, ∞)` with `ρ̄(x, ∞) = c_α V₀ x^{-α}`, where
`c_α = founderTailConst l₀ l₁ = α l₀ l₁^{-α} Γ(α)` does not involve `u₁`: for every bounded
continuous `g : ℝ → ℝ` the expectations of `g` converge. The value `V₀` is fixed, so the
statement is the one conditional on `V₀`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Limit theorems,
Theorem 1, Eq. (3) and the display after Theorem 1. -/
public theorem tendsto_typeOneSize {l₀ l₁ u₁ V₀ : ℝ} (hl₀ : 0 < l₀) (hl : l₀ < l₁)
    (hl₁ : l₁ ≤ 1) (hu₁ : 0 < u₁) (hV₀ : 0 < V₀) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun t => ∫ p, g (exp (-(l₁ * (t - medianSuccessTime l₀ l₁ u₁))) *
        typeOneSize l₀ l₁ u₁ V₀ t p) ∂twoTypeLaw) atTop
      (𝓝 (∫ e, g (founderSum (founderTailConst l₀ l₁ * V₀) (l₀ / l₁) e) ∂arrivalLaw)) := by
  have hl₁0 : 0 < l₁ := hl₀.trans hl
  have hα0 : 0 < l₀ / l₁ := div_pos hl₀ hl₁0
  have hα1 : l₀ / l₁ < 1 := (div_lt_one hl₁0).2 hl
  have hC : 0 < founderTailConst l₀ l₁ * V₀ := by
    have := Gamma_pos_of_pos hα0
    unfold founderTailConst
    positivity
  have hB : 0 < l₀ / l₁ * V₀ := mul_pos hα0 hV₀
  have hZ0 : ∀ t p, 0 ≤ typeOneSize l₀ l₁ u₁ V₀ t p := fun t p => tsum_nonneg fun i => by
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  have hZm := measurable_typeOneSize l₀ l₁ u₁ V₀
  have hYm := measurable_founderSum (founderTailConst l₀ l₁ * V₀) (l₀ / l₁)
  refine tendsto_integral_of_tendsto_laplace (fun t => ((hZm t).const_mul _).aemeasurable)
    (fun t => ae_of_all _ fun p => mul_nonneg (exp_pos _).le (hZ0 t p)) hYm.aemeasurable ?_
    (fun θ hθ => ?_) g
  · filter_upwards [ae_arrival] with e he
    exact tsum_nonneg fun j => Real.rpow_nonneg (div_pos (arrival_succ_pos he.1 j) hC).le _
  have h1 : ∀ t, ∫ p, exp (-(θ * (exp (-(l₁ * (t - medianSuccessTime l₀ l₁ u₁))) *
      typeOneSize l₀ l₁ u₁ V₀ t p))) ∂twoTypeLaw =
        exp (-∫ x in (0 : ℝ)..horizon l₀ u₁ V₀ t, cloneRatio l₁
          (1 - exp (-(θ * (horizon l₀ u₁ V₀ t / (l₀ / l₁ * V₀)) ^ (-(1 / (l₀ / l₁))))))
            ((x / horizon l₀ u₁ V₀ t) ^ (1 / (l₀ / l₁)))) := by
    intro t
    have hθ' : 0 < θ * (horizon l₀ u₁ V₀ t / (l₀ / l₁ * V₀)) ^ (-(1 / (l₀ / l₁))) :=
      mul_pos hθ (Real.rpow_pos_of_pos (div_pos (horizon_pos hl₀ hu₁ hV₀ t) hB) _)
    have hm : Measurable fun p => exp (-(θ * (exp (-(l₁ * (t - medianSuccessTime l₀ l₁ u₁))) *
        typeOneSize l₀ l₁ u₁ V₀ t p))) := (((hZm t).const_mul _).const_mul θ).neg.exp
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => (exp_pos _).le)
      hm.aestronglyMeasurable]
    simp_rw [← mul_assoc, exp_neg_shift hl₀ hl₁0 hu₁ hV₀ t]
    rw [lintegral_exp_neg_typeOneSize hl₀ hl₁0 hl₁ hu₁ hV₀ hθ' t,
      ENNReal.toReal_ofReal (exp_pos _).le]
  have h2 : ∫ e, exp (-(θ * founderSum (founderTailConst l₀ l₁ * V₀) (l₀ / l₁) e)) ∂arrivalLaw =
      exp (-∫ x in Ioi (0 : ℝ), l₁ * θ / (θ + l₁ * (x / (l₀ / l₁ * V₀)) ^ (1 / (l₀ / l₁)))) := by
    have hm : Measurable fun e =>
        exp (-(θ * founderSum (founderTailConst l₀ l₁ * V₀) (l₀ / l₁) e)) :=
      (hYm.const_mul θ).neg.exp
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun e => (exp_pos _).le)
      hm.aestronglyMeasurable, lintegral_exp_neg_founderSum hC hα0 hα1 hθ,
      ENNReal.toReal_ofReal (exp_pos _).le, integral_clone_exponent hl₀ hl₁0 hV₀ hθ]
  have hH : Tendsto (horizon l₀ u₁ V₀) atTop atTop :=
    ((tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hl₀)).const_mul_atTop
      (mul_pos hu₁ hV₀)).atTop_div_const hl₀
  simp_rw [h1]
  rw [h2]
  exact (continuous_exp.tendsto _).comp
    ((tendsto_exponent hl₁0 hl₁ ((one_lt_div hα0).2 hα1) hB hθ).comp hH).neg

end WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted
