/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NutrientEnergyEvolution.LowerBound
import MathlibExt.Probability.Moments.CorrelationCauchySchwarz
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A one-sided chain estimate for energy paths

Choose one regular time on each grid cell, controlling the error from replacing the field
by a continuous path. A supporting inequality at those times telescopes up to the final
time, which need not be a regular time. This compares the energy there with energies
arbitrarily close to the initial time.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Chain

open MeasureTheory Set Topology Filter Metric Neumann Kernel Step Compactness
open Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Uniform
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

variable {T : ℝ}

/-- For an integrable real function on `(a,b]` with `a < b`, select a time satisfying a given
almost everywhere property with function value no larger than its cell average. -/
theorem select_time {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc a b))
    {P : ℝ → Prop} (hp : ∀ᵐ t ∂volume.restrict (Ioc a b), P t) :
    ∃ t ∈ Ioc a b, P t ∧ (b - a) * f t ≤ ∫ r in Ioc a b, f r := by
  have hμ : volume.restrict (Ioc a b) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  have h := hp.and (ae_restrict_mem measurableSet_Ioc)
  obtain ⟨t, ht, he⟩ := exists_notMem_null_le_average hμ hf (ae_iff.1 h)
  have h' : P t ∧ t ∈ Ioc a b := not_not.mp ht
  rw [setAverage_eq, Real.volume_real_Ioc, max_eq_left (sub_nonneg.2 hab.le), smul_eq_mul] at he
  exact ⟨t, h'.2, h'.1, (le_inv_mul_iff₀ (sub_pos.2 hab)).1 he⟩

/-- For `f` integrable on `(0,T]` and `0 ≤ a ≤ b ≤ T`, `setIntegral_union` gives the
integral over `(a,b]` as the difference of the primitives from zero. -/
theorem difference {f : ℝ → ℝ} (hf : Integrable f (time T)) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ T) :
    (∫ r in Ioc a b, f r) = (∫ r in Ioc 0 b, f r) - ∫ r in Ioc 0 a, f r := by
  have hj : IntegrableOn f (Ioc 0 T) := hf
  have h := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hj.mono_set (Ioc_subset_Ioc_right (hab.trans hb))) (hj.mono_set (Ioc_subset_Ioc ha hb))
  rw [Ioc_union_Ioc_eq_Ioc ha hab] at h
  rw [h, add_sub_cancel_left]

private theorem chain_grid {R A B : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    (ha : MonotoneOn A (Icc 0 T))
    (h : ∀ a b, 0 ≤ a → a < b → b ≤ T → b - a < δ → ∃ s ∈ Ioc a b,
      ∀ t ∈ Icc s T, t - s ≤ 2 * (b - a) → R s ≤ R t + (A t - A s) + (B b - B a)) :
    ∃ s ∈ Ioc 0 T, s < δ ∧ R s ≤ R T + (A T - A 0) + (B T - B 0) := by
  have lim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop T
  obtain ⟨N, hn, hε⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (lim.eventually (gt_mem_nhds hδ))).exists
  let d := T / (N : ℝ)
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have hd : 0 < d := div_pos hT hn'
  let x (n : ℕ) := (n : ℝ) * d
  have hz : x 0 = 0 := by simp [x]
  have he : x N = T := mul_div_cancel₀ _ hn'.ne'
  have hstep (n) : x (n + 1) - x n = d := by simp [x, add_mul]
  have hx (n) (h : n ≤ N) : x n ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hd.le,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) hd.le).trans_eq he⟩
  have hsel (n : ℕ) : ∃ s ∈ Icc (x n) T ∪ {T}, n < N → s ∈ Ioc (x n) (x (n+1)) ∧
      ∀ t ∈ Icc s T, t - s ≤ 2 * d → R s ≤ R t + (A t - A s) + (B (x (n+1)) - B (x n)) := by
    by_cases hi : n < N
    · obtain ⟨s, hs, hl⟩ := h _ _ (hx n hi.le).1 (sub_pos.1 ((hstep n).symm ▸ hd))
        (hx (n+1) hi).2 ((hstep n).trans_lt hε)
      rw [hstep] at hl
      exact ⟨s, Or.inl ⟨hs.1.le, hs.2.trans (hx (n+1) hi).2⟩, fun _ => ⟨hs, hl⟩⟩
    · exact ⟨T, Or.inr rfl, fun hn => (hi hn).elim⟩
  choose s hs hstep' using hsel
  have hs' (n) (h : n ≤ N) : s n ∈ Icc (x n) T := by
    rcases hs n with e | e
    · exact e
    · rw [show s n = T from e]; exact ⟨(hx n h).2, le_rfl⟩
  have hsN : s N = T := le_antisymm (hs' _ le_rfl).2 (he.symm.trans_le (hs' _ le_rfl).1)
  have hsum (n) (hi : n < N) : R (s n) + A (s n) + B (x n) ≤
      R (s (n+1)) + A (s (n+1)) + B (x (n+1)) := by
    obtain ⟨h₁, h₂⟩ := hstep' n hi
    have h₃ : s (n+1) ≤ x (n+1) + d := by
      rcases lt_or_eq_of_le (show n+1 ≤ N from hi) with h | h
      · linarith only [(hstep' _ h).1.2, hstep (n+1)]
      · rw [h, hsN, he]; exact le_add_of_nonneg_right hd.le
    have h₄ := hs' (n+1) hi
    have h₅ := h₂ (s (n+1)) ⟨h₁.2.trans h₄.1, h₄.2⟩
      (by linarith only [h₃, h₁.1, hstep n])
    linarith only [h₅]
  have hle (n) (hi : n ≤ N) : R (s 0) + A (s 0) + B (x 0) ≤ R (s n) + A (s n) + B (x n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (ih (Nat.le_of_succ_le hi)).trans (hsum _ hi)
  have hf := (hstep' 0 hn).1
  have h₀ : s 0 ∈ Ioc 0 T := ⟨hz.symm.trans_lt hf.1, (hs' _ hn.le).2⟩
  refine ⟨s 0, h₀, ?_, ?_⟩
  · have hδ' : d < δ := hε
    linarith only [hf.2, hstep 0, hz, hδ']
  · have hN := hle N le_rfl
    rw [hz, hsN, he] at hN
    linarith only [hN, ha ⟨le_rfl, hT.le⟩ (Ioc_subset_Icc_self h₀) h₀.1.le]

section Comparison

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {Y : ℝ → G} {R g : ℝ → ℝ}

/-- At almost every starting point the scalar path satisfies a one-sided comparison on
sufficiently short forward intervals. For each positive tolerance the error is bounded by that
tolerance times the integral of `g`, plus a fixed multiple of the integrated squared
oscillation of `Y` from the starting point. -/
def Comparison (T : ℝ) (R g : ℝ → ℝ) (Y : ℝ → G) : Prop :=
  ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᵐ s ∂time T,
    ∀ t ∈ Icc s T, t - s ≤ δ → R s ≤ R t + η * (∫ r in Ioc s t, g r) +
      C * ∫ r in Ioc s t, ‖Y s - Y r‖ ^ 2

/-- For `T > 0`, a one-sided comparison with integrable nonnegative cost and square-integrable
field gives, for each `ε > 0`, a time `s` in `(0,T]` with `s < ε` and `R s ≤ R T + ε`. -/
theorem comparison (hT : 0 < T) (hy : MemLp Y 2 (time T)) (hg : Integrable g (time T))
    (hp : ∀ r, 0 ≤ g r) (h : Comparison T R g Y) {ε : ℝ} (he : 0 < ε) :
    ∃ s ∈ Ioc 0 T, s < ε ∧ R s ≤ R T + ε := by
  obtain ⟨η, hη, hη'⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) (∫ r in Ioc 0 T, g r)
  obtain ⟨δ, hd, C, hc, hstep⟩ := h η hη
  obtain ⟨α, ha, ha'⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) (12 * C)
  obtain ⟨β, hb, hb'⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) (4 * C * T)
  have hy' : MemLp Y (ENNReal.ofReal (2 : ℝ)) (time T) := by norm_num; exact hy
  obtain ⟨u, hu, hm⟩ := hy'.exists_boundedContinuous_integral_rpow_sub_le (by norm_num) ha
  norm_num [Real.rpow_two] at hu hm
  let f (r) := ‖Y r - u r‖ ^ 2
  have hf : Integrable f (time T) := (hy.sub hm).norm.integrable_sq
  obtain ⟨d, hd', hd''⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (show ContinuousOn (⇑u) (Icc 0 T) from u.continuous.continuousOn))
    (√β) (Real.sqrt_pos.2 hb)
  let l := min ε (min (δ / 2) (d / 2))
  have hl : 0 < l := by unfold l; positivity
  let A (t) := η * (∫ r in Ioc 0 t, g r) + 4 * C * ((∫ r in Ioc 0 t, f r) + t * β)
  let B (t) := 8 * C * (∫ r in Ioc 0 t, f r)
  have hA : MonotoneOn A (Icc 0 T) := by
    intro a h₁ b h₂ hab
    have h₃ : 0 ≤ ∫ r in Ioc a b, g r := integral_nonneg fun r => hp r
    have h₄ : 0 ≤ ∫ r in Ioc a b, f r := integral_nonneg fun _ => sq_nonneg _
    rw [difference hg h₁.1 hab h₂.2] at h₃
    rw [difference hf h₁.1 hab h₂.2] at h₄
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_nonneg.1 h₃) hη.le)
      (mul_le_mul_of_nonneg_left (add_le_add (sub_nonneg.1 h₄)
        (mul_le_mul_of_nonneg_right hab hb.le)) (by positivity))
  suffices hsel : ∀ a b, 0 ≤ a → a < b → b ≤ T → b - a < l → ∃ s ∈ Ioc a b,
      ∀ t ∈ Icc s T, t - s ≤ 2 * (b - a) → R s ≤ R t + (A t - A s) + (B b - B a) by
    obtain ⟨s, hs, h₁, h₂⟩ := chain_grid hl hT hA hsel
    refine ⟨s, hs, h₁.trans_le (min_le_left _ _), ?_⟩
    have hu' : (∫ r in Ioc 0 T, f r) ≤ α := hu
    simp [A, B] at h₂
    linarith only [h₂, hη', hb', ha', mul_le_mul_of_nonneg_left hu' hc.le]
  intro a b h₀ hab hT' h₁
  have hs : Ioc a b ⊆ Ioc 0 T := Ioc_subset_Ioc h₀ hT'
  have hfo : IntegrableOn f (Ioc 0 T) := hf
  obtain ⟨s, hS, hₛ, hav⟩ := select_time hab (hfo.mono_set hs)
    (hstep.filter_mono (ae_mono (Measure.restrict_mono_set _ hs)))
  refine ⟨s, hS, fun t ht hτ => ?_⟩
  have hs₀ := (hs hS).1.le
  have h₁' := lt_min_iff.1 (lt_min_iff.1 h₁).2
  have h₂ := hₛ t ht (by linarith only [hτ, h₁'.1])
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs₀ ht.2
  have hfi : IntegrableOn f (Ioc s t) := hfo.mono_set hsub
  have hle : (∫ r in Ioc s t, ‖Y s - Y r‖ ^ 2) ≤
      ∫ r in Ioc s t, 4 * (f s + β + f r) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (((integrable_const _).add hfi).const_mul 4) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr' := hd'' s (Ioc_subset_Icc_self (hs hS)) r (Ioc_subset_Icc_self (hsub hr)) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hr.1, hr.2, hτ, h₁'.2])
    rw [dist_eq_norm] at hr'
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hr'.le 2).trans_eq (Real.sq_sqrt hb.le)
    have hnorm := dist_triangle (Y s) (u s) (Y r)
    have hnorm' := dist_triangle (u s) (u r) (Y r)
    rw [dist_comm (u r) (Y r)] at hnorm'
    simp only [dist_eq_norm] at hnorm hnorm'
    change ‖Y s - Y r‖ ^ 2 ≤ 4 * (f s + β + f r)
    unfold f
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans
      (add_le_add le_rfl hnorm')) 2
    linarith only [hpow, add_sq_le (a := ‖Y s - u s‖) (b := ‖u s - u r‖ + ‖Y r - u r‖),
      add_sq_le (a := ‖u s - u r‖) (b := ‖Y r - u r‖), hsq, sq_nonneg ‖Y s - u s‖]
  rw [integral_const_mul, integral_add (integrable_const _) hfi, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc, max_eq_left (sub_nonneg.2 ht.1), difference hf hs₀ ht.1 ht.2] at hle
  rw [difference hg hs₀ ht.1 ht.2] at h₂
  rw [difference hf h₀ hab.le hT'] at hav
  have h₃ := mul_le_mul_of_nonneg_right hτ (show 0 ≤ f s from sq_nonneg _)
  have h₄ : (∫ r in Ioc s t, ‖Y s - Y r‖ ^ 2) ≤
      4 * ((∫ r in Ioc 0 t, f r) - (∫ r in Ioc 0 s, f r) + (t - s) * β) +
      8 * ((∫ r in Ioc 0 b, f r) - ∫ r in Ioc 0 a, f r) := by linarith only [hle, hav, h₃]
  unfold A B
  linarith only [h₂, mul_le_mul_of_nonneg_left h₄ hc.le]

end Comparison

/-! ## Estimates for multiplication on the graph -/

variable {Ω : Set (E 3)} {p : Params} {m : Model p} {z : X p.Ω} {F : Family m T z}

private theorem mixed_power {a b : ℝ} (x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (x * y) ^ 2 ≤ a ^ 2 / b * |x| ^ 3 + b ^ 2 / a ^ 4 * y ^ 6 := by
  rcases le_total (b * y ^ 2) (a ^ 2 * |x|) with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    have e := mul_le_mul_of_nonneg_left h (sq_nonneg |x|)
    rw [sq_abs] at e
    rw [pow_succ |x| 2, sq_abs]
    linarith only [e]
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (sq_nonneg y)
    rw [mul_pow, sq_abs] at e
    linarith only [e]

/-- On a bounded connected regular `C²` domain, an almost everywhere strongly measurable
coefficient with integrable absolute third power and third moment at most `r³`, for `r > 0`,
multiplies graph values into `L²` with squared bound `C r² ‖v‖²`. -/
theorem multiplier (hΩ : IsBoundedC2Domain Ω) :
    ∃ C > (0 : ℝ), ∀ {f : E 3 → ℝ} {r : ℝ}, 0 < r →
    AEStronglyMeasurable f (volume.restrict Ω) → IntegrableOn (fun a => |f a| ^ 3) Ω →
    (∫ a in Ω, |f a| ^ 3) ≤ r ^ 3 → ∀ v : V Ω,
      MemLp (fun a => f a * value Ω v a) 2 (volume.restrict Ω) ∧
      (∫ a in Ω, (f a * value Ω v a) ^ 2) ≤ C * r ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨C, hc, h⟩ := sixth hΩ
  refine ⟨1 + C, by positivity, ?_⟩
  intro f r hr hm hi hb v
  have hg : AEStronglyMeasurable (fun a => f a * value Ω v a) (volume.restrict Ω) :=
    hm.mul (Lp.aestronglyMeasurable _)
  rw [memLp_two_iff_integrable_sq hg]
  by_cases hz : v = 0
  · subst v
    have he : (fun a => (f a * value Ω 0 a) ^ 2) =ᵐ[volume.restrict Ω] fun _ => 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with a ha
      rw [map_zero, ha]; simp
    exact ⟨(integrable_zero _ _ _).congr he.symm, by rw [integral_congr_ae he]; simp⟩
  have hp := norm_pos_iff.2 hz
  have ha := hi.const_mul (‖v‖ ^ 2 / r)
  have hc' := (h v).1.const_mul (r ^ 2 / ‖v‖ ^ 4)
  have hx (a) := mixed_power (f a) (value Ω v a) hp hr
  have hf : IntegrableOn (fun a => (f a * value Ω v a) ^ 2) Ω := by
    have hs := (show Continuous (fun r : ℝ => r ^ 2) from continuous_id.pow 2
      ).comp_aestronglyMeasurable hg
    refine (ha.add hc').mono' hs ?_
    filter_upwards with a
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx a
  refine ⟨hf, (integral_mono hf (ha.add hc') hx).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ha hc', integral_const_mul, integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left (h v).2 (by positivity))).trans_eq ?_
  field_simp

/-- For two square-integrable real functions, `CDIS.cauchy_schwarz` bounds the absolute
integral of their product by the product of the square roots of their second moments. -/
theorem pair_bound {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ a, f a * g a ∂μ| ≤ √(∫ a, f a ^ 2 ∂μ) * √(∫ a, g a ^ 2 ∂μ) := by
  have h := CDIS.cauchy_schwarz hf hg
  exact (h.1.trans h.2.1).trans_eq (Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _) _)

private theorem bounded_root {q : ℝ} (hq : p.ExistenceHypotheses q) (h : q ≤ 4 / 3) :
    ∃ C > (0 : ℝ), ∀ x, |√(p.P x)| ^ 3 ≤ C * (1 + x ^ 2) := by
  obtain ⟨C, hc, hC⟩ := hq.source_growth
  refine ⟨(√(2 * C)) ^ 3, by positivity, fun x => ?_⟩
  have he : 0 ≤ q := zero_le_one.trans hq.exponent.1
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases le_total |x| 1 with hx | hx
  · have h₁ : p.P x ≤ 2 * C := by
      linarith only [(hC x).2, mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (abs_nonneg _) hx he) hc.le]
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h₁) 3).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
  · have h₁ : p.P x ≤ 2 * C * |x| ^ (4 / 3 : ℝ) := by
      have h₁ := Real.rpow_le_rpow_of_exponent_le hx h
      have h₂ := Real.one_le_rpow hx he
      linarith only [(hC x).2, mul_le_mul_of_nonneg_left h₁ hc.le,
        mul_le_mul_of_nonneg_left h₂ hc.le]
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h₁) 3).trans ?_
    rw [Real.sqrt_mul (by positivity), mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_mul_natCast (abs_nonneg _)]
    norm_num [Real.rpow_two, sq_abs]

/-! ## Time-dependent test functionals -/

open LowerBound

/-- Integrated scalar test identity with a time-dependent functional on the graph pair.
The sign convention is that the functional is subtracted in the balance. -/
structure Law (Ω : Set (E 3)) (T : ℝ) (u : ℝ → X Ω) (A : ℝ → Fields Ω → ℝ)
    (k : ℝ → ℝ) : Prop where
  /-- Time integrability of the bound. -/
  mem : MemLp k 2 (time T)
  /-- Integrability of the evaluation at a fixed test. -/
  fixed : ∀ v, Integrable (fun t => A t v) (time T)
  /-- Boundedness and subtraction at almost every time, simultaneously for all tests. -/
  linear : ∀ᵐ t ∂time T, (∀ v, |A t v| ≤ k t * ‖v‖) ∧ ∀ v w, A t (v - w) = A t v - A t w
  /-- The integrated identity for all graph tests. -/
  balance : ∀ v t, t ∈ Icc 0 T → ⟪u t, inclusion Ω v⟫ = ⟪u 0, inclusion Ω v⟫ -
    ∫ s in Ioc 0 t, A s v

set_option maxHeartbeats 750000 in
-- The two component identities extend through the graph embedding and spatial density.
/-- On a bounded connected regular `C²` domain, smooth single-component tests suffice for the
graph law if fixed evaluations are integrable and the action respects subtraction and has a
common square-integrable bound almost everywhere in time. -/
theorem law_extend (hΩ : IsBoundedC2Domain Ω) (u : ℝ → X Ω)
    (A : ℝ → Fields Ω → ℝ) (k : ℝ → ℝ) (hk : MemLp k 2 (time T))
    (hf : ∀ v, Integrable (fun t => A t v) (time T))
    (hl : ∀ᵐ t ∂time T, (∀ v, |A t v| ≤ k t * ‖v‖) ∧ ∀ v w, A t (v - w) = A t v - A t w)
    (hb : ∀ (j : Fin 2) (ζ : E 3 → ℝ) (hζ : ContDiff ℝ ∞ ζ) t, t ∈ Icc 0 T →
      let v := test j (smooth hΩ.2.1 ⟨ζ, hζ⟩)
      ⟪u t, inclusion Ω v⟫ = ⟪u 0, inclusion Ω v⟫ - ∫ s in Ioc 0 t, A s v) :
    Law Ω T u A k := by
  refine ⟨hk, hf, hl, fun v t ht => ?_⟩
  let I (v : Fields Ω) := ∫ s in Ioc 0 t, A s v
  have hsub : time t ≤ time T := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
  have hi (v) := (hf v).mono_measure hsub
  have isub (v w) : I (v - w) = I v - I w := by
    rw [show I v - I w = _ from (integral_sub (hi v) (hi w)).symm]
    apply integral_congr_ae
    filter_upwards [hl.filter_mono (ae_mono hsub)] with s hs
    exact hs.2 v w
  have hk' := (hk.integrable (by norm_num)).mono_measure hsub
  have hc : Continuous I := by
    let C := ∫ s in Ioc 0 t, |k s|
    have hC : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
    refine (show LipschitzWith ⟨C, hC⟩ I from lipschitzWith_iff_norm_sub_le.2 ?_).continuous
    intro a b
    rw [← isub]
    refine (norm_integral_le_integral_norm _).trans ?_
    change _ ≤ (∫ s in Ioc 0 t, |k s|) * ‖a - b‖
    rw [← integral_mul_const]
    refine integral_mono_ae (hi _).norm (hk'.abs.mul_const _) ?_
    filter_upwards [hl.filter_mono (ae_mono hsub)] with s hs
    exact (hs.1 _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have aux (j : Fin 2) (w : V Ω) : ⟪u t, inclusion Ω (test j w)⟫ =
      ⟪u 0, inclusion Ω (test j w)⟫ - I (test j w) := by
    have htest : Continuous (test (Ω := Ω) j) := by
      refine (show Isometry (test (Ω := Ω) j) from Isometry.of_dist_eq fun a b => ?_).continuous
      rw [dist_eq_norm, dist_eq_norm, test, test, ← PiLp.single_sub, PiLp.norm_single]
    refine (Neumann.dense hΩ).induction_on (p := fun a => ⟪u t, inclusion Ω (test j a)⟫ =
      ⟪u 0, inclusion Ω (test j a)⟫ - I (test j a)) w ?_ ?_
    · exact isClosed_eq (continuous_const.inner ((inclusion Ω).continuous.comp htest))
        ((continuous_const.inner ((inclusion Ω).continuous.comp htest)).sub (hc.comp htest))
    · exact fun f => hb j f.val f.property t ht
  have eq : v = test 0 (v 0) - test 1 (-v 1) := by
    apply PiLp.ext
    intro i; fin_cases i <;> simp [test]
  have eq' (x : X Ω) : ⟪x, inclusion Ω v⟫ =
      ⟪x, inclusion Ω (test 0 (v 0))⟫ - ⟪x, inclusion Ω (test 1 (-v 1))⟫ := by
    rw [← inner_sub_right, ← map_sub, ← eq]
  have e : I v = I (test 0 (v 0)) - I (test 1 (-v 1)) := by rw [← isub, ← eq]
  change _ = _ - I v
  rw [eq', eq', e, aux, aux]
  ring

/-- The flux functional of a pair, with the exchange contribution acting on the
difference of the two component tests. -/
def action (f : Term → ℝ × E 3 → ℝ) (t : ℝ) (v : Fields Ω) :=
  ∑ i, ∫ a in Ω, f i (t, a) * component Ω i v a

/-- If each spatial test product is integrable and its pairing has a square-integrable time
bound times the graph norm, simultaneously for all tests at almost every time, the full action
has such a bound and respects subtraction almost everywhere in time. -/
theorem action_bound (f : Term → ℝ × E 3 → ℝ)
    (h : ∀ i, ∃ k : ℝ → ℝ, MemLp k 2 (time T) ∧ ∀ᵐ t ∂time T, ∀ v : Fields Ω,
      IntegrableOn (fun a => f i (t, a) * component Ω i v a) Ω ∧
      |∫ a in Ω, f i (t, a) * component Ω i v a| ≤ k t * ‖v‖) :
    ∃ k : ℝ → ℝ, MemLp k 2 (time T) ∧ ∀ᵐ t ∂time T,
      (∀ v : Fields Ω, |action f t v| ≤ k t * ‖v‖) ∧
      ∀ v w : Fields Ω, action f t (v - w) = action f t v - action f t w := by
  choose k hk hh using h
  refine ⟨fun t => ∑ i, k i t, memLp_finsetSum _ (fun i _ => hk i), ?_⟩
  filter_upwards [ae_all_iff.2 hh] with t ht
  constructor
  · intro v
    unfold action
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (ht i v).2)
  · intro v w
    unfold action
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_sub (ht i v).1 (ht i w).1]
    apply integral_congr_ae
    have h₁ : ⇑(component Ω i (v - w)) =ᵐ[volume.restrict Ω] fun a =>
        component Ω i v a - component Ω i w a := by
      simp only [map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [h₁] with a ha
    rw [ha, mul_sub]

/-- For almost everywhere strongly measurable cylinder fluxes with a square-integrable
bound on the action, each fixed graph test gives an integrable scalar time function. -/
theorem action_fixed (f : Term → ℝ × E 3 → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (f i) (cylinder Ω T))
    {k : ℝ → ℝ} (hk : MemLp k 2 (time T))
    (h : ∀ᵐ t ∂time T, ∀ v : Fields Ω, |action f t v| ≤ k t * ‖v‖) (v : Fields Ω) :
    Integrable (fun t => action f t v) (time T) := by
  have hm' (i) : AEStronglyMeasurable (fun t => ∫ a in Ω, f i (t, a) * component Ω i v a)
      (time T) := ((hm i).mul (Lp.aestronglyMeasurable (component Ω i v)).comp_snd
        ).integral_prod_right'
  exact ((hk.integrable (by norm_num)).mul_const ‖v‖).mono'
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ => hm' i) (h.mono fun _ ht => ht v)

/-! ## Reaction and diffusion estimates -/

variable {e : Evolution F} {q : ℝ}

/-- For a square-integrable cylinder field, almost every spatial slice belongs to `L²` and its
`L²` norm is square-integrable in time. -/
theorem slice_size {f : ℝ × E 3 → ℝ} (hf : MemLp f 2 (cylinder Ω T)) :
    MemLp (fun t => √(∫ a in Ω, f (t, a) ^ 2)) 2 (time T) ∧
    ∀ᵐ t ∂time T, MemLp (fun a => f (t, a)) 2 (volume.restrict Ω) := by
  obtain ⟨L, hL⟩ := fubini Ω T
  let u := L (hf.toLp _)
  have h : ∀ᵐ t ∂time T, ⇑(u t) =ᵐ[volume.restrict Ω] fun a => f (t, a) := by
    filter_upwards [hL (hf.toLp _), Measure.ae_ae_of_ae_prod hf.coeFn_toLp] with t ht he
    exact ht.trans he
  refine ⟨(Lp.memLp u).norm.ae_eq ?_, h.mono fun t ht => (Lp.memLp _).ae_eq ht⟩
  filter_upwards [h] with t ht
  have he := pairing ht ht
  simp only [real_inner_self_eq_norm_sq, ← sq] at he
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

private theorem bounded_product {b : E 3 → ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict Ω)) {C : ℝ}
    (hle : ∀ᵐ a ∂volume.restrict Ω, |b a| ≤ C) (v : H Ω) :
    MemLp (fun a => b a * v a) 2 (volume.restrict Ω) ∧
    √(∫ a in Ω, (b a * v a) ^ 2) ≤ |C| * ‖v‖ := by
  have h : MemLp (fun a => b a * v a) 2 (volume.restrict Ω) :=
    (memLp_top_of_bound hb C hle).mul (Lp.memLp v)
  refine ⟨h, (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)⟩
  have he : (∫ a in Ω, v a ^ 2) = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp only [sq, Real.inner_apply]
  rw [mul_pow, ← he, ← integral_const_mul]
  refine integral_mono_ae h.integrable_sq ((Lp.memLp v).integrable_sq.const_mul _) ?_
  filter_upwards [hle] with a ha
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.2 (by simpa using ha.trans (le_abs_self C)))
    (sq_nonneg _)

set_option maxHeartbeats 560000 in
-- For each projection the spatial pointwise estimate must be transported across sections.
private theorem weighted_test (h : Fluxes e) (hq : p.ExistenceHypotheses q) (hsmall : q ≤ 4 / 3)
    (i : Term) : ∃ C : ℝ, ∀ᵐ t ∂time T, ∀ v : Fields p.Ω,
    MemLp (fun a => h.b i (t, a) * component p.Ω i v a) 2 (volume.restrict p.Ω) ∧
    √(∫ a in p.Ω, (h.b i (t, a) * component p.Ω i v a) ^ 2) ≤ C * ‖v‖ := by
  have hm := (slice_size (Lp.memLp (h.b i))).2
  have hb := Measure.ae_ae_of_ae_prod (h.b_eq i)
  cases i with
  | some j =>
    have hB : ∃ M, ∀ x, factor p (some j) x ≤ M := by
      cases j with
      | inl i =>
        obtain ⟨_, C, -, -, h⟩ := hq.mobility_m.2
        exact ⟨C, fun x => (h x).2⟩
      | inr i =>
        obtain ⟨_, C, -, -, h⟩ := hq.mobility_n.2
        exact ⟨C, fun x => (h x).2⟩
    obtain ⟨M, hM⟩ := hB
    refine ⟨|√M| * ‖component p.Ω (some j)‖, ?_⟩
    filter_upwards [hm, hb] with t ht he v
    have hle : ∀ᵐ a ∂volume.restrict p.Ω, |h.b (some j) (t, a)| ≤ √M := by
      filter_upwards [he] with a ha
      rw [ha, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hM _)
    obtain ⟨hi, hh⟩ := bounded_product ht.aestronglyMeasurable hle (component p.Ω (some j) v)
    rw [mul_assoc]
    exact ⟨hi, hh.trans (mul_le_mul_of_nonneg_left ((component p.Ω (some j)).le_opNorm _)
      (abs_nonneg _))⟩
  | none =>
    have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
    obtain ⟨B, hB, hP⟩ := bounded_root hq hsmall
    obtain ⟨C, hc, hC⟩ := multiplier m.dom
    obtain ⟨R, hR⟩ := (e.continuous_rep 0).2.1
    let r := 1 + |B * (volume.real p.Ω + R)|
    have hr : 0 < r := by unfold r; positivity
    refine ⟨√(C * r ^ 2) * 2, ?_⟩
    filter_upwards [hm, hb, ae_restrict_mem measurableSet_Ioc] with t ht he ht' v
    let b (a) := h.b none (t, a)
    have hle : ∀ᵐ a ∂volume.restrict p.Ω, |b a| ^ 3 ≤ B * (1 + e.rep 0 t a ^ 2) := by
      filter_upwards [he] with a ha
      unfold b; rw [ha]; exact hP _
    have hx := ((e.continuous_rep 0).1 t (Ioc_subset_Icc_self ht')).integrable_sq
    have hi := ((integrable_const (μ := volume.restrict p.Ω) (1 : ℝ)).add hx).const_mul B
    have hp : IntegrableOn (fun a => |b a| ^ 3) p.Ω := by
      have hc := (show Continuous (fun x : ℝ => |x| ^ 3) from continuous_abs.pow 3)
      refine hi.mono' (hc.comp_aestronglyMeasurable ht.aestronglyMeasurable) ?_
      filter_upwards [hle] with a ha
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ |b a| ^ 3)]; exact ha
    have h₃ : (∫ a in p.Ω, |b a| ^ 3) ≤ r ^ 3 := by
      refine (integral_mono_ae hp hi hle).trans ?_
      simp only [Pi.add_apply, integral_const_mul, integral_add (integrable_const _) hx,
        setIntegral_const, smul_eq_mul, mul_one]
      have hu : (∫ a in p.Ω, e.rep 0 t a ^ 2) ≤ R := hR ⟨t, Ioc_subset_Icc_self ht', rfl⟩
      refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) hB.le).trans ?_
      exact (le_abs_self _).trans ((le_add_of_nonneg_left zero_le_one).trans
        (le_self_pow₀ (show 1 ≤ r from le_add_of_nonneg_right (abs_nonneg _)) (by decide)))
    obtain ⟨hi', hx'⟩ := hC hr ht.aestronglyMeasurable hp h₃ (v 0 - v 1)
    refine ⟨hi', (Real.sqrt_le_sqrt hx').trans ?_⟩
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ((add_le_add
      (PiLp.norm_apply_le v 0) (PiLp.norm_apply_le v 1)).trans_eq (two_mul _).symm))
      (Real.sqrt_nonneg _)

/-- Under the existence hypotheses with `q ≤ 4/3`, each limiting flux has integrable spatial
test products at almost every time and defines a bounded functional on graph pairs with
square-integrable bound. -/
theorem flux_bound (h : Fluxes e) (hq : p.ExistenceHypotheses q) (hsmall : q ≤ 4 / 3)
    (i : Term) : ∃ k : ℝ → ℝ, MemLp k 2 (time T) ∧ ∀ᵐ t ∂time T, ∀ v : Fields p.Ω,
      IntegrableOn (fun a => h.flux i (t, a) * component p.Ω i v a) p.Ω ∧
      |∫ a in p.Ω, h.flux i (t, a) * component p.Ω i v a| ≤ k t * ‖v‖ := by
  obtain ⟨C, hc⟩ := weighted_test h hq hsmall i
  obtain ⟨hk, hd⟩ := slice_size (Lp.memLp (h.d i))
  refine ⟨fun t => √(∫ a in p.Ω, h.d i (t, a) ^ 2) * C, hk.mul_const C, ?_⟩
  filter_upwards [hd, hc] with t ht hv v
  obtain ⟨hf, hl⟩ := hv v
  simp only [Fluxes.flux, mul_assoc]
  exact ⟨ht.integrable_mul hf, (pair_bound ht hf).trans
    (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _))⟩

/-! ## Scalar balances and the dual time norms -/

/-- The diffusion term associated with a chosen state component and spatial direction. -/
def channel (j : Fin 2) (i : Fin 3) : Term := if j = 0 then some (.inl i) else some (.inr i)

/-- Exchange enters the two balances with opposite signs. -/
def exchange (j : Fin 2) (a : ℝ) := if j = 0 then a else -a

set_option maxHeartbeats 600000 in
-- Split the finite family of fluxes into the two gradient groups and the exchange term.
private theorem smooth_test_eq (hΩ : IsBoundedC2Domain Ω) (j : Fin 2)
    (f : Term → E 3 → ℝ) (hf : ∀ i, IntegrableOn (f i) Ω)
    {ζ : E 3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    let v := test j (smooth hΩ.2.1 ⟨ζ, hζ⟩)
    (∑ i, ∫ a in Ω, f i a * component Ω i v a) =
      ∫ a in Ω, (∑ i, f (channel j i) a * partialDeriv i ζ a) + exchange j (f none a) * ζ a := by
  let v := smooth hΩ.2.1 ⟨ζ, hζ⟩
  have hv : ⇑(value Ω v) =ᵐ[volume.restrict Ω] ζ := (smooth_weak hΩ.2.1 hζ).1.coeFn_toLp
  have hd (i) : ⇑(grad Ω i v) =ᵐ[volume.restrict Ω] partialDeriv i ζ :=
    ((smooth_weak hΩ.2.1 hζ).2 i).1.coeFn_toLp
  have hi (i) : IntegrableOn (fun a => f (channel j i) a * partialDeriv i ζ a) Ω := by
    have hc : Continuous (partialDeriv i ζ) :=
      (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hf _).mul_bdd hc.aestronglyMeasurable (test_bound hΩ hc).choose_spec
  have hx : IntegrableOn (fun a => exchange j (f none a) * ζ a) Ω := by
    have h : IntegrableOn (fun a => exchange j (f none a)) Ω := by
      by_cases e : j = 0
      · simpa only [exchange, e, ↓reduceIte] using hf none
      · simp only [exchange, e, ↓reduceIte]; exact (hf none).neg
    exact h.mul_bdd hζ.continuous.aestronglyMeasurable (test_bound hΩ hζ.continuous).choose_spec
  have hsum := integrable_finsetSum Finset.univ fun i _ => hi i
  dsimp only
  rw [integral_add hsum hx, integral_finsetSum _ (fun i _ => hi i), Fintype.sum_option,
    Fintype.sum_sum_type, add_comm _ (∫ a in Ω, exchange j (f none a) * ζ a)]
  have hg : (∫ a in Ω, f none a * component Ω none (test j v) a) =
      ∫ a in Ω, exchange j (f none a) * ζ a := by
    change (∫ a in Ω, f none a * value Ω (test j v 0 - test j v 1) a) = _
    apply integral_congr_ae
    filter_upwards [hv, Lp.coeFn_neg (value Ω v)] with a ha he
    fin_cases j
    · simp [test, exchange, ha]
    · simpa [test, exchange] using
        (congrArg (f none a * ·) (he.trans (congrArg Neg.neg ha))).trans (mul_neg _ _)
  refine congrArg₂ (· + ·) hg ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : ∀ w : Term, (∫ a in Ω, f w a * (0 : H Ω) a) = 0 := by
    intro w
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with a ha
    rw [ha]; simp
  have h (w : Term) : (∫ a in Ω, f w a * grad Ω i v a) =
      ∫ a in Ω, f w a * partialDeriv i ζ a := by
    apply integral_congr_ae
    filter_upwards [hd i] with a ha
    rw [ha]
  change (∫ a in Ω, f (some (.inl i)) a * grad Ω i (test j v 0) a) +
    (∫ a in Ω, f (some (.inr i)) a * grad Ω i (test j v 1) a) = _
  fin_cases j
  · simpa [test, h, channel] using hz (some (.inr i))
  · simpa [test, h, channel] using hz (some (.inl i))

/-- The smooth-test balances on the closed time interval for both components, written using the
scalar integrands from the dual time estimate. -/
def Balances (Ω : Set (E 3)) (T : ℝ) (u : ℝ → X Ω) (f : Term → ℝ × E 3 → ℝ) : Prop :=
  ∀ (j : Fin 2) (ζ : E 3 → ℝ) (_ : ContDiff ℝ ∞ ζ) (t : ℝ), t ∈ Icc 0 T →
    (∫ a in Ω, coord Ω j (u t) a * ζ a) = (∫ a in Ω, coord Ω j (u 0) a * ζ a) -
      ∫ w, (∑ i, f (channel j i) w * partialDeriv i ζ w.2) + exchange j (f none w) * ζ w.2
        ∂cylinder Ω t

set_option maxHeartbeats 550000 in
-- The space-time pairing is reduced to time integrals of the scalar graph tests.
/-- On a bounded connected regular `C²` domain, suppose the cylinder fluxes are integrable and
their action respects subtraction and has a square-integrable graph bound almost everywhere in
time. The scalar balances then imply the full graph law. -/
theorem law_of_balances (hΩ : IsBoundedC2Domain Ω) {f : Term → ℝ × E 3 → ℝ}
    (hf : ∀ i, Integrable (f i) (cylinder Ω T)) {u : ℝ → X Ω} (hb : Balances Ω T u f)
    {k : ℝ → ℝ} (hk : MemLp k 2 (time T))
    (hl : ∀ᵐ t ∂time T, (∀ v : Fields Ω, |action f t v| ≤ k t * ‖v‖) ∧
      ∀ v w : Fields Ω, action f t (v - w) = action f t v - action f t w) :
    Law Ω T u (action f) k := by
  refine law_extend hΩ u _ k hk (action_fixed f (fun i => (hf i).aestronglyMeasurable)
    hk (hl.mono fun _ h => h.1)) hl ?_
  intro j ζ hζ t ht v
  have hv : ⇑(value Ω (smooth hΩ.2.1 ⟨ζ, hζ⟩)) =ᵐ[volume.restrict Ω] ζ :=
    (smooth_weak hΩ.2.1 hζ).1.coeFn_toLp
  have sub : cylinder Ω t ≤ cylinder Ω T := by
    rw [← restrict_slab ht.2]; exact Measure.restrict_le_self
  let F (w : ℝ × E 3) := (∑ i, f (channel j i) w * partialDeriv i ζ w.2) +
    exchange j (f none w) * ζ w.2
  have help (g : ℝ × E 3 → ℝ) (hg : Integrable g (cylinder Ω T)) {ψ : E 3 → ℝ}
      (hψ : Continuous ψ) : Integrable (fun w => g w * ψ w.2) (cylinder Ω t) := by
    refine (hg.mono_measure sub).mul_bdd (c := (test_bound hΩ hψ).choose)
      hψ.aestronglyMeasurable.comp_snd ?_
    exact Measure.quasiMeasurePreserving_snd.ae (test_bound hΩ hψ).choose_spec
  have he : Integrable (fun w => exchange j (f none w)) (cylinder Ω T) := by
    by_cases h : j = 0
    · simpa only [exchange, h, ↓reduceIte] using hf none
    · simp only [exchange, h, ↓reduceIte]; exact (hf none).neg
  have hi : Integrable F ((time t).prod (volume.restrict Ω)) := by
    refine (integrable_finsetSum _ fun i _ => help _ (hf _) ?_).add (help _ he hζ.continuous)
    exact (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have eq : (∫ w, F w ∂cylinder Ω t) = ∫ s in Ioc 0 t, action f s v := by
    refine (integral_prod _ hi).trans (integral_congr_ae ?_)
    have h (i) : ∀ᵐ s ∂time t, IntegrableOn (fun a => f i (s, a)) Ω :=
      ((hf i).mono_measure sub).prod_right_ae
    filter_upwards [ae_all_iff.2 h] with s hs
    exact (smooth_test_eq hΩ j (fun i a => f i (s, a)) hs hζ).symm
  have H : (∫ a in Ω, coord Ω j (u t) a * ζ a) =
      (∫ a in Ω, coord Ω j (u 0) a * ζ a) - ∫ w, F w ∂cylinder Ω t := hb j ζ hζ t ht
  rw [eq] at H
  simp only [v, test_inner, pairing (EventuallyEq.rfl) hv]
  exact H

/-- On a bounded connected regular `C²` domain, integrable cylinder fluxes whose action
satisfies the graph law obey the scalar dual estimate for each component. -/
theorem law_dual (hΩ : IsBoundedC2Domain Ω) {f : Term → ℝ × E 3 → ℝ}
    (hf : ∀ i, Integrable (f i) (cylinder Ω T)) {u : ℝ → X Ω} {k : ℝ → ℝ}
    (hl : Law Ω T u (action f) k) (j : Fin 2) : IsL2DualFunctional Ω T
      (fun i t a => f (channel j i) (t, a)) (fun t a => exchange j (f none (t, a))) := by
  refine ⟨k, ?_, ?_⟩
  · rw [restrict_Ioo_eq_restrict_Ioc]; exact hl.mem
  rw [restrict_Ioo_eq_restrict_Ioc]
  have h (i) : ∀ᵐ t ∂time T, IntegrableOn (fun a => f i (t, a)) Ω := (hf i).prod_right_ae
  filter_upwards [ae_all_iff.2 h, hl.linear] with t ht hv ζ hζ
  let v := smooth hΩ.2.1 ⟨ζ, hζ⟩
  have he : ‖v‖ ^ 2 = h1NormSq Ω ζ := bundle_norm_sq (smooth_weak hΩ.2.1 hζ)
  have h₁ := hv.1 (test j v)
  have h₂ := smooth_test_eq hΩ j (fun i a => f i (t, a)) ht hζ
  change action f t (test j v) = _ at h₂
  rw [h₂, test, PiLp.norm_single] at h₁
  rw [← he, Real.sqrt_sq (norm_nonneg _)]
  exact h₁

/-! ## From the given weak formulation to a graph law -/

variable {φ₀ σ₀ : E 3 → ℝ} {φ σ : ℝ → E 3 → ℝ} {Dφ Dσ Dμ : Fin 3 → ℝ → E 3 → ℝ}

/-- The seven scalar integrands acting on the spatial tests in the weak equations. -/
def data (p : Params) (φ σ : ℝ → E 3 → ℝ) (Dφ Dσ Dμ : Fin 3 → ℝ → E 3 → ℝ) :
    Term → ℝ × E 3 → ℝ
  | none => fun w => -p.source (φ w.1) (σ w.1) w.2
  | some (.inl i) => fun w => p.m (φ w.1 w.2) * Dμ i w.1 w.2
  | some (.inr i) => fun w => p.n (φ w.1 w.2) * (Dσ i w.1 w.2 - p.χ * Dφ i w.1 w.2)

/-- The integrands associated to a weak solution are integrable on the cylinder. -/
theorem data_mem (hw : p.IsWeakSolution T φ₀ σ₀ φ σ Dφ Dσ Dμ) (i : Term) :
    Integrable (data p φ σ Dφ Dσ Dμ i) (cylinder p.Ω T) := by
  rw [cylinder_eq]
  rcases i with _ | (i | i)
  · exact hw.source_integrable.neg
  · exact hw.phi_flux i
  · exact hw.sigma_flux i

set_option maxHeartbeats 480000 in
-- The two scalar equations are written with different signed exchange terms.
/-- For positive final time the weak balances give both scalar identities for any state path
with the prescribed spatial representatives at each time on the closed interval. -/
theorem data_balances (hw : p.IsWeakSolution T φ₀ σ₀ φ σ Dφ Dσ Dμ) (hT : 0 < T)
    {u : ℝ → X p.Ω} (hφ : ∀ t ∈ Icc 0 T, ⇑(coord p.Ω 0 (u t)) =ᵐ[volume.restrict p.Ω] φ t)
    (hσ : ∀ t ∈ Icc 0 T, ⇑(coord p.Ω 1 (u t)) =ᵐ[volume.restrict p.Ω] σ t) :
    Balances p.Ω T u (data p φ σ Dφ Dσ Dμ) := by
  intro j ζ hζ t ht
  have eq {a b : E 3 → ℝ} (he : a =ᵐ[volume.restrict p.Ω] b) :
      (∫ x in p.Ω, a x * ζ x) = ∫ x in p.Ω, b x * ζ x :=
    integral_congr_ae (he.mul EventuallyEq.rfl)
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
  · simp only [channel, exchange, ↓reduceIte, data, cylinder_eq]
    rw [eq (hφ t ht), eq ((hφ 0 ⟨le_rfl, hT.le⟩).trans hw.phi_initial)]
    refine (hw.phi_eq t ht ζ hζ).trans (congrArg (_ - ·) (integral_congr_ae ?_))
    filter_upwards with w
    simp only [Finset.mul_sum, mul_assoc, neg_mul, sub_eq_add_neg]
  · simp only [channel, exchange, one_ne_zero, ↓reduceIte, data, neg_neg, cylinder_eq]
    rw [eq (hσ t ht), eq ((hσ 0 ⟨le_rfl, hT.le⟩).trans hw.sigma_initial)]
    refine (hw.sigma_eq t ht ζ hζ).trans (congrArg (_ - ·) (integral_congr_ae ?_))
    filter_upwards with w
    simp only [Finset.mul_sum, mul_assoc]

/-- Under the existence hypotheses the constructed weak-solution fluxes agree almost everywhere
on the cylinder with the products of limiting weights and weighted projections. -/
theorem data_eq (h : Fluxes e) (hq : p.ExistenceHypotheses q) (i : Term) :
    data p (e.rep 0) (e.rep 1) (fun i t x => project (derivative p.Ω 0 i) e.Z (t, x))
      (fun i t x => project (derivative p.Ω 1 i) e.Z (t, x))
      (fun i t x => project (derivative p.Ω 0 i) e.Y (t, x)) i =ᵐ[cylinder p.Ω T] h.flux i := by
  rcases i with _ | (i | i)
  · exact (h.source_eq hq).symm
  · exact (h.flux_eq hq (some (.inl i))).symm
  · filter_upwards [h.flux_eq hq (some (.inr i)), e.second_gradient i] with w hw he
    simp only [hw, factor, component, he, data]

set_option maxHeartbeats 1100000 in
-- Transport the constructed scalar projections through the two weak solution identities.
/-- For positive final time under the existence hypotheses with `q ≤ 4/3`, the constructed
fluxes induce a graph law and give both dual time bounds with the signs from the scalar weak
equations. -/
theorem dual (h : Fluxes e) (hq : p.ExistenceHypotheses q) (hsmall : q ≤ 4 / 3) (hT : 0 < T) :
    (∃ k : ℝ → ℝ, Law p.Ω T e.u (action h.flux) k) ∧
    IsL2DualFunctional p.Ω T
      (fun i t x => p.m (e.rep 0 t x) * project (derivative p.Ω 0 i) e.Y (t, x))
      (fun t x => -p.source (e.rep 0 t) (e.rep 1 t) x) ∧
    IsL2DualFunctional p.Ω T
      (fun i t x => p.n (e.rep 0 t x) * (project (derivative p.Ω 1 i) e.Z (t, x) -
        p.χ * project (derivative p.Ω 0 i) e.Z (t, x)))
      (fun t x => p.source (e.rep 0 t) (e.rep 1 t) x) := by
  let f := data p (e.rep 0) (e.rep 1) (fun i t x => project (derivative p.Ω 0 i) e.Z (t, x))
    (fun i t x => project (derivative p.Ω 1 i) e.Z (t, x))
    (fun i t x => project (derivative p.Ω 0 i) e.Y (t, x))
  have hf (i) : f i =ᵐ[cylinder p.Ω T] h.flux i := data_eq h hq i
  have hw := h.solution hq (f := ⇑(coord p.Ω 0 z)) (g := ⇑(coord p.Ω 1 z))
    EventuallyEq.rfl EventuallyEq.rfl
  have hb : Balances p.Ω T e.u f := data_balances hw hT (fun t _ => e.slice 0 t)
    (fun t _ => e.slice 1 t)
  obtain ⟨k, hk, hl⟩ := action_bound h.flux (flux_bound h hq hsmall)
  have he : ∀ᵐ t ∂time T, ∀ v : Fields p.Ω, action f t v = action h.flux t v := by
    filter_upwards [ae_all_iff.2 fun i => Measure.ae_ae_of_ae_prod (hf i)] with t ht v
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [ht i] with x hx
    rw [hx]
  have hf' : ∀ i, Integrable (f i) (cylinder p.Ω T) := data_mem hw
  have ha : Law p.Ω T e.u (action f) k := by
    refine law_of_balances m.dom hf' hb hk ?_
    filter_upwards [he, hl] with t ht h
    simpa only [ht] using h
  refine ⟨⟨k, hk, action_fixed _ (fun i => (h.integrable i).aestronglyMeasurable) hk
    (hl.mono fun _ h => h.1), hl, ?_⟩, law_dual m.dom hf' ha 0, ?_⟩
  · intro v t ht
    refine (ha.balance v t ht).trans (congrArg (_ - ·) (integral_congr_ae ?_))
    exact (he.filter_mono (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2))))
      |>.mono fun _ h => h v
  · simpa only [channel, exchange, one_ne_zero, ↓reduceIte, f, data, neg_neg] using
      law_dual m.dom hf' ha 1

/-! ## Integration of a supporting inequality -/

/-- Riesz image of a pair of state components under the adjoint graph embedding. -/
def pivot (Ω : Set (E 3)) := (inclusion Ω).adjoint

variable {u : ℝ → X Ω} {A : ℝ → Fields Ω → ℝ} {k : ℝ → ℝ}

/-- The integrated law computes increments on any subinterval. -/
theorem Law.increment (l : Law Ω T u A k) (v : Fields Ω) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ⟪u s - u t, inclusion Ω v⟫ = ∫ r in Ioc s t, A r v := by
  rw [inner_sub_left, l.balance v s ⟨hs, hst.trans ht⟩, l.balance v t ⟨hs.trans hst, ht⟩,
    difference (l.fixed v) hs hst ht]
  ring

/-- Squared pivot increments are bounded by the length of the interval times the
integral of the squared functional bound. -/
theorem Law.pivot_estimate (l : Law Ω T u A k) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖pivot Ω (u s - u t)‖ ^ 2 ≤ (t - s) * ∫ r in Ioc s t, k r ^ 2 := by
  let v := pivot Ω (u s - u t)
  let μ := volume.restrict (Ioc s t)
  have hsub : μ ≤ time T := Measure.restrict_mono_set _ (Ioc_subset_Ioc hs ht)
  have h := l.mem.mono_measure hsub
  have h₁ : ‖v‖ ^ 2 ≤ (∫ r, k r ∂μ) * ‖v‖ := by
    have h₂ := l.increment v hs hst ht
    rw [← ContinuousLinearMap.adjoint_inner_left] at h₂
    change ⟪v, v⟫ = _ at h₂
    rw [← real_inner_self_eq_norm_sq, h₂, ← integral_mul_const]
    refine integral_mono_ae ((l.fixed v).mono_measure hsub)
      ((h.integrable (by norm_num)).mul_const _) ?_
    filter_upwards [l.linear.filter_mono (ae_mono hsub)] with r hr
    exact (le_abs_self _).trans (hr.1 v)
  have hp : 0 ≤ ∫ r, k r ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  by_cases hz : v = 0
  · change ‖v‖ ^ 2 ≤ (t-s) * ∫ r, k r ^ 2 ∂μ
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sub_nonneg.2 hst) hp
  have hv : ‖v‖ ≤ ∫ r, k r ∂μ := le_of_mul_le_mul_right (by rwa [← sq]) (norm_pos_iff.2 hz)
  have h₂ := pair_bound (memLp_const (p := 2) (μ := μ) (1 : ℝ)) h
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one,
    μ, measureReal_restrict_apply_univ, Real.volume_real_Ioc, max_eq_left (sub_nonneg.2 hst)] at h₂
  have hm := pow_le_pow_left₀ (norm_nonneg _) (hv.trans ((le_abs_self _).trans h₂)) 2
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 hst), Real.sq_sqrt hp] at hm
  exact hm

/-- For a path satisfying the graph law, the pivot path is continuous in the graph norm on the
closed time interval. -/
theorem Law.pivot_continuous (l : Law Ω T u A k) :
    ContinuousOn (fun t => pivot Ω (u t)) (Icc 0 T) := by
  let C := ∫ r in Ioc 0 T, k r ^ 2
  have hc : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have aux {s t} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hle : s ≤ t) :
      dist (pivot Ω (u s)) (pivot Ω (u t)) ^ 2 ≤ dist s t * C := by
    rw [dist_eq_norm, ← map_sub, dist_comm s, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hle)]
    refine (l.pivot_estimate hs.1 hle ht.2).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hle))
    exact setIntegral_mono_set l.mem.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc hs.1 ht.2))
  refine Metric.continuousOn_iff.2 fun t ht ε he => ?_
  obtain ⟨δ, hd, hd'⟩ := exists_pos_mul_lt (sq_pos_of_pos he) C
  refine ⟨δ, hd, fun s hs hδ => ?_⟩
  have h : dist (pivot Ω (u s)) (pivot Ω (u t)) ^ 2 ≤ dist s t * C := by
    rcases le_total s t with h | h
    · exact aux hs ht h
    · rw [dist_comm, dist_comm s t]; exact aux ht hs h
  apply lt_of_not_ge
  intro hx
  linarith only [h, hd', mul_le_mul_of_nonneg_right hδ.le hc, pow_le_pow_left₀ he.le hx 2]

private theorem small_product {η : ℝ} (h : 0 < η) (a b : ℝ) :
    a * b ≤ η * a ^ 2 + η⁻¹ * b ^ 2 := by
  apply le_of_mul_le_mul_left _ h
  rw [mul_add, mul_inv_cancel_left₀ h.ne']
  linarith only [sq_nonneg (η * a - b), sq_nonneg (η * a), sq_nonneg b]

private theorem to_comparison (l : Law Ω T u A k) (R b : ℝ → ℝ) (Y : ℝ → Fields Ω)
    (hy : MemLp Y 2 (time T)) (hb : Integrable b (time T))
    (hle : ∀ᵐ r ∂time T, A r (Y r) ≤ b r) {C : ℝ} (hc : 0 < C)
    (hs : ∀ᵐ s ∂time T, ∀ t ∈ Icc s T, R s ≤ R t + ⟪u s - u t, inclusion Ω (Y s)⟫ +
      C * ‖pivot Ω (u s - u t)‖ ^ 2) :
    Comparison T (fun t => R t + ∫ r in Ioc 0 t, b r) (fun r => k r ^ 2) Y := by
  intro η hη
  obtain ⟨δ, hd, hd'⟩ := exists_pos_mul_lt (half_pos hη) C
  refine ⟨δ, hd, (η / 2)⁻¹, by positivity, ?_⟩
  filter_upwards [hs, ae_restrict_mem measurableSet_Ioc] with s hs' hs₀ t ht hδ
  let μ := volume.restrict (Ioc s t)
  have hm : μ ≤ time T := Measure.restrict_mono_set _ (Ioc_subset_Ioc hs₀.1.le ht.2)
  have hk := l.mem.integrable_sq.mono_measure hm
  have hY : Integrable (fun r => ‖Y s - Y r‖ ^ 2) μ :=
    ((memLp_const (Y s)).sub (hy.mono_measure hm)).norm.integrable_sq
  have he : (∫ r, A r (Y s) ∂μ) - (∫ r, b r ∂μ) ≤ (η / 2) * (∫ r, k r ^ 2 ∂μ) +
      (η / 2)⁻¹ * ∫ r, ‖Y s - Y r‖ ^ 2 ∂μ := by
    rw [← integral_sub ((l.fixed _).mono_measure hm) (hb.mono_measure hm), ← integral_const_mul,
      ← integral_const_mul, ← integral_add (hk.const_mul _) (hY.const_mul _)]
    refine integral_mono_ae (((l.fixed _).mono_measure hm).sub (hb.mono_measure hm))
      ((hk.const_mul _).add (hY.const_mul _)) ?_
    filter_upwards [hle.filter_mono (ae_mono hm), l.linear.filter_mono (ae_mono hm)] with r hr h
    refine (sub_le_sub le_rfl hr).trans ?_
    rw [← h.2]
    exact ((le_abs_self _).trans (h.1 _)).trans (small_product (half_pos hη) _ _)
  have h₁ := hs' t ht
  rw [l.increment _ hs₀.1.le ht.1 ht.2] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (l.pivot_estimate hs₀.1.le ht.1 ht.2) hc.le
  have h₃ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hδ hc.le).trans hd'.le)
    (show 0 ≤ (∫ r, k r ^ 2 ∂μ) from integral_nonneg fun _ => sq_nonneg _)
  unfold μ at he h₃
  have h₄ := difference hb hs₀.1.le ht.1 ht.2
  linarith only [he, h₁, h₂, h₃, h₄]

/-- For `T > 0` and a path satisfying the graph law, suppose the scalar energy is lower
semicontinuous at zero along the path and has a supporting inequality at almost every starting
time against all later times up to `T`, with a positive quadratic pivot error. If the
supporting tests are square-integrable in time and the action on them is bounded above almost
everywhere by an integrable `b`, the initial energy is at most the final energy plus the
integral of `b`. -/
theorem reverse_energy (hT : 0 < T) (l : Law Ω T u A k) (R b : ℝ → ℝ) (Y : ℝ → Fields Ω)
    (hy : MemLp Y 2 (time T)) (hb : Integrable b (time T))
    (hle : ∀ᵐ r ∂time T, A r (Y r) ≤ b r) {C : ℝ} (hc : 0 < C)
    (hs : ∀ᵐ s ∂time T, ∀ t ∈ Icc s T, R s ≤ R t + ⟪u s - u t, inclusion Ω (Y s)⟫ +
      C * ‖pivot Ω (u s - u t)‖ ^ 2)
    (hl : ∀ (s : ℕ → ℝ), (∀ n, s n ∈ Icc 0 T) → Tendsto s atTop (𝓝 0) →
      ∀ (a : ℕ → ℝ) (K : ℝ), Tendsto a atTop (𝓝 K) → (∀ n, R (s n) ≤ a n) → R 0 ≤ K) :
    R 0 ≤ R T + ∫ r in Ioc 0 T, b r := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hp (n) : 0 < ε n := by unfold ε; positivity
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := to_comparison l R b Y hy hb hle hc hs
  choose s ht hs' h using fun n => comparison hT hy l.mem.integrable_sq (fun _ => sq_nonneg _)
    hh (hp n)
  have hw := squeeze_zero (fun n => (ht n).1.le) (fun n => (hs' n).le) he
  have hbi : IntegrableOn b (Icc 0 T) := by
    rw [IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]; exact hb
  have hc' := intervalIntegral.continuousOn_primitive hbi 0 ⟨le_rfl, hT.le⟩
  have hn := hc'.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hw,
    Eventually.of_forall fun n => Ioc_subset_Icc_self (ht n)⟩)
  have hlim := (he.const_add (R T + ∫ r in Ioc 0 T, b r)).sub hn
  simp only [Ioc_self, setIntegral_empty, add_zero, sub_zero] at hlim
  refine hl s (fun n => Ioc_subset_Icc_self (ht n)) hw _ _ hlim (fun n => ?_)
  exact le_sub_iff_add_le.2 (h n)

/-! ## Quadratic pivot errors -/

set_option maxHeartbeats 460000 in
-- The image of the convolution operator is taken in the first graph component.
/-- The nonlocal form on a pair of states is controlled by the pivot norm of the
first state and the spatial state norm of the second. -/
theorem smoothing (m : Model p) : ∃ C > (0 : ℝ), ∀ x y,
    |⟪x, m.L y⟫| ≤ C * ‖pivot p.Ω x‖ * ‖y‖ := by
  let L := m.T.comp (coord p.Ω 0)
  refine ⟨|p.B| * ‖L‖ + 1, by positivity, fun x y => ?_⟩
  have h : ⟪coord p.Ω 0 x, value p.Ω (m.T (coord p.Ω 0 y))⟫ =
      ⟪pivot p.Ω x, test 0 (L y)⟫ := by
    rw [pivot, ContinuousLinearMap.adjoint_inner_left, test_inner]; rfl
  rw [m.L_inner, h, abs_mul]
  have he : ‖test 0 (L y)‖ = ‖L y‖ := PiLp.norm_single _ _ _ _
  have hh := abs_real_inner_le_norm (pivot p.Ω x) (test 0 (L y))
  rw [he] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg p.B),
    mul_nonneg (norm_nonneg (pivot p.Ω x)) (norm_nonneg y)]

/-- The indefinite part of the interaction is controlled by half the convexity
margin and a fixed multiple of the squared pivot norm. -/
theorem interaction_error (m : Model p) : ∃ C > (0 : ℝ), ∀ x,
    ⟪x, m.L x⟫ ≤ m.D.δ / 2 * ‖x‖ ^ 2 + C * ‖pivot p.Ω x‖ ^ 2 := by
  obtain ⟨C, hc, h⟩ := smoothing m
  have hd := half_pos m.D.pos
  refine ⟨(m.D.δ / 2)⁻¹ * C ^ 2, by positivity, fun x => ?_⟩
  have hh := small_product hd ‖x‖ (C * ‖pivot p.Ω x‖)
  linarith only [(le_abs_self _).trans (h x x), hh]

set_option maxHeartbeats 500000 in
-- Polarization uses both the state-space and graph-space pairings.
private theorem support (m : Model p) : ∃ C > (0 : ℝ), ∀ x y v,
    Split.Represents m.D (coeff p) x (m.L x + inclusion p.Ω v) → m.Finite y →
    m.energy x ≤ m.energy y + ⟪x - y, inclusion p.Ω v⟫ + C * ‖pivot p.Ω (x - y)‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  obtain ⟨C, hc, h⟩ := interaction_error m
  refine ⟨C / 2, half_pos hc, fun x y v hx hy => ?_⟩
  have he := Split.integral_support m.D m.coeff_meas hx hy
  rw [inner_add_left, real_inner_comm (y - x) (m.L x),
    real_inner_comm (y - x) (inclusion p.Ω v), ← neg_sub x y, inner_neg_left,
    inner_neg_left, norm_neg] at he
  have h₁ := h (x - y)
  rw [inner_sub_left, map_sub, inner_sub_right, inner_sub_right, m.L_sym y x] at h₁
  rw [inner_sub_left x y (m.L x), m.L_sym y x] at he
  unfold Model.energy Split.energy
  linarith only [h₁, he, mul_nonneg m.D.pos.le (sq_nonneg ‖x - y‖)]

/-- The integrated law holds on every shorter interval. -/
theorem Law.shorten (l : Law Ω T u A k) {t : ℝ} (ht : t ≤ T) : Law Ω t u A k := by
  have hm : time t ≤ time T := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)
  exact ⟨l.mem.mono_measure hm, fun v => (l.fixed v).mono_measure hm,
    l.linear.filter_mono (ae_mono hm), fun v _ hs => l.balance v _ ⟨hs.1, hs.2.trans ht⟩⟩

private theorem energy_spent (h : Fluxes e) :
    ∃ b : ℝ → ℝ, Integrable b (time T) ∧ (∀ t ≤ T, h.spent t = ∫ s in Ioc 0 t, b s) ∧
      ∀ᵐ s ∂time T, action h.flux s (e.Y s) = b s := by
  let g (i) (s : ℝ) := ∫ a in p.Ω, h.d i (s, a) ^ 2
  have hi (i) : Integrable (g i) (time T) := (Lp.memLp (h.d i)).integrable_sq.integral_prod_left
  refine ⟨fun s => ∑ i, g i s, integrable_finsetSum _ (fun i _ => hi i), ?_, ?_⟩
  · intro t ht
    have hm : time t ≤ time T := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)
    rw [integral_finsetSum _ (fun i _ => (hi i).mono_measure hm)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : cylinder p.Ω t ≤ cylinder p.Ω T := by
      rw [← restrict_slab ht]; exact Measure.restrict_le_self
    have h₁ : Integrable (fun w => h.d i w ^ 2) ((time t).prod (volume.restrict p.Ω)) :=
      (Lp.memLp (h.d i)).integrable_sq.mono_measure hs
    exact integral_prod _ h₁
  · filter_upwards [ae_all_iff.2 (fun i => Measure.ae_ae_of_ae_prod (h.d_eq i)),
      ae_all_iff.2 (fun i => project_ae (component p.Ω i) e.Y)] with s hd he
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [hd i, he i] with a ha hb
    change h.d i (s, a) = project (component p.Ω i) e.Y (s, a) * h.b i (s, a) at ha
    simp only [Fluxes.flux, ha, hb]
    ring

/-- The graph law gives equality in the energy inequality for the constructed path
whenever the existence hypotheses hold. -/
theorem equality (h : Fluxes e) (hq : p.ExistenceHypotheses q) {k : ℝ → ℝ}
    (hl : Law p.Ω T e.u (action h.flux) k) {t : ℝ} (ht : t ∈ Icc 0 T) :
    m.energy (e.u t) + h.spent t = m.energy z := by
  have h₀ : m.energy (e.u t) + h.spent t ≤ m.energy z := (h.decrease hq ht).2
  refine le_antisymm h₀ ?_
  obtain ⟨b, hb, he, ha⟩ := energy_spent h
  rw [he t ht.2]
  rcases ht.1.eq_or_lt with hzero | hp
  · simp [← hzero, e.initial]
  have hm : time t ≤ time T := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
  obtain ⟨C, hc, hs⟩ := support m
  have hR (s) (h₁ : s ∈ Icc 0 t) := (h.decrease hq ⟨h₁.1, h₁.2.trans ht.2⟩).1
  have h₁ : ∀ᵐ s ∂time t, ∀ r ∈ Icc s t,
      m.energy (e.u s) ≤ m.energy (e.u r) + ⟪e.u s - e.u r, inclusion p.Ω (e.Y s)⟫ +
        C * ‖pivot p.Ω (e.u s - e.u r)‖ ^ 2 := by
    filter_upwards [e.local_field.filter_mono (ae_mono hm), ae_restrict_mem measurableSet_Ioc]
      with s hloc hₛ r hr
    exact hs _ _ _ hloc (hR r ⟨hₛ.1.le.trans hr.1, hr.2⟩)
  refine (congrArg m.energy e.initial.symm).trans_le ?_
  refine reverse_energy hp (hl.shorten ht.2) (fun r => m.energy (e.u r)) b (⇑e.Y)
    ((Lp.memLp _).mono_measure hm) (hb.mono_measure hm) ((ha.mono fun _ h => h.le).filter_mono
      (ae_mono hm))
    hc h₁ ?_
  intro s hst hs0 a K hK hk'
  have hn := tendsto_nhdsWithin_iff.2 ⟨hs0, Eventually.of_forall fun n =>
    show s n ∈ Icc 0 T from ⟨(hst n).1, (hst n).2.trans ht.2⟩⟩
  have hweak (w) := ((e.continuous w) 0 ⟨le_rfl, ht.1.trans ht.2⟩).tendsto.comp hn
  exact (energy_lower m (fun n => Real.le_sqrt_of_sq_le
    (e.bound (s n) ⟨(hst n).1, (hst n).2.trans ht.2⟩)) hweak (fun n => hR _ (hst n)) hK hk').2

/-! ## Continuity of the states -/

private theorem midpoint_point (D : Split.Density) (a : ℝ) (x y : Split.Pair) :
    D.F a ((1/2 : ℝ) • (x+y)) + D.δ / 8 * ‖x-y‖ ^ 2 ≤ (D.F a x + D.F a y) / 2 := by
  let v := (1/2 : ℝ) • (x + y)
  have he : x - v = (1/2 : ℝ) • (x-y) := by unfold v; module
  have he' : y - v = -(x - v) := by unfold v; module
  have h₁ := D.support a v x
  have h₂ := D.support a v y
  rw [he', norm_neg, inner_neg_right] at h₂
  rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h₁ h₂
  change D.F a v + _ ≤ _
  linarith only [h₁, h₂]

set_option maxHeartbeats 650000 in
-- This step compares the local functions and their spatial classes at three states.
private theorem midpoint_integral (m : Model p) {x y : X p.Ω} (hx : m.Finite x) (hy : m.Finite y) :
    let v := (1/2 : ℝ) • (x+y)
    m.Finite v ∧ Split.localEnergy m.D (coeff p) v + m.D.δ / 8 * ‖x-y‖ ^ 2 ≤
      (Split.localEnergy m.D (coeff p) x + Split.localEnergy m.D (coeff p) y) / 2 := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  let v := (1/2 : ℝ) • (x+y)
  let f (z : X p.Ω) (a : E 3) := m.D.F (coeff p a) (z a)
  let G (a : E 3) := m.D.F 0 0 + ⟪m.D.g 0 0, v a⟫
  let K (a : E 3) := (f x a + f y a) / 2
  have hg : IntegrableOn G p.Ω := (integrable_const _).add (Integrable.const_inner (𝕜 := ℝ)
    (m.D.g 0 0) ((Lp.memLp v).integrable (by norm_num)))
  have hk : IntegrableOn K p.Ω := (hx.add hy).div_const 2
  have hlo (a) : G a ≤ f v a := by
    have h := m.D.support (coeff p a) 0 (v a)
    rw [m.D.zero, sub_zero, m.D.origin] at h
    exact (le_add_of_nonneg_right (mul_nonneg (half_pos m.D.pos).le (sq_nonneg _))).trans h
  have hmid : ∀ᵐ a ∂volume.restrict p.Ω,
      f v a + m.D.δ / 8 * ‖(x-y) a‖ ^ 2 ≤ K a := by
    filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (x+y), Lp.coeFn_add x y, Lp.coeFn_sub x y]
      with a ha hb hc
    simp only [f, v, ha, Pi.smul_apply, hb, Pi.add_apply, hc, Pi.sub_apply]
    exact midpoint_point _ _ _ _
  have hi : IntegrableOn (f v) p.Ω := by
    have hm : AEStronglyMeasurable (f v) (volume.restrict p.Ω) :=
      m.D.value.comp_aestronglyMeasurable (m.coeff_meas.prodMk (Lp.aestronglyMeasurable _))
    refine (hg.norm.add hk.norm).mono' hm ?_
    filter_upwards [hmid] with a ha
    have hl := (le_add_of_nonneg_right (mul_nonneg (div_nonneg m.D.pos.le
      (by norm_num : (0 : ℝ) ≤ 8)) (sq_nonneg _))).trans ha
    change |f v a| ≤ |G a| + |K a|
    rw [abs_le]
    constructor <;> linarith only [hl, hlo a, neg_le_abs (G a), le_abs_self (K a),
      abs_nonneg (K a), abs_nonneg (G a)]
  have hn := (Lp.memLp (x-y)).norm.integrable_sq
  have H := integral_mono_ae (hi.add (hn.const_mul (m.D.δ / 8))) hk hmid
  have hfx : IntegrableOn (f x) p.Ω := hx
  have hfy : IntegrableOn (f y) p.Ω := hy
  simp only [Pi.add_apply, K, integral_add hi (hn.const_mul _), integral_const_mul,
    integral_div, integral_add hfx hfy] at H
  have eq : (∫ a in p.Ω, ‖(x-y) a‖ ^ 2) = ‖x-y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp only [real_inner_self_eq_norm_sq]
  rw [eq] at H
  exact ⟨hi, H⟩

set_option maxHeartbeats 550000 in
-- Expand the symmetric interaction at the midpoint in both slots.
private theorem midpoint_energy (m : Model p) : ∃ C > (0 : ℝ), ∀ x y, m.Finite x → m.Finite y →
    let v := (1/2 : ℝ) • (x+y)
    m.Finite v ∧ m.energy v + m.D.δ / 16 * ‖x-y‖ ^ 2 ≤
      (m.energy x + m.energy y) / 2 + C * ‖pivot p.Ω (x-y)‖ ^ 2 := by
  obtain ⟨C, hc, h⟩ := interaction_error m
  refine ⟨C / 8, by positivity, fun x y hx hy => ?_⟩
  obtain ⟨hf, hb⟩ := midpoint_integral m hx hy
  refine ⟨hf, ?_⟩
  have h₁ := h (x-y)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at h₁
  dsimp only [Model.energy, Split.energy]
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, map_add,
    inner_add_left, inner_add_right, inner_add_right]
  linarith only [hb, h₁]

set_option maxHeartbeats 700000 in
-- Track energy, weak pairings, and pivot convergence on the same sequence of midpoints.
/-- Under the existence hypotheses the graph law for the limiting fluxes gives continuity of
the constructed state in its spatial norm on the closed time interval. -/
theorem continuous_state (h : Fluxes e) (hq : p.ExistenceHypotheses q) {k : ℝ → ℝ}
    (hl : Law p.Ω T e.u (action h.flux) k) : ContinuousOn e.u (Icc 0 T) := by
  obtain ⟨b, hb, he, -⟩ := energy_spent h
  have hi : IntegrableOn b (Icc 0 T) := by
    rw [IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]; exact hb
  have hc : ContinuousOn (fun t => m.energy (e.u t)) (Icc 0 T) := by
    refine (continuousOn_const (c := m.energy z) |>.sub
      (intervalIntegral.continuousOn_primitive hi)).congr ?_
    intro t ht
    exact eq_sub_iff_add_eq.2 ((congrArg (m.energy (e.u t) + ·) (he t ht.2).symm).trans
      (equality h hq hl ht))
  obtain ⟨C, hC, hmid⟩ := midpoint_energy m
  refine Metric.continuousOn_iff.2 fun t ht ε hε => ?_
  by_contra hn
  push Not at hn
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  choose s hs hr hd using fun n => hn (r n) (by unfold r; positivity)
  have hs₀ : Tendsto s atTop (𝓝 t) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hr n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hs' := tendsto_nhdsWithin_iff.2 ⟨hs₀, Eventually.of_forall hs⟩
  let x n := (1/2 : ℝ) • (e.u (s n) + e.u t)
  have hw (w) : Tendsto (fun n => ⟪x n, w⟫) atTop (𝓝 ⟪e.u t, w⟫) := by
    have hp := ((((e.continuous w) t ht).tendsto.comp hs').add_const ⟪e.u t, w⟫).const_mul (1/2)
    rw [show (1/2 : ℝ) * (⟪e.u t, w⟫ + ⟪e.u t, w⟫) = ⟪e.u t, w⟫ by ring] at hp
    simpa only [x, real_inner_smul_left, inner_add_left, Function.comp_apply] using hp
  have hA n : ‖x n‖ ≤ √F.A := by
    have h₁ := (norm_add_le _ _).trans (add_le_add
      (Real.le_sqrt_of_sq_le (e.bound (s n) (hs n))) (Real.le_sqrt_of_sq_le (e.bound t ht)))
    unfold x
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith only [h₁]
  let d n := e.u (s n) - e.u t
  have hp : Tendsto (fun n => ‖pivot p.Ω (d n)‖ ^ 2) atTop (𝓝 0) := by
    have h₀ := ((((hl.pivot_continuous t ht).tendsto.comp hs').sub_const
      (pivot p.Ω (e.u t))).norm.pow 2)
    simpa only [d, map_sub, Function.comp_apply, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      using h₀
  let a (n) := (m.energy (e.u (s n)) + m.energy (e.u t)) / 2 + C * ‖pivot p.Ω (d n)‖ ^ 2 -
    m.D.δ / 16 * ε ^ 2
  have ha : Tendsto a atTop (𝓝 (m.energy (e.u t) - m.D.δ / 16 * ε ^ 2)) := by
    have h₁ := (((((hc t ht).tendsto.comp hs').add_const (m.energy (e.u t))).div_const 2
      ).add (hp.const_mul C)).sub_const (m.D.δ / 16 * ε ^ 2)
    rw [mul_zero, add_zero, add_self_div_two] at h₁
    exact h₁
  have hh n := hmid (e.u (s n)) (e.u t) (h.decrease hq (hs n)).1 (h.decrease hq ht).1
  have hm (n) : m.energy (x n) ≤ a n := by
    refine le_sub_iff_add_le.2 ((add_le_add le_rfl ?_).trans (hh n).2)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le ?_ 2) (div_nonneg m.D.pos.le
      (by norm_num))
    simpa only [dist_eq_norm] using hd n
  have h₁ := (energy_lower m hA hw (fun n => (hh n).1) ha hm).2
  exact (sub_lt_self _ (mul_pos (div_pos m.D.pos (by norm_num)) (sq_pos_of_pos hε))).not_ge h₁

/-- Each scalar component of a continuous state path is continuous for the spatial
`L²` seminorm on representatives. -/
theorem continuous_rep (e : Evolution F) (hc : ContinuousOn e.u (Icc 0 T)) (j : Fin 2) :
    IsContinuousL2On p.Ω T (e.rep j) := by
  intro t ht
  let f (r) := coord p.Ω j (e.u r)
  have hl : Tendsto f (𝓝[Icc 0 T] t) (𝓝 (f t)) :=
    (coord p.Ω j).continuous.continuousAt.tendsto.comp (hc t ht).tendsto
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' f (f t)).1 hl).congr fun r => ?_
  exact eLpNorm_congr_ae ((e.slice j r).sub (e.slice j t))

end Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Chain
