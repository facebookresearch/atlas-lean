/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The limit for an initial population

For finitely many founders, there is no further immigration. The limit is the growth rate
times accumulated discounted input. The errors have zero expectation under this discount.
-/

open MeasureTheory Filter Set Topology Real MathlibExt.Biology.Biophysics.CompartmentKinetics
open scoped ENNReal

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

open BirthDeathTumourTree

local notation "Ω" => BirthDeathTumourTree.Noise
local notation "P" => BirthDeathTumourTree.noiseLaw 0

variable {n : ℕ} {b d t u : ℝ} {w : Ω}

/-- Start exactly the first `n` roots at time zero. -/
@[expose] public def initial (n i : ℕ) : ℝ≥0∞ := if i < n then 0 else ⊤

/-- The growth rate times the discounted input integral for `n` initial founders. -/
@[expose] public def value (n : ℕ) (b d : ℝ) (w : Ω) : ℝ := (b - d) * mass (initial n) b d w

/-- Integer-time extinction test for a population started with `n` founders. -/
@[expose] public def extinct (n : ℕ) (b d : ℝ) (w : Ω) : Prop :=
  ∃ m : ℕ, popSize n b d m w = 0

/-- The measurable event of extinction at some integer time. -/
public theorem measurable_extinct (n : ℕ) (b d : ℝ) : Measurable (extinct n b d) := by
  unfold extinct
  refine Measurable.exists fun m ↦ ?_
  exact measurableSet_setOfPred.mp (measurableSet_eq_fun
    ((measurable_size n b d).comp (f := fun w ↦ (w, (m : ℝ))) (by fun_prop)) measurable_const)

/-- The integral expression for the limit is measurable on the original forest space. -/
public theorem measurable_value (n : ℕ) (b d : ℝ) : Measurable (value n b d) := by
  have hm (k : Bool) : Measurable fun z : Ω × ℝ ↦ err (initial n) b d k z.1 z.2 :=
    (err_measurable b d k).comp (f := fun z : Ω × ℝ ↦ ((initial n, z.1), z.2)) (by fun_prop)
  have h : Measurable fun z : Ω × ℝ ↦ residual (initial n) b d (b - d) z.1 z.2 :=
    Measurable.mul (by fun_prop) ((hm true).sub (hm false))
  exact measurable_const.mul (measurable_const.add
    h.stronglyMeasurable.integral_prod_right'.measurable)

/-- For an initial forest, the scheduled birth predicate is the original birth predicate. -/
public theorem born_initial (i : ℕ) (p : List Bool) :
    Born (initial n) b d (i, p) w ↔ IsBorn n b d w i p := by
  induction p with
  | nil => by_cases h : i < n <;> simp [Born, initial, IsBorn, h]
  | cons a p ih =>
    simp only [Born, IsBorn, ← and_assoc] at ih ⊢
    exact and_congr_left' ih

/-- On the initial schedule, all potential birth times agree with the original forest. -/
public theorem start_initial (n : ℕ) (b d : ℝ) (w : Ω) (c : Cell) :
    start (initial n) b d c w = birthTime b d w c.1 c.2 := by
  by_cases h : c.1 < n <;> simp [start, initial, h]

/-- The scheduled population with all founders at time zero counts exactly `popSize`. -/
public theorem living_initial (n : ℕ) (b d t : ℝ) (w : Ω) :
    living (initial n) b d w t = {c | IsAlive n b d w t c} := by
  ext ⟨i, p⟩
  simp only [living, eligible, finish, mem_ofPred_eq, born_initial, start_initial, IsAlive, BornBy]

/-- The initial schedule has exactly `n` entered roots at any nonnegative time. -/
public theorem roots_initial (n : ℕ) (ht : 0 ≤ t) : (roots (initial n) t).ncard = n := by
  have he : roots (initial n) t = Iio n := by
    ext i
    by_cases h : i < n <;> simp [roots, initial, h, ht]
  rw [he, show (Iio n : Set ℕ) = ↑(Finset.range n) by ext; simp, ncard_coe_finset,
    Finset.card_range]

private theorem summable_initial (n : ℕ) (q : ℝ) : Summable (rootWeight (initial n) q) := by
  apply summable_of_ne_finset_zero (s := Finset.range n)
  intro i hi
  simp only [Finset.mem_range] at hi
  simp [rootWeight, initial, hi]

private theorem integrable_initial (n : ℕ) (hr : 0 < b - d) :
    IntegrableOn (fun t ↦ exp (-(b - d) * t) * (roots (initial n) t).ncard) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), exp (-(b - d) * t) * (roots (initial n) t).ncard) =
      (n : ℝ) / (b - d) := by
  have he : (fun t ↦ exp (-(b - d) * t) * (roots (initial n) t).ncard) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ exp (-(b - d) * t) * (n : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [roots_initial n (le_of_lt ht)]
  refine ⟨((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).mul_const (n : ℝ)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hr),
    mul_zero, exp_zero, neg_div_neg_eq]
  ring

/-- Almost surely for nonnegative rates with positive growth, the initial forest is locally
finite, the normalized population tends to its nonnegative integral value, and the normalized
area tends to that value divided by the growth rate. -/
public theorem initial_limit (n : ℕ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) :
    ∀ᵐ w ∂P, LocallyFinite (initial n) b d w ∧ 0 ≤ value n b d w ∧
      Tendsto (fun t ↦ exp (-(b - d) * t) * popSize n b d t w) atTop (𝓝 (value n b d w)) ∧
      Tendsto (fun t ↦ exp (-(b - d) * t) * ∫ u in (0 : ℝ)..t, (popSize n b d u w : ℝ))
        atTop (𝓝 (value n b d w / (b - d))) := by
  let q := 3 * (b - d) / 2
  have hq : 0 < q := by unfold q; positivity
  have hg : 0 < b + d := by linarith
  have hs := summable_initial n q
  have hz : Tendsto (fun t ↦ exp (-(b - d) * t) * (roots (initial n) t).ncard) atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_mul hr).mul_const (n : ℝ)
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [roots_initial n ht]
  filter_upwards [good_ae hb hd hg hq (by unfold q; linarith) hs
    (show q < 2 * (b - d) by unfold q; linarith)] with w hw
  obtain ⟨ha, hp⟩ := hw.dominant hg hq hr (integrable_initial n hr).1 hz
  have he (t : ℝ) : size (initial n) b d w t = (popSize n b d t w : ℝ) := by
    rw [size, living_initial, popSize]
  simp only [area, he] at ha hp
  refine ⟨hw.finite hq, ge_of_tendsto hp (Eventually.of_forall fun _ ↦ by positivity), hp, ?_⟩
  rw [value, mul_div_cancel_left₀ _ hr.ne']
  exact ha

private theorem mean_error (n : ℕ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) (k : Bool) :
    Integrable (fun z : Ω × ℝ ↦ exp (-(b - d) * z.2) * err (initial n) b d k z.1 z.2)
      ((P).prod (volume.restrict (Ioi 0))) ∧
    (∫ w, ∫ t in Ioi (0 : ℝ), exp (-(b - d) * t) * err (initial n) b d k w t ∂volume ∂P) = 0 := by
  let q := 3 * (b - d) / 2
  obtain ⟨hi, hc⟩ := error_integrable hb hd (by linarith) (show 0 < q by unfold q; positivity)
    (by unfold q; linarith) (summable_initial n q) k (show q < 2 * (b - d) by unfold q; linarith)
  refine ⟨hi, ?_⟩
  rw [← integral_prod _ hi, integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [integral_const_mul, hc t (le_of_lt ht), mul_zero, Pi.zero_apply]

/-- For nonnegative rates with positive growth the limit from `n` founders is integrable
with expectation `n`. -/
public theorem value_mean (n : ℕ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) :
    Integrable (value n b d) P ∧ (∫ w, value n b d w ∂P) = n := by
  obtain ⟨ha, ea⟩ := mean_error n hb hd hr true
  obtain ⟨he, ee⟩ := mean_error n hb hd hr false
  let F := fun k w t ↦ exp (-(b - d) * t) * err (initial n) b d k w t
  let A := fun k w ↦ ∫ t in Ioi (0 : ℝ), F k w t
  have hi : Integrable (fun w ↦ A true w - A false w) P :=
    ha.integral_prod_left.sub he.integral_prod_left
  have hc := integrable_const (μ := P) ((n : ℝ) / (b - d))
  have h : value n b d =ᵐ[P] fun w ↦ (b - d) * ((n : ℝ) / (b - d) + (A true w - A false w)) := by
    filter_upwards [ha.prod_right_ae, he.prod_right_ae] with w hw hw'
    simp only [value, mass, (integrable_initial n hr).2, residual, mul_sub]
    rw [integral_sub hw hw']
  refine ⟨((hc.add hi).const_mul _).congr h.symm, ?_⟩
  rw [integral_congr_ae h, integral_const_mul, integral_add hc hi, integral_const, probReal_univ,
    one_smul, integral_sub ha.integral_prod_left he.integral_prod_left, ea, ee, sub_zero, add_zero]
  field_simp

private theorem alive_ancestor (ht : 0 ≤ t) (i : ℕ) (p : List Bool) (hp : IsBorn n b d w i p)
    (he : t < birthTime b d w i p + lifetime b d w (i, p)) :
    ∃ c, IsAlive n b d w t c := by
  induction p with
  | nil => exact ⟨(i, []), ⟨hp, ht⟩, he⟩
  | cons a p ih =>
    rcases le_or_gt (birthTime b d w i (a :: p)) t with h | h
    · exact ⟨(i, a :: p), ⟨hp, h⟩, he⟩
    · exact ih hp.1 h

/-- In a locally finite initial forest, zero population at a nonnegative time implies zero
population at every later time. -/
public theorem stays_zero (hf : LocallyFinite (initial n) b d w) (ht : 0 ≤ t)
    (hz : popSize n b d t w = 0) (hu : t ≤ u) : popSize n b d u w = 0 := by
  have hfin (x : ℝ) : {c | IsAlive n b d w x c}.Finite := by
    rw [← living_initial]; exact hf.finite_living x
  rw [popSize, ncard_eq_zero (hfin t)] at hz
  rw [popSize, ncard_eq_zero (hfin u)]
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨i, p⟩ hc
  obtain ⟨c, h⟩ := alive_ancestor ht i p hc.1.1 (hu.trans_lt hc.2)
  exact (eq_empty_iff_forall_notMem.mp hz c) h

/-- In a locally finite initial forest, extinction at any nonnegative time is equivalent to
extinction at some natural time. -/
public theorem extinct_iff (hf : LocallyFinite (initial n) b d w) :
    extinct n b d w ↔ ∃ t : ℝ, 0 ≤ t ∧ popSize n b d t w = 0 := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, Nat.cast_nonneg _, hm⟩, ?_⟩
  rintro ⟨t, ht, hz⟩
  obtain ⟨m, hm⟩ := exists_nat_gt t
  exact ⟨m, stays_zero hf ht hz hm.le⟩

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
