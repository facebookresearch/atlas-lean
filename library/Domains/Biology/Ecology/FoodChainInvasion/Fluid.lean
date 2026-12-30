/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain
public import MathlibExt.Analysis.InnerProductSpace.ShiftFredholmIndex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fluid limits of a tridiagonal food chain

At a differentiability point, the positive derivatives of cumulative densities form
an initial segment. The first missing species has the invasion rate of that segment.
Weights chosen from the top down turn each shortage into the same unit drift, so
absolute continuity determines the cumulative densities from zero initial log levels.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams

open MathlibExt.Analysis.InnerProductSpace.ShiftFredholmIndex renaming extZeroFun → densityAt
open MeasureTheory Set Filter Topology
open scoped NNReal

variable {p : FoodChainParams} {j k : ℕ}

/-- The three entries of row `i` acting on a vector of length `m`, including the two
boundary cases where a neighbor is absent. -/
theorem chainMatrix_row (p : FoodChainParams) {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    (p.chainMatrix m).mulVec v i =
      (if 0 < i.val then p.conv i * densityAt v (i.val - 1) else 0) -
        p.comp i * v i - p.pred i * densityAt v (i.val + 1) := by
  have select (r : ℕ) : (∑ c : Fin m, if c.val = r then v c else 0) = densityAt v r := by
    by_cases hr : r < m
    · rw [Finset.sum_eq_single_of_mem (⟨r, hr⟩ : Fin m) (Finset.mem_univ _) (by
        intro b _ hb
        exact ite_eq_right (fun he => hb (Fin.ext he)))]
      simp [densityAt, hr]
    · rw [Finset.sum_eq_zero (fun c _ => ite_eq_right (by omega))]
      simp [densityAt, hr]
  have diag : v i = (∑ c : Fin m, if c.val = i.val then v c else 0) := by
    rw [select]; simp [densityAt]
  have factor (x : ℝ) : (if 0 < i.val then p.conv i * x else 0) =
      (if 0 < i.val then p.conv i else 0) * x := by split <;> simp
  rw [diag, ← select, ← select, factor]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  unfold chainMatrix
  split_ifs <;> first | omega | ring

/-- Each predator has a strictly positive noise-corrected death rate. -/
theorem rateDeath_pos (p : FoodChainParams) (i : ℕ) (hi : 0 < i) (hin : i < p.n) :
    0 < p.rateDeath i hin := by
  have hdiag : 0 ≤ p.noiseDiag i hin := by
    unfold noiseDiag cov
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_self_nonneg _
  exact add_pos_of_pos_of_nonneg (p.hdeath i hi hin) (div_nonneg hdiag (by norm_num))

/-- The algebra needed for fluid limits: a unit determinant for each nonempty prefix
and the sign test at its last species. -/
structure PrefixAlgebra (p : FoodChainParams) : Prop where
  unit : ∀ k, 0 < k → k ≤ p.n → IsUnit (p.chainMatrix k).det
  sign : ∀ k (hk : k < p.n), 0 < p.chainSol (k + 1) hk ⟨k, by omega⟩ ↔
    0 < p.invasionRate k hk

/-- All species below `j` have positive invasion rates, and no species at or above `j`
has a positive invasion rate. -/
def InvasionCut (p : FoodChainParams) (j : ℕ) : Prop :=
  ∀ i : Fin p.n, 0 < p.invasionRate i i.isLt ↔ i.val < j

/-- Cumulative change in log density without the noise increment, for elapsed time `t`
and integrated densities `v`. -/
def logStep (p : FoodChainParams) (t : ℝ) (v : State p) : State p :=
  fun i => (p.chainMatrix p.n).mulVec v i - p.chainRHS p.n le_rfl i * t

/-- The equilibrium of the first `k ≤ n` levels, with zeros above them. -/
def equilibrium (p : FoodChainParams) (k : ℕ) (hk : k ≤ p.n) : State p :=
  fun i => densityAt (p.chainSol k hk) i

/-- The log slopes for a prefix of length `k`: zero on that prefix, the invasion rate
at the first missing species and negative corrected death rates thereafter. -/
def logSlope (p : FoodChainParams) (k : ℕ) : State p :=
  fun i => if i.val < k then 0 else if i.val = k then p.invasionRate i i.isLt
    else -p.rateDeath i i.isLt

private lemma zero_above_gap {v : State p} (hv : ∀ i, 0 ≤ v i)
    (he : ∀ i, 0 < v i → p.logStep 1 v i = 0) (hk : densityAt v k = 0) :
    ∀ i : ℕ, k ≤ i → densityAt v i = 0 := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact hk
  | succ i hi ih =>
    by_cases hin : i + 1 < p.n
    · let l : Fin p.n := ⟨i + 1, hin⟩
      change densityAt v l.val = 0
      rw [densityAt, dite_eq_left hin]
      refine le_antisymm (le_of_not_gt fun hpos => ?_) (hv l)
      have hz := he l hpos
      have hpred : 0 ≤ p.pred (i + 1) * densityAt v (i + 1 + 1) := by
        unfold densityAt
        split
        · exact mul_nonneg (p.hpred _ ‹_›).le (hv _)
        · simp
      simp [logStep, chainMatrix_row, chainRHS, l, ih] at hz
      linarith [mul_pos (p.hcomp _ hin) hpos, p.rateDeath_pos _ (Nat.succ_pos i) hin]
    · simp [densityAt, hin]

private lemma restrict_solution {v : State p} (hk : k ≤ p.n)
    (hbelow : ∀ i : Fin p.n, i.val < k → p.logStep 1 v i = 0)
    (habove : ∀ i : ℕ, k ≤ i → densityAt v i = 0) :
    (p.chainMatrix k).mulVec (fun i => v ⟨i, i.isLt.trans_le hk⟩) = p.chainRHS k hk := by
  have hv (l : ℕ) : densityAt (fun i : Fin k => v ⟨i, i.isLt.trans_le hk⟩) l =
      densityAt v l := by
    rcases lt_or_ge l k with hl | hl
    · simp [densityAt, hl, hl.trans_le hk]
    · rw [habove l hl]
      simp [densityAt, hl.not_gt]
  funext i
  have hi := hbelow ⟨i, i.isLt.trans_le hk⟩ i.isLt
  rw [logStep, mul_one, sub_eq_zero, chainMatrix_row] at hi
  simpa only [chainMatrix_row, hv, chainRHS] using hi

private lemma active_prefix (halg : p.PrefixAlgebra) (hj : p.InvasionCut j)
    {v : State p} (hv : ∀ i, 0 ≤ v i) (he : ∀ i, 0 < v i → p.logStep 1 v i = 0) :
    ∃ k, ∃ hk : k ≤ p.n, k ≤ j ∧ (∀ i, 0 < v i ↔ i.val < k) ∧
      v = p.equilibrium k hk ∧ p.logStep 1 v = p.logSlope k := by
  classical
  have hex : ∃ l, densityAt v l = 0 := ⟨p.n, by simp [densityAt]⟩
  generalize hkdef : Nat.find hex = k
  have hk : k ≤ p.n := hkdef ▸ Nat.find_min' hex (by simp [densityAt])
  have habove := zero_above_gap hv he (show densityAt v k = 0 from hkdef ▸ Nat.find_spec hex)
  have hpos (i : Fin p.n) : 0 < v i ↔ i.val < k := by
    have hi : densityAt v i = v i := by simp [densityAt]
    constructor
    · intro hp
      by_contra! h
      exact hp.ne' (hi.symm.trans (habove i h))
    · intro h
      exact lt_of_le_of_ne (hv i) fun hz => Nat.find_min hex (hkdef.symm ▸ h) (hi.trans hz.symm)
  clear hkdef
  have hbelow (i : Fin p.n) (hi : i.val < k) := he i ((hpos i).mpr hi)
  have hs : (fun i : Fin k => v ⟨i, i.isLt.trans_le hk⟩) = p.chainSol k hk := by
    rcases k.eq_zero_or_pos with hz | hk0
    · funext i
      have := i.isLt
      omega
    unfold chainSol
    rw [← restrict_solution hk hbelow habove, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (halg.unit k hk0 hk), Matrix.one_mulVec]
  have hkj : k ≤ j := by
    by_contra! h
    cases k with
    | zero => omega
    | succ k =>
      have hlast : 0 < p.chainSol (k + 1) hk ⟨k, by omega⟩ := by
        rw [← hs]
        exact (hpos _).mpr (Nat.lt_succ_self k)
      exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ h))
        ((hj ⟨k, hk⟩).mp ((halg.sign k hk).mp hlast))
  refine ⟨k, hk, hkj, hpos, ?_, ?_⟩
  · funext i
    unfold equilibrium densityAt
    split
    · rw [← hs]
    · simpa [densityAt] using habove i (by omega)
  funext i
  rcases lt_or_ge i.val k with hi | hi
  · simpa [logSlope, hi] using hbelow i hi
  have hz : v i = 0 := by simpa [densityAt] using habove i hi
  rw [logStep, chainMatrix_row, hz, habove (i.val + 1) (by omega)]
  rcases hi.eq_or_lt with heq | hgt
  · subst k
    by_cases hi0 : i.val = 0
    · simp [logSlope, chainRHS, invasionRate, hi0]
    have hprev' : i.val - 1 < p.n := by omega
    simp [logSlope, chainRHS, invasionRate, hi0, Nat.pos_of_ne_zero hi0, densityAt,
      ← hs, hprev']
    ring
  · simp [logSlope, chainRHS, hgt.not_gt, ne_of_gt hgt, show i.val ≠ 0 by omega,
      habove (i.val - 1) (by omega)]

/-- Weights supported on the first `j` levels, positive there, whose scalar product
with the slopes of each shorter chain is one. -/
structure DriftWeights (p : FoodChainParams) (j : ℕ) (w : State p) : Prop where
  pos : ∀ i, i.val < j → 0 < w i
  vanish : ∀ i, j ≤ i.val → w i = 0
  unit : ∀ k, k < j → ∑ i, w i * p.logSlope k i = 1

private lemma weights_from (hj : j ≤ p.n) (hc : p.InvasionCut j) (d : ℕ) (hd : d ≤ j) :
    ∃ w : State p, (∀ i, d ≤ i.val → i.val < j → 0 < w i) ∧
      (∀ i, i.val < d ∨ j ≤ i.val → w i = 0) ∧
      ∀ k, d ≤ k → k < j → ∑ i, w i * p.logSlope k i = 1 := by
  induction hd using Nat.decreasingInduction with
  | self =>
    refine ⟨0, fun i h h' => (h'.not_ge h).elim, fun _ _ => rfl, ?_⟩
    exact fun _ h h' => (h'.not_ge h).elim
  | of_succ d hd ih =>
    obtain ⟨w, hp, hz, hw⟩ := ih
    let r : Fin p.n := ⟨d, hd.trans_le hj⟩
    let s := ∑ i, w i * p.logSlope d i
    have hs : s ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      by_cases hi : i.val < d + 1 ∨ j ≤ i.val
      · simp [hz i hi]
      have hgt : d < i.val := by omega
      have hw' := hp i hgt (by omega)
      rw [logSlope, ite_eq_right hgt.not_gt, ite_eq_right hgt.ne']
      exact mul_nonpos_of_nonneg_of_nonpos hw'.le
        (neg_nonpos.mpr (p.rateDeath_pos i (by omega) i.isLt).le)
    have hr := (hc r).mpr hd
    let b := (1 - s) / p.invasionRate r r.isLt
    have hb : 0 < b := div_pos (by linarith) hr
    refine ⟨fun i => w i + if i = r then b else 0, ?_, ?_, ?_⟩
    · intro i hdi hij
      by_cases hi : i = r
      · subst i
        simpa [hz r (.inl (Nat.lt_succ_self d))] using hb
      have hne : i.val ≠ d := fun he => hi (Fin.ext he)
      simpa [hi] using hp i (by omega) hij
    · intro i hi
      have hne : i ≠ r := by rintro rfl; simp [r] at hi; omega
      simp [hne, hz i (by omega)]
    · intro k hk hkj
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rcases hk.eq_or_lt with rfl | hlt
      · change s + b * p.logSlope d r = 1
        have he : p.logSlope d r = p.invasionRate r r.isLt := by simp [logSlope, r]
        rw [he, show b * p.invasionRate r r.isLt = 1 - s from div_mul_cancel₀ _ hr.ne']
        ring
      · rw [hw k hlt hkj]
        simp [logSlope, r, hlt]

/-- For a cut `j ≤ n` at the end of the positive invasion rates, there are drift weights,
including the zero vector when `j = 0`. -/
theorem InvasionCut.exists_weights (hc : p.InvasionCut j) (hj : j ≤ p.n) :
    ∃ w, p.DriftWeights j w := by
  obtain ⟨w, hpos, hz, hunit⟩ := weights_from hj hc 0 (Nat.zero_le _)
  exact ⟨w, fun i => hpos i (Nat.zero_le _), fun i h => hz i (.inr h),
    fun k => hunit k (Nat.zero_le _)⟩

/-- A fluid path on `[0,1]`: cumulative densities start at zero, are Lipschitz and
nondecreasing, and are locally constant at interior times where the corresponding
log level is strictly negative. All log levels are nonpositive throughout. -/
structure FluidPath (p : FoodChainParams) (a : State p) (q : ℝ → State p) : Prop where
  start : q 0 = 0
  lip : ∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (fun t => q t i) (Icc (0 : ℝ) 1)
  mono : ∀ i, MonotoneOn (fun t => q t i) (Icc (0 : ℝ) 1)
  bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, a i + p.logStep t (q t) i ≤ 0
  flat : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, a i + p.logStep t (q t) i < 0 →
    ∀ᶠ s in 𝓝 t, q s i = q t i

variable {a w : State p} {q : ℝ → State p}

private def velocity (q : ℝ → State p) (t : ℝ) : State p :=
  fun i => deriv (fun s => q s i) t

private lemma coord_ac (h : p.FluidPath a q) (i : Fin p.n) :
    AbsolutelyContinuousOnInterval (fun t => q t i) 0 1 := by
  obtain ⟨K, hK⟩ := h.lip i
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
  rwa [uIcc_of_le zero_le_one]

private lemma step_deriv {t : ℝ} (hd : ∀ i, DifferentiableAt ℝ (fun s => q s i) t)
    (i : Fin p.n) : HasDerivAt (fun s => p.logStep s (q s) i)
      (p.logStep 1 (velocity q t) i) t := by
  simp only [logStep, Matrix.mulVec, dotProduct, velocity]
  apply HasDerivAt.sub _ ((hasDerivAt_id' t).const_mul _)
  exact HasDerivAt.fun_sum fun l _ => (hd l).hasDerivAt.const_mul _

private lemma complementarity (h : p.FluidPath a q) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      (∀ i, 0 ≤ velocity q t i) ∧ (∀ i, 0 < velocity q t i →
        a i + p.logStep t (q t) i = 0 ∧ p.logStep 1 (velocity q t) i = 0) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
  have hd : ∀ᵐ t, ∀ i, t ∈ uIcc (0 : ℝ) 1 → DifferentiableAt ℝ (fun s => q s i) t :=
    ae_all_iff.mpr fun i => (coord_ac h i).ae_differentiableAt
  filter_upwards [hd] with t ht ht'
  have hmem := Icc_mem_nhds ht'.1 ht'.2
  have hdiff (i) := ht i (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht')
  constructor
  · intro i
    unfold velocity
    rw [← derivWithin_of_mem_nhds hmem]
    exact (h.mono i).derivWithin_nonneg
  intro i hi
  have heq : a i + p.logStep t (q t) i = 0 := by
    refine (h.bound t (Ioo_subset_Icc_self ht') i).eq_or_lt.resolve_right fun hneg => ?_
    have hc : HasDerivAt (fun s => q s i) 0 t :=
      (hasDerivAt_const t (q t i)).congr_of_eventuallyEq (h.flat t ht' i hneg)
    exact hi.ne' hc.deriv
  refine ⟨heq, ?_⟩
  have hmax : IsLocalMax (fun s => a i + p.logStep s (q s) i) t := by
    filter_upwards [hmem] with s hs using (h.bound s hs i).trans_eq heq.symm
  exact hmax.hasDerivAt_eq_zero ((step_deriv hdiff i).const_add _)

private lemma velocity_integral (h : p.FluidPath a q) (i : Fin p.n) :
    IntegrableOn (fun t => velocity q t i) (Ioc (0 : ℝ) 1) ∧
    (∫ t in Ioc (0 : ℝ) 1, velocity q t i) = q 1 i := by
  have ha := coord_ac h i
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ha.intervalIntegrable_deriv, ?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simpa [h.start, velocity] using ha.integral_deriv_eq_sub

private lemma weighted_integral (h : p.FluidPath a q) (w : State p) :
    IntegrableOn (fun t => ∑ i, w i * p.logStep 1 (velocity q t) i) (Ioc (0 : ℝ) 1) ∧
    (∫ t in Ioc (0 : ℝ) 1, ∑ i, w i * p.logStep 1 (velocity q t) i) =
      ∑ i, w i * p.logStep 1 (q 1) i := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hi (i l : Fin p.n) (_ : l ∈ Finset.univ) :
      Integrable (fun t => p.chainMatrix p.n i l * velocity q t l) μ :=
    (show Integrable (fun t => velocity q t l) μ from (velocity_integral h l).1).const_mul _
  have hb (i : Fin p.n) : Integrable (fun _ : ℝ => p.chainRHS p.n le_rfl i * 1) μ :=
    integrable_const _
  have hr (i : Fin p.n) (_ : i ∈ Finset.univ) :
      Integrable (fun t => w i * p.logStep 1 (velocity q t) i) μ :=
    ((integrable_finsetSum _ (hi i)).sub (hb i)).const_mul _
  refine ⟨integrable_finsetSum _ hr, ?_⟩
  rw [integral_finsetSum _ hr]
  apply Finset.sum_congr rfl
  intro i _
  simp only [integral_const_mul, logStep, Matrix.mulVec, dotProduct]
  rw [integral_sub (integrable_finsetSum _ (hi i)) (hb i), integral_finsetSum _ (hi i)]
  simp [μ, integral_const_mul, (velocity_integral h _).2, Real.volume_real_Ioc]

/-- At almost every time of a fluid path, the velocity is the equilibrium on a prefix
no longer than the invasion cut, the log increments computed from that velocity are
its slopes, and the weighted
log drift is one for every shorter prefix and zero at the cut. The active coordinates
have log level zero. Assumes prefix algebra and drift weights for the cut. -/
theorem FluidPath.classify (h : p.FluidPath a q) (halg : p.PrefixAlgebra)
    (hc : p.InvasionCut j) (hw : p.DriftWeights j w) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      ∃ k, ∃ hk : k ≤ p.n, k ≤ j ∧
      (∀ i : Fin p.n, deriv (fun s => q s i) t = p.equilibrium k hk i) ∧
      (∀ i : Fin p.n, i.val < k → a i + p.logStep t (q t) i = 0) ∧
      p.logStep 1 (fun i => deriv (fun s => q s i) t) = p.logSlope k ∧
      (∑ i, w i * p.logStep 1 (fun i => deriv (fun s => q s i) t) i) =
        if k < j then 1 else 0 := by
  filter_upwards [complementarity h] with t ht
  obtain ⟨k, hk, hkj, hp, hv, hs⟩ := active_prefix halg hc ht.1 fun i hi => (ht.2 i hi).2
  refine ⟨k, hk, hkj, congrFun hv, fun i hi => (ht.2 i ((hp i).mpr hi)).1, hs, ?_⟩
  change ∑ i, w i * p.logStep 1 (velocity q t) i = _
  rw [hs]
  split
  · exact hw.unit _ ‹_›
  apply Finset.sum_eq_zero
  intro i _
  rcases lt_or_ge i.val k with hi | hi
  · simp [logSlope, hi]
  · simp [hw.vanish i (by omega)]

/-- If a survivor stays strictly below zero throughout the interior of the fluid
interval, the weighted log levels increase by one. Assumes prefix algebra and drift
weights for an invasion cut. -/
theorem FluidPath.unit_gain (h : p.FluidPath a q) (halg : p.PrefixAlgebra)
    (hc : p.InvasionCut j) (hw : p.DriftWeights j w) (i : Fin p.n) (hi : i.val < j)
    (hneg : ∀ t ∈ Ioo (0 : ℝ) 1, a i + p.logStep t (q t) i < 0) :
    ∑ l, w l * p.logStep 1 (q 1) l = 1 := by
  rw [← (weighted_integral h w).2]
  have hmem : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have hone : (fun t => ∑ l, w l * p.logStep 1 (velocity q t) l) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) 1)] fun _ => 1 := by
    filter_upwards [h.classify halg hc hw, hmem] with t ht ht'
    obtain ⟨k, _, hkj, _, he, _, hd⟩ := ht
    have hk : k < j := hkj.lt_of_ne fun e => (hneg t ht').ne (he i (e.symm ▸ hi))
    exact hd.trans (ite_eq_left hk)
  rw [integral_congr_ae hone]
  simp [Real.volume_real_Ioc]

/-- From zero initial log levels, the terminal cumulative densities and log levels of
a fluid path are the equilibrium and the log slopes of the invasion cut `j ≤ n`.
Assumes prefix algebra. The result includes the empty and full prefixes. -/
theorem FluidPath.from_zero (h : p.FluidPath 0 q) (halg : p.PrefixAlgebra)
    (hc : p.InvasionCut j) (hj : j ≤ p.n) :
    q 1 = p.equilibrium j hj ∧ p.logStep 1 (q 1) = p.logSlope j := by
  obtain ⟨w, hw⟩ := hc.exists_weights hj
  have hall := h.classify halg hc hw
  obtain ⟨hint, hval⟩ := weighted_integral h w
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun t => ∑ i, w i * p.logStep 1 (velocity q t) i := by
    filter_upwards [hall] with t ht
    obtain ⟨k, _, _, _, _, _, hsum⟩ := ht
    change (0 : ℝ) ≤ ∑ i, w i * p.logStep 1 (fun i => deriv (fun s => q s i) t) i
    rw [hsum]
    split <;> simp
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hint).mp (le_antisymm (by
    rw [hval]
    apply Finset.sum_nonpos
    intro i _
    have hw' : 0 ≤ w i := by
      rcases lt_or_ge i.val j with hi | hi
      · exact (hw.pos i hi).le
      · exact (hw.vanish i hi).ge
    exact mul_nonpos_of_nonneg_of_nonpos hw' (by simpa using h.bound 1 ⟨zero_le_one, le_rfl⟩ i))
    (integral_nonneg_of_ae hn))
  have hmax : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      velocity q t = p.equilibrium j hj ∧ p.logStep 1 (velocity q t) = p.logSlope j := by
    filter_upwards [hall, hz] with t ht hzero
    obtain ⟨k, hk, hkj, hq, _, hs, hsum⟩ := ht
    obtain hlt | rfl := hkj.lt_or_eq
    · rw [ite_eq_left hlt] at hsum
      exact (one_ne_zero (hsum.symm.trans hzero)).elim
    exact ⟨funext hq, hs⟩
  have heq : q 1 = p.equilibrium j hj := by
    funext i
    rw [← (velocity_integral h i).2, integral_congr_ae
      (g := fun _ => p.equilibrium j hj i) (hmax.mono fun t ht => congrFun ht.1 i)]
    simp [Real.volume_real_Ioc]
  refine ⟨heq, ?_⟩
  have : NeZero (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp [Measure.restrict_eq_zero]⟩
  obtain ⟨t, ht, hs⟩ := hmax.exists
  rwa [heq, ← ht]

end Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams
