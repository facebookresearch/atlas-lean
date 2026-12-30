/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Transcriptomics.GenerationStructuredBranchingSDE
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import MathlibExt.Analysis.PDE.GaussianSmoothing

/-!
# The generation-structured master equation of a branching SDE

The expected empirical measures of the generations of a binary branching gradient SDE solve the
weak generation-structured master equation, and their sum, the total intensity, solves the weak
equation with reaction coefficient `b - d`.

## Main results

* `WantedExt.Biology.GenerationStructuredBranchingSDEWanted.generation_structured_master_equation`:
  for probability measures `P` and `μ₀`, `τ ≥ 0`, differentiable potentials `Ψ t` with jointly
  measurable gradients that are Lipschitz with one constant, and measurable nonnegative rates `b`
  and `d` with `b + d` bounded above, the intensities of an `IsBranchingSDE` realization are finite,
  represent the expected pairings with bounded measurable functions, start from `μ₀` in generation
  zero and from zero in the later ones, vanish in generation `-1`, and satisfy the time-integrated
  generation equations for compactly supported `C²` tests; the same holds for the total intensity,
  which is the sum of the intensities of the generations.

## Proof outline

Almost surely, the path of a born cell agrees with a measurable functional `flow` of its birth
time, birth position and driving path, obtained by Picard iteration. For a deterministic start,
Dynkin's formula for the flow
killed at rate `b + d` follows from the heat equation for Gaussian averages of the test function
along finer and finer partitions of the time interval. The birth data of a cell agree almost surely
with a measurable function of the founder state and the drivers of earlier generations, hence are
independent of the cell's own drivers, so the formula
extends to random birth data. The exponential clock turns survival into the killing factor, and the
uniform mark makes the daughters appear at rate `b` along the killed path. Summing over the
`2 ^ m` cells of generation `m` gives the generation equations. A cell of generation `m` is born
before time `t` with probability at most `(C t) ^ m / m!`, where `C` bounds `b + d`, which allows
the summation over all generations.

Source: proof derived here for the generation-structured master equation stated in
`WantedExt.Biology.GenerationStructuredBranchingSDEWanted` (E. Ventre, A. Forrow,
N. Gadhiwala, P. Chakraborty, O. Angel and G. Schiebinger, "Trajectory inference for a
branching SDE model of cell differentiation via lineage tracing",
Journal of Mathematical Biology 92(5) (2026), 68, Proposition 5 (not read; unverified)).
-/

namespace WantedExt.Biology.GenerationStructuredBranchingSDEWanted

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Fundamental theorem of calculus for `F` whose increments are bounded by an absolutely
continuous `N`: `|F x - F y| ≤ |N x - N y|`. -/
private lemma integral_eq_sub_of_dominated {F F' N : ℝ → ℝ} {a b : ℝ}
    (hN : AbsolutelyContinuousOnInterval N a b)
    (hdom : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, |F x - F y| ≤ |N x - N y|)
    (hder : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt F (F' x) x) :
    ∫ x in a..b, F' x = F b - F a := by
  have hF : AbsolutelyContinuousOnInterval F a b := by
    rw [absolutelyContinuousOnInterval_iff] at hN ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hN ε hε
    refine ⟨δ, hδ, fun E hE hlt => lt_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) (h E hE hlt)⟩
    exact hdom _ (hE.1 i hi).1 _ (hE.1 i hi).2
  rw [← hF.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hder] with x hx hxm
  exact (hx (uIoc_subset_uIcc hxm)).deriv.symm

private lemma abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |Real.exp (-y) - Real.exp (-x)| ≤ y - x := by
  have h1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by
    have := Real.add_one_le_exp (-(y - x)); linarith
  have h4 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [abs_sub_comm, abs_of_nonneg (by linarith), h4]
  nlinarith [Real.exp_pos (-x)]

/-- Chain rule along an absolutely continuous curve with an exponential killing factor. -/
private lemma killed_chain_rule {θ : E → ℝ} {K : ℝ≥0} {C : ℝ} (hθ : Differentiable ℝ θ)
    (hK : LipschitzWith K θ) (hC : ∀ x, |θ x| ≤ C) {q : ℝ → E} {h : ℝ → ℝ}
    (hq : ∀ a b, IntervalIntegrable q volume a b) (hh : ∀ a b, IntervalIntegrable h volume a b)
    (h0 : ∀ r, 0 ≤ h r) (c : E) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ r in a..b, (fderiv ℝ θ (c + ∫ x in (0 : ℝ)..r, q x) (q r) -
        θ (c + ∫ x in (0 : ℝ)..r, q x) * h r) * Real.exp (-∫ x in (0 : ℝ)..r, h x) =
      θ (c + ∫ x in (0 : ℝ)..b, q x) * Real.exp (-∫ x in (0 : ℝ)..b, h x) -
        θ (c + ∫ x in (0 : ℝ)..a, q x) * Real.exp (-∫ x in (0 : ℝ)..a, h x) := by
  set Q : ℝ → E := fun r => c + ∫ x in (0 : ℝ)..r, q x with hQ
  set H : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..r, h x with hH
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hint : ∀ x y, IntervalIntegrable (fun r => K * ‖q r‖ + C * h r) volume x y := fun x y =>
    ((hq x y).norm.const_mul _).add ((hh x y).const_mul _)
  refine integral_eq_sub_of_dominated (F := fun r => θ (Q r) * Real.exp (-H r))
    ((hint a b).absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc) ?_ ?_
  · have key : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, x ≤ y →
        |θ (Q y) * Real.exp (-H y) - θ (Q x) * Real.exp (-H x)| ≤
          |(∫ r in a..y, (K * ‖q r‖ + C * h r)) - ∫ r in a..x, (K * ‖q r‖ + C * h r)| := by
      intro x hx y hy hxy
      rw [uIcc_of_le hab] at hx hy
      rw [intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
      have hHx : 0 ≤ H x := intervalIntegral.integral_nonneg (ha.trans hx.1) fun r _ => h0 r
      have hHy : 0 ≤ H y := intervalIntegral.integral_nonneg (ha.trans hy.1) fun r _ => h0 r
      have hHd : H y - H x = ∫ r in x..y, h r :=
        intervalIntegral.integral_interval_sub_left (hh _ _) (hh _ _)
      have hHm : H x ≤ H y := by
        have := intervalIntegral.integral_nonneg (μ := volume) hxy fun r _ => h0 r
        linarith
      have hQd : ‖Q y - Q x‖ ≤ ∫ r in x..y, ‖q r‖ := by
        have : Q y - Q x = ∫ r in x..y, q r := by
          simp only [hQ, add_sub_add_left_eq_sub]
          exact intervalIntegral.integral_interval_sub_left (hq _ _) (hq _ _)
        rw [this]
        exact intervalIntegral.norm_integral_le_integral_norm hxy
      have e1 : |θ (Q y) - θ (Q x)| ≤ K * ∫ r in x..y, ‖q r‖ := by
        have := hK.dist_le_mul (Q y) (Q x)
        rw [Real.dist_eq, dist_eq_norm] at this
        exact this.trans (by gcongr)
      have e2 := abs_exp_neg_sub_le hHx hHm
      have e3 : Real.exp (-H y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [intervalIntegral.integral_add ((hq x y).norm.const_mul _) ((hh x y).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hHd]
      refine le_trans ?_ (le_abs_self _)
      have e4 : θ (Q y) * Real.exp (-H y) - θ (Q x) * Real.exp (-H x) =
          (θ (Q y) - θ (Q x)) * Real.exp (-H y) +
            θ (Q x) * (Real.exp (-H y) - Real.exp (-H x)) := by ring
      rw [e4]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_right (abs_nonneg _) e3).trans e1
      · rw [abs_mul]
        exact mul_le_mul (hC _) e2 (abs_nonneg _) hC0
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · rw [abs_sub_comm (θ (Q x) * _), abs_sub_comm (∫ r in a..x, _)]
      exact key x hx y hy hxy
    · exact key y hy x hx hxy
  · have h0b : (0 : ℝ) ∈ uIcc 0 b := left_mem_uIcc
    filter_upwards [(hq 0 b).ae_hasDerivAt_integral, (hh 0 b).ae_hasDerivAt_integral]
      with x hx1 hx2 hx
    rw [uIcc_of_le hab] at hx
    have hx' : x ∈ uIcc 0 b := by
      rw [uIcc_of_le (ha.trans hab)]; exact ⟨ha.trans hx.1, hx.2⟩
    have d1 : HasDerivAt Q (q x) x := (hx1 hx' 0 h0b).const_add c
    have d2 : HasDerivAt H (h x) x := hx2 hx' 0 h0b
    have d3 := (hθ (Q x)).hasFDerivAt.comp_hasDerivAt x d1
    have d4 := d3.mul d2.neg.exp
    refine d4.congr_deriv ?_
    simp only [Function.comp_apply, Pi.neg_apply, hQ, hH]
    ring

/-- Summation along partitions: an increment identity with frozen arguments passes to the
diagonal. -/
private lemma sub_eq_integral_diagonal {g : ℝ → ℝ} {A B : ℝ → ℝ → ℝ} {α ℓ₁ ℓ₂ : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hα : IntervalIntegrable α volume 0 T)
    (hA : ∀ u v, 0 ≤ u → u ≤ v → v ≤ T → IntervalIntegrable (fun r => A r v) volume u v)
    (hB : ∀ u v, 0 ≤ u → u ≤ v → v ≤ T → IntervalIntegrable (fun r => B u r) volume u v)
    (hg : ∀ u v, 0 ≤ u → u ≤ v → v ≤ T →
      g v - g u = (∫ r in u..v, A r v) + ∫ r in u..v, B u r)
    (hbd : ∀ u r v, 0 ≤ u → u ≤ r → r ≤ v → v ≤ T → |A r v + B u r| ≤ α r)
    (hAl : ∀ r ∈ Ioc 0 T, ∀ v : ℕ → ℝ, (∀ n, r ≤ v n) → (∀ n, v n ≤ T) →
      Tendsto v atTop (𝓝 r) → Tendsto (fun n => A r (v n)) atTop (𝓝 (ℓ₁ r)))
    (hBl : ∀ r ∈ Ioc 0 T, ∀ u : ℕ → ℝ, (∀ n, 0 ≤ u n) → (∀ n, u n ≤ r) →
      Tendsto u atTop (𝓝 r) → Tendsto (fun n => B (u n) r) atTop (𝓝 (ℓ₂ r))) :
    g T - g 0 = ∫ r in (0 : ℝ)..T, (ℓ₁ r + ℓ₂ r) := by
  rcases hT.eq_or_lt with rfl | hT0
  · simp
  let k : ℕ → ℝ → ℕ := fun n r => ⌈(n + 1 : ℝ) * r / T⌉₊
  let up : ℕ → ℝ → ℝ := fun n r => T * k n r / (n + 1)
  let dn : ℕ → ℝ → ℝ := fun n r => T * ((k n r : ℝ) - 1) / (n + 1)
  let F : ℕ → ℝ → ℝ := fun n r => A r (up n r) + B (dn n r) r
  let t : ℕ → ℕ → ℝ := fun n i => T * i / (n + 1)
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have ht0 : ∀ n, t n 0 = 0 := fun n => by simp [t]
  have htT : ∀ n, t n (n + 1) = T := fun n => by
    simp only [t]; push_cast; field_simp
  have htm : ∀ n i, t n i ≤ t n (i + 1) := fun n i => by
    simp only [t]; push_cast
    have := hn n
    gcongr; linarith
  have ht0' : ∀ n i, 0 ≤ t n i := fun n i => by
    have := hn n
    simp only [t]; positivity
  have htT' : ∀ n i, i < n + 1 → t n (i + 1) ≤ T := fun n i hi => by
    rw [← htT n]
    simp only [t]
    have := hn n
    have : ((i + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hi
    gcongr
  -- the piece containing `r`
  have hk : ∀ n i r, r ∈ Ioc (t n i) (t n (i + 1)) → k n r = i + 1 := by
    intro n i r hr
    have hn' := hn n
    have h1 : (i : ℝ) < (n + 1 : ℝ) * r / T := by
      have := hr.1
      simp only [t] at this
      rw [div_lt_iff₀ hn'] at this
      rw [lt_div_iff₀ hT0]; linarith
    have h2 : (n + 1 : ℝ) * r / T ≤ ((i + 1 : ℕ) : ℝ) := by
      have := hr.2
      simp only [t] at this
      rw [le_div_iff₀ hn'] at this
      rw [div_le_iff₀ hT0]; linarith
    refine (Nat.ceil_eq_iff (Nat.succ_ne_zero i)).2 ⟨?_, h2⟩
    simpa using h1
  have hFe : ∀ n i, EqOn (F n) (fun r => A r (t n (i + 1)) + B (t n i) r)
      (Ioc (t n i) (t n (i + 1))) := by
    intro n i r hr
    simp only [F, up, dn, hk n i r hr, t]
    push_cast
    rw [add_sub_cancel_right]
  have hFi : ∀ n i, i < n + 1 → IntervalIntegrable (F n) volume (t n i) (t n (i + 1)) := by
    intro n i hi
    refine IntervalIntegrable.congr ?_ ((hA _ _ (ht0' n i) (htm n i) (htT' n i hi)).add
      (hB _ _ (ht0' n i) (htm n i) (htT' n i hi)))
    rw [uIoc_of_le (htm n i)]
    exact fun r hr => (hFe n i hr).symm
  have hsum : ∀ n, ∫ r in (0 : ℝ)..T, F n r = g T - g 0 := by
    intro n
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := F n) (μ := volume)
      (a := t n) (n := n + 1) (fun i hi => hFi n i hi)
    rw [ht0, htT] at h1
    rw [← h1]
    have h2 : ∀ i ∈ Finset.range (n + 1), ∫ r in t n i..t n (i + 1), F n r =
        g (t n (i + 1)) - g (t n i) := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      rw [hg _ _ (ht0' n i) (htm n i) (htT' n i hi),
        ← intervalIntegral.integral_add (hA _ _ (ht0' n i) (htm n i) (htT' n i hi))
          (hB _ _ (ht0' n i) (htm n i) (htT' n i hi))]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
      rw [uIoc_of_le (htm n i)] at hr
      exact hFe n i hr
    rw [Finset.sum_congr rfl h2, Finset.sum_range_sub (fun i => g (t n i)), ht0, htT]
  have hr0 : ∀ n r, r ∈ Ioc 0 T → 0 ≤ dn n r ∧ dn n r ≤ r ∧ r ≤ up n r ∧ up n r ≤ T ∧
      up n r ≤ r + T / (n + 1) ∧ r - T / (n + 1) ≤ dn n r := by
    intro n r hr
    have hn' := hn n
    have hx0 : 0 < (n + 1 : ℝ) * r / T := div_pos (mul_pos hn' hr.1) hT0
    have h1 : (n + 1 : ℝ) * r / T ≤ k n r := Nat.le_ceil _
    have h2 : (k n r : ℝ) < (n + 1 : ℝ) * r / T + 1 := Nat.ceil_lt_add_one hx0.le
    have h3 : (1 : ℝ) ≤ k n r := by
      have : 0 < k n r := Nat.ceil_pos.2 hx0
      exact_mod_cast this
    have h4 : (k n r : ℝ) ≤ n + 1 := by
      have : k n r ≤ n + 1 := by
        refine Nat.ceil_le.2 ?_
        push_cast
        rw [div_le_iff₀ hT0]
        exact mul_le_mul_of_nonneg_left hr.2 hn'.le
      exact_mod_cast this
    rw [div_le_iff₀ hT0] at h1
    have h2' : (k n r : ℝ) * T < (n + 1 : ℝ) * r + T := by
      have := mul_lt_mul_of_pos_right h2 hT0
      rwa [add_mul, div_mul_cancel₀ _ hT0.ne', one_mul] at this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (mul_nonneg hT0.le (by linarith)) hn'.le
    · rw [div_le_iff₀ hn']; nlinarith
    · rw [le_div_iff₀ hn']; nlinarith
    · rw [div_le_iff₀ hn']; nlinarith
    · rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']; nlinarith
    · rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']; nlinarith
  have hlim0 : Tendsto (fun n : ℕ => T / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hlim : Tendsto (fun n => ∫ r in (0 : ℝ)..T, F n r) atTop
      (𝓝 (∫ r in (0 : ℝ)..T, (ℓ₁ r + ℓ₂ r))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence α ?_ ?_ hα ?_
    · refine Eventually.of_forall fun n => ?_
      have := IntervalIntegrable.trans_iterate (f := F n) (μ := volume) (a := t n) (n := n + 1)
        (fun i hi => hFi n i hi)
      rw [ht0, htT] at this
      exact this.def'.aestronglyMeasurable
    · refine Eventually.of_forall fun n => ae_of_all _ fun r hr => ?_
      rw [uIoc_of_le hT] at hr
      obtain ⟨h1, h2, h3, h4, -, -⟩ := hr0 n r hr
      exact hbd _ _ _ h1 h2 h3 h4
    · refine ae_of_all _ fun r hr => ?_
      rw [uIoc_of_le hT] at hr
      refine (hAl r hr (fun n => up n r) (fun n => (hr0 n r hr).2.2.1)
        (fun n => (hr0 n r hr).2.2.2.1) ?_).add
        (hBl r hr (fun n => dn n r) (fun n => (hr0 n r hr).1) (fun n => (hr0 n r hr).2.1) ?_)
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hlim0.const_add r) (fun n => (hr0 n r hr).2.2.1)
          (fun n => (hr0 n r hr).2.2.2.2.1)
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa using hlim0.const_sub r) tendsto_const_nhds
          (fun n => (hr0 n r hr).2.2.2.2.2) (fun n => (hr0 n r hr).2.1)
  simp_rw [hsum] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Grönwall's inequality in integrated form. -/
private lemma integral_le_of_le_add_integral {φ α : ℝ → ℝ} {K T : ℝ} (hK : 0 ≤ K)
    (hφ : Continuous φ) (hα : Continuous α) (hα0 : ∀ t, 0 ≤ α t)
    (h : ∀ t ∈ Icc 0 T, φ t ≤ α t + K * ∫ r in (0 : ℝ)..t, φ r) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ r in (0 : ℝ)..t, φ r ≤ Real.exp (K * t) * ∫ r in (0 : ℝ)..t, α r := by
  let D : ℝ → ℝ := fun t =>
    Real.exp (-(K * t)) * (∫ r in (0 : ℝ)..t, φ r) - ∫ r in (0 : ℝ)..t, α r
  have hd : ∀ t,
      HasDerivAt D (Real.exp (-(K * t)) * (φ t - K * ∫ r in (0 : ℝ)..t, φ r) - α t) t := by
    intro t
    have h1 : HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, φ r) (φ t) t :=
      intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
        (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
    have h2 : HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, α r) (α t) t :=
      intervalIntegral.integral_hasDerivAt_right (hα.intervalIntegrable _ _)
        (hα.stronglyMeasurableAtFilter _ _) hα.continuousAt
    have h3 : HasDerivAt (fun t => Real.exp (-(K * t))) (Real.exp (-(K * t)) * (-(K * 1))) t :=
      (((hasDerivAt_id t).const_mul K).neg).exp
    refine ((h3.mul h1).sub h2).congr_deriv ?_
    ring
  have hanti : AntitoneOn D (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have h1 := h x ⟨hx.1.le, hx.2.le⟩
    have h2 : Real.exp (-(K * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hx.1])
    have h3 := Real.exp_pos (-(K * x))
    nlinarith [hα0 x]
  have h0 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [D, intervalIntegral.integral_same, mul_zero, sub_zero] at h0
  have h1 : Real.exp (K * t) * Real.exp (-(K * t)) = 1 := by rw [← Real.exp_add]; simp
  have h2 := mul_le_mul_of_nonneg_left (sub_nonpos.1 h0) (Real.exp_pos (K * t)).le
  rwa [← mul_assoc, h1, one_mul] at h2

end Analysis

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The values of a path at the times `j / (k + 1)`. -/
private noncomputable def grid (β : ℝ≥0 → E) : ℕ × ℕ → E :=
  fun i => β ((i.1 : ℝ≥0) / ((i.2 : ℝ≥0) + 1))

/-- Reconstruction of a continuous path from its values at the times `j / (k + 1)`. -/
private noncomputable def gridLim (W : ℕ × ℕ → E) (u : ℝ) : E :=
  limUnder atTop fun k : ℕ => W (⌊((k : ℝ) + 1) * u⌋₊, k)

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
private lemma gridLim_grid {β : ℝ≥0 → E} (hβ : Continuous β) (u : ℝ) :
    gridLim (grid β) u = β u.toNNReal := by
  refine Tendsto.limUnder_eq ((hβ.tendsto _).comp ?_)
  rw [← NNReal.tendsto_coe]
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  rcases le_total 0 u with hu | hu
  · have h2 := (tendsto_nat_floor_mul_div_atTop hu).comp h1
    rw [Real.coe_toNNReal _ hu]
    refine h2.congr fun k => ?_
    simp [mul_comm]
  · rw [Real.toNNReal_of_nonpos hu]
    refine tendsto_const_nhds.congr fun k => ?_
    have : ((k : ℝ) + 1) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hu
    simp [Nat.floor_of_nonpos this]

omit [NormedSpace ℝ E] in
private lemma measurable_gridLim :
    Measurable fun p : (ℕ × ℕ → E) × ℝ => gridLim p.1 p.2 := by
  refine (StronglyMeasurable.limUnder fun k => Measurable.stronglyMeasurable ?_).measurable
  have h1 : Measurable fun p : (ℕ × ℕ → E) × ℕ => p.1 (p.2, k) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply (j, k)
  exact h1.comp (measurable_fst.prodMk
    ((Nat.measurable_floor (R := ℝ)).comp (measurable_snd.const_mul ((k : ℝ) + 1))))

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma stronglyMeasurable_primitive {α : Type*} [MeasurableSpace α] {f : α × ℝ → E}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable fun p : α × ℝ => ∫ r in (0 : ℝ)..p.2, f (p.1, r) := by
  have h1 : StronglyMeasurable fun p : α × ℝ =>
      ∫ r, (Ioc 0 p.2).indicator (fun r => f (p.1, r)) r := by
    refine StronglyMeasurable.integral_prod_right'
      (f := fun z : (α × ℝ) × ℝ => (Ioc 0 z.1.2).indicator (fun r => f (z.1.1, r)) z.2) ?_
    have : (fun z : (α × ℝ) × ℝ => (Ioc 0 z.1.2).indicator (fun r => f (z.1.1, r)) z.2) =
        {z : (α × ℝ) × ℝ | 0 < z.2 ∧ z.2 ≤ z.1.2}.indicator (fun z => f (z.1.1, z.2)) := by
      ext z; simp [indicator_apply]
    rw [this]
    refine (hf.comp_measurable (by fun_prop)).indicator ?_
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop))
  have h2 : StronglyMeasurable fun p : α × ℝ =>
      ∫ r, (Ioc p.2 0).indicator (fun r => f (p.1, r)) r := by
    refine StronglyMeasurable.integral_prod_right'
      (f := fun z : (α × ℝ) × ℝ => (Ioc z.1.2 0).indicator (fun r => f (z.1.1, r)) z.2) ?_
    have : (fun z : (α × ℝ) × ℝ => (Ioc z.1.2 0).indicator (fun r => f (z.1.1, r)) z.2) =
        {z : (α × ℝ) × ℝ | z.1.2 < z.2 ∧ z.2 ≤ 0}.indicator (fun z => f (z.1.1, z.2)) := by
      ext z; simp [indicator_apply]
    rw [this]
    refine (hf.comp_measurable (by fun_prop)).indicator ?_
    exact (measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  convert h1.sub h2 using 1
  ext p
  simp only [Pi.sub_apply, intervalIntegral, integral_indicator measurableSet_Ioc]

/-- Picard iterates of the integral equation, as functions of the starting time, the starting
position and the driving path on the grid. -/
private noncomputable def picard (F : ℝ → E → E) (σ : ℝ) : ℕ → ℝ × E × (ℕ × ℕ → E) → ℝ → E
  | 0 => fun q _ => q.2.1
  | k + 1 => fun q u => q.2.1 - (∫ r in (0 : ℝ)..u, F (q.1 + r) (picard F σ k q r)) +
      σ • (gridLim q.2.2 u - gridLim q.2.2 0)

/-- Limit of Picard iterates for `F` (solves the integral equation under the hypotheses of
`flow_spec`). -/
private noncomputable def flow (F : ℝ → E → E) (σ : ℝ) (q : ℝ × E × (ℕ × ℕ → E)) (u : ℝ) : E :=
  limUnder atTop fun k => picard F σ k q (max u 0)

variable {F : ℝ → E → E} {K : ℝ≥0} {σ : ℝ}

private lemma measurable_picard (hF : Measurable (Function.uncurry F)) (k : ℕ) :
    Measurable fun p : (ℝ × E × (ℕ × ℕ → E)) × ℝ => picard F σ k p.1 p.2 := by
  induction k with
  | zero => exact measurable_fst.snd.fst
  | succ k ih =>
    have h1 : Measurable fun p : (ℝ × E × (ℕ × ℕ → E)) × ℝ =>
        F (p.1.1 + p.2) (picard F σ k p.1 p.2) :=
      hF.comp ((measurable_fst.fst.add measurable_snd).prodMk ih)
    have h2 := (stronglyMeasurable_primitive h1.stronglyMeasurable).measurable
    have h3 : Measurable fun p : (ℝ × E × (ℕ × ℕ → E)) × ℝ => gridLim p.1.2.2 p.2 :=
      measurable_gridLim.comp (measurable_fst.snd.snd.prodMk measurable_snd)
    have h4 : Measurable fun p : (ℝ × E × (ℕ × ℕ → E)) × ℝ => gridLim p.1.2.2 0 :=
      measurable_gridLim.comp (measurable_fst.snd.snd.prodMk measurable_const)
    exact (measurable_fst.snd.fst.sub h2).add ((h3.sub h4).const_smul σ)

private lemma measurable_flow (hF : Measurable (Function.uncurry F)) :
    Measurable fun p : (ℝ × E × (ℕ × ℕ → E)) × ℝ => flow F σ p.1 p.2 := by
  refine (StronglyMeasurable.limUnder fun k => Measurable.stronglyMeasurable ?_).measurable
  exact (measurable_picard hF k).comp (measurable_fst.prodMk (measurable_snd.max measurable_const))

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
private lemma norm_drift_le (hK : ∀ r, LipschitzWith K (F r)) (r : ℝ) (x : E) :
    ‖F r x‖ ≤ ‖F r 0‖ + K * ‖x‖ := by
  have h := (hK r).dist_le_mul x 0
  rw [dist_eq_norm, dist_zero_right] at h
  linarith [norm_le_norm_add_norm_sub' (F r x) (F r 0)]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The drift along a measurable, locally bounded curve is locally integrable. -/
private lemma intervalIntegrable_drift (hF : Measurable (Function.uncurry F))
    (hK : ∀ r, LipschitzWith K (F r))
    (h0 : ∀ a b, IntervalIntegrable (fun r => F r 0) volume a b) {x : ℝ → E} (hx : Measurable x)
    (hxb : ∀ a b, ∃ B, ∀ r ∈ uIoc a b, ‖x r‖ ≤ B) (s a b : ℝ) :
    IntervalIntegrable (fun r => F (s + r) (x r)) volume a b := by
  obtain ⟨B, hB⟩ := hxb a b
  have h1 : IntervalIntegrable (fun r => F (s + r) 0) volume a b := by
    have := (h0 (s + a) (s + b)).comp_add_left s
    simpa using this
  refine IntervalIntegrable.mono_fun' (g := fun r => ‖F (s + r) 0‖ + K * B)
    (h1.norm.add intervalIntegrable_const) ?_ ?_
  · exact (hF.comp ((measurable_const.add measurable_id).prodMk hx)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun r hr => ?_)
    refine (norm_drift_le hK _ _).trans ?_
    change ‖F (s + r) 0‖ + K * ‖x r‖ ≤ ‖F (s + r) 0‖ + K * B
    gcongr
    exact hB r hr

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma intervalIntegrable_drift_of_continuous (hF : Measurable (Function.uncurry F))
    (hK : ∀ r, LipschitzWith K (F r))
    (h0 : ∀ a b, IntervalIntegrable (fun r => F r 0) volume a b) {x : ℝ → E} (hx : Continuous x)
    (s a b : ℝ) : IntervalIntegrable (fun r => F (s + r) (x r)) volume a b := by
  refine intervalIntegrable_drift hF hK h0 hx.measurable (fun a b => ?_) s a b
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hx.continuousOn (s := uIcc a b))
  exact ⟨B, fun r hr => hB r (uIoc_subset_uIcc hr)⟩

/-- The integral equation is solved by `flow`, for every start and every continuous path. -/
private lemma flow_spec (hF : Measurable (Function.uncurry F)) (hK : ∀ r, LipschitzWith K (F r))
    (h0 : ∀ a b, IntervalIntegrable (fun r => F r 0) volume a b) (s : ℝ) (x₀ : E)
    {β : ℝ≥0 → E} (hβ : Continuous β) :
    Continuous (flow F σ (s, x₀, grid β)) ∧
      ∀ u, 0 ≤ u → flow F σ (s, x₀, grid β) u =
        x₀ - (∫ r in (0 : ℝ)..u, F (s + r) (flow F σ (s, x₀, grid β) r)) +
          σ • (β u.toNNReal - β 0) := by
  set q : ℝ × E × (ℕ × ℕ → E) := (s, x₀, grid β) with hq
  set P : ℕ → ℝ → E := fun k => picard F σ k q with hP
  have hPs : ∀ k u, P (k + 1) u =
      x₀ - (∫ r in (0 : ℝ)..u, F (s + r) (P k r)) + σ • (β u.toNNReal - β 0) := by
    intro k u
    simp only [hP, hq, picard, gridLim_grid hβ, Real.toNNReal_zero]
  have hn : Continuous fun u : ℝ => σ • (β u.toNNReal - β 0) := by fun_prop
  have hPc : ∀ k, Continuous (P k) := by
    intro k
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      have h1 := intervalIntegral.continuous_primitive
        (intervalIntegrable_drift_of_continuous hF hK h0 ih s) 0
      have h2 : P (k + 1) = fun u => x₀ - (∫ r in (0 : ℝ)..u, F (s + r) (P k r)) +
          σ • (β u.toNNReal - β 0) := funext (hPs k)
      rw [h2]
      exact (continuous_const.sub h1).add hn
  have hPi : ∀ k a b, IntervalIntegrable (fun r => F (s + r) (P k r)) volume a b := fun k =>
    intervalIntegrable_drift_of_continuous hF hK h0 (hPc k) s
  have hstep : ∀ T, 0 ≤ T → ∃ M, 0 ≤ M ∧ ∀ k, ∀ u ∈ Icc 0 T,
      ‖P (k + 1) u - P k u‖ ≤ M * ((K * u) ^ k / k.factorial) := by
    intro T hT
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((hPc 1).sub (hPc 0)).continuousOn (s := Icc 0 T))
    refine ⟨M, (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩), fun k => ?_⟩
    induction k with
    | zero => intro u hu; simpa using hM u hu
    | succ k ih =>
      intro u hu
      have e1 : P (k + 1 + 1) u - P (k + 1) u =
          -∫ r in (0 : ℝ)..u, (F (s + r) (P (k + 1) r) - F (s + r) (P k r)) := by
        rw [intervalIntegral.integral_sub (hPi _ _ _) (hPi _ _ _), hPs (k + 1) u, hPs k u]
        abel
      rw [e1, norm_neg]
      have e2 : ‖∫ r in (0 : ℝ)..u, (F (s + r) (P (k + 1) r) - F (s + r) (P k r))‖ ≤
          ∫ r in (0 : ℝ)..u, K * (M * ((K * r) ^ k / k.factorial)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hu.1 (ae_of_all _ fun r hr => ?_)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        have h1 := (hK (s + r)).dist_le_mul (P (k + 1) r) (P k r)
        rw [dist_eq_norm, dist_eq_norm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (ih r ⟨hr.1.le, hr.2.trans hu.2⟩) K.coe_nonneg)
      refine e2.trans (le_of_eq ?_)
      have e3 : (fun r : ℝ => (K : ℝ) * (M * ((K * r) ^ k / k.factorial))) =
          fun r => (K * M * K ^ k / k.factorial) * r ^ k := by
        ext r; rw [mul_pow]; ring
      rw [e3, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
      push_cast
      have : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
  have hsum : ∀ T, 0 ≤ T → ∃ B, 0 ≤ B ∧ ∀ k, ∀ u ∈ Icc 0 T, ‖P k u‖ ≤ B := by
    intro T hT
    obtain ⟨M, hM0, hM⟩ := hstep T hT
    refine ⟨‖x₀‖ + M * Real.exp (K * T), by positivity, fun k u hu => ?_⟩
    have h1 : dist (P 0 u) (P k u) ≤ M * Real.exp (K * T) := by
      refine (dist_le_range_sum_dist (fun k => P k u) k).trans ?_
      calc ∑ i ∈ Finset.range k, dist (P i u) (P (i + 1) u)
          ≤ ∑ i ∈ Finset.range k, M * ((K * u) ^ i / i.factorial) :=
            Finset.sum_le_sum fun i _ => by rw [dist_comm, dist_eq_norm]; exact hM i u hu
        _ = M * ∑ i ∈ Finset.range k, (K * u) ^ i / i.factorial := by rw [Finset.mul_sum]
        _ ≤ M * Real.exp (K * u) := by
            gcongr
            exact Real.sum_le_exp_of_nonneg (mul_nonneg K.coe_nonneg hu.1) k
        _ ≤ M * Real.exp (K * T) := by
            gcongr
            exact hu.2
    have h2 : P 0 u = x₀ := rfl
    rw [h2, dist_comm, dist_eq_norm] at h1
    linarith [norm_le_norm_add_norm_sub' (P k u) x₀]
  have hlim : ∀ u, 0 ≤ u → Tendsto (fun k => P k u) atTop (𝓝 (flow F σ q u)) := by
    intro u hu
    obtain ⟨M, hM0, hM⟩ := hstep u hu
    have : CauchySeq fun k => P k u := by
      refine cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun _ => dist_nonneg)
        (fun k => ?_) ((Real.summable_pow_div_factorial (K * u)).mul_left M))
      rw [dist_comm, dist_eq_norm]
      exact hM k u ⟨hu, le_rfl⟩
    have h := this.tendsto_limUnder
    simpa only [flow, max_eq_left hu] using h
  have hfm : Measurable (flow F σ q) :=
    (measurable_flow hF).comp (measurable_const.prodMk measurable_id)
  have hfmax : ∀ u, flow F σ q (max u 0) = flow F σ q u := by
    intro u; simp only [flow, max_assoc, max_self]
  have hfb : ∀ a b, ∃ B, ∀ r ∈ uIoc a b, ‖flow F σ q r‖ ≤ B := by
    intro a b
    obtain ⟨B, hB0, hB⟩ := hsum (max (max a b) 0) (le_max_right _ _)
    refine ⟨B, fun r hr => ?_⟩
    rw [← hfmax]
    refine le_of_tendsto (hlim _ (le_max_right r 0)).norm (Eventually.of_forall fun k => ?_)
    exact hB k _ ⟨le_max_right _ _, max_le_max_right _ hr.2⟩
  have hfi : ∀ a b, IntervalIntegrable (fun r => F (s + r) (flow F σ q r)) volume a b :=
    intervalIntegrable_drift hF hK h0 hfm hfb s
  have heq : ∀ u, 0 ≤ u → flow F σ q u =
      x₀ - (∫ r in (0 : ℝ)..u, F (s + r) (flow F σ q r)) + σ • (β u.toNNReal - β 0) := by
    intro u hu
    obtain ⟨B, hB0, hB⟩ := hsum u hu
    refine tendsto_nhds_unique ((hlim u hu).comp (tendsto_add_atTop_nat 1)) ?_
    have h1 : Tendsto (fun k => ∫ r in (0 : ℝ)..u, F (s + r) (P k r)) atTop
        (𝓝 (∫ r in (0 : ℝ)..u, F (s + r) (flow F σ q r))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun r => ‖F (s + r) 0‖ + K * B) (Eventually.of_forall fun k =>
          (hPi k 0 u).def'.aestronglyMeasurable) ?_ ?_ ?_
      · refine Eventually.of_forall fun k => ae_of_all _ fun r hr => ?_
        rw [uIoc_of_le hu] at hr
        exact (norm_drift_le hK _ _).trans (by gcongr; exact hB k r ⟨hr.1.le, hr.2⟩)
      · have := (h0 (s + 0) (s + u)).comp_add_left s
        simp only [add_sub_cancel_left] at this
        exact this.norm.add intervalIntegrable_const
      · refine ae_of_all _ fun r hr => ?_
        rw [uIoc_of_le hu] at hr
        exact ((hK (s + r)).continuous.tendsto _).comp (hlim r hr.1.le)
    refine ((tendsto_const_nhds.sub h1).add tendsto_const_nhds).congr fun k => ?_
    exact (hPs k u).symm
  refine ⟨?_, heq⟩
  have h1 : flow F σ q = fun u => x₀ - (∫ r in (0 : ℝ)..max u 0, F (s + r) (flow F σ q r)) +
      σ • (β u.toNNReal - β 0) := by
    ext u
    rw [← hfmax u, heq _ (le_max_right u 0)]
    congr 3
    rcases le_total 0 u with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Real.toNNReal_of_nonpos h, Real.toNNReal_zero]
  rw [h1]
  exact (continuous_const.sub ((intervalIntegral.continuous_primitive hfi 0).comp
    (continuous_id.max continuous_const))).add hn

omit [CompleteSpace E] in
/-- Uniqueness for the integral equation on `[0, T]`. -/
private lemma eq_of_integral_eq (hF : Measurable (Function.uncurry F))
    (hK : ∀ r, LipschitzWith K (F r))
    (h0 : ∀ a b, IntervalIntegrable (fun r => F r 0) volume a b) {s T : ℝ} {x₀ : E}
    {n x y : ℝ → E} (hx : Continuous x) (hy : Continuous y)
    (hxe : ∀ u ∈ Icc 0 T, x u = x₀ - (∫ r in (0 : ℝ)..u, F (s + r) (x r)) + n u)
    (hye : ∀ u ∈ Icc 0 T, y u = x₀ - (∫ r in (0 : ℝ)..u, F (s + r) (y r)) + n u)
    {u : ℝ} (hu : u ∈ Icc 0 T) : x u = y u := by
  have hc : Continuous fun r => ‖x r - y r‖ := (hx.sub hy).norm
  have hle : ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ 0 + K * ∫ r in (0 : ℝ)..t, ‖x r - y r‖ := by
    intro t ht
    have e1 : x t - y t = -∫ r in (0 : ℝ)..t, (F (s + r) (x r) - F (s + r) (y r)) := by
      rw [intervalIntegral.integral_sub
        (intervalIntegrable_drift_of_continuous hF hK h0 hx s _ _)
        (intervalIntegrable_drift_of_continuous hF hK h0 hy s _ _), hxe t ht, hye t ht]
      abel
    rw [e1, norm_neg, zero_add, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun r _ => ?_)
      ((hc.const_mul _).intervalIntegrable _ _)
    have h1 := (hK (s + r)).dist_le_mul (x r) (y r)
    rwa [dist_eq_norm, dist_eq_norm] at h1
  have h1 := integral_le_of_le_add_integral K.coe_nonneg hc continuous_const (fun _ => le_rfl)
    hle hu
  simp only [intervalIntegral.integral_zero, mul_zero] at h1
  have h2 := hle u hu
  have h3 : ‖x u - y u‖ ≤ 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos K.coe_nonneg h1
    linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

end Flow

section Heat

open MathlibExt.Analysis.PDE Laplacian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private lemma contDiff_dir {θ : V → ℝ} (hθ : ContDiff ℝ 2 θ) (v : V) :
    ContDiff ℝ 1 fun z => fderiv ℝ θ z v :=
  (hθ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

omit [FiniteDimensional ℝ V] in
private lemma continuous_dir_dir {θ : V → ℝ} (hθ : ContDiff ℝ 2 θ) (v : V) :
    Continuous fun z => fderiv ℝ (fun z => fderiv ℝ θ z v) z v :=
  ((contDiff_dir hθ v).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma laplacian_eq_sum {θ : V → ℝ} (hθ : ContDiff ℝ 2 θ) :
    Δ θ = fun z => ∑ i, fderiv ℝ (fun z => fderiv ℝ θ z (stdOrthonormalBasis ℝ V i)) z
      (stdOrthonormalBasis ℝ V i) :=
  funext fun z => GaussianSmoothing.laplacian_eq_sum_fderiv _ hθ z

private lemma continuous_laplacian {θ : V → ℝ} (hθ : ContDiff ℝ 2 θ) : Continuous (Δ θ) := by
  rw [laplacian_eq_sum hθ]
  exact continuous_finsetSum _ fun i _ => continuous_dir_dir hθ _

private lemma exists_laplacian_bound {θ : V → ℝ} (hθ : ContDiff ℝ 2 θ) (hc : HasCompactSupport θ) :
    ∃ C, ∀ x, ‖Δ θ x‖ ≤ C := by
  choose C hC using fun i => (continuous_dir_dir hθ (stdOrthonormalBasis ℝ V
    i)).bounded_above_of_compact_support ((hc.fderiv_apply (𝕜 := ℝ) _).fderiv_apply (𝕜 := ℝ) _)
  refine ⟨∑ i, C i, fun x => ?_⟩
  rw [laplacian_eq_sum hθ]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i x)

variable [MeasurableSpace V] [BorelSpace V]

/-- Green's second identity against a compactly supported function. -/
private lemma integral_mul_laplacian {u φ : V → ℝ} (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) : ∫ x, φ x * Δ u x = ∫ x, Δ φ x * u x := by
  rw [laplacian_eq_sum hu, laplacian_eq_sum hφ]
  simp only [Finset.mul_sum, Finset.sum_mul]
  set e := stdOrthonormalBasis ℝ V
  have cu := fun i => contDiff_dir hu (e i)
  have cφ := fun i => contDiff_dir hφ (e i)
  have sφ := fun i => hc.fderiv_apply (𝕜 := ℝ) (e i)
  have sφ' := fun i => (sφ i).fderiv_apply (𝕜 := ℝ) (e i)
  have i1 : ∀ i, Integrable fun x => φ x * fderiv ℝ (fun z => fderiv ℝ u z (e i)) x (e i) :=
    fun i => (hφ.continuous.mul (continuous_dir_dir hu _)).integrable_of_hasCompactSupport
      hc.mul_right
  have i2 : ∀ i, Integrable fun x => fderiv ℝ φ x (e i) * fderiv ℝ u x (e i) :=
    fun i => ((cφ i).continuous.mul (cu i).continuous).integrable_of_hasCompactSupport
      (sφ i).mul_right
  have i3 : ∀ i, Integrable fun x => fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i) * u x :=
    fun i => ((continuous_dir_dir hφ _).mul hu.continuous).integrable_of_hasCompactSupport
      (sφ' i).mul_right
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i3 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i2 i) (i1 i)
    ((hφ.continuous.mul (cu i).continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => (hφ.differentiable two_ne_zero) x)
    (fun x _ => ((cu i).differentiable one_ne_zero) x)]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i3 i) (i2 i)
    (((cφ i).continuous.mul hu.continuous).integrable_of_hasCompactSupport (sφ i).mul_right)
    (fun x _ => ((cφ i).differentiable one_ne_zero) x)
    (fun x _ => (hu.differentiable two_ne_zero) x), neg_neg]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma fderiv_const_sub_comp {f : V → ℝ} (hf : Differentiable ℝ f) (y z v : V) :
    fderiv ℝ (fun z => f (y - z)) z v = -fderiv ℝ f (y - z) v := by
  have h1 : HasFDerivAt (fun z : V => y - z) (-ContinuousLinearMap.id ℝ V) z :=
    (hasFDerivAt_id z).const_sub y
  have h2 := (hf (y - z)).hasFDerivAt.comp z h1
  have h3 := h2.fderiv
  simp only [Function.comp_def] at h3
  rw [h3]
  simp

omit [MeasurableSpace V] [BorelSpace V] in
private lemma laplacian_const_sub {θ : V → ℝ} (hθ : ContDiff ℝ 2 θ) (y z : V) :
    Δ (fun z => θ (y - z)) z = Δ θ (y - z) := by
  have hφ : ContDiff ℝ 2 fun z => θ (y - z) := hθ.comp (contDiff_const.sub contDiff_id)
  rw [laplacian_eq_sum hφ, laplacian_eq_sum hθ]
  refine Finset.sum_congr rfl fun i _ => ?_
  set e := stdOrthonormalBasis ℝ V i
  have h1 : (fun z => fderiv ℝ (fun z => θ (y - z)) z e) = fun z => -fderiv ℝ θ (y - z) e :=
    funext fun z => fderiv_const_sub_comp (hθ.differentiable two_ne_zero) y z e
  rw [h1]
  have h2 := fderiv_const_sub_comp ((contDiff_dir hθ e).differentiable one_ne_zero).neg y z e
  simp only [Pi.neg_apply] at h2
  rw [h2]
  have h3 : fderiv ℝ (-fun z => fderiv ℝ θ z e) (y - z) =
      -fderiv ℝ (fun z => fderiv ℝ θ z e) (y - z) := fderiv_neg
  rw [h3]
  simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma contDiff_heatKernel (t : ℝ) : ContDiff ℝ 2 (HeatKernel.heatKernel V t) := by
  have hq : ContDiff ℝ 2 fun x : V => -‖x‖ ^ 2 / (4 * t) := (contDiff_norm_sq ℝ).neg.div_const _
  exact contDiff_const.mul hq.exp

/-- The heat equation `∂ₜ heat t θ = ½ heat t (Δ θ)` for compactly supported `C²` functions. -/
private lemma hasDerivAt_heat {θ : V → ℝ} (hθ : ContDiff ℝ 2 θ) (hc : HasCompactSupport θ) (y : V)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => GaussianSmoothing.heat r θ y)
      (1 / 2 * GaussianSmoothing.heat t (Δ θ) y) t := by
  set φ : V → ℝ := fun z => θ (y - z) with hφd
  have hφ : ContDiff ℝ 2 φ := hθ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft y)
  let c : ℝ → V → ℝ := fun s a => ‖a‖ ^ 2 / (4 * s ^ 2) - Module.finrank ℝ V / (2 * s)
  have key : ∀ s : ℝ, 0 < s → HasDerivAt (fun r => ∫ z, HeatKernel.heatKernel V r z * φ z)
      (GaussianSmoothing.heat (2 * s) (Δ θ) y) s := by
    intro s hs
    have hcont : ContinuousOn (fun p : ℝ × V => HeatKernel.heatKernel V p.1 p.2 * c p.1 p.2)
        (Icc (s / 2) (2 * s) ×ˢ tsupport φ) := by
      intro p hp
      have hp1 : 0 < p.1 := lt_of_lt_of_le (by positivity) hp.1.1
      have h1 : (4 * Real.pi * p.1) ≠ 0 := by positivity
      have h2 : (4 * p.1) ≠ 0 := by positivity
      have h3 : (4 * p.1 ^ 2) ≠ 0 := by positivity
      have h4 : (2 * p.1) ≠ 0 := by positivity
      refine ContinuousAt.continuousWithinAt ?_
      unfold HeatKernel.heatKernel
      refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) (ContinuousAt.sub ?_ ?_)
      · have h5 : ContinuousAt (fun p : ℝ × V => 4 * Real.pi * p.1) p := by fun_prop
        exact h5.rpow_const (Or.inl h1)
      · have h6 : ContinuousAt (fun p : ℝ × V => -‖p.2‖ ^ 2 / (4 * p.1)) p :=
          ContinuousAt.div (by fun_prop) (by fun_prop) h2
        exact h6.rexp
      · exact ContinuousAt.div (by fun_prop) (by fun_prop) h3
      · exact ContinuousAt.div (by fun_prop) (by fun_prop) h4
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod hφc.isCompact).exists_bound_of_continuousOn hcont
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure V))
      (F := fun r z => HeatKernel.heatKernel V r z * φ z)
      (F' := fun r z => HeatKernel.heatKernel V r z * c r z * φ z) (x₀ := s)
      (bound := fun z => C * ‖φ z‖)
      (Icc_mem_nhds (by linarith : s / 2 < s) (by linarith : s < 2 * s))
      (Eventually.of_forall fun r =>
        ((contDiff_heatKernel r).continuous.mul hφ.continuous).aestronglyMeasurable)
      (((contDiff_heatKernel s).continuous.mul hφ.continuous).integrable_of_hasCompactSupport
        hφc.mul_left)
      (by
        refine Continuous.aestronglyMeasurable
          (((contDiff_heatKernel s).continuous.mul ?_).mul hφ.continuous)
        simp only [c]
        fun_prop)
      (ae_of_all _ fun z r hr => by
        rw [norm_mul]
        by_cases hz : z ∈ tsupport φ
        · exact mul_le_mul_of_nonneg_right (hC (r, z) ⟨hr, hz⟩) (norm_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport hz]; simp)
      ((hφ.continuous.norm.integrable_of_hasCompactSupport hφc.norm).const_mul C)
      (ae_of_all _ fun z r hr => by
        have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1
        exact (HeatKernel.hasDerivAt_heatKernel_time hr0 z).mul_const _)
    refine h.2.congr_deriv ?_
    have e1 : ∀ z, HeatKernel.heatKernel V s z * c s z * φ z =
        φ z * Δ (HeatKernel.heatKernel V s) z := by
      intro z; rw [HeatKernel.laplacian_heatKernel hs]; ring
    simp_rw [e1]
    rw [integral_mul_laplacian (contDiff_heatKernel s) hφ hφc,
      ← GaussianSmoothing.integral_heatKernel_mul_sub hs (continuous_laplacian hθ) y]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hφd]
    rw [laplacian_const_sub hθ, mul_comm]
  have h1 := (key (t / 2) (by positivity)).scomp t ((hasDerivAt_id t).div_const 2)
  have h2 : (fun r => GaussianSmoothing.heat r θ y) =ᶠ[𝓝 t]
      fun r => ∫ z, HeatKernel.heatKernel V (r / 2) z * φ z := by
    filter_upwards [lt_mem_nhds ht] with r hr
    rw [GaussianSmoothing.integral_heatKernel_mul_sub (by positivity) hθ.continuous]
    congr 1; ring
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  rw [show 2 * (t / 2) = t by ring, smul_eq_mul]

private lemma continuous_heat_time {f : V → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (y : V) : Continuous fun r : ℝ => GaussianSmoothing.heat r f y := by
  have h1 := GaussianSmoothing.continuous_heat hf hC
  have h2 : Continuous fun r : ℝ => (r, y) := by fun_prop
  exact h1.comp h2

private lemma heat_sub_eq_integral {θ : V → ℝ} (hθ : ContDiff ℝ 2 θ) (hc : HasCompactSupport θ)
    (y : V) {t : ℝ} (ht : 0 ≤ t) :
    GaussianSmoothing.heat t θ y - θ y =
      ∫ r in (0 : ℝ)..t, 1 / 2 * GaussianSmoothing.heat r (Δ θ) y := by
  obtain ⟨C, hC⟩ := hθ.continuous.bounded_above_of_compact_support hc
  obtain ⟨C', hC'⟩ := exists_laplacian_bound hθ hc
  have h1 := continuous_heat_time hθ.continuous hC y
  have h2 := (continuous_heat_time (continuous_laplacian hθ) hC' y).const_mul (1 / 2)
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht h1.continuousOn
    (fun r hr => hasDerivAt_heat hθ hc y hr.1) (h2.intervalIntegrable _ _)
  rw [h3, GaussianSmoothing.heat_zero]

end Heat

section Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Independence in each block of an independent family of pairs gives independence of the two
vectors of components. -/
private lemma indepFun_pi_of_iIndepFun {ι 𝒳 𝒴 : Type*} [Finite ι] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {U : ι → Ω → 𝒳} {V : ι → Ω → 𝒴} (hU : ∀ k, AEMeasurable (U k) P)
    (hV : ∀ k, AEMeasurable (V k) P) (hi : iIndepFun (fun k ω => (U k ω, V k ω)) P)
    (hUV : ∀ k, IndepFun (U k) (V k) P) :
    IndepFun (fun ω k => U k ω) (fun ω k => V k ω) P := by
  have := Fintype.ofFinite ι
  have hU' : AEMeasurable (fun ω k => U k ω) P := AEMeasurable.of_eval hU
  have hV' : AEMeasurable (fun ω k => V k ω) P := AEMeasurable.of_eval hV
  have hp : ∀ k, IsProbabilityMeasure (P.map (U k)) := fun k => inferInstance
  have hp' : ∀ k, IsProbabilityMeasure (P.map (V k)) := fun k => inferInstance
  have h1 : P.map (fun ω k => U k ω) = Measure.pi fun k => P.map (U k) :=
    (iIndepFun_iff_map_fun_eq_pi_map hU).1 (hi.comp (fun _ => Prod.fst) fun _ => measurable_fst)
  have h2 : P.map (fun ω k => V k ω) = Measure.pi fun k => P.map (V k) :=
    (iIndepFun_iff_map_fun_eq_pi_map hV).1 (hi.comp (fun _ => Prod.snd) fun _ => measurable_snd)
  have h3 : P.map (fun ω k => (U k ω, V k ω)) =
      Measure.pi fun k => (P.map (U k)).prod (P.map (V k)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun k => (hU k).prodMk (hV k)).1 hi]
    congr 1
    ext1 k
    exact (indepFun_iff_map_prod_eq_prod_map_map (hU k) (hV k)).1 (hUV k)
  rw [indepFun_iff_map_prod_eq_prod_map_map hU' hV', h1, h2,
    ← (measurePreserving_arrowProdEquivProdArrow 𝒳 𝒴 ι (fun k => P.map (U k))
      fun k => P.map (V k)).map_eq, ← h3,
    AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.arrowProdEquivProdArrow 𝒳 𝒴 ι).measurable.aemeasurable
      (AEMeasurable.of_eval fun k => (hU k).prodMk (hV k))]
  rfl

variable {g : ℕ} {β : ℝ≥0 → Ω → State g}

omit [IsProbabilityMeasure P] in
private lemma aemeasurable_path (hB : ∀ k, IsBrownianReal (fun t ω => β t ω k) P) (t : ℝ≥0) :
    AEMeasurable (β t) P := by
  have h1 : AEMeasurable (fun ω k => β t ω k) P :=
    AEMeasurable.of_eval fun k => (hB k).toIsPreBrownianReal.aemeasurable t
  exact (WithLp.measurable_toLp 2 (Fin g → ℝ)).comp_aemeasurable h1

/-- The weak Markov property of a vector of independent Brownian motions, on the time grid. -/
private lemma indepFun_stopped_increment (hB : ∀ k, IsBrownianReal (fun t ω => β t ω k) P)
    (hi : iIndepFun (fun (k : Fin g) ω (t : ℝ≥0) => β t ω k) P) {u v : ℝ≥0} (huv : u ≤ v) :
    IndepFun (fun ω => grid fun t => β (min t u) ω) (fun ω => β v ω - β u ω) P := by
  let τ : ℕ × ℕ → ℝ≥0 := fun i => (i.1 : ℝ≥0) / ((i.2 : ℝ≥0) + 1)
  let U : Fin g → Ω → (ℕ × ℕ → ℝ) := fun k ω i => β (min (τ i) u) ω k
  let V : Fin g → Ω → ℝ := fun k ω => β v ω k - β u ω k
  have hU : ∀ k, AEMeasurable (U k) P := fun k =>
    AEMeasurable.of_eval fun i => (hB k).toIsPreBrownianReal.aemeasurable _
  have hV : ∀ k, AEMeasurable (V k) P := fun k =>
    ((hB k).toIsPreBrownianReal.aemeasurable v).sub ((hB k).toIsPreBrownianReal.aemeasurable u)
  have hUV : ∀ k, IndepFun (U k) (V k) P := by
    intro k
    have h := ((hB k).toIsPreBrownianReal.indepFun_shift u).symm
    have hψ : Measurable fun w : ℝ≥0 → ℝ => w (v - u) := measurable_pi_apply _
    have h1 := h.comp
      (φ := fun (w : Set.Iic u → ℝ) (i : ℕ × ℕ) => w ⟨min (τ i) u, min_le_right _ _⟩)
      (ψ := fun w : ℝ≥0 → ℝ => w (v - u)) (Measurable.of_eval fun i => measurable_pi_apply _) hψ
    convert h1 using 1
    · rfl
    · ext ω
      simp [V, add_tsub_cancel_of_le huv]
  have hpair : iIndepFun (fun k ω => (U k ω, V k ω)) P := by
    refine hi.comp (fun _ (w : ℝ≥0 → ℝ) => ((fun i => w (min (τ i) u)), w v - w u)) fun _ => ?_
    exact (Measurable.of_eval fun i => measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have h := indepFun_pi_of_iIndepFun hU hV hpair hUV
  refine h.comp (φ := fun (w : Fin g → ℕ × ℕ → ℝ) (i : ℕ × ℕ) => WithLp.toLp 2 fun k => w k i)
    (ψ := fun w : Fin g → ℝ => WithLp.toLp 2 w) (Measurable.of_eval fun i => ?_)
    (WithLp.measurable_toLp 2 _)
  exact (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun k => (measurable_pi_apply i).comp (measurable_pi_apply k))

/-- Increments of a vector of independent Brownian motions are scaled standard Gaussians. -/
private lemma map_increment (hB : ∀ k, IsBrownianReal (fun t ω => β t ω k) P)
    (hi : iIndepFun (fun (k : Fin g) ω (t : ℝ≥0) => β t ω k) P) {u v : ℝ≥0} (huv : u ≤ v) :
    P.map (fun ω => β v ω - β u ω) =
      (stdGaussian (State g)).map fun z => Real.sqrt ((v : ℝ) - u) • z := by
  let V : Fin g → Ω → ℝ := fun k ω => β v ω k - β u ω k
  have hV : ∀ k, AEMeasurable (V k) P := fun k =>
    ((hB k).toIsPreBrownianReal.aemeasurable v).sub ((hB k).toIsPreBrownianReal.aemeasurable u)
  have huv' : (0 : ℝ) ≤ (v : ℝ) - u := sub_nonneg.2 huv
  have h1 : ∀ k, P.map (V k) = (gaussianReal 0 1).map (Real.sqrt ((v : ℝ) - u) * ·) := by
    intro k
    have h := ((hB k).toIsPreBrownianReal.hasLaw_sub v u).map_eq
    rw [gaussianReal_map_const_mul]
    refine h.trans ?_
    rw [mul_zero, mul_one]
    congr 1
    ext
    simp only [coe_nndist, NNReal.coe_mk, Real.sq_sqrt huv']
    exact (Real.dist_eq _ _).trans (abs_of_nonneg huv')
  have h2 : P.map (fun ω k => V k ω) = Measure.pi fun k => P.map (V k) := by
    refine (iIndepFun_iff_map_fun_eq_pi_map hV).1 ?_
    exact hi.comp (fun _ (w : ℝ≥0 → ℝ) => w v - w u) fun _ =>
      (measurable_pi_apply _).sub (measurable_pi_apply _)
  have h3 : (fun ω => β v ω - β u ω) = fun ω => WithLp.toLp 2 fun k => V k ω := rfl
  have h4 : Measurable (WithLp.toLp 2 : (Fin g → ℝ) → State g) := WithLp.measurable_toLp 2 _
  have h5 : P.map (fun ω => β v ω - β u ω) =
      (P.map fun ω k => V k ω).map (WithLp.toLp 2 : (Fin g → ℝ) → State g) := by
    rw [AEMeasurable.map_map_of_aemeasurable h4.aemeasurable (AEMeasurable.of_eval hV)]
    rfl
  have h6 : (Measure.pi fun k => P.map (V k)) =
      (Measure.pi fun _ : Fin g => gaussianReal 0 1).map
        fun x k => Real.sqrt ((v : ℝ) - u) * x k := by
    simp_rw [h1]
    have : ∀ _ : Fin g, SigmaFinite
        ((gaussianReal 0 1).map (Real.sqrt ((v : ℝ) - u) * ·)) := fun _ => by
      rw [gaussianReal_map_const_mul]; infer_instance
    exact (Measure.pi_map_pi fun _ => (measurable_const_mul _).aemeasurable).symm
  have h7 : Measurable fun (x : Fin g → ℝ) (k : Fin g) => Real.sqrt ((v : ℝ) - u) * x k :=
    Measurable.of_eval fun k => (measurable_pi_apply k).const_mul _
  have h8 : Measurable fun z : State g => Real.sqrt ((v : ℝ) - u) • z := measurable_const_smul _
  rw [h5, h2, h6, ← map_pi_eq_stdGaussian, Measure.map_map h4 h7, Measure.map_map h8 h4]
  rfl

end Brownian

section Dynkin

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Regularity of the drift `F` and of the killing rate `c`, in absolute time. -/
private structure Coeff (F : ℝ → State g → State g) (K : ℝ≥0) (c : ℝ → State g → ℝ) (C : ℝ) :
    Prop where
  meas : Measurable (Function.uncurry F)
  lip : ∀ r, LipschitzWith K (F r)
  int : ∀ a b, IntervalIntegrable (fun r => F r 0) volume a b
  rate_meas : Measurable (Function.uncurry c)
  rate_nonneg : ∀ r x, 0 ≤ c r x
  rate_le : ∀ r x, c r x ≤ C

/-- `β` is a vector of independent Brownian motions, and `W` a measurable version of its values on
the time grid. -/
private structure Noise (β : ℝ≥0 → Ω → State g) (W : Ω → ℕ × ℕ → State g) (P : Measure Ω) :
    Prop where
  brownian : ∀ k, IsBrownianReal (fun t ω => β t ω k) P
  indep : iIndepFun (fun (k : Fin g) ω (t : ℝ≥0) => β t ω k) P
  meas : Measurable W
  ae_eq : ∀ᵐ ω ∂P, W ω = grid fun t => β t ω

/-- The noise term of the integral equation, read off the grid. -/
private noncomputable def noiseTerm (σ : ℝ) (w : ℕ × ℕ → State g) (u : ℝ) : State g :=
  σ • (gridLim w u - gridLim w 0)

/-- The integrated killing rate along the flow. -/
private noncomputable def killing (F : ℝ → State g → State g) (c : ℝ → State g → ℝ) (σ : ℝ)
    (q : ℝ × State g × (ℕ × ℕ → State g)) (u : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..u, c (q.1 + r) (flow F σ q r)

variable {F : ℝ → State g → State g} {K : ℝ≥0} {c : ℝ → State g → ℝ} {C σ : ℝ}
  {β : ℝ≥0 → Ω → State g} {W : Ω → ℕ × ℕ → State g}

private lemma measurable_rate (hc : Coeff F K c C) :
    Measurable fun p : (ℝ × State g × (ℕ × ℕ → State g)) × ℝ =>
      c (p.1.1 + p.2) (flow F σ p.1 p.2) :=
  hc.rate_meas.comp ((measurable_fst.fst.add measurable_snd).prodMk (measurable_flow hc.meas))

private lemma measurable_killing (hc : Coeff F K c C) :
    Measurable fun p : (ℝ × State g × (ℕ × ℕ → State g)) × ℝ => killing F c σ p.1 p.2 :=
  (stronglyMeasurable_primitive (measurable_rate hc).stronglyMeasurable).measurable

private lemma intervalIntegrable_rate (hc : Coeff F K c C)
    (q : ℝ × State g × (ℕ × ℕ → State g)) (a b : ℝ) :
    IntervalIntegrable (fun r => c (q.1 + r) (flow F σ q r)) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => C) intervalIntegrable_const
    ((measurable_rate hc).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun r => ?_)
  change ‖c (q.1 + r) (flow F σ q r)‖ ≤ C
  rw [Real.norm_of_nonneg (hc.rate_nonneg _ _)]
  exact hc.rate_le _ _

private lemma killing_nonneg (hc : Coeff F K c C) (q : ℝ × State g × (ℕ × ℕ → State g)) {u : ℝ}
    (hu : 0 ≤ u) : 0 ≤ killing F c σ q u :=
  intervalIntegral.integral_nonneg hu fun _ _ => hc.rate_nonneg _ _

private lemma continuous_killing (hc : Coeff F K c C) (q : ℝ × State g × (ℕ × ℕ → State g)) :
    Continuous (killing F c σ q) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_rate hc q) 0

private lemma exp_killing_le (hc : Coeff F K c C) (q : ℝ × State g × (ℕ × ℕ → State g)) {u : ℝ}
    (hu : 0 ≤ u) : Real.exp (-killing F c σ q u) ≤ 1 :=
  Real.exp_le_one_iff.2 (by linarith [killing_nonneg (σ := σ) hc q hu])

private lemma Noise.continuous (hN : Noise β W P) : ∀ᵐ ω ∂P, Continuous fun t => β t ω := by
  filter_upwards [ae_all_iff.2 fun k => (hN.brownian k).cont] with ω hω
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hω)

/-- Almost surely, `flow` solves the integral equation from every start. -/
private lemma flow_ae (hc : Coeff F K c C) (hN : Noise β W P) : ∀ᵐ ω ∂P,
    Continuous (noiseTerm σ (W ω)) ∧ noiseTerm σ (W ω) 0 = 0 ∧
      (∀ u : ℝ, noiseTerm σ (W ω) u = σ • (β u.toNNReal ω - β 0 ω)) ∧ ∀ s x₀,
      Continuous (flow F σ (s, x₀, W ω)) ∧ ∀ u, 0 ≤ u → flow F σ (s, x₀, W ω) u =
        x₀ - (∫ r in (0 : ℝ)..u, F (s + r) (flow F σ (s, x₀, W ω) r)) +
          noiseTerm σ (W ω) u := by
  filter_upwards [hN.continuous, hN.ae_eq] with ω h1 h2
  have h3 : ∀ u : ℝ, noiseTerm σ (W ω) u = σ • (β u.toNNReal ω - β 0 ω) := by
    intro u
    rw [noiseTerm, h2, gridLim_grid h1, gridLim_grid h1, Real.toNNReal_zero]
  refine ⟨?_, by simp [noiseTerm], h3, fun s x₀ => ?_⟩
  · have : noiseTerm σ (W ω) = fun u : ℝ => σ • (β u.toNNReal ω - β 0 ω) := funext h3
    rw [this]
    exact ((h1.comp continuous_real_toNNReal).sub continuous_const).const_smul σ
  · have h4 := flow_spec (σ := σ) hc.meas hc.lip hc.int s x₀ h1
    rw [← h2] at h4
    refine ⟨h4.1, fun u hu => ?_⟩
    rw [h3]
    exact h4.2 u hu

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma measurable_noise_joint (hN : Noise β W P) :
    Measurable fun p : ℝ × Ω => noiseTerm σ (W p.2) p.1 := by
  have h := hN.meas
  unfold noiseTerm
  have h1 : Measurable fun p : ℝ × Ω => gridLim (W p.2) p.1 :=
    measurable_gridLim.comp ((h.comp measurable_snd).prodMk measurable_fst)
  have h2 : Measurable fun p : ℝ × Ω => gridLim (W p.2) 0 :=
    measurable_gridLim.comp ((h.comp measurable_snd).prodMk measurable_const)
  exact (h1.sub h2).const_smul σ

omit [IsProbabilityMeasure P] in
private lemma measurable_flow_joint (hc : Coeff F K c C) (hN : Noise β W P) (s : ℝ)
    (x₀ : State g) : Measurable fun p : ℝ × Ω => flow F σ (s, x₀, W p.2) p.1 :=
  (measurable_flow hc.meas).comp ((measurable_const.prodMk (measurable_const.prodMk
    (hN.meas.comp measurable_snd))).prodMk measurable_fst)

omit [IsProbabilityMeasure P] in
private lemma measurable_killing_joint (hc : Coeff F K c C) (hN : Noise β W P) (s : ℝ)
    (x₀ : State g) : Measurable fun p : ℝ × Ω => killing F c σ (s, x₀, W p.2) p.1 :=
  (measurable_killing hc).comp ((measurable_const.prodMk (measurable_const.prodMk
    (hN.meas.comp measurable_snd))).prodMk measurable_fst)

/-- First moments of the noise. -/
private lemma integrable_noiseTerm (hN : Noise β W P) :
    ∃ M, 0 ≤ M ∧ ∀ T, ∀ r ∈ Icc 0 T, Integrable (fun ω => ‖noiseTerm σ (W ω) r‖) P ∧
      ∫ ω, ‖noiseTerm σ (W ω) r‖ ∂P ≤ M * Real.sqrt T := by
  have hZ : Integrable (fun z : State g => ‖z‖) (stdGaussian (State g)) :=
    (IsGaussian.integrable_id (μ := stdGaussian (State g))).norm
  refine ⟨|σ| * ∫ z, ‖z‖ ∂stdGaussian (State g), by positivity, fun T r hr => ?_⟩
  have h1 : (fun ω => ‖noiseTerm σ (W ω) r‖) =ᵐ[P]
      fun ω => |σ| * ‖β r.toNNReal ω - β 0 ω‖ := by
    filter_upwards [hN.continuous, hN.ae_eq] with ω h1 h2
    rw [noiseTerm, h2, gridLim_grid h1, gridLim_grid h1, Real.toNNReal_zero, norm_smul,
      Real.norm_eq_abs]
  have hm := map_increment hN.brownian hN.indep (zero_le (a := r.toNNReal))
  have ha : AEMeasurable (fun ω => β r.toNNReal ω - β 0 ω) P :=
    (aemeasurable_path hN.brownian _).sub (aemeasurable_path hN.brownian _)
  have hs : Measurable fun z : State g => Real.sqrt ((r.toNNReal : ℝ) - (0 : ℝ≥0)) • z :=
    measurable_const_smul _
  have hr' : ((r.toNNReal : ℝ) - (0 : ℝ≥0)) = r := by simp [hr.1]
  have h2 : Integrable (fun z : State g => ‖z‖) (P.map fun ω => β r.toNNReal ω - β 0 ω) := by
    rw [hm, integrable_map_measure measurable_norm.aestronglyMeasurable hs.aemeasurable]
    refine (hZ.const_mul (Real.sqrt r)).congr (ae_of_all _ fun z => ?_)
    simp only [Function.comp_apply, hr', norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h3 : Integrable (fun ω => ‖β r.toNNReal ω - β 0 ω‖) P := h2.comp_aemeasurable ha
  have h4 : ∫ ω, ‖β r.toNNReal ω - β 0 ω‖ ∂P =
      Real.sqrt r * ∫ z, ‖z‖ ∂stdGaussian (State g) := by
    rw [← integral_map (φ := fun ω => β r.toNNReal ω - β 0 ω) (f := fun z : State g => ‖z‖) ha
      measurable_norm.aestronglyMeasurable, hm, integral_map hs.aemeasurable
      measurable_norm.aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hr', norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨(h3.const_mul _).congr h1.symm, ?_⟩
  rw [integral_congr_ae h1, integral_const_mul, h4]
  have h5 : Real.sqrt r ≤ Real.sqrt T := Real.sqrt_le_sqrt hr.2
  have h6 : 0 ≤ ∫ z, ‖z‖ ∂stdGaussian (State g) := integral_nonneg fun _ => norm_nonneg _
  calc |σ| * (Real.sqrt r * ∫ z, ‖z‖ ∂stdGaussian (State g))
      ≤ |σ| * (Real.sqrt T * ∫ z, ‖z‖ ∂stdGaussian (State g)) := by gcongr
    _ = _ := by ring

/-- An integrable bound for the flow on `[0, T]`, by Grönwall's inequality. -/
private lemma exists_flow_bound (hc : Coeff F K c C) (hN : Noise β W P) (s : ℝ) (x₀ : State g)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ (R : ℝ → Ω → ℝ) (D : ℝ),
      (∀ᵐ ω ∂P, ∀ r ∈ Icc 0 T, ‖flow F σ (s, x₀, W ω) r‖ ≤ R r ω) ∧
      (∀ r ∈ Icc 0 T, Integrable (R r) P ∧ ∫ ω, R r ω ∂P ≤ D) ∧
      Integrable (Function.uncurry R) ((volume.restrict (Ioc 0 T)).prod P) := by
  obtain ⟨M, hM0, hM⟩ := integrable_noiseTerm (σ := σ) hN
  have hFi : ∀ a b, IntervalIntegrable (fun r => ‖F (s + r) 0‖) volume a b := by
    intro a b
    have := (hc.int (s + a) (s + b)).comp_add_left s
    simp only [add_sub_cancel_left] at this
    exact this.norm
  have hprod : Integrable (Function.uncurry fun r ω => ‖noiseTerm σ (W ω) r‖)
      ((volume.restrict (Ioc 0 T)).prod P) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun r ω => ‖noiseTerm σ (W ω) r‖)
        ((volume.restrict (Ioc 0 T)).prod P) :=
      (measurable_noise_joint hN).norm.aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
      exact (hM T r ⟨hr.1.le, hr.2⟩).1
    · refine Integrable.mono' (g := fun _ => M * Real.sqrt T) (integrable_const _)
        hm.norm.integral_prod_right' ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
      simp only [Function.uncurry_apply_pair, norm_norm]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hM T r ⟨hr.1.le, hr.2⟩).2
  have hI : Integrable (fun ω => ∫ r in (0 : ℝ)..T, ‖noiseTerm σ (W ω) r‖) P := by
    simp_rw [intervalIntegral.integral_of_le hT]
    exact hprod.integral_prod_right
  have hI' : ∫ ω, (∫ r in (0 : ℝ)..T, ‖noiseTerm σ (W ω) r‖) ∂P ≤ T * (M * Real.sqrt T) := by
    have e : ∫ ω, (∫ r in (0 : ℝ)..T, ‖noiseTerm σ (W ω) r‖) ∂P =
        ∫ r in (0 : ℝ)..T, ∫ ω, ‖noiseTerm σ (W ω) r‖ ∂P := by
      refine (intervalIntegral_integral_swap ?_).symm
      rwa [uIoc_of_le hT]
    rw [e]
    have h1 : ‖∫ r in (0 : ℝ)..T, ∫ ω, ‖noiseTerm σ (W ω) r‖ ∂P‖ ≤ M * Real.sqrt T * |T - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
      rw [uIoc_of_le hT] at hr
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hM T r ⟨hr.1.le, hr.2⟩).2
    rw [sub_zero, abs_of_nonneg hT] at h1
    linarith [le_abs_self (∫ r in (0 : ℝ)..T, ∫ ω, ‖noiseTerm σ (W ω) r‖ ∂P), Real.norm_eq_abs
      (∫ r in (0 : ℝ)..T, ∫ ω, ‖noiseTerm σ (W ω) r‖ ∂P)]
  set A : ℝ := ∫ r in (0 : ℝ)..T, (‖F (s + r) 0‖ + K * ‖x₀‖) with hA
  have hAi : ∀ a b, IntervalIntegrable (fun r => ‖F (s + r) 0‖ + K * ‖x₀‖) volume a b :=
    fun a b => (hFi a b).add intervalIntegrable_const
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hT fun r _ => by positivity
  set e : ℝ := K * Real.exp (K * T) with he
  have he0 : 0 ≤ e := by positivity
  refine ⟨fun r ω => ‖x₀‖ + A + ‖noiseTerm σ (W ω) r‖ +
      e * (A * T + ∫ r in (0 : ℝ)..T, ‖noiseTerm σ (W ω) r‖),
    ‖x₀‖ + A + M * Real.sqrt T + e * (A * T + T * (M * Real.sqrt T)), ?_, ?_, ?_⟩
  · filter_upwards [flow_ae (σ := σ) hc hN] with ω hω t ht
    obtain ⟨hn, -, -, hX⟩ := hω
    obtain ⟨hXc, hXe⟩ := hX s x₀
    set X := flow F σ (s, x₀, W ω)
    have hle : ∀ t ∈ Icc 0 T, ‖X t - x₀‖ ≤ (A + ‖noiseTerm σ (W ω) t‖) +
        K * ∫ r in (0 : ℝ)..t, ‖X r - x₀‖ := by
      intro t ht
      have e1 : X t - x₀ = -(∫ r in (0 : ℝ)..t, F (s + r) (X r)) + noiseTerm σ (W ω) t := by
        rw [hXe t ht.1]; abel
      have hφi : IntervalIntegrable (fun r => (K : ℝ) * ‖X r - x₀‖) volume 0 t :=
        ((hXc.sub continuous_const).norm.const_mul _).intervalIntegrable _ _
      have e2 : ‖∫ r in (0 : ℝ)..t, F (s + r) (X r)‖ ≤
          ∫ r in (0 : ℝ)..t, ((‖F (s + r) 0‖ + K * ‖x₀‖) + K * ‖X r - x₀‖) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun r _ => ?_)
          ((hAi 0 t).add hφi)
        have h1 := norm_drift_le hc.lip (s + r) (X r)
        have h2 : ‖X r‖ ≤ ‖x₀‖ + ‖X r - x₀‖ := norm_le_norm_add_norm_sub' _ _
        have h3 := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
        linarith
      rw [intervalIntegral.integral_add (hAi 0 t) hφi, intervalIntegral.integral_const_mul] at e2
      have e3 : ∫ r in (0 : ℝ)..t, (‖F (s + r) 0‖ + K * ‖x₀‖) ≤ A :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ fun r => by positivity) (hAi 0 T)
      have e4 := norm_add_le (-(∫ r in (0 : ℝ)..t, F (s + r) (X r))) (noiseTerm σ (W ω) t)
      rw [norm_neg, ← e1] at e4
      linarith
    have hα : Continuous fun t => A + ‖noiseTerm σ (W ω) t‖ := continuous_const.add hn.norm
    have hXc' : Continuous fun t => ‖X t - x₀‖ := (hXc.sub continuous_const).norm
    have h1 := integral_le_of_le_add_integral K.coe_nonneg hXc' hα
      (fun t => by positivity) hle ht
    have h2 : ∫ r in (0 : ℝ)..t, (A + ‖noiseTerm σ (W ω) r‖) ≤
        A * T + ∫ r in (0 : ℝ)..T, ‖noiseTerm σ (W ω) r‖ := by
      refine (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ fun r => by positivity) (hα.intervalIntegrable 0 T)).trans (le_of_eq ?_)
      rw [intervalIntegral.integral_add intervalIntegrable_const (hn.norm.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    have h3 : Real.exp (K * t) ≤ Real.exp (K * T) := by gcongr; exact ht.2
    have h4 : 0 ≤ ∫ r in (0 : ℝ)..t, (A + ‖noiseTerm σ (W ω) r‖) :=
      intervalIntegral.integral_nonneg ht.1 fun r _ => by positivity
    have h5 := h1.trans (mul_le_mul h3 h2 h4 (Real.exp_pos _).le)
    have h6 := mul_le_mul_of_nonneg_left h5 K.coe_nonneg
    have h7 := hle t ht
    have h8 : ‖X t‖ ≤ ‖x₀‖ + ‖X t - x₀‖ := norm_le_norm_add_norm_sub' _ _
    rw [he, mul_assoc]
    linarith
  · intro r hr
    obtain ⟨h1, h2⟩ := hM T r hr
    have h3 : Integrable (fun ω => ‖x₀‖ + A + ‖noiseTerm σ (W ω) r‖) P :=
      (integrable_const _).add h1
    have h4 : Integrable (fun ω => A * T + ∫ r in (0 : ℝ)..T, ‖noiseTerm σ (W ω) r‖) P :=
      (integrable_const _).add hI
    refine ⟨h3.add (h4.const_mul e), ?_⟩
    rw [integral_add h3 (h4.const_mul e), integral_add (integrable_const _) h1,
      integral_const_mul, integral_add (integrable_const _) hI]
    simp only [integral_const, probReal_univ, one_smul]
    gcongr
  · refine ((integrable_const _).add hprod).add (Integrable.const_mul ?_ e)
    exact (integrable_const _).add (hI.comp_snd _)

end Dynkin

section Increment

open MathlibExt.Analysis.PDE

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Expectations of bounded functions of two independent variables are iterated integrals. -/
private lemma integral_of_indepFun {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {X : Ω → 𝒳} {Y : Ω → 𝒴} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (h : IndepFun X Y P)
    {φ : 𝒳 × 𝒴 → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ p, |φ p| ≤ B) :
    ∫ ω, φ (X ω, Y ω) ∂P = ∫ ω, (∫ y, φ (X ω, y) ∂P.map Y) ∂P := by
  have h1 : IsProbabilityMeasure (P.map X) := inferInstance
  have h2 : IsProbabilityMeasure (P.map Y) := inferInstance
  have hi : Integrable φ ((P.map X).prod (P.map Y)) :=
    (integrable_const B).mono' hφ.aestronglyMeasurable (ae_of_all _ hB)
  rw [← integral_map (φ := fun ω => (X ω, Y ω)) (f := φ) (hX.prodMk hY) hφ.aestronglyMeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map hX hY).1 h, integral_prod _ hi,
    integral_map hX hi.aestronglyMeasurable.integral_prod_right']

variable {F : ℝ → State g → State g} {K : ℝ≥0} {c : ℝ → State g → ℝ} {C τ : ℝ}
  {β : ℝ≥0 → Ω → State g} {W : Ω → ℕ × ℕ → State g}

/-- Conditioning on the past of the noise: the next increment smooths a test function. -/
private lemma integral_increment (hτ : 0 ≤ τ) (hc : Coeff F K c C) (hN : Noise β W P) (s : ℝ)
    (x₀ : State g) {f : State g → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) :
    ∫ ω, f (flow F (Real.sqrt τ) (s, x₀, W ω) u +
        (noiseTerm (Real.sqrt τ) (W ω) v - noiseTerm (Real.sqrt τ) (W ω) u)) *
          Real.exp (-killing F c (Real.sqrt τ) (s, x₀, W ω) u) ∂P =
      ∫ ω, GaussianSmoothing.heat (τ * (v - u)) f (flow F (Real.sqrt τ) (s, x₀, W ω) u) *
          Real.exp (-killing F c (Real.sqrt τ) (s, x₀, W ω) u) ∂P := by
  set σ : ℝ := Real.sqrt τ with hσ
  have hv : 0 ≤ v := hu.trans huv
  have huv' : u.toNNReal ≤ v.toNNReal := Real.toNNReal_le_toNNReal huv
  let W' : Ω → ℕ × ℕ → State g := fun ω => grid fun t => β (min t u.toNNReal) ω
  let Z : Ω → State g := fun ω => β v.toNNReal ω - β u.toNNReal ω
  have hW' : AEMeasurable W' P :=
    AEMeasurable.of_eval fun i => aemeasurable_path hN.brownian _
  have hZ : AEMeasurable Z P :=
    (aemeasurable_path hN.brownian _).sub (aemeasurable_path hN.brownian _)
  have hind : IndepFun W' Z P := indepFun_stopped_increment hN.brownian hN.indep huv'
  let X : (ℕ × ℕ → State g) → State g := fun w => flow F σ (s, x₀, w) u
  let H : (ℕ × ℕ → State g) → ℝ := fun w => killing F c σ (s, x₀, w) u
  have hXm : Measurable X := (measurable_flow hc.meas).comp
    ((measurable_const.prodMk (measurable_const.prodMk measurable_id)).prodMk measurable_const)
  have hHm : Measurable H := (measurable_killing hc).comp
    ((measurable_const.prodMk (measurable_const.prodMk measurable_id)).prodMk measurable_const)
  have hkey : ∀ᵐ ω ∂P, X (W ω) = X (W' ω) ∧ H (W ω) = H (W' ω) ∧
      noiseTerm σ (W ω) v - noiseTerm σ (W ω) u = σ • Z ω := by
    filter_upwards [flow_ae (σ := σ) hc hN, hN.continuous] with ω hω hβ
    obtain ⟨-, -, hn, hX⟩ := hω
    obtain ⟨hXc, hXe⟩ := hX s x₀
    have hβ' : Continuous fun t => β (min t u.toNNReal) ω :=
      hβ.comp (continuous_id.min continuous_const)
    obtain ⟨hYc, hYe⟩ := flow_spec (σ := σ) hc.meas hc.lip hc.int s x₀ hβ'
    have heq : ∀ r ∈ Icc 0 u, flow F σ (s, x₀, W ω) r = flow F σ (s, x₀, W' ω) r := by
      intro r hr
      refine eq_of_integral_eq (n := noiseTerm σ (W ω)) hc.meas hc.lip hc.int hXc hYc
        (fun t ht => hXe t ht.1) (fun t ht => ?_) hr
      have h1 : min t.toNNReal u.toNNReal = t.toNNReal :=
        min_eq_left (Real.toNNReal_le_toNNReal ht.2)
      have h2 : min 0 u.toNNReal = 0 := min_eq_left (zero_le (a := u.toNNReal))
      rw [hYe t ht.1, hn, h1, h2]
    refine ⟨heq u ⟨hu, le_rfl⟩, ?_, ?_⟩
    · refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hu] at hr
      simp only [heq r hr]
    · rw [hn, hn, ← smul_sub, sub_sub_sub_cancel_right]
  let φ : (ℕ × ℕ → State g) × State g → ℝ := fun p => f (X p.1 + σ • p.2) * Real.exp (-H p.1)
  have hφ : Measurable φ :=
    (hf.measurable.comp ((hXm.comp measurable_fst).add (measurable_snd.const_smul σ))).mul
      (hHm.comp measurable_fst).neg.exp
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hφB : ∀ p, |φ p| ≤ B := by
    intro p
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (hB _) (exp_killing_le hc (s, x₀, p.1) hu) (Real.exp_pos _).le hB0).trans
      (by rw [mul_one])
  have e1 : ∫ ω, f (X (W ω) + (noiseTerm σ (W ω) v - noiseTerm σ (W ω) u)) *
      Real.exp (-H (W ω)) ∂P = ∫ ω, φ (W' ω, Z ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hkey] with ω hω
    simp only [φ, hω.1, hω.2.1, hω.2.2]
  have e2 : ∀ w, ∫ z, φ (w, z) ∂P.map Z =
      GaussianSmoothing.heat (τ * (v - u)) f (X w) * Real.exp (-H w) := by
    intro w
    have h1 := map_increment hN.brownian hN.indep huv'
    have h2 : Measurable fun z : State g =>
        Real.sqrt ((v.toNNReal : ℝ) - u.toNNReal) • z := measurable_const_smul _
    change ∫ z, f (X w + σ • z) * Real.exp (-H w) ∂P.map Z = _
    rw [integral_mul_const, h1, integral_map h2.aemeasurable (by fun_prop),
      GaussianSmoothing.heat]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Real.coe_toNNReal _ hv, Real.coe_toNNReal _ hu, smul_smul, hσ, Real.sqrt_mul hτ]
  have e3 : ∫ ω, GaussianSmoothing.heat (τ * (v - u)) f (X (W' ω)) * Real.exp (-H (W' ω)) ∂P =
      ∫ ω, GaussianSmoothing.heat (τ * (v - u)) f (X (W ω)) * Real.exp (-H (W ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hkey] with ω hω
    rw [hω.1, hω.2.1]
  have e4 := integral_of_indepFun hW' hZ hind hφ hφB
  simp only [e2] at e4
  exact e1.trans (e4.trans e3)

end Increment

section DynkinFormula

open MathlibExt.Analysis.PDE Laplacian

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : ℝ → State g → State g} {K : ℝ≥0} {c : ℝ → State g → ℝ} {C τ : ℝ}
  {β : ℝ≥0 → Ω → State g} {W : Ω → ℕ × ℕ → State g}

attribute [local irreducible] noiseTerm gridLim flow

/-- The generator of the killed diffusion. -/
private noncomputable def generator (F : ℝ → State g → State g) (c : ℝ → State g → ℝ) (τ : ℝ)
    (θ : State g → ℝ) (r : ℝ) (x : State g) : ℝ :=
  fderiv ℝ θ x (-F r x) - θ x * c r x + τ / 2 * Δ θ x

/-- Dynkin's formula for the killed diffusion started at a fixed time and position. -/
private lemma dynkin (hτ : 0 ≤ τ) (hc : Coeff F K c C) (hN : Noise β W P) (s : ℝ) (x₀ : State g)
    {θ : State g → ℝ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω, θ (flow F (Real.sqrt τ) (s, x₀, W ω) T) *
        Real.exp (-killing F c (Real.sqrt τ) (s, x₀, W ω) T) ∂P =
      θ x₀ + ∫ r in (0 : ℝ)..T,
        ∫ ω, generator F c τ θ (s + r) (flow F (Real.sqrt τ) (s, x₀, W ω) r) *
          Real.exp (-killing F c (Real.sqrt τ) (s, x₀, W ω) r) ∂P := by
  set σ : ℝ := Real.sqrt τ with hσ
  -- bounds for the test function
  obtain ⟨C₀, hC₀⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  obtain ⟨C₁, hC₁⟩ := (hθ.continuous_fderiv two_ne_zero).bounded_above_of_compact_support
    (hθc.fderiv (𝕜 := ℝ))
  obtain ⟨C₂, hC₂⟩ := exists_laplacian_bound hθ hθc
  obtain ⟨L, hL⟩ := hθ.lipschitzWith_of_hasCompactSupport hθc two_ne_zero
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have hC0 : 0 ≤ C := (hc.rate_nonneg 0 0).trans (hc.rate_le 0 0)
  have hθd : Differentiable ℝ θ := hθ.differentiable two_ne_zero
  have hθ' : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv two_ne_zero
  have hΔ : Continuous (Δ θ) := continuous_laplacian hθ
  obtain ⟨R, D, hR, hRi, hRp⟩ := exists_flow_bound (σ := σ) hc hN s x₀ hT
  -- the processes
  let X : ℝ → Ω → State g := fun r ω => flow F σ (s, x₀, W ω) r
  let N : ℝ → Ω → State g := fun r ω => noiseTerm σ (W ω) r
  let H : ℝ → Ω → ℝ := fun r ω => killing F c σ (s, x₀, W ω) r
  have hXm : Measurable fun p : ℝ × Ω => X p.1 p.2 := measurable_flow_joint hc hN s x₀
  have hNm : Measurable fun p : ℝ × Ω => N p.1 p.2 := measurable_noise_joint hN
  have hHm : Measurable fun p : ℝ × Ω => H p.1 p.2 := measurable_killing_joint hc hN s x₀
  have hXr : ∀ r, Measurable (X r) := fun r => hXm.comp (measurable_const.prodMk measurable_id)
  have hNr : ∀ r, Measurable (N r) := fun r => hNm.comp (measurable_const.prodMk measurable_id)
  have hHr : ∀ r, Measurable (H r) := fun r => hHm.comp (measurable_const.prodMk measurable_id)
  have hFX : Measurable fun p : ℝ × Ω => F (s + p.1) (X p.1 p.2) :=
    hc.meas.comp ((measurable_const.add measurable_fst).prodMk hXm)
  have hcX : Measurable fun p : ℝ × Ω => c (s + p.1) (X p.1 p.2) :=
    hc.rate_meas.comp ((measurable_const.add measurable_fst).prodMk hXm)
  have hexp1 : ∀ r ω, 0 ≤ r → Real.exp (-H r ω) ≤ 1 := fun r ω hr => exp_killing_le hc _ hr
  have happ : Continuous fun p : (State g →L[ℝ] ℝ) × State g => p.1 p.2 :=
    isBoundedBilinearMap_apply.continuous
  -- the two frozen integrands
  let a : ℝ → ℝ → Ω → ℝ := fun r v ω =>
    (fderiv ℝ θ (X r ω + (N v ω - N r ω)) (-F (s + r) (X r ω)) -
      θ (X r ω + (N v ω - N r ω)) * c (s + r) (X r ω)) * Real.exp (-H r ω)
  let b : ℝ → ℝ → Ω → ℝ := fun u r ω =>
    τ / 2 * GaussianSmoothing.heat (τ * (r - u)) (Δ θ) (X u ω) * Real.exp (-H u ω)
  have ham : ∀ v, Measurable fun p : ℝ × Ω => a p.1 v p.2 := by
    intro v
    have h1 : Measurable fun p : ℝ × Ω => X p.1 p.2 + (N v p.2 - N p.1 p.2) :=
      hXm.add (((hNr v).comp measurable_snd).sub hNm)
    exact (((happ.measurable.comp ((hθ'.measurable.comp h1).prodMk hFX.neg))).sub
      ((hθ.continuous.measurable.comp h1).mul hcX)).mul hHm.neg.exp
  have hheat := GaussianSmoothing.continuous_heat hΔ hC₂
  have hbm : ∀ u, Measurable fun p : ℝ × Ω => b u p.1 p.2 := by
    intro u
    have h1 : Measurable fun p : ℝ × Ω => (τ * (p.1 - u), X u p.2) :=
      ((measurable_fst.sub_const u).const_mul τ).prodMk ((hXr u).comp measurable_snd)
    exact ((hheat.measurable.comp h1).const_mul (τ / 2)).mul
      ((hHr u).comp measurable_snd).neg.exp
  -- pointwise bounds
  let ρ : ℝ → ℝ := fun r => ‖F (s + r) 0‖
  have hρi : ∀ a b, IntervalIntegrable ρ volume a b := by
    intro a b
    have := (hc.int (s + a) (s + b)).comp_add_left s
    simp only [add_sub_cancel_left] at this
    exact this.norm
  have hab : ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 T, ∀ v, ‖a r v ω‖ ≤ C₁ * (ρ r + K * R r ω) + C₀ * C := by
    filter_upwards [hR] with ω hω r hr v
    have h1 : ‖F (s + r) (X r ω)‖ ≤ ρ r + K * R r ω :=
      (norm_drift_le hc.lip _ _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hω r hr) K.coe_nonneg))
    have h2 : ‖fderiv ℝ θ (X r ω + (N v ω - N r ω)) (-F (s + r) (X r ω))‖ ≤
        C₁ * (ρ r + K * R r ω) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_neg]
      exact mul_le_mul (hC₁ _) h1 (norm_nonneg _) hC₁0
    have h3 : ‖θ (X r ω + (N v ω - N r ω)) * c (s + r) (X r ω)‖ ≤ C₀ * C := by
      rw [norm_mul, Real.norm_of_nonneg (hc.rate_nonneg _ _)]
      exact mul_le_mul (hC₀ _) (hc.rate_le _ _) (hc.rate_nonneg _ _) hC₀0
    have h4 := (norm_sub_le _ _).trans (add_le_add h2 h3)
    simp only [a]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hexp1 r ω hr.1)).trans h4
  have hbb : ∀ u r ω, 0 ≤ u → ‖b u r ω‖ ≤ τ / 2 * C₂ := by
    intro u r ω hu
    simp only [b]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by positivity : 0 ≤ τ / 2)]
    refine (mul_le_of_le_one_right (by positivity) (hexp1 u ω hu)).trans ?_
    exact mul_le_mul_of_nonneg_left (GaussianSmoothing.norm_heat_le hC₂ _ _) (by positivity)
  -- integrability of the frozen integrands
  have hap : ∀ v, Integrable (Function.uncurry fun r ω => a r v ω)
      ((volume.restrict (Ioc 0 T)).prod P) := by
    intro v
    have h1 : Integrable (Function.uncurry fun r ω => C₁ * (ρ r + K * R r ω) + C₀ * C)
        ((volume.restrict (Ioc 0 T)).prod P) :=
      ((((hρi 0 T).1.integrable.comp_fst P).add (hRp.const_mul K)).const_mul C₁).add
        (integrable_const _)
    refine h1.mono' (ham v).aestronglyMeasurable ?_
    have h2 : ∀ᵐ p ∂(volume.restrict (Ioc 0 T)).prod P, p.1 ∈ Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have h3 : ∀ᵐ p ∂(volume.restrict (Ioc 0 T)).prod P, ∀ r ∈ Icc 0 T, ∀ v,
        ‖a r v p.2‖ ≤ C₁ * (ρ r + K * R r p.2) + C₀ * C :=
      Measure.quasiMeasurePreserving_snd.ae hab
    filter_upwards [h2, h3] with p hp2 hp3
    exact hp3 p.1 ⟨hp2.1.le, hp2.2⟩ v
  have hsub : ∀ {u v : ℝ}, 0 ≤ u → v ≤ T → Ioc u v ⊆ Ioc 0 T := fun hu hv =>
    Ioc_subset_Ioc hu hv
  have hap' : ∀ u v w, 0 ≤ u → u ≤ v → v ≤ T → Integrable (Function.uncurry fun r ω => a r w ω)
      ((volume.restrict (uIoc u v)).prod P) := by
    intro u v w hu huv hv
    rw [uIoc_of_le huv]
    exact (hap w).mono_measure
      (Measure.prod_mono (Measure.restrict_mono (hsub hu hv) le_rfl) le_rfl)
  have hbp : ∀ u v, 0 ≤ u → Integrable (Function.uncurry fun r ω => b u r ω)
      ((volume.restrict (uIoc u v)).prod P) := by
    intro u v hu
    have : IsFiniteMeasure (volume.restrict (uIoc u v)) := by
      rw [uIoc]; infer_instance
    exact (integrable_const (τ / 2 * C₂)).mono' (hbm u).aestronglyMeasurable
      (ae_of_all _ fun p => hbb u p.1 p.2 hu)
  let gg : ℝ → ℝ := fun u => ∫ ω, θ (X u ω) * Real.exp (-H u ω) ∂P
  have hθi : ∀ (f : State g → ℝ) (Y : Ω → State g) (B u : ℝ), Continuous f → (∀ x, ‖f x‖ ≤ B) →
      Measurable Y → 0 ≤ u → Integrable (fun ω => f (Y ω) * Real.exp (-H u ω)) P := by
    intro f Y B u hf hfB hY hu
    refine (integrable_const B).mono'
      ((hf.measurable.comp hY).mul (hHr u).neg.exp).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hexp1 u ω hu)).trans (hfB _)
  have hmain := sub_eq_integral_diagonal (g := gg) (A := fun r v => ∫ ω, a r v ω ∂P)
    (B := fun u r => ∫ ω, b u r ω ∂P)
    (α := fun r => (C₁ * (ρ r + K * D) + C₀ * C) + τ / 2 * C₂)
    (ℓ₁ := fun r => ∫ ω, a r r ω ∂P) (ℓ₂ := fun r => ∫ ω, b r r ω ∂P) hT ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : gg 0 = θ x₀ := by
      have : ∀ᵐ ω ∂P, θ (X 0 ω) * Real.exp (-H 0 ω) = θ x₀ := by
        filter_upwards [flow_ae (σ := σ) hc hN] with ω hω
        obtain ⟨-, hn0, -, hX⟩ := hω
        have h1 : X 0 ω = x₀ := by
          have := (hX s x₀).2 0 le_rfl
          rw [intervalIntegral.integral_same, hn0, sub_zero, add_zero] at this
          exact this
        have h2 : H 0 ω = 0 := intervalIntegral.integral_same
        rw [h1, h2, neg_zero, Real.exp_zero, mul_one]
      simp only [gg]
      rw [integral_congr_ae this]
      simp
    have h2 : ∀ r ∈ uIoc 0 T, (∫ ω, a r r ω ∂P) + ∫ ω, b r r ω ∂P =
        ∫ ω, generator F c τ θ (s + r) (X r ω) * Real.exp (-H r ω) ∂P := by
      intro r hr
      rw [uIoc_of_le hT] at hr
      have hr' : r ∈ Icc 0 T := ⟨hr.1.le, hr.2⟩
      have i1 : Integrable (a r r) P := by
        refine Integrable.mono' (g := fun ω => C₁ * (ρ r + K * R r ω) + C₀ * C)
          ((((integrable_const _).add ((hRi r hr').1.const_mul _)).const_mul _).add
            (integrable_const _))
          ((ham r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
        filter_upwards [hab] with ω hω
        exact hω r hr' r
      have i2 : Integrable (b r r) P :=
        (integrable_const (τ / 2 * C₂)).mono'
          ((hbm r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (ae_of_all _ fun ω => hbb r r ω hr.1.le)
      rw [← integral_add i1 i2]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [a, b, generator, sub_self, add_zero, mul_zero, GaussianSmoothing.heat_zero]
      ring
    have h3 : ∫ r in (0 : ℝ)..T, ((∫ ω, a r r ω ∂P) + ∫ ω, b r r ω ∂P) =
        ∫ r in (0 : ℝ)..T, ∫ ω, generator F c τ θ (s + r) (X r ω) * Real.exp (-H r ω) ∂P :=
      intervalIntegral.integral_congr_ae (ae_of_all _ h2)
    rw [h1, h3] at hmain
    exact sub_eq_iff_eq_add'.1 hmain
  · exact ((((hρi 0 T).add intervalIntegrable_const).const_mul _).add
      intervalIntegrable_const).add intervalIntegrable_const
  · intro u v hu huv hv
    have h1 := (hap' u v v hu huv hv).integral_prod_left
    exact intervalIntegrable_iff.2 h1
  · intro u v hu huv hv
    exact intervalIntegrable_iff.2 (hbp u v hu).integral_prod_left
  · intro u v hu huv hv
    have hv0 : 0 ≤ v := hu.trans huv
    -- the absolutely continuous part
    have p1 : ∫ r in u..v, (∫ ω, a r v ω ∂P) =
        ∫ ω, (θ (X v ω) * Real.exp (-H v ω) -
          θ (X u ω + (N v ω - N u ω)) * Real.exp (-H u ω)) ∂P := by
      rw [intervalIntegral_integral_swap (hap' u v v hu huv hv)]
      refine integral_congr_ae ?_
      filter_upwards [flow_ae (σ := σ) hc hN] with ω hω
      obtain ⟨-, -, -, hX⟩ := hω
      obtain ⟨hXc, hXe⟩ := hX s x₀
      have hq : ∀ a b, IntervalIntegrable (fun r => -F (s + r) (X r ω)) volume a b := fun a b =>
        (intervalIntegrable_drift_of_continuous hc.meas hc.lip hc.int hXc s a b).neg
      have hY : ∀ r, 0 ≤ r → x₀ + N v ω + (∫ x in (0 : ℝ)..r, -F (s + x) (X x ω)) =
          X r ω + (N v ω - N r ω) := by
        intro r hr
        have := hXe r hr
        change X r ω = x₀ - (∫ x in (0 : ℝ)..r, F (s + x) (X x ω)) + N r ω at this
        rw [this, intervalIntegral.integral_neg]
        abel
      have hch := killed_chain_rule hθd hL hC₀ hq (intervalIntegrable_rate (σ := σ) hc (s, x₀, W ω))
        (fun r => hc.rate_nonneg _ _) (x₀ + N v ω) hu huv
      rw [hY v hv0, hY u hu, sub_self, add_zero] at hch
      refine Eq.trans (intervalIntegral.integral_congr fun r hr => ?_) hch
      rw [uIcc_of_le huv] at hr
      simp only [hY r (hu.trans hr.1)]
      rfl
    -- the noise part
    have p2 : ∫ r in u..v, (∫ ω, b u r ω ∂P) =
        ∫ ω, (θ (X u ω + (N v ω - N u ω)) * Real.exp (-H u ω) -
          θ (X u ω) * Real.exp (-H u ω)) ∂P := by
      have hY : Measurable fun ω => X u ω + (N v ω - N u ω) := (hXr u).add ((hNr v).sub (hNr u))
      rw [integral_sub (hθi θ _ C₀ u hθ.continuous hC₀ hY hu)
        (hθi θ _ C₀ u hθ.continuous hC₀ (hXr u) hu),
        intervalIntegral_integral_swap (hbp u v hu)]
      have e1 := integral_increment (c := c) hτ hc hN s x₀ hθ.continuous hC₀ hu huv
      have hhc : Continuous fun y => GaussianSmoothing.heat (τ * (v - u)) θ y :=
        (GaussianSmoothing.continuous_heat hθ.continuous hC₀).comp
          (continuous_const.prodMk continuous_id)
      refine Eq.trans ?_ (congrArg (· - ∫ ω, θ (X u ω) * Real.exp (-H u ω) ∂P) e1.symm)
      rw [← integral_sub (hθi _ _ C₀ u hhc (fun x => GaussianSmoothing.norm_heat_le hC₀ _ _)
        (hXr u) hu) (hθi θ _ C₀ u hθ.continuous hC₀ (hXr u) hu)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have e2 := heat_sub_eq_integral hθ hθc (X u ω) (mul_nonneg hτ (sub_nonneg.2 huv))
      change _ = GaussianSmoothing.heat (τ * (v - u)) θ (X u ω) * Real.exp (-H u ω) -
        θ (X u ω) * Real.exp (-H u ω)
      rw [← sub_mul, e2]
      simp only [b]
      rw [intervalIntegral.integral_mul_const]
      congr 1
      have e3 := intervalIntegral.smul_integral_comp_mul_sub (a := u) (b := v)
        (fun x => 1 / 2 * GaussianSmoothing.heat x (Δ θ) (X u ω)) τ (τ * u)
      rw [sub_self, ← mul_sub, smul_eq_mul] at e3
      rw [← e3, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [mul_sub]
      ring
    rw [p1, p2, ← integral_add]
    · simp only [gg]
      rw [← integral_sub (hθi θ _ C₀ v hθ.continuous hC₀ (hXr v) hv0)
        (hθi θ _ C₀ u hθ.continuous hC₀ (hXr u) hu)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only
      ring
    · exact (hθi θ _ C₀ v hθ.continuous hC₀ (hXr v) hv0).sub
        (hθi θ _ C₀ u hθ.continuous hC₀ ((hXr u).add ((hNr v).sub (hNr u))) hu)
    · exact (hθi θ _ C₀ u hθ.continuous hC₀ ((hXr u).add ((hNr v).sub (hNr u))) hu).sub
        (hθi θ _ C₀ u hθ.continuous hC₀ (hXr u) hu)
  · intro u r v hu hur hrv hv
    have hr' : r ∈ Icc 0 T := ⟨hu.trans hur, hrv.trans hv⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have i1 : Integrable (fun ω => C₁ * (ρ r + K * R r ω) + C₀ * C) P :=
        (((integrable_const _).add ((hRi r hr').1.const_mul _)).const_mul _).add
          (integrable_const _)
      have h1 := norm_integral_le_of_norm_le i1 (f := a r v) (by
        filter_upwards [hab] with ω hω
        exact hω r hr' v)
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ?_
      have i2 : Integrable (fun ω => K * R r ω) P := (hRi r hr').1.const_mul _
      have i3 : Integrable (fun ω => ρ r + K * R r ω) P := (integrable_const _).add i2
      rw [integral_add (i3.const_mul C₁) (integrable_const _), integral_const_mul,
        integral_add (integrable_const _) i2, integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      have := (hRi r hr').2
      gcongr
    · have h1 := norm_integral_le_of_norm_le_const (μ := P) (f := b u r)
        (ae_of_all _ fun ω => hbb u r ω hu)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
      exact h1
  · intro r hr v hv1 hv2 hv3
    have hr' : r ∈ Icc 0 T := ⟨hr.1.le, hr.2⟩
    refine tendsto_integral_of_dominated_convergence (fun ω => C₁ * (ρ r + K * R r ω) + C₀ * C)
      (fun n => ((ham (v n)).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      ((((integrable_const _).add ((hRi r hr').1.const_mul _)).const_mul _).add
        (integrable_const _)) (fun n => ?_) ?_
    · filter_upwards [hab] with ω hω
      exact hω r hr' (v n)
    · filter_upwards [flow_ae (σ := σ) hc hN] with ω hω
      have hn : Continuous fun v => N v ω := hω.1
      have h1 : Continuous fun v => a r v ω := by
        have h2 : Continuous fun v => X r ω + (N v ω - N r ω) :=
          continuous_const.add (hn.sub continuous_const)
        exact (((hθ'.comp h2).clm_apply continuous_const).sub
          ((hθ.continuous.comp h2).mul continuous_const)).mul continuous_const
      exact (h1.tendsto r).comp hv3
  · intro r hr u hu1 hu2 hu3
    refine tendsto_integral_of_dominated_convergence (fun _ => τ / 2 * C₂)
      (fun n => ((hbm (u n)).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => hbb _ _ _ (hu1 n)) ?_
    filter_upwards [flow_ae (σ := σ) hc hN] with ω hω
    have hXc : Continuous fun u => X u ω := (hω.2.2.2 s x₀).1
    have hHc : Continuous fun u => H u ω := continuous_killing hc (s, x₀, W ω)
    have h1 : Continuous fun u => b u r ω := by
      have h2 : Continuous fun u => (τ * (r - u), X u ω) :=
        (continuous_const.mul (continuous_const.sub continuous_id)).prodMk hXc
      exact (continuous_const.mul (hheat.comp h2)).mul hHc.neg.rexp
    exact (h1.tendsto r).comp hu3

end DynkinFormula

section Clock

/-- Supremum of nonnegative rationals `q` with `H q < ξ` (first crossing when `H` is continuous
and nondecreasing, `⊤` if unbounded). -/
private noncomputable def hitTime (H : ℝ → ℝ) (ξ : ℝ) : ℝ≥0∞ :=
  ⨆ q : ℚ, if H (Real.toNNReal q) < ξ then ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) else 0

private lemma lt_hitTime {H : ℝ → ℝ} (hc : Continuous H) (hm : MonotoneOn H (Ici 0)) {ξ : ℝ}
    (u : ℝ≥0) : (u : ℝ≥0∞) < hitTime H ξ ↔ H u < ξ := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := lt_iSup_iff.1 h
    split_ifs at hq with h1
    · have h2 : u < Real.toNNReal q := by exact_mod_cast hq
      exact (hm u.2 (Real.toNNReal q).2 (by exact_mod_cast h2.le)).trans_lt h1
    · simp at hq
  · intro h
    have h1 : ∀ᶠ x in 𝓝 (u : ℝ), H x < ξ := hc.continuousAt.eventually_lt_const h
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (u : ℝ) < u + ε by linarith)
    have hq0 : (0 : ℝ) ≤ q := u.2.trans hq1.le
    refine lt_iSup_iff.2 ⟨q, ?_⟩
    have h2 : H (Real.toNNReal q) < ξ := by
      rw [Real.coe_toNNReal _ hq0]
      refine hε' ?_
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    rw [ite_eq_left h2]
    have h3 : u < Real.toNNReal q := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hq1
    exact_mod_cast h3

private lemma eq_hitTime {H : ℝ → ℝ} (hc : Continuous H) (hm : MonotoneOn H (Ici 0)) {ξ : ℝ}
    {L : ℝ≥0∞} (hL : ∀ u : ℝ≥0, (u : ℝ≥0∞) < L ↔ H u < ξ) : L = hitTime H ξ := by
  refine le_antisymm (le_of_forall_lt fun x hx => ?_) (le_of_forall_lt fun x hx => ?_)
  · lift x to ℝ≥0 using (hx.trans_le le_top).ne
    exact (lt_hitTime hc hm x).2 ((hL x).1 hx)
  · lift x to ℝ≥0 using (hx.trans_le le_top).ne
    exact (hL x).2 ((lt_hitTime hc hm x).1 hx)

private lemma expMeasure_Iic {x : ℝ} (hx : 0 ≤ x) :
    expMeasure 1 (Iic x) = ENNReal.ofReal (1 - Real.exp (-x)) := by
  have := isProbabilityMeasure_expMeasure one_pos
  rw [← ofReal_cdf, cdf_expMeasure_eq one_pos, ite_eq_left hx, one_mul]

private lemma expMeasure_real_Ioi {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure 1).real (Ioi x) = Real.exp (-x) := by
  have := isProbabilityMeasure_expMeasure one_pos
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, expMeasure_Iic hx,
    ENNReal.toReal_ofReal (by linarith)]
  ring

variable {h : ℝ → ℝ}

private lemma monotoneOn_hazard (hh : ∀ a b, IntervalIntegrable h volume a b) (h0 : ∀ r, 0 ≤ h r) :
    Monotone fun u : ℝ => ∫ r in (0 : ℝ)..u, h r := by
  intro x y hxy
  have h1 := intervalIntegral.integral_interval_sub_left (hh 0 y) (hh 0 x)
  have h2 := intervalIntegral.integral_nonneg (μ := volume) hxy fun r _ => h0 r
  change (∫ r in (0 : ℝ)..x, h r) ≤ ∫ r in (0 : ℝ)..y, h r
  linarith

private lemma integral_hazard_mul_exp (hh : ∀ a b, IntervalIntegrable h volume a b)
    (h0 : ∀ r, 0 ≤ h r) {T : ℝ} (hT : 0 ≤ T) :
    ∫ r in (0 : ℝ)..T, h r * Real.exp (-∫ x in (0 : ℝ)..r, h x) =
      1 - Real.exp (-∫ x in (0 : ℝ)..T, h x) := by
  have h1 := killed_chain_rule (E := ℝ) (θ := fun _ => 1) (K := 0) (C := 1) (q := fun _ => 0)
    (differentiable_const _) (LipschitzWith.const _) (fun _ => by simp)
    (fun a b => intervalIntegrable_const) hh h0 0 le_rfl hT
  simp only [fderiv_const_apply, zero_apply, zero_sub, one_mul, intervalIntegral.integral_same,
    neg_zero, Real.exp_zero, neg_mul, intervalIntegral.integral_neg] at h1
  linarith

private lemma intervalIntegrable_hazard_mul_exp (hh : ∀ a b, IntervalIntegrable h volume a b)
    (a b : ℝ) :
    IntervalIntegrable (fun r => h r * Real.exp (-∫ x in (0 : ℝ)..r, h x)) volume a b :=
  (hh a b).mul_continuousOn
    ((intervalIntegral.continuous_primitive hh 0).neg.rexp).continuousOn

private lemma measurable_hitTime :
    Measurable (hitTime fun u => ∫ r in (0 : ℝ)..u, h r) := by
  refine Measurable.iSup fun q => ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    measurable_const

/-- Integral of `ψ` against the hitting time induced by an `Exp(1)` threshold up to `T` (mass
left after all finite times lies at `⊤`). -/
private lemma integral_exp_hitTime (hhm : Measurable h)
    (hh : ∀ a b, IntervalIntegrable h volume a b) (h0 : ∀ r, 0 ≤ h r) {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ ξ, (if hitTime (fun u => ∫ r in (0 : ℝ)..u, h r) ξ ≤ ENNReal.ofReal T then
        ψ (hitTime (fun u => ∫ r in (0 : ℝ)..u, h r) ξ).toReal else 0) ∂expMeasure 1 =
      ∫ r in (0 : ℝ)..T, ψ r * (h r * Real.exp (-∫ x in (0 : ℝ)..r, h x)) := by
  have := isProbabilityMeasure_expMeasure one_pos
  set H : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, h r
  have hHc : Continuous H := intervalIntegral.continuous_primitive hh 0
  have hHm : Monotone H := monotoneOn_hazard hh h0
  have hH0 : H 0 = 0 := intervalIntegral.integral_same
  have hLm : Measurable (hitTime H) := measurable_hitTime
  have hle : ∀ (x : ℝ), 0 ≤ x → ∀ ξ, hitTime H ξ ≤ ENNReal.ofReal x ↔ ξ ≤ H x := by
    intro x hx ξ
    have := lt_hitTime hHc (hHm.monotoneOn _) (ξ := ξ) x.toNNReal
    rw [Real.coe_toNNReal _ hx] at this
    rw [← not_lt, ← not_lt]
    exact not_congr this
  set S : Set ℝ := {ξ | hitTime H ξ ≤ ENNReal.ofReal T} with hS
  have hSm : MeasurableSet S := measurableSet_le hLm measurable_const
  set f : ℝ → ℝ := fun r => h r * Real.exp (-H r) with hf
  have hfm : Measurable f := hhm.mul hHc.measurable.neg.exp
  have hf0 : ∀ r, 0 ≤ f r := fun r => mul_nonneg (h0 r) (Real.exp_pos _).le
  have hfi : ∀ a b, IntervalIntegrable f volume a b := intervalIntegrable_hazard_mul_exp hh
  have hμ : ((expMeasure 1).restrict S).map (fun ξ => (hitTime H ξ).toReal) =
      (volume.restrict (Ioc 0 T)).withDensity fun r => ENNReal.ofReal (f r) := by
    refine Measure.ext_of_Iic _ _ fun x => ?_
    rw [Measure.map_apply hLm.ennreal_toReal measurableSet_Iic, Measure.restrict_apply
      (hLm.ennreal_toReal measurableSet_Iic), withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    rcases lt_or_ge x 0 with hx | hx
    · have e1 : ((fun ξ => (hitTime H ξ).toReal) ⁻¹' Iic x) ∩ S = ∅ := by
        ext ξ
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
        intro h1
        exact absurd h1 (not_le.2 (hx.trans_le ENNReal.toReal_nonneg))
      have e2 : Iic x ∩ Ioc 0 T = ∅ := by
        ext r
        simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        linarith
      rw [e1, e2]; simp
    · have hm : 0 ≤ min x T := le_min hx hT
      have e1 : ((fun ξ => (hitTime H ξ).toReal) ⁻¹' Iic x) ∩ S = Iic (H (min x T)) := by
        ext ξ
        simp only [mem_inter_iff, mem_preimage, mem_Iic, hS, mem_ofPred_eq]
        rw [← hle _ hm]
        constructor
        · rintro ⟨h1, h2⟩
          have h3 : hitTime H ξ ≠ ⊤ := (h2.trans_lt ENNReal.ofReal_lt_top).ne
          rw [ENNReal.ofReal_min]
          exact le_min (by rwa [← ENNReal.ofReal_toReal h3, ENNReal.ofReal_le_ofReal_iff hx]) h2
        · intro h1
          rw [ENNReal.ofReal_min, le_min_iff] at h1
          exact ⟨ENNReal.toReal_le_of_le_ofReal hx h1.1, h1.2⟩
      have e2 : Iic x ∩ Ioc 0 T = Ioc 0 (min x T) := by
        ext r; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
      have e3 : 0 ≤ H (min x T) := hH0 ▸ hHm hm
      rw [e1, e2, expMeasure_Iic e3, ← ofReal_integral_eq_lintegral_ofReal (hfi 0 (min x T)).1
        (ae_of_all _ hf0), ← intervalIntegral.integral_of_le hm, integral_hazard_mul_exp hh h0 hm]
  have h1 : ∀ ξ, (if hitTime H ξ ≤ ENNReal.ofReal T then ψ (hitTime H ξ).toReal else 0) =
      S.indicator (fun ξ => ψ (hitTime H ξ).toReal) ξ := fun ξ => by
    simp [indicator_apply, hS]
  simp_rw [h1]
  rw [integral_indicator hSm, ← integral_map (φ := fun ξ => (hitTime H ξ).toReal) (f := ψ)
    hLm.ennreal_toReal.aemeasurable hψ.aestronglyMeasurable, hμ,
    integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le hT]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  change (ENNReal.ofReal (f r)).toReal • ψ r = ψ r * f r
  rw [ENNReal.toReal_ofReal (hf0 r), smul_eq_mul, mul_comm]

/-- A uniform mark chooses division with probability `b / (b + d)`. -/
private lemma volume_real_mark {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (volume.restrict (Icc (0 : ℝ) 1)).real {η | η * (b + d) < b} = b / (b + d) := by
  have hm : MeasurableSet {η : ℝ | η * (b + d) < b} :=
    measurableSet_lt (measurable_id.mul_const _) measurable_const
  rw [measureReal_def, Measure.restrict_apply hm]
  rcases (add_nonneg hb hd).eq_or_lt with h | h
  · obtain rfl : b = 0 := by linarith
    obtain rfl : d = 0 := by linarith
    simp
  · have h1 : {η : ℝ | η * (b + d) < b} ∩ Icc 0 1 = Ico 0 (b / (b + d)) := by
      ext η
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ico, lt_div_iff₀ h]
      constructor
      · rintro ⟨h2, h3, -⟩; exact ⟨h3, h2⟩
      · rintro ⟨h2, h3⟩
        refine ⟨h3, h2, ?_⟩
        by_contra h4
        nlinarith
    rw [h1, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by positivity)]

end Clock

section Start

open Laplacian

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : ℝ → State g → State g} {K : ℝ≥0} {c : ℝ → State g → ℝ} {C σ τ : ℝ}
  {β : ℝ≥0 → Ω → State g} {W : Ω → ℕ × ℕ → State g}

attribute [local irreducible] noiseTerm gridLim flow killing

/-- The value at time `u` of an observable `f` along the flow started from birth time and
position `h`, killed at rate `c`; for `0 ≤ u`, it vanishes before birth. -/
private noncomputable def killed (F : ℝ → State g → State g) (c : ℝ → State g → ℝ) (σ : ℝ)
    (f : ℝ → State g → ℝ) (u : ℝ) (h : ℝ≥0∞ × State g) (w : ℕ × ℕ → State g) : ℝ :=
  if h.1 ≤ ENNReal.ofReal u then
    f u (flow F σ (h.1.toReal, h.2, w) (u - h.1.toReal)) *
      Real.exp (-killing F c σ (h.1.toReal, h.2, w) (u - h.1.toReal))
  else 0

private lemma measurable_age : Measurable fun p : ℝ × (ℝ≥0∞ × State g) × (ℕ × ℕ → State g) =>
    (((p.2.1.1.toReal, p.2.1.2, p.2.2) : ℝ × State g × (ℕ × ℕ → State g)),
      p.1 - p.2.1.1.toReal) := by
  have h1 : Measurable fun p : ℝ × (ℝ≥0∞ × State g) × (ℕ × ℕ → State g) => p.2.1.1.toReal :=
    measurable_snd.fst.fst.ennreal_toReal
  exact (h1.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd)).prodMk
    (measurable_fst.sub h1)

private lemma measurable_killed (hc : Coeff F K c C) {f : ℝ → State g → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ × (ℝ≥0∞ × State g) × (ℕ × ℕ → State g) =>
      killed F c σ f p.1 p.2.1 p.2.2 := by
  have h1 := (measurable_flow (σ := σ) hc.meas).comp (measurable_age (g := g))
  have h2 := (measurable_killing (σ := σ) hc).comp (measurable_age (g := g))
  refine Measurable.ite (measurableSet_le measurable_snd.fst.fst
    measurable_fst.ennreal_ofReal) ?_ measurable_const
  exact (hf.comp (measurable_fst.prodMk h1)).mul h2.neg.exp

private lemma toReal_le_of_le_ofReal' {b : ℝ≥0∞} {u : ℝ} (hu : 0 ≤ u) :
    b ≤ ENNReal.ofReal u ↔ b ≠ ⊤ ∧ b.toReal ≤ u := by
  constructor
  · intro h
    exact ⟨(h.trans_lt ENNReal.ofReal_lt_top).ne, ENNReal.toReal_le_of_le_ofReal hu h⟩
  · rintro ⟨h1, h2⟩
    rw [← ENNReal.ofReal_toReal h1]
    exact ENNReal.ofReal_le_ofReal h2

private lemma abs_killed_le (hc : Coeff F K c C) {f : ℝ → State g → ℝ} {u B : ℝ} (hu : 0 ≤ u)
    (hf : ∀ x, |f u x| ≤ B) (h : ℝ≥0∞ × State g) (w : ℕ × ℕ → State g) :
    |killed F c σ f u h w| ≤ B := by
  unfold killed
  split_ifs with hh
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := exp_killing_le (σ := σ) hc (h.1.toReal, h.2, w)
      (sub_nonneg.2 ((toReal_le_of_le_ofReal' hu).1 hh).2)
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hf _)
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hf 0)

/-- Change from the age to the absolute time. -/
private lemma integral_shift {φ : ℝ → ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ r in (0 : ℝ)..(t - s), φ (s + r) r =
      ∫ u in (0 : ℝ)..t, if s ≤ u then φ u (u - s) else 0 := by
  have h1 := intervalIntegral.integral_comp_add_left (a := 0) (b := t - s)
    (fun u => φ u (u - s)) s
  simp only [add_sub_cancel_left, add_zero, add_sub_cancel] at h1
  have h2 : (fun u => if s ≤ u then φ u (u - s) else 0) =ᵐ[volume]
      (Ioi s).indicator fun u => φ u (u - s) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) s)] with u hu
    have hu : u ≠ s := hu
    rw [indicator_apply]
    refine if_congr ?_ rfl rfl
    exact ⟨fun h => lt_of_le_of_ne h hu.symm, fun h => le_of_lt h⟩
  rw [h1, intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le (hs.trans hst),
    integral_congr_ae (ae_restrict_of_ae h2), setIntegral_indicator measurableSet_Ioi]
  congr 2
  ext u
  simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
  exact ⟨fun h => ⟨⟨hs.trans_lt h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

private lemma integral_killed_of_le {f : ℝ → State g → ℝ} {h : ℝ≥0∞ × State g}
    {w : ℕ × ℕ → State g} {t : ℝ} (ht : 0 ≤ t) (hh : h.1 ≤ ENNReal.ofReal t) :
    ∫ u in (0 : ℝ)..t, killed F c σ f u h w =
      ∫ r in (0 : ℝ)..(t - h.1.toReal), f (h.1.toReal + r)
        (flow F σ (h.1.toReal, h.2, w) r) *
          Real.exp (-killing F c σ (h.1.toReal, h.2, w) r) := by
  obtain ⟨h1, h2⟩ := (toReal_le_of_le_ofReal' ht).1 hh
  rw [integral_shift (φ := fun u r => f u (flow F σ (h.1.toReal, h.2, w) r) *
    Real.exp (-killing F c σ (h.1.toReal, h.2, w) r)) ENNReal.toReal_nonneg h2]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
  rw [uIoc_of_le ht] at hu
  unfold killed
  refine if_congr ?_ rfl rfl
  rw [toReal_le_of_le_ofReal' hu.1.le]
  exact and_iff_right h1

private lemma killed_eq_zero {f : ℝ → State g → ℝ} {h : ℝ≥0∞ × State g}
    {w : ℕ × ℕ → State g} {t u : ℝ} (hh : ¬h.1 ≤ ENNReal.ofReal t) (hu : u ≤ t) :
    killed F c σ f u h w = 0 :=
  ite_eq_right fun h1 => hh (h1.trans (ENNReal.ofReal_le_ofReal hu))

/-- The generator of the killed diffusion on a test function is bounded by an affine function of
the size of the drift at the origin. -/
private lemma exists_generator_bound (hτ : 0 ≤ τ) (hc : Coeff F K c C) {θ : State g → ℝ}
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ r x, |generator F c τ θ r x| ≤ A * ‖F r 0‖ + B := by
  obtain ⟨C₀, hC₀⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  obtain ⟨C₁, hC₁⟩ := (hθ.continuous_fderiv two_ne_zero).bounded_above_of_compact_support
    (hθc.fderiv (𝕜 := ℝ))
  obtain ⟨C₂, hC₂⟩ := exists_laplacian_bound hθ hθc
  obtain ⟨R, hR⟩ := (hθc.fderiv (𝕜 := ℝ)).isCompact.isBounded.exists_norm_le
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have hC0 : 0 ≤ C := (hc.rate_nonneg 0 0).trans (hc.rate_le 0 0)
  refine ⟨C₁, C₁ * (K * |R|) + C₀ * C + τ / 2 * C₂, hC₁0, by positivity, fun r x => ?_⟩
  have h1 : |fderiv ℝ θ x (-F r x)| ≤ C₁ * (‖F r 0‖ + K * |R|) := by
    by_cases hx : x ∈ tsupport (fderiv ℝ θ)
    · refine ((fderiv ℝ θ x).le_opNorm _).trans ?_
      rw [norm_neg]
      refine mul_le_mul (hC₁ x) ((norm_drift_le hc.lip r x).trans ?_) (norm_nonneg _) hC₁0
      gcongr
      exact (hR x hx).trans (le_abs_self R)
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp only [zero_apply, abs_zero]
      positivity
  have h2 : |θ x * c r x| ≤ C₀ * C := by
    rw [abs_mul, abs_of_nonneg (hc.rate_nonneg _ _)]
    exact mul_le_mul (hC₀ x) (hc.rate_le _ _) (hc.rate_nonneg _ _) hC₀0
  have h3 : |τ / 2 * Δ θ x| ≤ τ / 2 * C₂ := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ / 2)]
    exact mul_le_mul_of_nonneg_left (hC₂ x) (by positivity)
  have h4 := (abs_add_le (fderiv ℝ θ x (-F r x) - θ x * c r x) (τ / 2 * Δ θ x)).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
  refine h4.trans (le_of_eq ?_)
  ring

private lemma measurable_generator (hc : Coeff F K c C) {θ : State g → ℝ} (hθ : ContDiff ℝ 2 θ) :
    Measurable (Function.uncurry (generator F c τ θ)) := by
  have happ : Continuous fun p : (State g →L[ℝ] ℝ) × State g => p.1 p.2 :=
    isBoundedBilinearMap_apply.continuous
  have h1 : Measurable fun p : ℝ × State g => fderiv ℝ θ p.2 (-F p.1 p.2) :=
    happ.measurable.comp (((hθ.continuous_fderiv two_ne_zero).measurable.comp
      measurable_snd).prodMk hc.meas.neg)
  have h2 : Measurable fun p : ℝ × State g => θ p.2 * c p.1 p.2 :=
    (hθ.continuous.measurable.comp measurable_snd).mul hc.rate_meas
  exact (h1.sub h2).add (((continuous_laplacian hθ).measurable.comp measurable_snd).const_mul _)

/-- Dynkin's formula in absolute time, for fixed birth data. -/
private lemma dynkin_start (hτ : 0 ≤ τ) (hc : Coeff F K c C) (hN : Noise β W P)
    {θ : State g → ℝ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) {t : ℝ} (ht : 0 ≤ t)
    (h : ℝ≥0∞ × State g) :
    ∫ ω, killed F c (Real.sqrt τ) (fun _ => θ) t h (W ω) ∂P =
      (if h.1 ≤ ENNReal.ofReal t then θ h.2 else 0) +
        ∫ u in (0 : ℝ)..t, ∫ ω, killed F c (Real.sqrt τ) (generator F c τ θ) u h (W ω) ∂P := by
  by_cases hh : h.1 ≤ ENNReal.ofReal t
  · obtain ⟨h1, h2⟩ := (toReal_le_of_le_ofReal' ht).1 hh
    have e1 := dynkin hτ hc hN h.1.toReal h.2 hθ hθc (sub_nonneg.2 h2)
    rw [integral_shift (φ := fun u r => ∫ ω, generator F c τ θ u
      (flow F (Real.sqrt τ) (h.1.toReal, h.2, W ω) r) *
        Real.exp (-killing F c (Real.sqrt τ) (h.1.toReal, h.2, W ω) r) ∂P)
      ENNReal.toReal_nonneg h2] at e1
    rw [ite_eq_left hh]
    simp only [killed, ite_eq_left hh]
    rw [e1]
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
    rw [uIoc_of_le ht] at hu
    have h3 : h.1.toReal ≤ u ↔ h.1 ≤ ENNReal.ofReal u := by
      rw [toReal_le_of_le_ofReal' hu.1.le]
      exact (and_iff_right h1).symm
    by_cases h4 : h.1.toReal ≤ u
    · simp only [ite_eq_left h4, ite_eq_left (h3.1 h4)]
    · simp only [ite_eq_right h4, ite_eq_right (mt h3.2 h4), integral_zero]
  · rw [ite_eq_right hh, zero_add]
    have e1 : ∀ ω, killed F c (Real.sqrt τ) (fun _ => θ) t h (W ω) = 0 :=
      fun ω => killed_eq_zero hh le_rfl
    simp only [e1, integral_zero]
    refine (intervalIntegral.integral_zero_ae (ae_of_all _ fun u hu => ?_)).symm
    rw [uIoc_of_le ht] at hu
    simp only [killed_eq_zero hh hu.2, integral_zero]

variable {h : Ω → ℝ≥0∞ × State g}

omit [IsProbabilityMeasure P] in
private lemma measurable_killed_joint (hc : Coeff F K c C) {f : ℝ → State g → ℝ}
    (hf : Measurable (Function.uncurry f)) (hh : Measurable h) (hW : Measurable W) :
    Measurable fun p : ℝ × Ω => killed F c σ f p.1 (h p.2) (W p.2) :=
  (measurable_killed (σ := σ) hc hf).comp (measurable_fst.prodMk
    ((hh.comp measurable_snd).prodMk (hW.comp measurable_snd)))

/-- Expectation and time integral can be exchanged below an integrable function of time. -/
private lemma integral_interval_swap {Φ : ℝ × Ω → ℝ} (hΦ : Measurable Φ) {κ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hκ : IntervalIntegrable κ volume 0 t)
    (hle : ∀ u, 0 ≤ u → ∀ ω, |Φ (u, ω)| ≤ κ u) :
    IntervalIntegrable (fun u => ∫ ω, Φ (u, ω) ∂P) volume 0 t ∧
      Integrable (fun ω => ∫ u in (0 : ℝ)..t, Φ (u, ω)) P ∧
      ∫ ω, (∫ u in (0 : ℝ)..t, Φ (u, ω)) ∂P = ∫ u in (0 : ℝ)..t, ∫ ω, Φ (u, ω) ∂P := by
  have h1 : Integrable Φ ((volume.restrict (Ioc 0 t)).prod P) := by
    have h2 : Integrable (fun p : ℝ × Ω => κ p.1) ((volume.restrict (Ioc 0 t)).prod P) :=
      hκ.1.integrable.comp_fst P
    refine h2.mono' hΦ.aestronglyMeasurable ?_
    have h3 : ∀ᵐ p ∂(volume.restrict (Ioc 0 t)).prod P, p.1 ∈ Ioc 0 t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h3] with p hp
    exact hle p.1 hp.1.le p.2
  have h1' : Integrable (Function.uncurry fun u ω => Φ (u, ω))
      ((volume.restrict (uIoc 0 t)).prod P) := by
    rw [uIoc_of_le ht]; exact h1
  refine ⟨?_, ?_, ?_⟩
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 ?_
    exact h1.integral_prod_left
  · simp_rw [intervalIntegral.integral_of_le ht]
    exact h1.integral_prod_right
  · exact (intervalIntegral_integral_swap h1').symm

private lemma integral_killed_decouple (hc : Coeff F K c C) {f : ℝ → State g → ℝ}
    (hf : Measurable (Function.uncurry f)) (hh : Measurable h) (hW : Measurable W)
    (hi : IndepFun h W P) {u B : ℝ} (hu : 0 ≤ u) (hB : ∀ x, |f u x| ≤ B) :
    ∫ ω, killed F c σ f u (h ω) (W ω) ∂P =
      ∫ ω, (∫ ω', killed F c σ f u (h ω) (W ω') ∂P) ∂P := by
  have hm : Measurable fun p : (ℝ≥0∞ × State g) × (ℕ × ℕ → State g) =>
      killed F c σ f u p.1 p.2 := (measurable_killed (σ := σ) hc hf).comp measurable_prodMk_left
  rw [integral_of_indepFun hh.aemeasurable hW.aemeasurable hi hm
    fun p => abs_killed_le hc hu hB p.1 p.2]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact integral_map (f := fun w => killed F c σ f u (h ω) w) hW.aemeasurable
    (hm.comp measurable_prodMk_left).aestronglyMeasurable

/-- Dynkin's formula in absolute time, for random birth data independent of the noise. -/
private lemma dynkin_random (hτ : 0 ≤ τ) (hc : Coeff F K c C) (hN : Noise β W P)
    {θ : State g → ℝ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (hh : Measurable h)
    (hi : IndepFun h W P) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, killed F c (Real.sqrt τ) (fun _ => θ) t (h ω) (W ω) ∂P =
      (∫ ω, (if (h ω).1 ≤ ENNReal.ofReal t then θ (h ω).2 else 0) ∂P) +
        ∫ u in (0 : ℝ)..t,
          ∫ ω, killed F c (Real.sqrt τ) (generator F c τ θ) u (h ω) (W ω) ∂P := by
  obtain ⟨C₀, hC₀⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_generator_bound hτ hc hθ hθc
  have hgm := measurable_generator (τ := τ) hc hθ
  have hκ : IntervalIntegrable (fun r => A * ‖F r 0‖ + B) volume 0 t :=
    ((hc.int 0 t).norm.const_mul A).add intervalIntegrable_const
  have hθm : Measurable (Function.uncurry fun (_ : ℝ) (x : State g) => θ x) :=
    hθ.continuous.measurable.comp measurable_snd
  have hΦ : Measurable fun p : ℝ × Ω =>
      ∫ ω', killed F c (Real.sqrt τ) (generator F c τ θ) p.1 (h p.2) (W ω') ∂P := by
    have h1 : Measurable fun z : (ℝ × Ω) × Ω =>
        killed F c (Real.sqrt τ) (generator F c τ θ) z.1.1 (h z.1.2) (W z.2) :=
      (measurable_killed (σ := Real.sqrt τ) hc hgm).comp (measurable_fst.fst.prodMk
        ((hh.comp measurable_fst.snd).prodMk (hN.meas.comp measurable_snd)))
    exact (h1.stronglyMeasurable.integral_prod_right').measurable
  obtain ⟨-, h2, h3⟩ := integral_interval_swap (P := P) hΦ ht hκ fun u hu ω => by
    have h4 := norm_integral_le_of_norm_le_const (μ := P) (C := A * ‖F u 0‖ + B)
      (f := fun ω' => killed F c (Real.sqrt τ) (generator F c τ θ) u (h ω) (W ω'))
      (ae_of_all _ fun ω' => abs_killed_le hc hu (hAB u) _ _)
    rwa [probReal_univ, mul_one] at h4
  have h5 : Integrable (fun ω => if (h ω).1 ≤ ENNReal.ofReal t then θ (h ω).2 else 0) P := by
    refine (integrable_const C₀).mono' (Measurable.ite (measurableSet_le hh.fst measurable_const)
      (hθ.continuous.measurable.comp hh.snd) measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    split_ifs
    · exact hC₀ _
    · rw [norm_zero]; exact (norm_nonneg _).trans (hC₀ 0)
  rw [integral_killed_decouple hc hθm hh hN.meas hi ht hC₀]
  simp_rw [dynkin_start hτ hc hN hθ hθc ht]
  rw [integral_add h5 h2, h3]
  congr 1
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
  rw [uIoc_of_le ht] at hu
  exact (integral_killed_decouple hc hgm hh hN.meas hi hu.1.le (hAB u)).symm

end Start

section Child

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : ℝ → State g → State g} {K : ℝ≥0} {c b : ℝ → State g → ℝ} {C σ : ℝ}
  {W : Ω → ℕ × ℕ → State g} {h : Ω → ℝ≥0∞ × State g}

attribute [local irreducible] noiseTerm gridLim flow

/-- The joint law of a unit exponential clock and an independent uniform mark. -/
private noncomputable def clockMark : Measure (ℝ × ℝ) :=
  (expMeasure 1).prod (volume.restrict (Icc (0 : ℝ) 1))

/-- Cell lifetime `hitTime` for the cumulative hazard (first crossing of `ξ` when continuous and
nondecreasing). -/
private noncomputable def life (F : ℝ → State g → State g) (c : ℝ → State g → ℝ) (σ : ℝ)
    (h : ℝ≥0∞ × State g) (w : ℕ × ℕ → State g) (ξ : ℝ) : ℝ≥0∞ :=
  hitTime (killing F c σ (h.1.toReal, h.2, w)) ξ

/-- Birth data of the daughters of a cell with birth data `h`, driving path `w`, clock `z.1` and
mark `z.2`; the birth time is infinite unless the cell divides. -/
private noncomputable def child (F : ℝ → State g → State g) (c b : ℝ → State g → ℝ) (σ : ℝ)
    (h : ℝ≥0∞ × State g) (w : ℕ × ℕ → State g) (z : ℝ × ℝ) : ℝ≥0∞ × State g :=
  if h.1 ≠ ⊤ ∧ life F c σ h w z.1 ≠ ⊤ ∧
      z.2 * c (h.1.toReal + (life F c σ h w z.1).toReal)
        (flow F σ (h.1.toReal, h.2, w) (life F c σ h w z.1).toReal) <
      b (h.1.toReal + (life F c σ h w z.1).toReal)
        (flow F σ (h.1.toReal, h.2, w) (life F c σ h w z.1).toReal) then
    (h.1 + life F c σ h w z.1, flow F σ (h.1.toReal, h.2, w) (life F c σ h w z.1).toReal)
  else (⊤, 0)

private lemma measurable_life (hc : Coeff F K c C) :
    Measurable fun p : ((ℝ≥0∞ × State g) × (ℕ × ℕ → State g)) × ℝ =>
      life F c σ p.1.1 p.1.2 p.2 := by
  refine Measurable.iSup fun q => ?_
  refine Measurable.ite (measurableSet_lt ?_ measurable_snd) measurable_const measurable_const
  exact (measurable_killing (σ := σ) hc).comp
    (((measurable_fst.fst.fst.ennreal_toReal).prodMk
      (measurable_fst.fst.snd.prodMk measurable_fst.snd)).prodMk measurable_const)

attribute [local irreducible] life

private lemma measurable_child (hc : Coeff F K c C) (hb : Measurable (Function.uncurry b)) :
    Measurable fun p : ((ℝ≥0∞ × State g) × (ℕ × ℕ → State g)) × ℝ × ℝ =>
      child F c b σ p.1.1 p.1.2 p.2 := by
  have h1 : Measurable fun p : ((ℝ≥0∞ × State g) × (ℕ × ℕ → State g)) × ℝ × ℝ =>
      life F c σ p.1.1 p.1.2 p.2.1 :=
    (measurable_life (σ := σ) hc).comp (measurable_fst.prodMk measurable_snd.fst)
  have h2 : Measurable fun p : ((ℝ≥0∞ × State g) × (ℕ × ℕ → State g)) × ℝ × ℝ =>
      flow F σ (p.1.1.1.toReal, p.1.1.2, p.1.2) (life F c σ p.1.1 p.1.2 p.2.1).toReal :=
    (measurable_flow (σ := σ) hc.meas).comp (((measurable_fst.fst.fst.ennreal_toReal).prodMk
      (measurable_fst.fst.snd.prodMk measurable_fst.snd)).prodMk h1.ennreal_toReal)
  have h3 : Measurable fun p : ((ℝ≥0∞ × State g) × (ℕ × ℕ → State g)) × ℝ × ℝ =>
      p.1.1.1.toReal + (life F c σ p.1.1 p.1.2 p.2.1).toReal :=
    measurable_fst.fst.fst.ennreal_toReal.add h1.ennreal_toReal
  have h4 : MeasurableSet {p : ((ℝ≥0∞ × State g) × (ℕ × ℕ → State g)) × ℝ × ℝ | p.1.1.1 ≠ ⊤} :=
    (measurable_fst.fst.fst (measurableSet_singleton ⊤)).compl
  have h5 : MeasurableSet {p : ((ℝ≥0∞ × State g) × (ℕ × ℕ → State g)) × ℝ × ℝ |
      life F c σ p.1.1 p.1.2 p.2.1 ≠ ⊤} := (h1 (measurableSet_singleton ⊤)).compl
  exact Measurable.ite (h4.inter (h5.inter (measurableSet_lt
    (measurable_snd.snd.mul (hc.rate_meas.comp (h3.prodMk h2))) (hb.comp (h3.prodMk h2)))))
    ((measurable_fst.fst.fst.add h1).prodMk h2) measurable_const

private lemma monotoneOn_killing (hc : Coeff F K c C) (q : ℝ × State g × (ℕ × ℕ → State g)) :
    MonotoneOn (killing F c σ q) (Ici 0) :=
  (monotoneOn_hazard (intervalIntegrable_rate hc q) fun _ => hc.rate_nonneg _ _).monotoneOn _

/-- For fixed birth data and driving path, a cell is alive at time `u` with probability `0`
before birth and `exp (-killing)` once `birth ≤ u`. -/
private lemma integral_clock (hc : Coeff F K c C) (f : ℝ → State g → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (h : ℝ≥0∞ × State g) (w : ℕ × ℕ → State g) :
    ∫ ξ, (if h.1 ≤ ENNReal.ofReal u ∧
        killing F c σ (h.1.toReal, h.2, w) (u - h.1.toReal) < ξ then
          f u (flow F σ (h.1.toReal, h.2, w) (u - h.1.toReal)) else 0) ∂expMeasure 1 =
      killed F c σ f u h w := by
  unfold killed
  split_ifs with hh
  · have h1 := killing_nonneg (σ := σ) hc (h.1.toReal, h.2, w)
      (sub_nonneg.2 ((toReal_le_of_le_ofReal' hu).1 hh).2)
    have h2 : (fun ξ => if h.1 ≤ ENNReal.ofReal u ∧
        killing F c σ (h.1.toReal, h.2, w) (u - h.1.toReal) < ξ then
          f u (flow F σ (h.1.toReal, h.2, w) (u - h.1.toReal)) else 0) =
        (Ioi (killing F c σ (h.1.toReal, h.2, w) (u - h.1.toReal))).indicator
          fun _ => f u (flow F σ (h.1.toReal, h.2, w) (u - h.1.toReal)) := by
      ext ξ
      simp [indicator_apply, hh]
    rw [h2, integral_indicator_const _ measurableSet_Ioi, expMeasure_real_Ioi h1, smul_eq_mul,
      mul_comm]
  · simp [hh]

/-- For fixed birth data and driving path, the daughters are born at rate `b` along the killed
flow. -/
private lemma integral_child (hc : Coeff F K c C) (hbm : Measurable (Function.uncurry b))
    (hb0 : ∀ r x, 0 ≤ b r x) (hbc : ∀ r x, b r x ≤ c r x) {θ : State g → ℝ} (hθ : Measurable θ)
    {B : ℝ} (hB : ∀ x, |θ x| ≤ B) {t : ℝ} (ht : 0 ≤ t) (h : ℝ≥0∞ × State g)
    (w : ℕ × ℕ → State g) :
    ∫ z, (if (child F c b σ h w z).1 ≤ ENNReal.ofReal t then θ (child F c b σ h w z).2 else 0)
        ∂clockMark =
      ∫ u in (0 : ℝ)..t, killed F c σ (fun u x => b u x * θ x) u h w := by
  have hp1 := isProbabilityMeasure_expMeasure one_pos
  have hp2 : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  set s : ℝ := h.1.toReal with hs
  set X : ℝ → State g := fun r => flow F σ (s, h.2, w) r with hX
  set L : ℝ → ℝ≥0∞ := fun ξ => life F c σ h w ξ with hL
  have hXm : Measurable X := (measurable_flow (σ := σ) hc.meas).comp measurable_prodMk_left
  have hsX : Measurable fun r : ℝ => (s + r, X r) := (measurable_const.add measurable_id).prodMk hXm
  have hrate : Measurable fun r : ℝ => c (s + r) (X r) := hc.rate_meas.comp hsX
  have hbX : Measurable fun r : ℝ => b (s + r) (X r) := hbm.comp hsX
  by_cases hh : h.1 ≤ ENNReal.ofReal t
  · obtain ⟨h1, h2⟩ := (toReal_le_of_le_ofReal' ht).1 hh
    let ψ : ℝ → ℝ := fun r => θ (X r) * (b (s + r) (X r) / c (s + r) (X r))
    have hψ : Measurable ψ := (hθ.comp hXm).mul (hbX.div hrate)
    have hsplit : ∀ z : ℝ × ℝ, (if (child F c b σ h w z).1 ≤ ENNReal.ofReal t then
        θ (child F c b σ h w z).2 else 0) =
        if L z.1 ≤ ENNReal.ofReal (t - s) then
          (if z.2 * c (s + (L z.1).toReal) (X (L z.1).toReal) <
            b (s + (L z.1).toReal) (X (L z.1).toReal) then θ (X (L z.1).toReal) else 0)
        else 0 := by
      intro z
      have e1 : h.1 + L z.1 ≤ ENNReal.ofReal t ↔ L z.1 ≤ ENNReal.ofReal (t - s) := by
        rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h1]
        exact (ENNReal.le_sub_iff_add_le_left h1 hh).symm
      by_cases h3 : L z.1 ≤ ENNReal.ofReal (t - s)
      · have h4 : L z.1 ≠ ⊤ := (h3.trans_lt ENNReal.ofReal_lt_top).ne
        rw [ite_eq_left h3]
        by_cases h5 : z.2 * c (s + (L z.1).toReal) (X (L z.1).toReal) <
            b (s + (L z.1).toReal) (X (L z.1).toReal)
        · have e2 : child F c b σ h w z = (h.1 + L z.1, X (L z.1).toReal) :=
            ite_eq_left ⟨h1, h4, h5⟩
          rw [e2, ite_eq_left (e1.2 h3), ite_eq_left h5]
        · have e2 : child F c b σ h w z = (⊤, 0) := ite_eq_right fun h6 => h5 h6.2.2
          rw [e2, ite_eq_right h5]
          simp
      · rw [ite_eq_right h3]
        refine ite_eq_right fun h4 => ?_
        unfold child at h4
        split_ifs at h4
        · exact h3 (e1.1 h4)
        · simp at h4
    simp_rw [hsplit]
    have hLm : Measurable L := (measurable_life (σ := σ) hc).comp
      (measurable_prodMk_left (x := ((h, w) : (ℝ≥0∞ × State g) × (ℕ × ℕ → State g))))
    have hm : Measurable fun z : ℝ × ℝ => if L z.1 ≤ ENNReal.ofReal (t - s) then
          (if z.2 * c (s + (L z.1).toReal) (X (L z.1).toReal) <
            b (s + (L z.1).toReal) (X (L z.1).toReal) then θ (X (L z.1).toReal) else 0)
        else 0 := by
      have hL1 : Measurable fun z : ℝ × ℝ => (L z.1).toReal :=
        (hLm.comp measurable_fst).ennreal_toReal
      refine Measurable.ite (measurableSet_le (hLm.comp measurable_fst) measurable_const)
        (Measurable.ite (measurableSet_lt ?_ ?_) ?_ measurable_const) measurable_const
      · exact measurable_snd.mul (hrate.comp hL1)
      · exact hbX.comp hL1
      · exact (hθ.comp hXm).comp hL1
    have hint : Integrable (fun z : ℝ × ℝ => if L z.1 ≤ ENNReal.ofReal (t - s) then
          (if z.2 * c (s + (L z.1).toReal) (X (L z.1).toReal) <
            b (s + (L z.1).toReal) (X (L z.1).toReal) then θ (X (L z.1).toReal) else 0)
        else 0) ((expMeasure 1).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      refine (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
      split_ifs
      · exact hB _
      · simpa using hB0
      · simpa using hB0
    rw [clockMark, integral_prod _ hint]
    have hmark : ∀ ξ, ∫ η, (if L ξ ≤ ENNReal.ofReal (t - s) then
          (if η * c (s + (L ξ).toReal) (X (L ξ).toReal) <
            b (s + (L ξ).toReal) (X (L ξ).toReal) then θ (X (L ξ).toReal) else 0)
        else 0) ∂volume.restrict (Icc (0 : ℝ) 1) =
        if L ξ ≤ ENNReal.ofReal (t - s) then ψ (L ξ).toReal else 0 := by
      intro ξ
      by_cases h3 : L ξ ≤ ENNReal.ofReal (t - s)
      · simp only [ite_eq_left h3]
        set r := (L ξ).toReal
        have e1 := volume_real_mark (hb0 (s + r) (X r)) (sub_nonneg.2 (hbc (s + r) (X r)))
        rw [add_sub_cancel] at e1
        have e2 : (fun η => if η * c (s + r) (X r) < b (s + r) (X r) then θ (X r) else 0) =
            {η | η * c (s + r) (X r) < b (s + r) (X r)}.indicator fun _ => θ (X r) := by
          ext η; simp [indicator_apply]
        have e3 : MeasurableSet {η : ℝ | η * c (s + r) (X r) < b (s + r) (X r)} :=
          measurableSet_lt (measurable_id.mul_const _) measurable_const
        rw [e2, integral_indicator_const _ e3, e1, smul_eq_mul, mul_comm]
      · simp only [ite_eq_right h3, integral_zero]
    simp_rw [hmark]
    have hLe : L = hitTime fun u => ∫ r in (0 : ℝ)..u, c (s + r) (X r) := by
      ext ξ
      simp only [hL, life]
      rfl
    rw [hLe]
    have e3 := integral_exp_hitTime hrate (intervalIntegrable_rate hc (s, h.2, w))
      (fun r => hc.rate_nonneg _ _) hψ (sub_nonneg.2 h2)
    refine e3.trans ?_
    rw [integral_killed_of_le ht hh]
    refine intervalIntegral.integral_congr fun r _ => ?_
    change θ (X r) * (b (s + r) (X r) / c (s + r) (X r)) * (c (s + r) (X r) * _) =
      b (s + r) (X r) * θ (X r) * _
    rcases (hc.rate_nonneg (s + r) (X r)).eq_or_lt with h3 | h3
    · have h4 : b (s + r) (X r) = 0 := le_antisymm ((hbc _ _).trans h3.symm.le) (hb0 _ _)
      rw [h4, ← h3]; simp
    · have h4 := h3.ne'
      field_simp
      rfl
  · have e1 : ∀ z, (if (child F c b σ h w z).1 ≤ ENNReal.ofReal t then
        θ (child F c b σ h w z).2 else 0) = 0 := by
      intro z
      refine ite_eq_right fun h4 => hh ?_
      unfold child at h4
      split_ifs at h4
      · exact le_self_add.trans h4
      · simp at h4
    simp only [e1, integral_zero]
    refine (intervalIntegral.integral_zero_ae (ae_of_all _ fun u hu => ?_)).symm
    rw [uIoc_of_le ht] at hu
    exact killed_eq_zero hh hu.2

variable {ξ : Ω → ℝ} {ζ : Ω → ℝ × ℝ}

/-- Averaging over an independent exponential clock kills the flow at rate `c`. -/
private lemma integral_alive (hc : Coeff F K c C) {f : ℝ → State g → ℝ}
    (hf : Measurable (Function.uncurry f)) (hh : Measurable h) (hW : Measurable W)
    (hξ : Measurable ξ) (hl : P.map ξ = expMeasure 1)
    (hi : IndepFun (fun ω => (h ω, W ω)) ξ P) {u B : ℝ} (hu : 0 ≤ u) (hB : ∀ x, |f u x| ≤ B) :
    ∫ ω, (if (h ω).1 ≤ ENNReal.ofReal u ∧
        killing F c σ ((h ω).1.toReal, (h ω).2, W ω) (u - (h ω).1.toReal) < ξ ω then
          f u (flow F σ ((h ω).1.toReal, (h ω).2, W ω) (u - (h ω).1.toReal)) else 0) ∂P =
      ∫ ω, killed F c σ f u (h ω) (W ω) ∂P := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 : Measurable fun p : ((ℝ≥0∞ × State g) × (ℕ × ℕ → State g)) × ℝ =>
      (((p.1.1.1.toReal, p.1.1.2, p.1.2) : ℝ × State g × (ℕ × ℕ → State g)),
        u - p.1.1.1.toReal) :=
    (measurable_age (g := g)).comp (measurable_const.prodMk measurable_fst)
  have hm : Measurable fun p : ((ℝ≥0∞ × State g) × (ℕ × ℕ → State g)) × ℝ =>
      if p.1.1.1 ≤ ENNReal.ofReal u ∧
        killing F c σ (p.1.1.1.toReal, p.1.1.2, p.1.2) (u - p.1.1.1.toReal) < p.2 then
          f u (flow F σ (p.1.1.1.toReal, p.1.1.2, p.1.2) (u - p.1.1.1.toReal)) else 0 := by
    refine Measurable.ite (MeasurableSet.inter
      (measurableSet_le measurable_fst.fst.fst measurable_const) (measurableSet_lt
        ((measurable_killing (σ := σ) hc).comp h1) measurable_snd)) ?_ measurable_const
    exact hf.comp (measurable_const.prodMk ((measurable_flow (σ := σ) hc.meas).comp h1))
  have h2 := integral_of_indepFun (hh.prodMk hW).aemeasurable hξ.aemeasurable hi hm (B := B)
    fun p => by
      split_ifs
      · exact hB _
      · simpa using hB0
  refine h2.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
  simp only [hl]
  exact integral_clock hc f hu (h ω) (W ω)

/-- The birth law of the daughters: they are born at rate `b` along the killed flow. -/
private lemma integral_child_random (hc : Coeff F K c C) (hbm : Measurable (Function.uncurry b))
    (hb0 : ∀ r x, 0 ≤ b r x) (hbc : ∀ r x, b r x ≤ c r x) {θ : State g → ℝ} (hθ : Measurable θ)
    {B : ℝ} (hB : ∀ x, |θ x| ≤ B) (hh : Measurable h) (hW : Measurable W) (hζ : Measurable ζ)
    (hl : P.map ζ = clockMark) (hi : IndepFun (fun ω => (h ω, W ω)) ζ P) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (if (child F c b σ (h ω) (W ω) (ζ ω)).1 ≤ ENNReal.ofReal t then
        θ (child F c b σ (h ω) (W ω) (ζ ω)).2 else 0) ∂P =
      ∫ u in (0 : ℝ)..t, ∫ ω, killed F c σ (fun u x => b u x * θ x) u (h ω) (W ω) ∂P := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hm1 := measurable_child (σ := σ) hc hbm
  have hm : Measurable fun p : ((ℝ≥0∞ × State g) × (ℕ × ℕ → State g)) × ℝ × ℝ =>
      if (child F c b σ p.1.1 p.1.2 p.2).1 ≤ ENNReal.ofReal t then
        θ (child F c b σ p.1.1 p.1.2 p.2).2 else 0 :=
    Measurable.ite (measurableSet_le hm1.fst measurable_const) (hθ.comp hm1.snd) measurable_const
  have h2 := integral_of_indepFun (hh.prodMk hW).aemeasurable hζ.aemeasurable hi hm (B := B)
    fun p => by
      split_ifs
      · exact hB _
      · simpa using hB0
  have hbθ : Measurable (Function.uncurry fun u x => b u x * θ x) :=
    hbm.mul (hθ.comp measurable_snd)
  obtain ⟨-, -, h3⟩ := integral_interval_swap (P := P) (κ := fun _ => C * B)
    (measurable_killed_joint (σ := σ) hc hbθ hh hW) ht intervalIntegrable_const
    fun u hu ω => abs_killed_le hc hu (fun x => by
      rw [abs_mul, abs_of_nonneg (hb0 _ _)]
      exact mul_le_mul ((hbc _ _).trans (hc.rate_le _ _)) (hB x) (abs_nonneg _)
        ((hc.rate_nonneg 0 0).trans (hc.rate_le 0 0))) _ _
  refine h2.trans (Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) h3)
  simp only [hl]
  exact integral_child hc hbm hb0 hbc hθ hB ht (h ω) (W ω)

end Child

section Versions

variable {g : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Index set of the driving variables. -/
private abbrev DriverIdx (g : ℕ) := Unit ⊕ (Cell × (Fin g ⊕ Bool))

/-- Indices of the initial state and of the drivers of all cells in generations before `m`. -/
private def past (g m : ℕ) : Set (DriverIdx g) :=
  {i | ∀ a k, i = Sum.inr (a, k) → a.length < m}

/-- Measurable versions of the driving variables in an independent family `𝒢`: `X₀`, `ξ a`, and
`η a` are measurable for their individual indices, and `W a` for the join over coordinates `k`. -/
private structure Versions (D : Drivers g Ω) (P : Measure Ω) (𝒢 : DriverIdx g → MeasurableSpace Ω)
    (X₀ : Ω → State g) (W : Cell → Ω → ℕ × ℕ → State g) (ξ η : Cell → Ω → ℝ) : Prop where
  le : ∀ i, 𝒢 i ≤ mΩ
  indep : iIndep 𝒢 P
  meas_init : Measurable[𝒢 (Sum.inl ())] X₀
  init_ae : X₀ =ᵐ[P] D.initial
  meas_path : ∀ a, Measurable[⨆ k : Fin g, 𝒢 (Sum.inr (a, Sum.inl k))] (W a)
  path_ae : ∀ a, ∀ᵐ ω ∂P, W a ω = grid fun t => D.brownian a t ω
  meas_clock : ∀ a, Measurable[𝒢 (Sum.inr (a, Sum.inr false))] (ξ a)
  clock_ae : ∀ a, ξ a =ᵐ[P] D.clock a
  meas_mark : ∀ a, Measurable[𝒢 (Sum.inr (a, Sum.inr true))] (η a)
  mark_ae : ∀ a, η a =ᵐ[P] D.mark a

private lemma exists_versions {D : Drivers g Ω} {μ₀ : Measure (State g)}
    (h0 : HasLaw D.initial μ₀ P)
    (hB : ∀ a k, IsBrownianReal (fun t ω => D.brownian a t ω k) P)
    (hξ : ∀ a, HasLaw (D.clock a) (expMeasure 1) P)
    (hη : ∀ a, HasLaw (D.mark a) (volume.restrict (Icc (0 : ℝ) 1)) P)
    (hi : iIndepFun (driverFamily D) P) :
    ∃ 𝒢 X₀ W ξ η, Versions D P 𝒢 X₀ W ξ η := by
  let ρ : ℕ × ℕ → ℝ≥0 := fun j => (j.1 : ℝ≥0) / ((j.2 : ℝ≥0) + 1)
  let S : ((ℝ≥0 → ℝ) ⊕ (ℝ ⊕ State g)) → ((ℕ × ℕ → ℝ) ⊕ (ℝ ⊕ State g)) :=
    Sum.map (fun w j => w (ρ j)) id
  have hS : Measurable S :=
    Measurable.sumMap (Measurable.of_eval fun j => measurable_pi_apply (ρ j)) measurable_id
  have hae : ∀ i, AEMeasurable (S ∘ driverFamily D i) P := by
    rintro (u | ⟨a, k | e⟩)
    · exact (measurable_inr.comp measurable_inr).comp_aemeasurable h0.aemeasurable
    · have h1 : AEMeasurable (fun ω (j : ℕ × ℕ) => D.brownian a (ρ j) ω k) P :=
        AEMeasurable.of_eval fun j => (hB a k).toIsPreBrownianReal.aemeasurable _
      exact measurable_inl.comp_aemeasurable h1
    · cases e
      · exact (measurable_inr.comp measurable_inl).comp_aemeasurable (hξ a).aemeasurable
      · exact (measurable_inr.comp measurable_inl).comp_aemeasurable (hη a).aemeasurable
  let Y : DriverIdx g → Ω → ((ℕ × ℕ → ℝ) ⊕ (ℝ ⊕ State g)) := fun i => (hae i).mk _
  have hY : ∀ i, Measurable (Y i) := fun i => (hae i).measurable_mk
  have hYe : ∀ i, ∀ᵐ ω ∂P, S (driverFamily D i ω) = Y i ω := fun i => (hae i).ae_eq_mk
  have hYi : iIndepFun Y P := (hi.comp (fun _ => S) fun _ => hS).congr hYe
  let p₁ : ((ℕ × ℕ → ℝ) ⊕ (ℝ ⊕ State g)) → ℕ × ℕ → ℝ := Sum.elim id fun _ _ => 0
  let p₂ : ((ℕ × ℕ → ℝ) ⊕ (ℝ ⊕ State g)) → ℝ := Sum.elim (fun _ => 0) (Sum.elim id fun _ => 0)
  let p₃ : ((ℕ × ℕ → ℝ) ⊕ (ℝ ⊕ State g)) → State g :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) id)
  have hp₁ : Measurable p₁ := measurable_id.sumElim measurable_const
  have hp₂ : Measurable p₂ := measurable_const.sumElim (measurable_id.sumElim measurable_const)
  have hp₃ : Measurable p₃ := measurable_const.sumElim (measurable_const.sumElim measurable_id)
  let 𝒢 : DriverIdx g → MeasurableSpace Ω := fun i => MeasurableSpace.comap (Y i) inferInstance
  have hY𝒢 : ∀ i, Measurable[𝒢 i] (Y i) := fun i => comap_measurable (Y i)
  refine ⟨𝒢, fun ω => p₃ (Y (Sum.inl ()) ω),
    fun a ω j => WithLp.toLp 2 fun k => p₁ (Y (Sum.inr (a, Sum.inl k)) ω) j,
    fun a ω => p₂ (Y (Sum.inr (a, Sum.inr false)) ω),
    fun a ω => p₂ (Y (Sum.inr (a, Sum.inr true)) ω), ?_⟩
  constructor
  · exact fun i => (hY i).comap_le
  · exact hYi.iIndep
  · exact hp₃.comp (hY𝒢 _)
  · filter_upwards [hYe (Sum.inl ())] with ω hω
    rw [← hω]
    rfl
  · intro a
    refine @Measurable.of_eval _ _ _ (_) _ _ fun j => ?_
    refine (WithLp.measurable_toLp 2 (Fin g → ℝ)).comp
      (@Measurable.of_eval _ _ _ (_) _ _ fun k => ?_)
    have h1 : Measurable[𝒢 (Sum.inr (a, Sum.inl k))]
        fun ω => p₁ (Y (Sum.inr (a, Sum.inl k)) ω) j :=
      ((measurable_pi_apply j).comp hp₁).comp (hY𝒢 _)
    exact h1.mono (le_iSup (fun k : Fin g => 𝒢 (Sum.inr (a, Sum.inl k))) k) le_rfl
  · intro a
    filter_upwards [ae_all_iff.2 fun k : Fin g => hYe (Sum.inr (a, Sum.inl k))] with ω hω
    ext j k
    simp only [← hω]
    rfl
  · exact fun a => hp₂.comp (hY𝒢 _)
  · intro a
    filter_upwards [hYe (Sum.inr (a, Sum.inr false))] with ω hω
    rw [← hω]
    rfl
  · exact fun a => hp₂.comp (hY𝒢 _)
  · intro a
    filter_upwards [hYe (Sum.inr (a, Sum.inr true))] with ω hω
    rw [← hω]
    rfl

variable {D : Drivers g Ω} {𝒢 : DriverIdx g → MeasurableSpace Ω} {X₀ : Ω → State g}
  {W : Cell → Ω → ℕ × ℕ → State g} {ξ η : Cell → Ω → ℝ}

/-- Functions of disjoint groups of drivers are independent. -/
private lemma Versions.indepFun (hV : Versions D P 𝒢 X₀ W ξ η) {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {S T : Set (DriverIdx g)} (hST : Disjoint S T)
    {f : Ω → 𝒳} {f' : Ω → 𝒴} (hf : Measurable[⨆ i ∈ S, 𝒢 i] f)
    (hf' : Measurable[⨆ i ∈ T, 𝒢 i] f') : IndepFun f f' P :=
  (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le (indep_iSup_of_disjoint hV.le hV.indep hST)
    hf.comap_le hf'.comap_le)

private lemma Versions.path_mono (hV : Versions D P 𝒢 X₀ W ξ η) (a : Cell)
    {S : Set (DriverIdx g)} (hS : ∀ k, Sum.inr (a, Sum.inl k) ∈ S) :
    Measurable[⨆ i ∈ S, 𝒢 i] (W a) :=
  (hV.meas_path a).mono (iSup_le fun k => le_iSup₂ (f := fun i (_ : i ∈ S) => 𝒢 i) _ (hS k)) le_rfl

private lemma Versions.clock_mono (hV : Versions D P 𝒢 X₀ W ξ η) (a : Cell)
    {S : Set (DriverIdx g)} (hS : Sum.inr (a, Sum.inr false) ∈ S) :
    Measurable[⨆ i ∈ S, 𝒢 i] (ξ a) :=
  (hV.meas_clock a).mono (le_iSup₂ (f := fun i (_ : i ∈ S) => 𝒢 i) _ hS) le_rfl

private lemma Versions.mark_mono (hV : Versions D P 𝒢 X₀ W ξ η) (a : Cell)
    {S : Set (DriverIdx g)} (hS : Sum.inr (a, Sum.inr true) ∈ S) :
    Measurable[⨆ i ∈ S, 𝒢 i] (η a) :=
  (hV.meas_mark a).mono (le_iSup₂ (f := fun i (_ : i ∈ S) => 𝒢 i) _ hS) le_rfl

private lemma past_mono {m n : ℕ} (h : m ≤ n) : past g m ⊆ past g n :=
  fun _ hi a k he => (hi a k he).trans_le h

private lemma Versions.of_past (hV : Versions D P 𝒢 X₀ W ξ η) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {S : Set (DriverIdx g)} {f : Ω → 𝒳} (hf : Measurable[⨆ i ∈ S, 𝒢 i] f) : Measurable f :=
  hf.mono (iSup₂_le fun i _ => hV.le i) le_rfl

/-- Independence of the birth data of a cell, of its driving path and of its clock and mark, for
birth data determined by the drivers of earlier generations. -/
private lemma Versions.indep_cell (hV : Versions D P 𝒢 X₀ W ξ η) (a : Cell) {𝒳 : Type*}
    [MeasurableSpace 𝒳] {h : Ω → 𝒳} (hh : Measurable[⨆ i ∈ past g a.length, 𝒢 i] h) :
    IndepFun h (W a) P ∧ IndepFun (fun ω => (h ω, W a ω)) (ξ a) P ∧
      IndepFun (fun ω => (h ω, W a ω)) (fun ω => (ξ a ω, η a ω)) P ∧ IndepFun (ξ a) (η a) P := by
  let T₁ : Set (DriverIdx g) := {i | ∃ k : Fin g, i = Sum.inr (a, Sum.inl k)}
  let T₂ : Set (DriverIdx g) := {i | ∃ e : Bool, i = Sum.inr (a, Sum.inr e)}
  have hW : Measurable[⨆ i ∈ T₁, 𝒢 i] (W a) := hV.path_mono a fun k => ⟨k, rfl⟩
  have hξη : Measurable[⨆ i ∈ T₂, 𝒢 i] fun ω => (ξ a ω, η a ω) :=
    (hV.clock_mono (S := T₂) a ⟨false, rfl⟩).prodMk (hV.mark_mono (S := T₂) a ⟨true, rfl⟩)
  have d1 : Disjoint (past g a.length) T₁ := by
    refine Set.disjoint_left.2 ?_
    rintro i hi ⟨k, rfl⟩
    exact lt_irrefl _ (hi a _ rfl)
  have d2 : Disjoint (past g a.length ∪ T₁) T₂ := by
    refine Set.disjoint_left.2 ?_
    rintro i (hi | ⟨k, rfl⟩) ⟨e, he⟩
    · exact lt_irrefl _ (hi a _ he)
    · simp at he
  have hhW : Measurable[⨆ i ∈ past g a.length ∪ T₁, 𝒢 i] fun ω => (h ω, W a ω) := by
    refine Measurable.prodMk ?_ ?_
    · exact hh.mono (biSup_mono fun i hi => Or.inl hi) le_rfl
    · exact hV.path_mono a fun k => Or.inr ⟨k, rfl⟩
  have h2 := hV.indepFun d2 hhW hξη
  refine ⟨hV.indepFun d1 hh hW, h2.comp measurable_id measurable_fst, h2, ?_⟩
  refine hV.indepFun (S := {Sum.inr (a, Sum.inr false)}) (T := {Sum.inr (a, Sum.inr true)}) ?_
    (hV.clock_mono a (mem_singleton _)) (hV.mark_mono a (mem_singleton _))
  simp

end Versions

section Paths

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ψ b d : ℝ≥0 → State g → ℝ} {τ C : ℝ} {K : ℝ≥0} {D : Drivers g Ω} {G : Genealogy g Ω}
  {μ₀ : Measure (State g)}

attribute [local irreducible] noiseTerm gridLim flow

/-- The potential gradient `∇Ψ` in real time (the SDE drift is `-drift`). -/
private noncomputable def drift (Ψ : ℝ≥0 → State g → ℝ) (r : ℝ) (x : State g) : State g :=
  gradient (Ψ r.toNNReal) x

/-- The total event rate `b + d` in real time. -/
private def rate (b d : ℝ≥0 → State g → ℝ) (r : ℝ) (x : State g) : ℝ :=
  b r.toNNReal x + d r.toNNReal x

/-- Birth time and birth position of a cell, the latter set to zero for an unborn cell. -/
private noncomputable def birthData (G : Genealogy g Ω) (a : Cell) (ω : Ω) : ℝ≥0∞ × State g :=
  (G.birth a ω, if G.birth a ω = ⊤ then 0 else G.path a ω 0)

/-- Joint measurability of a family of functions of space indexed by nonnegative time. -/
private lemma measurable_real_time {E : Type*} [MeasurableSpace E] {f : ℝ≥0 → State g → E}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry fun (r : ℝ) x => f r.toNNReal x) :=
  hf.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

/-- The drift at the origin is locally integrable, because it is integrable along the root path. -/
private lemma coeff_of_model
    (hgrad : Measurable (fun p : ℝ≥0 × State g => gradient (Ψ p.1) p.2))
    (hLip : ∀ t, LipschitzWith K (gradient (Ψ t)))
    (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d))
    (hrates : ∀ t x, 0 ≤ b t x ∧ 0 ≤ d t x) (hC : ∀ t x, b t x + d t x ≤ C)
    (hmodel : IsBranchingSDE P μ₀ Ψ b d τ D G) : Coeff (drift Ψ) K (rate b d) C := by
  have hm : Measurable (Function.uncurry (drift Ψ)) :=
    measurable_real_time (f := fun t => gradient (Ψ t)) hgrad
  have hl : ∀ r, LipschitzWith K (drift Ψ r) := fun r => hLip _
  have h0m : Measurable fun r => drift Ψ r 0 := hm.comp measurable_prodMk_right
  obtain ⟨-, -, -, -, -, -, hae⟩ := hmodel
  obtain ⟨ω, h0, -, -, -, hcell⟩ := hae.exists
  obtain ⟨hcont, hsde, -, -⟩ := hcell [] (by simp [h0])
  have hpos : ∀ u : ℝ≥0, IntervalIntegrable (fun r => drift Ψ r 0) volume 0 u := by
    intro u
    have h1 := (hsde u).1
    simp only [h0, ENNReal.toNNReal_zero, zero_add] at h1
    have hc : Continuous fun r : ℝ => G.path [] ω r.toNNReal := hcont.comp continuous_real_toNNReal
    obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (hc.continuousOn (s := uIcc (0 : ℝ) u))
    refine (h1.norm.add (intervalIntegrable_const (c := (K : ℝ) * B))).mono_fun'
      h0m.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun r hr => ?_))
    have h2 := (hl r).dist_le_mul 0 (G.path [] ω r.toNNReal)
    rw [dist_eq_norm, dist_zero_left] at h2
    have h3 : ‖drift Ψ r 0‖ ≤ ‖drift Ψ r (G.path [] ω r.toNNReal)‖ +
        ‖drift Ψ r 0 - drift Ψ r (G.path [] ω r.toNNReal)‖ := norm_le_norm_add_norm_sub' _ _
    have h4 : (K : ℝ) * ‖G.path [] ω r.toNNReal‖ ≤ K * B :=
      mul_le_mul_of_nonneg_left (hB r (uIoc_subset_uIcc hr)) K.coe_nonneg
    change _ ≤ ‖drift Ψ r (G.path [] ω r.toNNReal)‖ + K * B
    linarith
  have hneg : ∀ u : ℝ≥0, IntervalIntegrable (fun r => drift Ψ r 0) volume (-u) 0 := by
    intro u
    refine (intervalIntegrable_const (c := gradient (Ψ 0) 0)).congr fun r hr => ?_
    rw [uIoc_of_le (by simp)] at hr
    simp only [drift, Real.toNNReal_of_nonpos hr.2]
  refine ⟨hm, hl, fun a a' => ?_, ?_, fun r x => ?_, fun r x => hC _ _⟩
  · set M : ℝ≥0 := ⟨max |a| |a'|, (abs_nonneg a).trans (le_max_left _ _)⟩
    have hM1 : |a| ≤ M := le_max_left _ _
    have hM2 : |a'| ≤ M := le_max_right _ _
    refine ((hneg M).trans (hpos M)).mono_set ?_
    rw [uIcc_of_le (by linarith [M.coe_nonneg] : -(M : ℝ) ≤ M)]
    exact uIcc_subset_Icc (abs_le.1 hM1) (abs_le.1 hM2)
  · exact (measurable_real_time hb).add (measurable_real_time hd)
  · exact add_nonneg (hrates _ _).1 (hrates _ _).2

variable {W : Ω → ℕ × ℕ → State g} {ξ η : Ω → ℝ} {a : Cell}

omit [IsProbabilityMeasure P] in
/-- Almost surely, the path of a born cell is the flow started from its birth data, and its
lifetime is the time at which the integrated killing rate reaches its exponential clock. -/
private lemma cell_path_ae (hc : Coeff (drift Ψ) K (rate b d) C)
    (hmodel : IsBranchingSDE P μ₀ Ψ b d τ D G) (hN : Noise (D.brownian a) W P)
    (hξ : ξ =ᵐ[P] D.clock a) :
    ∀ᵐ ω ∂P, G.birth a ω ≠ ⊤ →
      (∀ u : ℝ≥0, G.path a ω u = flow (drift Ψ) (Real.sqrt τ)
        ((birthData G a ω).1.toReal, (birthData G a ω).2, W ω) u) ∧
      G.lifetime a ω = life (drift Ψ) (rate b d) (Real.sqrt τ) (birthData G a ω) (W ω) (ξ ω) := by
  obtain ⟨-, -, -, -, -, -, hae⟩ := hmodel
  filter_upwards [hae, flow_ae (σ := Real.sqrt τ) hc hN, hξ] with ω hω hfl hξω hborn
  obtain ⟨-, -, -, -, hcell⟩ := hω
  obtain ⟨hcont, hsde, hlife, -⟩ := hcell a hborn
  obtain ⟨-, -, hn, hflow⟩ := hfl
  set s : ℝ := (G.birth a ω).toReal with hs
  set x : State g := G.path a ω 0 with hx
  have hbd : birthData G a ω = (G.birth a ω, x) := by simp [birthData, hborn, hx]
  rw [hbd]
  obtain ⟨hXc, hXe⟩ := hflow s x
  have htime : ∀ r : ℝ, 0 ≤ r → (s + r).toNNReal = (G.birth a ω).toNNReal + r.toNNReal := by
    intro r hr
    rw [Real.toNNReal_add ENNReal.toReal_nonneg hr]
    exact congrArg (· + r.toNNReal) Real.toNNReal_coe
  have hpath : ∀ u : ℝ≥0, G.path a ω u = flow (drift Ψ) (Real.sqrt τ) (s, x, W ω) u := by
    intro u
    have h1 := eq_of_integral_eq (n := noiseTerm (Real.sqrt τ) (W ω)) (s := s) (x₀ := x)
      (T := u) (x := fun r : ℝ => G.path a ω r.toNNReal)
      hc.meas hc.lip hc.int (hcont.comp continuous_real_toNNReal) hXc (fun r hr => ?_)
      (fun r hr => hXe r hr.1) (u := u) ⟨u.2, le_rfl⟩
    · simpa using h1
    · have h2 := (hsde r.toNNReal).2
      rw [Real.coe_toNNReal _ hr.1] at h2
      rw [h2, hn]
      congr 2
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le hr.1] at hv
      simp only [drift, htime v hv.1]
  refine ⟨hpath, ?_⟩
  refine eq_hitTime (continuous_killing hc _) (monotoneOn_killing hc _) fun u => ?_
  rw [hlife u, hξω]
  have h3 : hazard b d G a ω u = killing (drift Ψ) (rate b d) (Real.sqrt τ) (s, x, W ω) u := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le u.coe_nonneg] at hv
    simp only [rate, htime v hv.1, hpath, Real.coe_toNNReal _ hv.1]
  rw [h3]

omit [IsProbabilityMeasure P] in
/-- Almost surely, the birth data of both daughters of a cell are given by `child`. -/
private lemma birthData_cons_ae (hc : Coeff (drift Ψ) K (rate b d) C)
    (hmodel : IsBranchingSDE P μ₀ Ψ b d τ D G) (hN : Noise (D.brownian a) W P)
    (hξ : ξ =ᵐ[P] D.clock a) (hη : η =ᵐ[P] D.mark a) (e : Bool) :
    ∀ᵐ ω ∂P, birthData G (e :: a) ω =
      child (drift Ψ) (rate b d) (fun r x => b r.toNNReal x) (Real.sqrt τ) (birthData G a ω)
        (W ω) (ξ ω, η ω) := by
  have hpl := cell_path_ae hc hmodel hN hξ
  obtain ⟨-, -, -, -, -, -, hae⟩ := hmodel
  filter_upwards [hae, hpl, hη] with ω hω hplω hηω
  obtain ⟨-, -, hbirth, hpos, hcell⟩ := hω
  by_cases hborn : G.birth a ω = ⊤
  · have h1 : G.birth (e :: a) ω = ⊤ := by rw [hbirth a e]; simp [hborn]
    have h2 : birthData G (e :: a) ω = (⊤, 0) := by simp [birthData, h1]
    rw [h2]
    exact (ite_eq_right fun h3 => h3.1 hborn).symm
  · obtain ⟨hp, hl⟩ := hplω hborn
    obtain ⟨-, -, -, hdiv⟩ := hcell a hborn
    have h1 : (birthData G a ω).1 = G.birth a ω := rfl
    unfold child
    rw [← hl, h1]
    by_cases hL : G.lifetime a ω = ⊤
    · have h2 : G.birth (e :: a) ω = ⊤ := by rw [hbirth a e]; simp [hL]
      rw [ite_eq_right fun h3 => h3.2.1 hL]
      simp [birthData, h2]
    · have hdiv := hdiv hL
      have h3 : ((G.birth a ω).toReal + (G.lifetime a ω).toReal).toNNReal =
          (G.birth a ω + G.lifetime a ω).toNNReal := by
        rw [← ENNReal.toReal_add hborn hL]
        exact Real.toNNReal_coe
      have h4 := hp (G.lifetime a ω).toNNReal
      rw [h1] at h4
      change _ = flow _ _ _ (G.lifetime a ω).toReal at h4
      rw [← h4]
      simp only [rate, h3, hηω]
      simp only [← hdiv]
      by_cases h5 : G.divides a ω = true
      · have h6 : G.birth (e :: a) ω = G.birth a ω + G.lifetime a ω := by
          rw [hbirth a e]; exact ite_eq_left ⟨hborn, hL, h5⟩
        have h7 : G.birth (e :: a) ω ≠ ⊤ := by
          rw [h6]; exact ENNReal.add_ne_top.2 ⟨hborn, hL⟩
        rw [ite_eq_left ⟨hborn, hL, h5⟩, birthData, ite_eq_right h7, h6, hpos a e h7]
      · have h6 : G.birth (e :: a) ω = ⊤ := by
          rw [hbirth a e]; exact ite_eq_right fun h7 => h5 h7.2.2
        rw [ite_eq_right fun h7 => h5 h7.2.2]
        simp [birthData, h6]

end Paths

section Cells

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ψ b d : ℝ≥0 → State g → ℝ} {τ C : ℝ} {K : ℝ≥0} {D : Drivers g Ω} {G : Genealogy g Ω}
  {μ₀ : Measure (State g)} {𝒢 : DriverIdx g → MeasurableSpace Ω} {X₀ : Ω → State g}
  {W : Cell → Ω → ℕ × ℕ → State g} {ξ η : Cell → Ω → ℝ}

attribute [local irreducible] noiseTerm gridLim flow killing life child killed

/-- The hypotheses on the coefficients and on the model, together with measurable versions of the
driving variables. -/
private structure Setup (P : Measure Ω) (μ₀ : Measure (State g)) (Ψ b d : ℝ≥0 → State g → ℝ)
    (τ : ℝ) (D : Drivers g Ω) (G : Genealogy g Ω) (K : ℝ≥0) (C : ℝ)
    (𝒢 : DriverIdx g → MeasurableSpace Ω) (X₀ : Ω → State g)
    (W : Cell → Ω → ℕ × ℕ → State g) (ξ η : Cell → Ω → ℝ) : Prop where
  tau : 0 ≤ τ
  coeff : Coeff (drift Ψ) K (rate b d) C
  rates : ∀ t x, 0 ≤ b t x ∧ 0 ≤ d t x
  meas : Measurable (Function.uncurry b)
  model : IsBranchingSDE P μ₀ Ψ b d τ D G
  vers : Versions D P 𝒢 X₀ W ξ η

/-- The law of the position of a cell on the event that it is alive at time `t`. -/
private noncomputable def cellLaw (P : Measure Ω) (G : Genealogy g Ω) (a : Cell) (t : ℝ≥0) :
    Measure (State g) :=
  (P.restrict {ω | Alive G t ω a}).map fun ω => position G t ω a

private lemma measurableSet_alive (hG : ∀ a, Measurable (G.birth a) ∧ Measurable (G.lifetime a) ∧
    Measurable (G.divides a) ∧ Measurable fun p : ℝ≥0 × Ω => G.path a p.2 p.1) (a : Cell) :
    MeasurableSet {p : ℝ≥0 × Ω | Alive G p.1 p.2 a} := by
  have h1 : Measurable fun p : ℝ≥0 × Ω => G.birth a p.2 := (hG a).1.comp measurable_snd
  have h2 : Measurable fun p : ℝ≥0 × Ω => G.lifetime a p.2 := (hG a).2.1.comp measurable_snd
  exact (measurableSet_le h1 measurable_fst.coe_nnreal_ennreal).inter
    (measurableSet_lt measurable_fst.coe_nnreal_ennreal (h1.add h2))

private lemma measurable_position (hG : ∀ a, Measurable (G.birth a) ∧ Measurable (G.lifetime a) ∧
    Measurable (G.divides a) ∧ Measurable fun p : ℝ≥0 × Ω => G.path a p.2 p.1) (a : Cell) :
    Measurable fun p : ℝ≥0 × Ω => position G p.1 p.2 a := by
  have h1 : Measurable fun p : ℝ≥0 × Ω => ((p.1 : ℝ) - (G.birth a p.2).toReal).toNNReal :=
    (measurable_fst.coe_nnreal_real.sub
      ((hG a).1.comp measurable_snd).ennreal_toReal).real_toNNReal
  exact (hG a).2.2.2.comp (h1.prodMk measurable_snd)

omit [IsProbabilityMeasure P] in
private lemma integral_cellLaw (hG : ∀ a, Measurable (G.birth a) ∧ Measurable (G.lifetime a) ∧
    Measurable (G.divides a) ∧ Measurable fun p : ℝ≥0 × Ω => G.path a p.2 p.1) (a : Cell)
    (t : ℝ≥0) {f : State g → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂cellLaw P G a t =
      ∫ ω, {ω | Alive G t ω a}.indicator (fun ω => f (position G t ω a)) ω ∂P := by
  have h1 : Measurable fun ω => position G t ω a :=
    (measurable_position hG a).comp measurable_prodMk_left
  rw [cellLaw, integral_map h1.aemeasurable hf.aestronglyMeasurable, integral_indicator]
  exact measurable_prodMk_left (measurableSet_alive hG a)

omit [IsProbabilityMeasure P] in
private lemma cellLaw_univ_le (hG : ∀ a, Measurable (G.birth a) ∧ Measurable (G.lifetime a) ∧
    Measurable (G.divides a) ∧ Measurable fun p : ℝ≥0 × Ω => G.path a p.2 p.1) (a : Cell)
    (t : ℝ≥0) : cellLaw P G a t univ ≤ P {ω | G.birth a ω ≤ t} := by
  have h1 : Measurable fun ω => position G t ω a :=
    (measurable_position hG a).comp measurable_prodMk_left
  rw [cellLaw, Measure.map_apply h1 MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  exact measure_mono fun ω hω => hω.1

omit [IsProbabilityMeasure P] in
private lemma Setup.meas_genealogy (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) (a : Cell) :
    Measurable (G.birth a) ∧ Measurable (G.lifetime a) ∧ Measurable (G.divides a) ∧
      Measurable fun p : ℝ≥0 × Ω => G.path a p.2 p.1 := S.model.2.2.2.2.2.1 a

omit [IsProbabilityMeasure P] in
private lemma Setup.noise (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) (a : Cell) :
    Noise (D.brownian a) (W a) P := by
  refine ⟨S.model.2.1 a, ?_, S.vers.of_past (S.vers.path_mono (S := univ) a fun _ => mem_univ _),
    S.vers.path_ae a⟩
  have h1 := S.model.2.2.2.2.1.precomp (g := fun k : Fin g => Sum.inr (a, Sum.inl k))
    fun k k' h => by simpa using h
  exact h1.comp (fun _ => Sum.elim id fun _ _ => 0) fun _ => measurable_id.sumElim measurable_const

omit [IsProbabilityMeasure P] in
private lemma Setup.rate_b (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) :
    Measurable (Function.uncurry fun (r : ℝ) x => b r.toNNReal x) ∧
      (∀ (r : ℝ) x, 0 ≤ b r.toNNReal x) ∧ ∀ (r : ℝ) x, b r.toNNReal x ≤ rate b d r x :=
  ⟨measurable_real_time S.meas, fun _ x => (S.rates _ x).1,
    fun _ x => le_add_of_nonneg_right (S.rates _ x).2⟩

omit [IsProbabilityMeasure P] in
/-- The birth data of a cell agree almost surely with a function measurable with respect to the
founder state and the drivers of earlier generations. -/
private lemma Setup.exists_birth (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) (a : Cell) :
    ∃ h : Ω → ℝ≥0∞ × State g, Measurable[⨆ i ∈ past g a.length, 𝒢 i] h ∧
      h =ᵐ[P] birthData G a := by
  induction a with
  | nil =>
    refine ⟨fun ω => (0, X₀ ω), measurable_const.prodMk (S.vers.meas_init.mono
      (le_iSup₂ (f := fun i (_ : i ∈ past g 0) => 𝒢 i) (Sum.inl ()) ?_) le_rfl), ?_⟩
    · intro a k h
      simp at h
    · filter_upwards [S.vers.init_ae, S.model.2.2.2.2.2.2] with ω h1 h2
      simp [birthData, h1, h2.1, h2.2.1]
  | cons e a ih =>
    obtain ⟨h, hh, hhe⟩ := ih
    have hsub : past g a.length ⊆ past g (e :: a).length := past_mono (by simp)
    have hmem : ∀ k, Sum.inr (a, k) ∈ past g (e :: a).length := by
      intro k a' k' h'
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
      simp [← h'.1]
    refine ⟨fun ω => child (drift Ψ) (rate b d) (fun r x => b r.toNNReal x) (Real.sqrt τ) (h ω)
      (W a ω) (ξ a ω, η a ω), ?_, ?_⟩
    · have h1 : Measurable[⨆ i ∈ past g (e :: a).length, 𝒢 i] h :=
        hh.mono (biSup_mono hsub) le_rfl
      have h2 := S.vers.path_mono a fun k => hmem (Sum.inl k)
      have h3 := S.vers.clock_mono a (hmem (Sum.inr false))
      have h4 := S.vers.mark_mono a (hmem (Sum.inr true))
      exact (measurable_child (σ := Real.sqrt τ) S.coeff S.rate_b.1).comp
        ((h1.prodMk h2).prodMk (h3.prodMk h4))
    · filter_upwards [hhe, birthData_cons_ae S.coeff S.model (S.noise a) (S.vers.clock_ae a)
        (S.vers.mark_ae a) e] with ω h1 h2
      rw [h1, h2]

open scoped Classical in
/-- The law of a cell at time `u` is the law of the killed flow. -/
private lemma Setup.integral_cellLaw_eq (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) {a : Cell}
    {h : Ω → ℝ≥0∞ × State g} (hh : Measurable[⨆ i ∈ past g a.length, 𝒢 i] h)
    (hhe : h =ᵐ[P] birthData G a) {f : ℝ → State g → ℝ} (hf : Measurable (Function.uncurry f))
    {u : ℝ} (hu : 0 ≤ u) {B : ℝ} (hB : ∀ x, |f u x| ≤ B) :
    ∫ x, f u x ∂cellLaw P G a u.toNNReal =
      ∫ ω, killed (drift Ψ) (rate b d) (Real.sqrt τ) f u (h ω) (W a ω) ∂P := by
  have hξm : Measurable (ξ a) :=
    S.vers.of_past (S.vers.clock_mono (S := univ) a (mem_univ _))
  have hξl : P.map (ξ a) = expMeasure 1 :=
    (Measure.map_congr (S.vers.clock_ae a)).trans (S.model.2.2.1 a).map_eq
  have hfu : Measurable (f u) := hf.comp measurable_prodMk_left
  rw [← integral_alive S.coeff hf (S.vers.of_past hh) (S.noise a).meas hξm hξl
    (S.vers.indep_cell a hh).2.1 hu hB,
    integral_cellLaw S.meas_genealogy a u.toNNReal hfu]
  refine integral_congr_ae ?_
  filter_upwards [hhe, cell_path_ae S.coeff S.model (S.noise a) (S.vers.clock_ae a)] with ω h1 h2
  rw [h1]
  have h3 : (birthData G a ω).1 = G.birth a ω := rfl
  by_cases hborn : G.birth a ω = ⊤
  · rw [ite_eq_right (by rw [h3, hborn]; simp), indicator_of_notMem]
    intro h4
    have h5 : G.birth a ω ≤ (u.toNNReal : ℝ≥0∞) := h4.1
    rw [hborn] at h5
    simp at h5
  · obtain ⟨hp, hl⟩ := h2 hborn
    by_cases hle : G.birth a ω ≤ ENNReal.ofReal u
    · have hs := ((toReal_le_of_le_ofReal' hu).1 hle).2
      set v : ℝ≥0 := (u - (G.birth a ω).toReal).toNNReal with hv
      have hv' : (v : ℝ) = u - (G.birth a ω).toReal := Real.coe_toNNReal _ (sub_nonneg.2 hs)
      have h4 : (u.toNNReal : ℝ≥0∞) = G.birth a ω + v := by
        change ENNReal.ofReal u = G.birth a ω + ENNReal.ofReal _
        rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hborn,
          add_tsub_cancel_of_le hle]
      have h5 : position G u.toNNReal ω a = flow (drift Ψ) (Real.sqrt τ)
          ((birthData G a ω).1.toReal, (birthData G a ω).2, W a ω)
            (u - (birthData G a ω).1.toReal) := by
        rw [h3, ← hv', ← h3, ← hp v, position, Real.coe_toNNReal _ hu]
      have h6 : Alive G u.toNNReal ω a ↔ (birthData G a ω).1 ≤ ENNReal.ofReal u ∧
          killing (drift Ψ) (rate b d) (Real.sqrt τ)
            ((birthData G a ω).1.toReal, (birthData G a ω).2, W a ω)
              (u - (birthData G a ω).1.toReal) < ξ a ω := by
        refine and_congr Iff.rfl ?_
        rw [h4, ENNReal.add_lt_add_iff_left hborn, hl, life,
          lt_hitTime (continuous_killing S.coeff _) (monotoneOn_killing S.coeff _), hv', h3]
      rw [indicator_apply]
      refine if_congr h6 ?_ rfl
      rw [h5]
    · rw [ite_eq_right fun h4 => hle h4.1, indicator_of_notMem]
      exact fun h4 => hle h4.1

/-- Time integrability of the pairings of a cell law. -/
private lemma Setup.intervalIntegrable_cellLaw (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η)
    (a : Cell) {f : ℝ → State g → ℝ} (hf : Measurable (Function.uncurry f)) {κ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hκ : IntervalIntegrable κ volume 0 t) (hle : ∀ u x, |f u x| ≤ κ u) :
    IntervalIntegrable (fun u => ∫ x, f u x ∂cellLaw P G a u.toNNReal) volume 0 t := by
  obtain ⟨h, hh, hhe⟩ := S.exists_birth a
  refine (integral_interval_swap (P := P) (measurable_killed_joint (σ := Real.sqrt τ) S.coeff hf
    (S.vers.of_past hh) (S.noise a).meas) ht hκ
    fun u hu ω => abs_killed_le S.coeff hu (hle u) _ _).1.congr fun u hu => ?_
  rw [uIoc_of_le ht] at hu
  exact (S.integral_cellLaw_eq hh hhe hf hu.1.le (hle u)).symm

private lemma Setup.map_clockMark (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) (a : Cell) :
    Measurable (fun ω => (ξ a ω, η a ω)) ∧ P.map (fun ω => (ξ a ω, η a ω)) = clockMark := by
  have hξm : Measurable (ξ a) := S.vers.of_past (S.vers.clock_mono (S := univ) a (mem_univ _))
  have hηm : Measurable (η a) := S.vers.of_past (S.vers.mark_mono (S := univ) a (mem_univ _))
  obtain ⟨h, hh, -⟩ := S.exists_birth a
  refine ⟨hξm.prodMk hηm, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hξm.aemeasurable hηm.aemeasurable).1
    (S.vers.indep_cell a hh).2.2.2, Measure.map_congr (S.vers.clock_ae a),
    Measure.map_congr (S.vers.mark_ae a), (S.model.2.2.1 a).map_eq, (S.model.2.2.2.1 a).map_eq]
  rfl

/-- The daughters of a cell are born at rate `b` along its path. -/
private lemma Setup.integral_birth_cons (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) (a : Cell)
    (e : Bool) {θ : State g → ℝ} (hθ : Measurable θ) {B : ℝ} (hB : ∀ x, |θ x| ≤ B) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ ω, (if (birthData G (e :: a) ω).1 ≤ ENNReal.ofReal t then θ (birthData G (e :: a) ω).2
        else 0) ∂P =
      ∫ u in (0 : ℝ)..t, ∫ x, b u.toNNReal x * θ x ∂cellLaw P G a u.toNNReal := by
  obtain ⟨h, hh, hhe⟩ := S.exists_birth a
  obtain ⟨hbm, hb0, hbc⟩ := S.rate_b
  obtain ⟨hm, hl⟩ := S.map_clockMark a
  have h1 := integral_child_random (σ := Real.sqrt τ) S.coeff hbm hb0 hbc hθ hB (S.vers.of_past hh)
    (S.noise a).meas hm hl (S.vers.indep_cell a hh).2.2.1 ht
  refine Eq.trans (integral_congr_ae ?_) (h1.trans ?_)
  · filter_upwards [hhe, birthData_cons_ae S.coeff S.model (S.noise a) (S.vers.clock_ae a)
      (S.vers.mark_ae a) e] with ω h2 h3
    rw [h2, h3]
  · refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
    rw [uIoc_of_le ht] at hu
    refine (S.integral_cellLaw_eq (f := fun u x => b u.toNNReal x * θ x) (B := C * B) hh hhe
      (hbm.mul (hθ.comp measurable_snd)) hu.1.le fun x => ?_).symm
    rw [abs_mul, abs_of_nonneg (hb0 _ _)]
    exact mul_le_mul ((hbc _ _).trans (S.coeff.rate_le _ _)) (hB x) (abs_nonneg _)
      ((S.coeff.rate_nonneg 0 0).trans (S.coeff.rate_le 0 0))

/-- Dynkin's formula for one cell of the genealogy. -/
private lemma Setup.cell_dynkin (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) (a : Cell)
    {θ : State g → ℝ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, θ x ∂cellLaw P G a t.toNNReal =
      (∫ ω, (if (birthData G a ω).1 ≤ ENNReal.ofReal t then θ (birthData G a ω).2 else 0) ∂P) +
        ∫ u in (0 : ℝ)..t, ∫ x, generator (drift Ψ) (rate b d) τ θ u x
          ∂cellLaw P G a u.toNNReal := by
  obtain ⟨h, hh, hhe⟩ := S.exists_birth a
  obtain ⟨C₀, hC₀⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_generator_bound S.tau S.coeff hθ hθc
  have h1 := dynkin_random S.tau S.coeff (S.noise a) hθ hθc (S.vers.of_past hh)
    (S.vers.indep_cell a hh).1 ht
  rw [S.integral_cellLaw_eq (f := fun _ => θ) hh hhe (hθ.continuous.measurable.comp measurable_snd)
    ht hC₀, h1]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hhe] with ω h2
    rw [h2]
  · refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
    rw [uIoc_of_le ht] at hu
    exact (S.integral_cellLaw_eq hh hhe (measurable_generator S.coeff hθ) hu.1.le (hAB u)).symm

end Cells

section Kernels

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}

/-- Integration against the average of an s-finite kernel. -/
private lemma integral_bind_kernel [SFinite P] (κ : Kernel Ω X) [IsSFiniteKernel κ] {f : X → ℝ}
    (hf : Integrable f (P.bind κ)) :
    Integrable (fun ω => ∫ x, f x ∂κ ω) P ∧
      ∫ x, f x ∂P.bind κ = ∫ ω, (∫ x, f x ∂κ ω) ∂P := by
  have h : (κ ∘ₖ Kernel.const Unit P) () = P.bind κ := by
    rw [Kernel.comp_apply, Kernel.const_apply]
  rw [← h] at hf ⊢
  have h1 := hf.integral_comp
  have h2 := Kernel.integral_comp hf
  rw [Kernel.const_apply] at h1 h2
  exact ⟨h1, h2⟩

private lemma bind_sum_kernel {ι : Type*} [Countable ι] (κ : ι → Kernel Ω X) :
    P.bind (Kernel.sum κ) = Measure.sum fun i => P.bind (κ i) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.sum κ).measurable.aemeasurable, Measure.sum_apply _ hs]
  simp_rw [Kernel.sum_apply' _ _ hs, Measure.bind_apply hs (κ _).measurable.aemeasurable]
  exact lintegral_tsum fun i => ((κ i).measurable_coe hs).aemeasurable

end Kernels

section Generations

/-- The cells of generation `m`. -/
private def cells : ℕ → Finset Cell
  | 0 => {[]}
  | m + 1 => (Finset.univ ×ˢ cells m).image fun p : Bool × Cell => p.1 :: p.2

private lemma mem_cells {m : ℕ} {a : Cell} : a ∈ cells m ↔ a.length = m := by
  induction m generalizing a with
  | zero => simp [cells]
  | succ m ih => cases a <;> simp [cells, ih]

private lemma card_cells (m : ℕ) : (cells m).card ≤ 2 ^ m := by
  induction m with
  | zero => simp [cells]
  | succ m ih =>
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, pow_succ']
    exact Nat.mul_le_mul_left 2 ih

private lemma sum_cells_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (f : Cell → M) :
    ∑ a ∈ cells (m + 1), f a = ∑ a ∈ cells m, ∑ e : Bool, f (e :: a) := by
  rw [cells, Finset.sum_image fun p _ q _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2,
    Finset.sum_product_right]

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Genealogy g Ω}

open scoped Classical in
/-- The empirical measure of a family of cells is an s-finite kernel, whose average is the sum of
the laws of its cells. -/
private lemma exists_cellKernel (hG : ∀ a, Measurable (G.birth a) ∧ Measurable (G.lifetime a) ∧
    Measurable (G.divides a) ∧ Measurable fun p : ℝ≥0 × Ω => G.path a p.2 p.1) (t : ℝ≥0)
    (p : Cell → Prop) :
    ∃ κ : Kernel Ω (State g), IsSFiniteKernel κ ∧
      (∀ ω, κ ω = Measure.sum fun a : Cell =>
        if Alive G t ω a ∧ p a then Measure.dirac (position G t ω a) else 0) ∧
      P.bind κ = Measure.sum fun a : Cell => if p a then cellLaw P G a t else 0 := by
  have hA : ∀ a, MeasurableSet {ω | Alive G t ω a ∧ p a} := fun a =>
    (measurable_prodMk_left (measurableSet_alive hG a)).inter (MeasurableSet.const _)
  have hX : ∀ a, Measurable fun ω => position G t ω a := fun a =>
    (measurable_position hG a).comp measurable_prodMk_left
  let κ : Cell → Kernel Ω (State g) := fun a =>
    Kernel.piecewise (hA a) (Kernel.deterministic _ (hX a)) 0
  have hκ : ∀ a ω, κ a ω =
      if Alive G t ω a ∧ p a then Measure.dirac (position G t ω a) else 0 := by
    intro a ω
    simp only [κ, Kernel.piecewise_apply, Kernel.deterministic_apply]
    rfl
  refine ⟨Kernel.sum κ, inferInstance, fun ω => ?_, ?_⟩
  · rw [Kernel.sum_apply]
    simp_rw [hκ]
  · rw [bind_sum_kernel]
    congr 1
    ext1 a
    ext s hs
    rw [Measure.bind_apply hs (κ a).measurable.aemeasurable]
    have h1 : ∀ ω, κ a ω s = ({ω | Alive G t ω a ∧ p a} ∩
        (fun ω => position G t ω a) ⁻¹' s).indicator 1 ω := by
      intro ω
      rw [hκ]
      by_cases h : Alive G t ω a ∧ p a
      · simp [h, hs, indicator_apply]
      · simp [h]
    simp_rw [h1]
    rw [lintegral_indicator_one ((hA a).inter (hX a hs))]
    by_cases hp : p a
    · rw [ite_eq_left hp, cellLaw, Measure.map_apply (hX a) hs, Measure.restrict_apply (hX a hs),
        inter_comm]
      simp [hp]
    · simp [hp]

/-- The average of the empirical measure of a generation. -/
private lemma exists_generationKernel
    (hG : ∀ a, Measurable (G.birth a) ∧ Measurable (G.lifetime a) ∧
      Measurable (G.divides a) ∧ Measurable fun p : ℝ≥0 × Ω => G.path a p.2 p.1) (t : ℝ≥0)
    (m : ℕ) : ∃ κ : Kernel Ω (State g), IsSFiniteKernel κ ∧
      (∀ ω, κ ω = generationMeasure G t ω m) ∧ P.bind κ = intensity P G t m ∧
      intensity P G t m = ∑ a ∈ cells m, cellLaw P G a t := by
  classical
  obtain ⟨κ, h1, h2, h3⟩ := exists_cellKernel (P := P) hG t fun a => a.length = m
  have h4 : ∀ ω, κ ω = generationMeasure G t ω m := by
    intro ω
    rw [h2, generationMeasure]
    congr 1
    ext1 a
    by_cases h : Alive G t ω a ∧ a.length = m
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  have h5 : P.bind κ = intensity P G t m := by
    rw [intensity, ite_eq_right (by simp), Int.toNat_natCast]
    exact congrArg P.bind (funext h4)
  refine ⟨κ, h1, h4, h5, ?_⟩
  rw [← h5, h3]
  ext s hs
  rw [Measure.sum_apply _ hs, _root_.sum_apply, tsum_eq_sum (s := cells m)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [ite_eq_left (mem_cells.1 ha)]
  · intro a ha
    rw [ite_eq_right fun h => ha (mem_cells.2 h)]
    simp

/-- The average of the empirical measure of the population is the sum of those of the
generations. -/
private lemma exists_populationKernel
    (hG : ∀ a, Measurable (G.birth a) ∧ Measurable (G.lifetime a) ∧
      Measurable (G.divides a) ∧ Measurable fun p : ℝ≥0 × Ω => G.path a p.2 p.1) (t : ℝ≥0) :
    ∃ κ : Kernel Ω (State g), IsSFiniteKernel κ ∧
      (∀ ω, κ ω = populationMeasure G t ω) ∧ P.bind κ = totalIntensity P G t ∧
      totalIntensity P G t = Measure.sum fun m : ℕ => intensity P G t m := by
  classical
  obtain ⟨κ, h1, h2, h3⟩ := exists_cellKernel (P := P) hG t fun _ => True
  have h4 : ∀ ω, κ ω = populationMeasure G t ω := by
    intro ω
    rw [h2, populationMeasure]
    congr 1
    ext1 a
    by_cases h : Alive G t ω a
    · rw [ite_eq_left ⟨h, trivial⟩, ite_eq_left h]
    · rw [ite_eq_right fun h' => h h'.1, ite_eq_right h]
  have h5 : P.bind κ = totalIntensity P G t := congrArg P.bind (funext h4)
  refine ⟨κ, h1, h4, h5, ?_⟩
  rw [← h5, h3]
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  have h6 : ∀ m : ℕ, intensity P G t m s =
      ∑' a : Cell, if a.length = m then cellLaw P G a t s else 0 := by
    intro m
    obtain ⟨-, -, -, -, h⟩ := exists_generationKernel (P := P) hG t m
    rw [h, _root_.sum_apply, tsum_eq_sum (s := cells m)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [ite_eq_left (mem_cells.1 ha)]
    · exact fun a ha => ite_eq_right fun h => ha (mem_cells.2 h)
  simp_rw [h6]
  rw [_root_.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [ite_eq_left trivial, tsum_eq_single a.length fun m hm => ite_eq_right hm.symm,
    ite_eq_left rfl]

end Generations

section Mass

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ψ b d : ℝ≥0 → State g → ℝ} {τ C : ℝ} {K : ℝ≥0} {D : Drivers g Ω} {G : Genealogy g Ω}
  {μ₀ : Measure (State g)} {𝒢 : DriverIdx g → MeasurableSpace Ω} {X₀ : Ω → State g}
  {W : Cell → Ω → ℕ × ℕ → State g} {ξ η : Cell → Ω → ℝ}

attribute [local irreducible] noiseTerm gridLim flow killing life child killed

private instance instIsFiniteMeasureCellLaw (a : Cell) (t : ℝ≥0) :
    IsFiniteMeasure (cellLaw P G a t) := by
  unfold cellLaw
  infer_instance

omit [IsProbabilityMeasure P] in
private lemma Setup.bound_nonneg (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) : 0 ≤ C :=
  (S.coeff.rate_nonneg 0 0).trans (S.coeff.rate_le 0 0)

private lemma cellLaw_real_le (hG : ∀ a, Measurable (G.birth a) ∧ Measurable (G.lifetime a) ∧
    Measurable (G.divides a) ∧ Measurable fun p : ℝ≥0 × Ω => G.path a p.2 p.1) (a : Cell)
    (u : ℝ) : (cellLaw P G a u.toNNReal).real univ ≤
      P.real {ω | G.birth a ω ≤ ENNReal.ofReal u} :=
  ENNReal.toReal_mono (measure_ne_top _ _) (cellLaw_univ_le hG a u.toNNReal)

/-- A cell of generation `n` is born before time `t` with probability at most `(C t) ^ n / n!`. -/
private lemma Setup.birth_le (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) (a : Cell) {t : ℝ}
    (ht : 0 ≤ t) : P.real {ω | G.birth a ω ≤ ENNReal.ofReal t} ≤
      (C * t) ^ a.length / a.length.factorial := by
  induction a generalizing t with
  | nil => simp
  | cons e a ih =>
    have hC := S.bound_nonneg
    obtain ⟨hbm, hb0, hbc⟩ := S.rate_b
    have h1 := S.integral_birth_cons a e (θ := fun _ => 1) (B := 1) measurable_const
      (fun _ => by simp) ht
    have h2 : ∫ ω, (if (birthData G (e :: a) ω).1 ≤ ENNReal.ofReal t then (1 : ℝ) else 0) ∂P =
        P.real {ω | G.birth (e :: a) ω ≤ ENNReal.ofReal t} := by
      rw [← integral_indicator_one (measurableSet_le (S.meas_genealogy _).1 measurable_const)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases h : G.birth (e :: a) ω ≤ ENNReal.ofReal t <;> simp [birthData, h]
    have hb : ∀ (u : ℝ) x, |b u.toNNReal x * 1| ≤ C := fun u x => by
      rw [mul_one, abs_of_nonneg (hb0 _ _)]
      exact (hbc _ _).trans (S.coeff.rate_le _ _)
    have h3 : ∀ u ∈ Icc 0 t, ∫ x, b u.toNNReal x * 1 ∂cellLaw P G a u.toNNReal ≤
        C * ((C * u) ^ a.length / a.length.factorial) := by
      intro u hu
      have h4 := norm_integral_le_of_norm_le_const (μ := cellLaw P G a u.toNNReal)
        (f := fun x => b u.toNNReal x * 1) (ae_of_all _ (hb u))
      rw [Real.norm_eq_abs] at h4
      refine (le_abs_self _).trans (h4.trans ?_)
      exact mul_le_mul_of_nonneg_left
        ((cellLaw_real_le S.meas_genealogy a u).trans (ih hu.1)) hC
    rw [← h2, h1]
    refine (intervalIntegral.integral_mono_on ht (S.intervalIntegrable_cellLaw a
      (f := fun u x => b u.toNNReal x * 1) (κ := fun _ => C) (hbm.mul measurable_const) ht
        intervalIntegrable_const hb)
      (Continuous.intervalIntegrable (by fun_prop) _ _) h3).trans (le_of_eq ?_)
    have h4 : ∀ u : ℝ, C * ((C * u) ^ a.length / a.length.factorial) =
        C ^ (a.length + 1) / a.length.factorial * u ^ a.length := fun u => by
      rw [mul_pow]; ring
    simp_rw [h4]
    rw [intervalIntegral.integral_const_mul, integral_pow, List.length_cons, Nat.factorial_succ]
    have h5 : (a.length.factorial : ℝ) ≠ 0 := by positivity
    have h6 : ((a.length : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [zero_pow (Nat.succ_ne_zero _), mul_pow]
    field_simp
    ring

/-- Pairings with the intensity of a generation. -/
private lemma Setup.integral_intensity (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) (t : ℝ≥0)
    (m : ℕ) {f : State g → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ∫ x, f x ∂intensity P G t m = ∑ a ∈ cells m, ∫ x, f x ∂cellLaw P G a t := by
  obtain ⟨-, -, -, -, h⟩ := exists_generationKernel (P := P) S.meas_genealogy t m
  rw [h, integral_finsetSum_measure fun a _ =>
    (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hB)]

private lemma Setup.isFiniteMeasure_intensity (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η)
    (t : ℝ≥0) (m : ℕ) : IsFiniteMeasure (intensity P G t m) := by
  obtain ⟨-, -, -, -, h⟩ := exists_generationKernel (P := P) S.meas_genealogy t m
  rw [h]
  infer_instance

/-- The expected number of cells of generation `m` at time `u` is at most `(2 C u) ^ m / m!`. -/
private lemma Setup.intensity_real_le (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) {u : ℝ}
    (hu : 0 ≤ u) (m : ℕ) :
    (intensity P G u.toNNReal m).real univ ≤ (2 * (C * u)) ^ m / m.factorial := by
  have hC := S.bound_nonneg
  have h1 := S.integral_intensity u.toNNReal m (f := fun _ => 1) (B := 1) measurable_const
    fun _ => by simp
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  rw [h1]
  have h2 : ∀ a ∈ cells m, (cellLaw P G a u.toNNReal).real univ ≤ (C * u) ^ m / m.factorial := by
    intro a ha
    have h3 := (cellLaw_real_le S.meas_genealogy a u).trans (S.birth_le a hu)
    rwa [mem_cells.1 ha] at h3
  refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
  have h4 : ((cells m).card : ℝ) ≤ 2 ^ m := by exact_mod_cast card_cells m
  rw [nsmul_eq_mul, mul_pow 2, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right h4 (by positivity)

private lemma Setup.isFiniteMeasure_total (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η)
    (t : ℝ≥0) : IsFiniteMeasure (totalIntensity P G t) := by
  obtain ⟨-, -, -, -, h⟩ := exists_populationKernel (P := P) S.meas_genealogy t
  have hfin := S.isFiniteMeasure_intensity t
  refine ⟨?_⟩
  rw [h, Measure.sum_apply _ MeasurableSet.univ]
  have h1 : ∀ m : ℕ, intensity P G t m univ ≤
      ENNReal.ofReal ((2 * (C * t)) ^ m / m.factorial) := by
    intro m
    have h2 := S.intensity_real_le t.coe_nonneg m
    rw [Real.toNNReal_coe] at h2
    rw [← ENNReal.ofReal_toReal (measure_ne_top (intensity P G t m) univ)]
    exact ENNReal.ofReal_le_ofReal h2
  refine (_root_.tsum_le_tsum h1).trans_lt ?_
  have hC := S.bound_nonneg
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
    (Real.summable_pow_div_factorial _)]
  exact ENNReal.ofReal_lt_top

omit [IsProbabilityMeasure P] in
/-- The founder has law `μ₀` at time zero. -/
private lemma Setup.cellLaw_nil (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) :
    cellLaw P G [] 0 = μ₀ := by
  have hpos : ∀ᵐ ω ∂P, 0 < D.clock [] ω := by
    have h1 := (S.model.2.2.1 []).map_eq
    have h2 : ∀ᵐ x ∂expMeasure 1, 0 < x := by
      rw [ae_iff]
      have h3 := expMeasure_Iic (le_refl (0 : ℝ))
      simp only [neg_zero, Real.exp_zero, sub_self, ENNReal.ofReal_zero] at h3
      simpa [not_lt, Iic] using h3
    rw [← h1] at h2
    exact ae_of_ae_map (S.model.2.2.1 []).aemeasurable h2
  have h1 : ∀ᵐ ω ∂P, Alive G 0 ω [] ∧ position G 0 ω [] = D.initial ω := by
    filter_upwards [S.model.2.2.2.2.2.2, hpos] with ω hω hclock
    obtain ⟨h0, hi, -, -, hcell⟩ := hω
    obtain ⟨-, -, hlife, -⟩ := hcell [] (by simp [h0])
    have h2 : (0 : ℝ≥0∞) < G.lifetime [] ω := by
      have h3 := (hlife 0).2 (by simpa [hazard] using hclock)
      simpa using h3
    exact ⟨⟨by simp [h0], by simpa [h0] using h2⟩, by simp [position, h0, hi]⟩
  have h2 : P.restrict {ω | Alive G 0 ω []} = P := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [h1] with ω hω using hω.1
  rw [cellLaw, h2, Measure.map_congr (h1.mono fun ω hω => hω.2), S.model.1.map_eq]

private lemma Setup.intensity_zero (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) (m : ℕ) :
    intensity P G 0 m = if m = 0 then μ₀ else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨-, -, -, -, h⟩ := exists_generationKernel (P := P) S.meas_genealogy 0 0
    rw [ite_eq_left rfl, h]
    simpa [cells] using S.cellLaw_nil
  · have h1 := S.intensity_real_le le_rfl m
    have hfin := S.isFiniteMeasure_intensity 0 m
    rw [Real.toNNReal_zero, mul_zero, mul_zero, zero_pow hm.ne', zero_div] at h1
    rw [ite_eq_right hm.ne', ← Measure.measure_univ_eq_zero]
    exact (measureReal_eq_zero_iff).1 (le_antisymm h1 measureReal_nonneg)

end Mass

section Equations

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ψ b d : ℝ≥0 → State g → ℝ} {τ C : ℝ} {K : ℝ≥0} {D : Drivers g Ω} {G : Genealogy g Ω}
  {μ₀ : Measure (State g)} {𝒢 : DriverIdx g → MeasurableSpace Ω} {X₀ : Ω → State g}
  {W : Cell → Ω → ℕ × ℕ → State g} {ξ η : Cell → Ω → ℝ}

attribute [local irreducible] noiseTerm gridLim flow killing life child killed

private lemma diffusionOperator_sub_eq (θ : State g → ℝ) (u : ℝ) (x : State g) :
    diffusionOperator Ψ τ u.toNNReal θ x - (b u.toNNReal x + d u.toNNReal x) * θ x =
      generator (drift Ψ) (rate b d) τ θ u x := by
  simp only [diffusionOperator, generator, drift, rate, inner_gradient_right, map_neg,
    conj_trivial]
  ring

omit [IsProbabilityMeasure P] in
/-- Pointwise bound `|2 * b * θ| ≤ 2 * C * B` for the daughter gain integrand. -/
private lemma Setup.gain_bound (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) {θ : State g → ℝ}
    {B : ℝ} (hB : ∀ x, |θ x| ≤ B) (u : ℝ) (x : State g) :
    |2 * b u.toNNReal x * θ x| ≤ 2 * C * B := by
  have h1 := S.rate_b.2.1 u x
  have h2 : b u.toNNReal x ≤ C := (S.rate_b.2.2 u x).trans (S.coeff.rate_le _ _)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by linarith) (hB x) (abs_nonneg _) (by linarith [S.bound_nonneg])

omit [IsProbabilityMeasure P] in
private lemma Setup.integral_birth_nil (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η)
    {θ : State g → ℝ} (hθ : Measurable θ) (t : ℝ) :
    ∫ ω, (if (birthData G [] ω).1 ≤ ENNReal.ofReal t then θ (birthData G [] ω).2 else 0) ∂P =
      ∫ x, θ x ∂μ₀ := by
  rw [← S.model.1.map_eq, integral_map S.model.1.aemeasurable hθ.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [S.model.2.2.2.2.2.2] with ω hω
  simp [birthData, hω.1, hω.2.1]

/-- The equation of generation `m`. -/
private lemma Setup.generation_equation (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η)
    {θ : State g → ℝ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) {t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) :
    IntervalIntegrable (fun u => generationRHS P G Ψ b d τ m θ u.toNNReal) volume 0 t ∧
      ∫ x, θ x ∂intensity P G t.toNNReal m = ∫ x, θ x ∂intensity P G 0 m +
        ∫ u in (0 : ℝ)..t, generationRHS P G Ψ b d τ m θ u.toNNReal := by
  obtain ⟨C₀, hC₀⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_generator_bound S.tau S.coeff hθ hθc
  have hθm : Measurable θ := hθ.continuous.measurable
  have hgm := measurable_generator (τ := τ) S.coeff hθ
  have hgi : ∀ a, IntervalIntegrable (fun u => ∫ x, generator (drift Ψ) (rate b d) τ θ u x
      ∂cellLaw P G a u.toNNReal) volume 0 t := fun a =>
    S.intervalIntegrable_cellLaw a hgm ht
      (((S.coeff.int 0 t).norm.const_mul A).add intervalIntegrable_const) hAB
  have hbm : Measurable (Function.uncurry fun (u : ℝ) x => 2 * b u.toNNReal x * θ x) :=
    (S.rate_b.1.const_mul 2).mul (hθm.comp measurable_snd)
  have hbi : ∀ a, IntervalIntegrable (fun u => ∫ x, 2 * b u.toNNReal x * θ x
      ∂cellLaw P G a u.toNNReal) volume 0 t := fun a =>
    S.intervalIntegrable_cellLaw a hbm ht intervalIntegrable_const (S.gain_bound hC₀)
  have h1 : ∀ u : ℝ, ∫ x, diffusionOperator Ψ τ u.toNNReal θ x -
      (b u.toNNReal x + d u.toNNReal x) * θ x ∂intensity P G u.toNNReal m =
        ∑ a ∈ cells m, ∫ x, generator (drift Ψ) (rate b d) τ θ u x
          ∂cellLaw P G a u.toNNReal := by
    intro u
    simp_rw [diffusionOperator_sub_eq]
    exact S.integral_intensity _ m (hgm.comp measurable_prodMk_left) (hAB u)
  have h2 : ∫ x, θ x ∂intensity P G t.toNNReal m =
      (∑ a ∈ cells m, ∫ ω, (if (birthData G a ω).1 ≤ ENNReal.ofReal t then
        θ (birthData G a ω).2 else 0) ∂P) +
      ∫ u in (0 : ℝ)..t, ∑ a ∈ cells m, ∫ x, generator (drift Ψ) (rate b d) τ θ u x
        ∂cellLaw P G a u.toNNReal := by
    rw [S.integral_intensity _ m hθm hC₀, intervalIntegral.integral_finsetSum fun a _ => hgi a,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => S.cell_dynkin a hθ hθc ht
  have h3 : IntervalIntegrable (fun u => ∑ a ∈ cells m, ∫ x, generator (drift Ψ) (rate b d) τ θ u x
      ∂cellLaw P G a u.toNNReal) volume 0 t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (cells m) fun a _ => hgi a
  cases m with
  | zero =>
    have h4 : ∀ u : ℝ, generationRHS P G Ψ b d τ 0 θ u.toNNReal =
        ∑ a ∈ cells 0, ∫ x, generator (drift Ψ) (rate b d) τ θ u x
          ∂cellLaw P G a u.toNNReal := by
      intro u
      rw [generationRHS, h1]
      simp [intensity]
    simp_rw [h4]
    refine ⟨h3, ?_⟩
    rw [h2, S.intensity_zero, ite_eq_left rfl]
    congr 1
    rw [cells, Finset.sum_singleton, S.integral_birth_nil hθm]
  | succ m =>
    have h4 : ∀ u : ℝ, generationRHS P G Ψ b d τ (m + 1) θ u.toNNReal =
        (∑ a ∈ cells (m + 1), ∫ x, generator (drift Ψ) (rate b d) τ θ u x
          ∂cellLaw P G a u.toNNReal) +
        ∑ a ∈ cells m, ∫ x, 2 * b u.toNNReal x * θ x ∂cellLaw P G a u.toNNReal := by
      intro u
      have h5 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
      rw [generationRHS, h1, h5]
      congr 1
      exact S.integral_intensity _ m (hbm.comp measurable_prodMk_left) (S.gain_bound hC₀ u)
    have h6 : IntervalIntegrable (fun u => ∑ a ∈ cells m, ∫ x, 2 * b u.toNNReal x * θ x
        ∂cellLaw P G a u.toNNReal) volume 0 t := by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum (cells m) fun a _ => hbi a
    simp_rw [h4]
    refine ⟨h3.add h6, ?_⟩
    rw [h2, S.intensity_zero, ite_eq_right (Nat.succ_ne_zero m), integral_zero_measure, zero_add,
      intervalIntegral.integral_add h3 h6, add_comm]
    congr 1
    rw [sum_cells_succ, intervalIntegral.integral_finsetSum fun a _ => hbi a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun e _ => S.integral_birth_cons a e hθm hC₀ ht, Finset.sum_const,
      Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [mul_assoc, integral_const_mul]
    norm_num

end Equations

section Total

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ψ b d : ℝ≥0 → State g → ℝ} {τ C : ℝ} {K : ℝ≥0} {D : Drivers g Ω} {G : Genealogy g Ω}
  {μ₀ : Measure (State g)} {𝒢 : DriverIdx g → MeasurableSpace Ω} {X₀ : Ω → State g}
  {W : Cell → Ω → ℕ × ℕ → State g} {ξ η : Cell → Ω → ℝ}

attribute [local irreducible] noiseTerm gridLim flow killing life child killed

private lemma Setup.total_zero (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) :
    totalIntensity P G 0 = μ₀ := by
  obtain ⟨-, -, -, -, h⟩ := exists_populationKernel (P := P) S.meas_genealogy 0
  rw [h]
  ext s hs
  rw [Measure.sum_apply _ hs, tsum_eq_single 0 fun m hm => ?_]
  · rw [S.intensity_zero, ite_eq_left rfl]
  · rw [S.intensity_zero, ite_eq_right hm]
    simp

/-- Pairings with the total intensity are the sums of those with the generations. -/
private lemma Setup.hasSum_total (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η) (t : ℝ≥0)
    {f : State g → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f (totalIntensity P G t) ∧
      HasSum (fun m : ℕ => ∫ x, f x ∂intensity P G t m) (∫ x, f x ∂totalIntensity P G t) := by
  have hfin := S.isFiniteMeasure_total t
  have h1 : Integrable f (totalIntensity P G t) :=
    (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hB)
  obtain ⟨-, -, -, -, h⟩ := exists_populationKernel (P := P) S.meas_genealogy t
  refine ⟨h1, ?_⟩
  rw [h] at h1 ⊢
  exact hasSum_integral_measure h1

/-- Termwise integration of a series below a separated bound. -/
private lemma hasSum_intervalIntegral {F : ℕ → ℝ → ℝ} {f κ : ℝ → ℝ} {v : ℕ → ℝ} {t : ℝ}
    (hF : ∀ m, IntervalIntegrable (F m) volume 0 t) (hκ : IntervalIntegrable κ volume 0 t)
    (hv : Summable v) (hb : ∀ u ∈ uIoc 0 t, ∀ m, ‖F m u‖ ≤ κ u * v m)
    (hs : ∀ u, HasSum (fun m => F m u) (f u)) :
    IntervalIntegrable f volume 0 t ∧
      HasSum (fun m => ∫ u in (0 : ℝ)..t, F m u) (∫ u in (0 : ℝ)..t, f u) := by
  have hm : ∀ m, AEStronglyMeasurable (F m) (volume.restrict (uIoc 0 t)) := fun m =>
    (intervalIntegrable_iff.1 (hF m)).aestronglyMeasurable
  have hdom : IntervalIntegrable (fun u => κ u * ∑' m, v m) volume 0 t := hκ.mul_const _
  have hfm : AEStronglyMeasurable f (volume.restrict (uIoc 0 t)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun m _ => hm m)
      (ae_of_all _ fun u => (hs u).tendsto_sum_nat)
  refine ⟨intervalIntegrable_iff.2 ((intervalIntegrable_iff.1 hdom).mono' hfm
    ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun u hu => ?_))), ?_⟩
  · exact (hs u).norm_le_of_bounded (hv.hasSum.mul_left (κ u)) (hb u hu)
  · refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun m u => κ u * v m) hm
      (fun m => ae_of_all _ fun u hu => hb u hu m) (ae_of_all _ fun u _ => hv.mul_left _) ?_
      (ae_of_all _ fun u _ => hs u)
    simp_rw [tsum_mul_left]
    exact hdom

omit [IsProbabilityMeasure P] in
private lemma generationRHS_eq (m : ℕ) (θ : State g → ℝ) (u : ℝ) :
    generationRHS P G Ψ b d τ m θ u.toNNReal =
      ∫ x, generator (drift Ψ) (rate b d) τ θ u x ∂intensity P G u.toNNReal m +
        ∫ x, 2 * b u.toNNReal x * θ x ∂intensity P G u.toNNReal ((m : ℤ) - 1) := by
  simp_rw [generationRHS, diffusionOperator_sub_eq]

/-- The right-hand sides of the generation equations sum to that of the total equation. -/
private lemma Setup.hasSum_rhs (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η)
    {θ : State g → ℝ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (u : ℝ) :
    HasSum (fun m : ℕ => generationRHS P G Ψ b d τ m θ u.toNNReal)
      (totalRHS P G Ψ b d τ θ u.toNNReal) := by
  obtain ⟨C₀, hC₀⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_generator_bound S.tau S.coeff hθ hθc
  have hgm : Measurable fun x => generator (drift Ψ) (rate b d) τ θ u x :=
    (measurable_generator (τ := τ) S.coeff hθ).comp measurable_prodMk_left
  have hbm : Measurable fun x => 2 * b u.toNNReal x * θ x :=
    ((S.rate_b.1.comp measurable_prodMk_left).const_mul 2).mul hθ.continuous.measurable
  obtain ⟨i1, s1⟩ := S.hasSum_total u.toNNReal hgm (hAB u)
  obtain ⟨i2, s2⟩ := S.hasSum_total u.toNNReal hbm (S.gain_bound hC₀ u)
  have s3 : HasSum (fun m : ℕ => ∫ x, 2 * b u.toNNReal x * θ x
      ∂intensity P G u.toNNReal ((m : ℤ) - 1))
      (∫ x, 2 * b u.toNNReal x * θ x ∂totalIntensity P G u.toNNReal) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    have h1 : ∀ m : ℕ, (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := fun m => by push_cast; ring
    simp_rw [h1]
    simpa [intensity] using s2
  have h2 : totalRHS P G Ψ b d τ θ u.toNNReal =
      ∫ x, generator (drift Ψ) (rate b d) τ θ u x ∂totalIntensity P G u.toNNReal +
        ∫ x, 2 * b u.toNNReal x * θ x ∂totalIntensity P G u.toNNReal := by
    rw [totalRHS, ← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [← diffusionOperator_sub_eq]
    ring
  rw [h2]
  simp_rw [generationRHS_eq]
  exact s1.add s3

private lemma Setup.abs_integral_intensity_le (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (m : ℕ) {f : State g → ℝ} {B : ℝ}
    (hf : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂intensity P G u.toNNReal m| ≤ B * ((2 * (C * t)) ^ m / m.factorial) := by
  have hC := S.bound_nonneg
  have hfin := S.isFiniteMeasure_intensity u.toNNReal m
  have h1 := norm_integral_le_of_norm_le_const (μ := intensity P G u.toNNReal m) (f := f)
    (ae_of_all _ hf)
  refine h1.trans (mul_le_mul_of_nonneg_left ((S.intensity_real_le hu m).trans ?_)
    ((abs_nonneg _).trans (hf 0)))
  gcongr

/-- The right-hand sides of the generation equations are dominated by a convergent series. -/
private lemma Setup.exists_rhs_bound (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η)
    {θ : State g → ℝ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (κ : ℝ → ℝ) (v : ℕ → ℝ), IntervalIntegrable κ volume 0 t ∧ Summable v ∧
      ∀ u ∈ uIoc 0 t, ∀ m, ‖generationRHS P G Ψ b d τ m θ u.toNNReal‖ ≤ κ u * v m := by
  obtain ⟨C₀, hC₀⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_generator_bound S.tau S.coeff hθ hθc
  have hC := S.bound_nonneg
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  let w : ℕ → ℝ := fun m => (2 * (C * t)) ^ m / m.factorial
  let w' : ℕ → ℝ := fun m => m.casesOn 0 w
  have hw0 : ∀ m, 0 ≤ w m := fun m => by positivity
  have hw0' : ∀ m, 0 ≤ w' m := fun m => by cases m; exacts [le_rfl, hw0 _]
  have hws : Summable w := Real.summable_pow_div_factorial _
  have hws' : Summable w' := (summable_nat_add_iff 1).1 hws
  refine ⟨fun u => A * ‖drift Ψ u 0‖ + B + 2 * C * C₀, fun m => w m + w' m,
    (((S.coeff.int 0 t).norm.const_mul A).add intervalIntegrable_const).add
      intervalIntegrable_const, hws.add hws', fun u hu m => ?_⟩
  rw [uIoc_of_le ht] at hu
  have h1 : |∫ x, generator (drift Ψ) (rate b d) τ θ u x ∂intensity P G u.toNNReal m| ≤
      (A * ‖drift Ψ u 0‖ + B) * w m := S.abs_integral_intensity_le hu.1.le hu.2 m (hAB u)
  have h2 : |∫ x, 2 * b u.toNNReal x * θ x ∂intensity P G u.toNNReal ((m : ℤ) - 1)| ≤
      2 * C * C₀ * w' m := by
    cases m with
    | zero => simp [intensity, w']
    | succ m =>
      have h3 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
      rw [h3]
      exact S.abs_integral_intensity_le hu.1.le hu.2 m (S.gain_bound hC₀ u)
  rw [generationRHS_eq, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h4 : 0 ≤ (A * ‖drift Ψ u 0‖ + B) * w' m := mul_nonneg (by positivity) (hw0' m)
  have h5 : 0 ≤ 2 * C * C₀ * w m := mul_nonneg (by positivity) (hw0 m)
  linarith

/-- The equation of the total intensity. -/
private lemma Setup.total_equation (S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η)
    {θ : State g → ℝ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => totalRHS P G Ψ b d τ θ u.toNNReal) volume 0 t ∧
      ∫ x, θ x ∂totalIntensity P G t.toNNReal = ∫ x, θ x ∂μ₀ +
        ∫ u in (0 : ℝ)..t, totalRHS P G Ψ b d τ θ u.toNNReal := by
  obtain ⟨C₀, hC₀⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  obtain ⟨κ, v, hκ, hv, hb⟩ := S.exists_rhs_bound hθ hθc ht
  have hgen := S.generation_equation hθ hθc ht
  obtain ⟨h0, h1⟩ := hasSum_intervalIntegral (fun m => (hgen m).1) hκ hv hb (S.hasSum_rhs hθ hθc)
  refine ⟨h0, ?_⟩
  have h2 := (S.hasSum_total t.toNNReal hθ.continuous.measurable hC₀).2
  have h3 := (S.hasSum_total 0 hθ.continuous.measurable hC₀).2
  rw [S.total_zero] at h3
  simp_rw [(hgen _).2] at h2
  exact h2.unique (h3.add h1)

end Total

set_option linter.unusedVariables false in
/-- **Generation-structured master equation, Proposition 5.** Let `P` and the founder law `μ₀` be
probability measures, `τ ≥ 0`, each `Ψ t` differentiable with `(t, x) ↦ ∇Ψ t x` measurable and
`∇Ψ t` Lipschitz with one constant for all `t`, and the rates `b`, `d` measurable and nonnegative
with `b + d` bounded above. For an independently driven binary branching gradient SDE realization
(`IsBranchingSDE`), the expected counting measures of the generations are finite and satisfy the
weak generation equations, with zero negative generation and founder law in generation zero. Their
sum, the total intensity, is finite and satisfies the total-intensity equation with reaction
coefficient `b - d`. The weak equations are stated in time-integrated form for compactly supported
`C²` tests; intensity pairings hold for every bounded measurable test. Measurability and the
existence of the pathwise drift integrals are explicit in the stochastic realization, without
assuming smooth densities or normalizing the intensities.

E. Ventre, A. Forrow, N. Gadhiwala, P. Chakraborty, O. Angel and G. Schiebinger,
"Trajectory inference for a branching SDE model of cell differentiation via lineage tracing",
Journal of Mathematical Biology 92(5) (2026), 68, DOI 10.1007/s00285-026-02375-5,
Section 2 and Section 3.1, equations (9)–(12), Proposition 5. -/
public theorem generation_structured_master_equation
    (g : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ₀ : Measure (State g)) [IsProbabilityMeasure μ₀]
    (Ψ b d : ℝ≥0 → State g → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hΨ : ∀ t, Differentiable ℝ (Ψ t))
    (hgrad : Measurable (fun p : ℝ≥0 × State g => gradient (Ψ p.1) p.2))
    (hLip : ∃ K : ℝ≥0, ∀ t, LipschitzWith K (gradient (Ψ t)))
    (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d))
    (hrates : ∀ t x, 0 ≤ b t x ∧ 0 ≤ d t x)
    (hbound : ∃ C : ℝ, ∀ t x, b t x + d t x ≤ C)
    (D : Drivers g Ω) (G : Genealogy g Ω)
    (hmodel : IsBranchingSDE P μ₀ Ψ b d τ D G) :
    (∀ (t : ℝ≥0) (m : ℕ), IsFiniteMeasure (intensity P G t (m : ℤ))) ∧
    (∀ (t : ℝ≥0) (m : ℕ) (θ : State g → ℝ),
      Measurable θ → (∃ C : ℝ, ∀ x, |θ x| ≤ C) →
      Integrable (fun ω => ∫ x, θ x ∂generationMeasure G t ω m) P ∧
      (∫ x, θ x ∂intensity P G t (m : ℤ)) =
        ∫ ω, (∫ x, θ x ∂generationMeasure G t ω m) ∂P) ∧
    (∀ t, intensity P G t (-1) = 0) ∧
    (∀ m : ℕ, intensity P G 0 (m : ℤ) = if m = 0 then μ₀ else 0) ∧
    (∀ (t : ℝ≥0) (m : ℕ) (θ : State g → ℝ), ContDiff ℝ 2 θ → HasCompactSupport θ →
      IntervalIntegrable (fun s : ℝ => generationRHS P G Ψ b d τ m θ
        (Real.toNNReal s)) volume 0 t ∧
      (∫ x, θ x ∂intensity P G t (m : ℤ)) =
        (∫ x, θ x ∂intensity P G 0 (m : ℤ)) +
          ∫ s in (0 : ℝ)..(t : ℝ), generationRHS P G Ψ b d τ m θ (Real.toNNReal s)) ∧
    (∀ t, totalIntensity P G t = Measure.sum (fun m : ℕ => intensity P G t (m : ℤ))) ∧
    (∀ t, IsFiniteMeasure (totalIntensity P G t)) ∧
    (∀ t (θ : State g → ℝ), Measurable θ → (∃ C : ℝ, ∀ x, |θ x| ≤ C) →
      Integrable (fun ω => ∫ x, θ x ∂populationMeasure G t ω) P ∧
      (∫ x, θ x ∂totalIntensity P G t) =
        ∫ ω, (∫ x, θ x ∂populationMeasure G t ω) ∂P) ∧
    (totalIntensity P G 0 = μ₀) ∧
    (∀ (t : ℝ≥0) (θ : State g → ℝ), ContDiff ℝ 2 θ → HasCompactSupport θ →
      IntervalIntegrable (fun s : ℝ => totalRHS P G Ψ b d τ θ
        (Real.toNNReal s)) volume 0 t ∧
      (∫ x, θ x ∂totalIntensity P G t) = (∫ x, θ x ∂μ₀) +
        ∫ s in (0 : ℝ)..(t : ℝ), totalRHS P G Ψ b d τ θ (Real.toNNReal s)) := by
  obtain ⟨K, hK⟩ := hLip
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨𝒢, X₀, W, ξ, η, hV⟩ := exists_versions hmodel.1 hmodel.2.1 hmodel.2.2.1
    hmodel.2.2.2.1 hmodel.2.2.2.2.1
  have S : Setup P μ₀ Ψ b d τ D G K C 𝒢 X₀ W ξ η :=
    ⟨hτ, coeff_of_model hgrad hK hb hd hrates hC hmodel, hrates, hb, hmodel, hV⟩
  refine ⟨S.isFiniteMeasure_intensity, fun t m θ hθ ⟨B, hB⟩ => ?_, fun t => by simp [intensity],
    S.intensity_zero, fun t m θ hθ hθc => ?_, fun t => ?_, S.isFiniteMeasure_total,
    fun t θ hθ ⟨B, hB⟩ => ?_, S.total_zero, fun t θ hθ hθc => ?_⟩
  · obtain ⟨κ, h1, h2, h3, -⟩ := exists_generationKernel (P := P) S.meas_genealogy t m
    have hfin := S.isFiniteMeasure_intensity t m
    have h4 : Integrable θ (P.bind κ) := by
      rw [h3]
      exact (integrable_const B).mono' hθ.aestronglyMeasurable (ae_of_all _ hB)
    simpa only [h2, h3] using integral_bind_kernel κ h4
  · simpa only [Real.toNNReal_coe] using S.generation_equation hθ hθc t.coe_nonneg m
  · obtain ⟨-, -, -, -, h⟩ := exists_populationKernel (P := P) S.meas_genealogy t
    exact h
  · obtain ⟨κ, h1, h2, h3, -⟩ := exists_populationKernel (P := P) S.meas_genealogy t
    have hfin := S.isFiniteMeasure_total t
    have h4 : Integrable θ (P.bind κ) := by
      rw [h3]
      exact (integrable_const B).mono' hθ.aestronglyMeasurable (ae_of_all _ hB)
    simpa only [h2, h3] using integral_bind_kernel κ h4
  · simpa only [Real.toNNReal_coe] using S.total_equation hθ hθc t.coe_nonneg

end WantedExt.Biology.GenerationStructuredBranchingSDEWanted
