/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.PrescribedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter Metric MathlibExt.PrescribedZeros
open scoped Topology

namespace PrescribedZerosTest

private def clip (x : ℝ) := max (-1) (min 1 x)
private lemma clip_cont : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

-- Avoiding zero on the whole real line has infimal error one for the clipped identity.
-- That tolerance is not attained; the two points of equality are joined in the complement.
example : (∀ ε > 0, ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, g x = 0 ↔ x ∈ (∅ : Set ℝ)) ∧
    ∀ x, |g x - clip x| ≤ 1 + ε) ∧ ¬ (∃ g : ℝ → ℝ, Continuous g ∧
      (∀ x, g x = 0 ↔ x ∈ (∅ : Set ℝ)) ∧ ∀ x, |g x - clip x| ≤ 1) := by
  constructor
  · apply (threshold_iff clip_cont isClosed_empty zero_le_one).mpr
    refine ⟨fun _ hx ↦ hx.elim, fun x _ hl ↦ ?_⟩
    exact (not_lt_of_ge (le_max_left _ _) hl).elim
  · intro h; have cut := ((exact_iff clip_cont isClosed_empty zero_lt_one).mp h).2
    exact cut (-1) 1 (by norm_num [clip]) (by norm_num [clip])
      (by simpa using (isPathConnected_univ (X := ℝ)).joinedIn (-1) trivial 1 trivial)

private def plateau (x : ℝ) := min (x + 1) 0 + max (x - 1) 0
private lemma plateau_cont : Continuous plateau :=
  (continuous_id.add continuous_const).min continuous_const |>.add
    ((continuous_id.sub continuous_const).max continuous_const)

-- Every nonempty closed subset of the zero plateau can be kept as the exact zero set:
-- one retained point blocks all paths from the negative half to the positive half.
example (K : Set ℝ) (hk : IsClosed K) (sub : K ⊆ Icc (-1) 1) :
    (∀ ε > 0, ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, g x = 0 ↔ x ∈ K) ∧
      ∀ x, |g x - plateau x| ≤ ε) ↔ K.Nonempty := by
  have test := threshold_iff plateau_cont hk (r := 0) le_rfl
  simp only [zero_add, neg_zero] at test; rw [test]; constructor
  · rintro ⟨_, cut⟩; by_contra ne; have empty := Set.not_nonempty_iff_eq_empty.mp ne
    subst K; exact cut (-2) 2 (by norm_num [plateau]) (by norm_num [plateau])
      (by simpa using (isPathConnected_univ (X := ℝ)).joinedIn (-2) trivial 2 trivial)
  · rintro ⟨w, hw⟩; constructor
    · intro x hx; obtain ⟨hl, hu⟩ := sub hx
      simp [plateau, min_eq_right (by linarith : 0 ≤ x + 1), max_eq_right (by linarith : x - 1 ≤ 0)]
    · intro x y hl hu hp
      have xlt : x < -1 := by
        by_contra! h; simp only [plateau, min_eq_right (by linarith : 0 ≤ x + 1), zero_add] at hl
        exact not_lt_of_ge (le_max_right _ _) hl
      have ygt : 1 < y := by
        by_contra! h; simp only [plateau, max_eq_right (by linarith : y - 1 ≤ 0), add_zero] at hu
        exact not_lt_of_ge (min_le_right _ _) hu
      let p := hp.somePath
      have seg := (isConnected_range p.continuous).isPreconnected.intermediate_value
        (show x ∈ range p from ⟨0, p.source⟩) (show y ∈ range p from ⟨1, p.target⟩)
        continuous_id.continuousOn
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := seg (show w ∈ Icc x y from
        ⟨xlt.le.trans (sub hw).1, (sub hw).2.trans ygt.le⟩)
      exact hp.somePath_mem t ((show p t = w from ht).symm ▸ hw)

-- In the plane, deleting just the origin leaves a path around it. Uniform approximants of
-- the real-part function cannot have zero sets converging only to this single point.
example : ¬ ∃ g : ℕ → ℂ → ℝ, (∀ n, Continuous (g n)) ∧ TendstoUniformly g Complex.re atTop ∧
    (∀ U : Set ℂ, IsOpen U → (U ∩ {0}).Nonempty → ∀ᶠ n in atTop, ∃ x ∈ U, g n x = 0) ∧
      ∀ C : Set ℂ, IsCompact C → Disjoint C {0} → ∀ᶠ n in atTop, ∀ x ∈ C, g n x ≠ 0 := by
  intro H
  have cut := ((moving_zeros_iff Complex.continuous_re (isClosed_singleton (x := 0))).mp H).2
  have hd : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  exact cut (-1) 1 (by norm_num) (by norm_num) <|
    (isPathConnected_compl_singleton_of_one_lt_rank hd 0).joinedIn (-1) (by simp) 1 (by simp)

-- A crossing at zero is retained while a tangency at one is discarded. No boundedness of
-- the function or compactness of the domain is needed for this converse.
example : ∃ g : ℕ → ℝ → ℝ, (∀ n, Continuous (g n)) ∧
    TendstoUniformly g (fun x ↦ x * (x - 1)^2) atTop ∧
    (∀ U : Set ℝ, IsOpen U → (U ∩ {0}).Nonempty → ∀ᶠ n in atTop, ∃ x ∈ U, g n x = 0) ∧
      ∀ C : Set ℝ, IsCompact C → Disjoint C {0} → ∀ᶠ n in atTop, ∀ x ∈ C, g n x ≠ 0 := by
  apply (moving_zeros_iff (by fun_prop) isClosed_singleton).mpr
  refine ⟨fun x hx ↦ by simp [Set.mem_singleton_iff.mp hx], fun x y hx hy hp ↦ ?_⟩
  have low : x < 0 := by by_contra! h; exact not_lt_of_ge (mul_nonneg h (sq_nonneg _)) hx
  have high : 0 < y := by
    by_contra! h; exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)) hy
  let p := hp.somePath
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 p.continuous
    (show 0 ∈ Icc (p 0) (p 1) from by simpa [p] using And.intro low.le high.le)
  exact hp.somePath_mem t (Set.mem_singleton_iff.mpr ht)

-- Compact tests need not see every zero: the only zero escapes to infinity, while the
-- functions themselves are uniformly small.
example : ∃ g : ℕ → ℝ → ℝ, (∀ n, Continuous (g n)) ∧ TendstoUniformly g (fun _ ↦ 0) atTop ∧
    (∀ n x, g n x = 0 ↔ x = (n : ℝ)) ∧
      ∀ C : Set ℝ, IsCompact C → ∀ᶠ n in atTop, ∀ x ∈ C, g n x ≠ 0 := by
  let e (n : ℕ) := 1 / ((n : ℝ) + 1)
  let g (n : ℕ) (x : ℝ) := e n * min 1 |x - n|
  have pos n : 0 < e n := by dsimp [e]; positivity
  have zeros n x : g n x = 0 ↔ x = n := by
    by_cases h : x = (n : ℝ)
    · simp [g, h]
    · have hpos : 0 < min 1 |x - (n : ℝ)| := lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr h))
      simp [g, h, (pos n).ne', hpos.ne']
  have cont (n : ℕ) : Continuous (g n) :=
    continuous_const.mul (continuous_const.min (continuous_id.sub continuous_const).abs)
  refine ⟨g, cont, Metric.tendstoUniformly_iff.mpr ?_, zeros, ?_⟩
  · intro ε he; have lim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [lim.eventually (eventually_lt_nhds he)] with n hn x
    have hnon : 0 ≤ g n x := mul_nonneg (pos n).le (le_min zero_le_one (abs_nonneg _))
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnon]
    have bound := mul_le_mul_of_nonneg_left (min_le_left 1 |x - (n : ℝ)|) (pos n).le
    exact lt_of_le_of_lt (by simpa only [mul_one] using bound) hn
  · intro C hC; obtain ⟨M, hm⟩ := hC.bddAbove; obtain ⟨N, hN⟩ := exists_nat_gt M
    filter_upwards [eventually_ge_atTop N] with n hn x hx hg
    have hxn := (zeros n x).mp hg; have hnx : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hm hx]

private noncomputable def rounded (c x : ℝ) := ‖(x : ℂ) + (c : ℂ) * Complex.I‖

-- For the square-root family illustrating Lebl I 6.2.1, the unshifted approximation is
-- zero-free. Subtracting the smoothing parameter leaves its derivative unchanged and gives
-- exactly one zero. Both approximations stay within the parameter of the same corner.
private lemma rounded_properties {c : ℝ} (hc : 0 < c) : Differentiable ℝ (rounded c) ∧
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 ∧
    ∀ x, 0 < rounded c x ∧ (rounded c x - c = 0 ↔ x = 0) ∧
      |rounded c x - (|x|)| ≤ c ∧ |(rounded c x - c) - (|x|)| ≤ c := by
  have form x : rounded c x = √(x^2 + c^2) := Complex.norm_add_mul_I x c
  have sq x : (rounded c x)^2 = x^2 + c^2 := by rw [form, Real.sq_sqrt (by positivity)]
  have pos x : 0 < rounded c x := by rw [form]; positivity
  refine ⟨fun x ↦ ?_, not_differentiableAt_abs_zero, fun x ↦ ?_⟩
  · simp_rw [show rounded c = fun x ↦ √(x^2 + c^2) from funext form]
    exact (by fun_prop : DifferentiableAt ℝ (fun x : ℝ ↦ x^2 + c^2) x).sqrt (by positivity)
  · have lo : |x| ≤ rounded c x := by nlinarith [sq x, sq_abs x, pos x, abs_nonneg x, sq_nonneg c]
    have hi := norm_add_le ((x : ℂ)) ((c : ℂ) * Complex.I)
    change rounded c x ≤ _ at hi; simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc] at hi
    refine ⟨pos x, ⟨fun h ↦ ?_, ?_⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · nlinarith [sq x, sq_nonneg x]
    · rintro rfl; simp [form, Real.sqrt_sq hc.le]

-- Lebl, Basic Analysis I, v6.3, §6.2, Exercise 6.2.1, p. 243. On the entire real line,
-- two differentiable sequences approach |x|; one has no zeros, the other has only zero.
example : ∃ F G : ℕ → ℝ → ℝ, (∀ n, Differentiable ℝ (F n) ∧ Differentiable ℝ (G n)) ∧
    TendstoUniformly F abs atTop ∧ TendstoUniformly G abs atTop ∧
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 ∧
    ∀ n x, F n x ≠ 0 ∧ (G n x = 0 ↔ x = 0) := by
  let c (n : ℕ) := 1 / ((n : ℝ) + 1)
  have lim : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H n := rounded_properties (c := c n) (by dsimp [c]; positivity)
  refine ⟨fun n ↦ rounded (c n), fun n x ↦ rounded (c n) x - c n,
    fun n ↦ ⟨(H n).1, (H n).1.sub_const _⟩, ?_, ?_, (H 0).2.1, fun n x ↦
      ⟨((H n).2.2 x).1.ne', ((H n).2.2 x).2.1⟩⟩
  · apply Metric.tendstoUniformly_iff.mpr; intro ε he
    filter_upwards [lim.eventually (eventually_lt_nhds he)] with n hn x
    rw [Real.dist_eq, abs_sub_comm]; exact (((H n).2.2 x).2.2.1).trans_lt hn
  · apply Metric.tendstoUniformly_iff.mpr; intro ε he
    filter_upwards [lim.eventually (eventually_lt_nhds he)] with n hn x
    rw [Real.dist_eq, abs_sub_comm]; exact (((H n).2.2 x).2.2.2).trans_lt hn

-- If K is the entire space, no path obstruction remains. The error at a prescribed zero
-- is nevertheless compulsory and may equal the budget.
example (r : ℝ) (hr : 0 < r) : ∃ g : ℝ → ℝ, Continuous g ∧
    (∀ x, g x = 0 ↔ x ∈ (Set.univ : Set ℝ)) ∧ ∀ x, |g x - r| ≤ r := by
  apply (exact_iff continuous_const isClosed_univ hr).mpr
  exact ⟨fun _ _ ↦ (abs_of_pos hr).le, fun _ _ h ↦ by linarith⟩

end PrescribedZerosTest
