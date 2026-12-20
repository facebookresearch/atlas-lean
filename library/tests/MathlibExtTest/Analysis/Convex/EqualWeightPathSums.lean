/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.EqualWeightPathSums
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases

open Set Filter Metric MathlibExt.PathSampling
open scoped Topology NNReal

namespace PathSamplingTest

-- A grid point gives the exact chord value, even for a discontinuous path.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ → E) {n k : ℕ}
    (hn : n ≠ 0) (hk : k ≤ n) :
    sweptMean p n (k / (n : ℝ)) = p 0 + (k / (n : ℝ)) • (p 1 - p 0) := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hs : (k : ℝ)/n ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one pos).mpr (Nat.cast_le.mpr hk)⟩
  have eq := sweptMean_sub_chord p hn hs
  have u : (n:ℝ) * (k / (n:ℝ)) = k := by field_simp
  apply sub_eq_zero.mp; simpa [u] using eq

-- Every sample count attains the full 1/n error scale for the same quadratic arch.
example {n : ℕ} (hn : 0 < n) :
    sweptMean (fun t : ℝ ↦ t*(1-t)) n (1 / (2*(n:ℝ))) = 1 / (4*n) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 / (2*(n:ℝ)) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr; linarith
  have e := sweptMean_sub_chord (fun t : ℝ ↦ t*(1-t)) hn.ne' hs
  have u : (n:ℝ)*(1/(2*(n:ℝ))) = 1/2 := by field_simp
  rw [u, Nat.floor_eq_zero.mpr (by norm_num : (1/2 : ℝ) < 1)] at e
  simp only [Nat.cast_zero, sub_zero, zero_mul, mul_zero, sub_self, add_zero, smul_eq_mul] at e
  rw [e]; ring

private abbrev Plane := Fin 2 → ℝ
private def bent (i : Fin 2) (t : ℝ) : Plane := fun j ↦ if i = j then t else t*(1-t)
private lemma bent_cont i : ContinuousOn (bent i) (Icc 0 1) := by
  apply Continuous.continuousOn; apply continuous_pi; intro j
  by_cases h : i = j <;> simp [bent, h] <;> fun_prop
private lemma bent_zero i : bent i 0 = 0 := by ext j; simp [bent]
private lemma basis_eq (z : Plane) : (ContinuousLinearEquiv.refl ℝ Plane) z =
    ∑ i, z i • (bent i 1 - bent i 0) := by
  ext j; fin_cases j <;> simp [Pi.smul_apply, Pi.sub_apply, bent]

-- Two bent axes, sampled respectively twice and three times. Their off-diagonal errors
-- cost different margins: 1/12 in the first coordinate and 1/8 in the second.
example (v : Plane) (hx : v 0 ∈ Icc (1/12) (11/12)) (hy : v 1 ∈ Icc (1/8) (7/8)) :
    ∃ s t : ℝ, s ∈ Icc 0 1 ∧ t ∈ Icc 0 1 ∧ sweptMean (bent 0) 2 s + sweptMean (bent 1) 3 t = v := by
  let N (i : Fin 2) : ℕ := if i = 0 then 2 else 3
  let C (i j : Fin 2) : ℝ := if i = j then 0 else 1/4
  obtain ⟨s, hs, eq⟩ := realize_interior bent bent_cont (.refl ℝ Plane) basis_eq N
    (fun i ↦ by dsimp [N]; split_ifs <;> decide) C (by
      intro i t ht j; by_cases h : i = j
      · simp [bent, C, h]
      · have ht' : 0 ≤ t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
        simp [bent, C, h, abs_of_nonneg ht']; nlinarith [sq_nonneg (t-1/2)]) v (by
      intro j; fin_cases j <;> norm_num [Fin.sum_univ_two, N, C] <;> first | exact hx | exact hy)
  refine ⟨s 0, s 1, hs 0, hs 1, ?_⟩
  simpa [Fin.sum_univ_two, N, bent_zero] using eq

-- The whole *closed* chord box need not be attainable. With one arbitrary sample on
-- each of these paths, the midpoint of its bottom edge is impossible.
example : ¬ ∃ s t : ℝ, s ∈ Icc 0 1 ∧ t ∈ Icc 0 1 ∧
    bent 0 s + bent 1 t = (fun j : Fin 2 ↦ if j = 0 then 1/2 else 0) := by
  rintro ⟨s, t, hs, ht, eq⟩
  have x := congrFun eq 0; have y := congrFun eq 1
  norm_num [bent] at x y
  have nonneg : 0 ≤ s*(1-s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have tz : t = 0 := by linarith [ht.1]
  subst t; simp at x y; rcases y with z | z <;> linarith

-- One threshold is uniform over targets and independent sample counts; in particular
-- a linearly growing count can be paired with a quadratically growing one.
example : ∀ᶠ k : ℕ in atTop, ∀ v : Plane, (∀ i, v i ∈ Icc (1/9) (8/9)) →
    ∃ s t : ℝ, sweptMean (bent 0) (k+1) s + sweptMean (bent 1) (k*k+1) t = v := by
  obtain ⟨N, _, go⟩ := uniform_threshold bent bent_cont (.refl ℝ Plane) basis_eq
    (by norm_num : (0:ℝ) < 1/9)
  filter_upwards [eventually_ge_atTop N] with k hk v hv
  let counts (i : Fin 2) := if i = 0 then k+1 else k*k+1
  obtain ⟨s, _, eq⟩ := go counts (fun i ↦ by
    dsimp [counts]; split_ifs <;> nlinarith [Nat.le_mul_self k]) v (fun j ↦ by
      rw [show (1:ℝ) - 1/9 = 8/9 by norm_num]; exact hv j)
  exact ⟨s 0, s 1, by simpa [Fin.sum_univ_two, counts, bent_zero] using eq⟩

-- Lebl, Basic Analysis II, v6.3, §11.1, Exercise 11.1.8(b), p. 143. Apply the complex
-- mean value inequality to the departure from the chord, from each endpoint. A bound M
-- on the derivative departure gives uniform sampling error at most M/(2n).
example (p dp : ℝ → ℂ) (hc : ContinuousOn p (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt p (dp x) x) (M : ℝ≥0)
    (hb : ∀ x ∈ Ioo (0:ℝ) 1, ‖dp x - (p 1-p 0)‖ ≤ M) {n : ℕ} (hn : n ≠ 0)
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    ‖sweptMean p n s - (p 0 + s • (p 1 - p 0))‖ ≤ (M : ℝ) / (2*n) := by
  let d := p 1 - p 0
  let g (x : ℝ) := p x - (p 0 + x • d)
  have hg : ContinuousOn g (Icc 0 1) := hc.sub
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have derivG x (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt g (dp x-d) x := by
    simpa only [g, id_eq, one_smul] using
      (hd x hx).fun_sub (((hasDerivAt_id x).smul_const d).const_add (p 0))
  have lip : LipschitzOnWith M g (Ioo (0:ℝ) 1) :=
    (convex_Ioo (𝕜 := ℝ) ..).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx ↦ (derivG x hx).differentiableAt) (fun x hx ↦ by
        change ‖deriv g x‖ ≤ (M:ℝ); rw [(derivG x hx).deriv]; exact hb x hx)
  have cl : closure (Ioo (0:ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  have closedLip : LipschitzOnWith M g (Icc 0 1) := cl ▸ lip.closure (by rwa [cl])
  let u := (n:ℝ)*s
  let q := u - (⌊u⌋₊ : ℝ)
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) hs.1
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le hu), by
    dsimp [q]; linarith [Nat.lt_floor_add_one u]⟩
  have g0 : g 0 = 0 := by simp [g]
  have g1 : g 1 = 0 := by simp [g, d]
  have lo := closedLip.dist_le_mul q hq 0 (by norm_num)
  have hi := closedLip.dist_le_mul q hq 1 (by norm_num)
  rw [g0, dist_zero_right, Real.dist_eq, sub_zero, abs_of_nonneg hq.1] at lo
  rw [g1, dist_zero_right, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hq.2)] at hi
  have half : ‖g q‖ ≤ (M:ℝ)/2 := by linarith
  rw [sweptMean_sub_chord _ hn hs, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (n:ℝ)⁻¹ * ((M:ℝ)/2) := mul_le_mul_of_nonneg_left half (by positivity)
       _ = _ := by ring

end PathSamplingTest
