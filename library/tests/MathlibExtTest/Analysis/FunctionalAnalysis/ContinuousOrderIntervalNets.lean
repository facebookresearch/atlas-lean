/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.ContinuousOrderIntervalNets
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.Nat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Constant and decaying envelopes, the critical radius, and missing a point sample -/

open Set Metric ContinuousMap Filter Topology
open scoped OnePoint

namespace ContinuousOrderIntervalNetsTest

private abbrev J := Icc (0 : ℝ) 1

private theorem ball_eq : closedBall (0 : C(J, ℝ)) 1 = Icc (-(1 : C(J, ℝ))) 1 := by
  ext f
  rw [mem_closedBall, dist_zero_right, f.norm_le zero_le_one]
  constructor
  · intro h; exact ⟨fun t ↦ (abs_le.mp (h t)).1, fun t ↦ (abs_le.mp (h t)).2⟩
  · intro h t; exact abs_le.mpr ⟨h.1 t, h.2 t⟩

private theorem radius_test {r : ℝ} (hr : 0 < r) :
    (∃ A : Set C(J, ℝ), A.Finite ∧ closedBall (0 : C(J, ℝ)) 1 ⊆ ⋃ g ∈ A, closedBall g r) ↔
      1 ≤ r := by
  rw [ball_eq, finite_closedBall_cover_orderInterval_iff 1 (fun _ ↦ zero_le_one) hr]
  change { _x : J | r < 1 }.Finite ↔ _
  let : Infinite J := (Icc_infinite (by norm_num : (0 : ℝ) < 1)).to_subtype
  by_cases h : r < 1
  · simpa [h, h.not_ge] using (infinite_univ : (univ : Set J).Infinite)
  · simp [h, le_of_not_gt h]

-- Jiří Lebl, Basic Analysis I, v6.3, §7.4, Exercise 7.4.8, p. 286, https://www.jirka.org/ra/.
-- The supremum metric is from Example 7.1.8. Instead of the suggested separated sequence,
-- a finite covering obstruction at radius 1/2 proves noncompactness.
example : IsClosed (closedBall (0 : C(J, ℝ)) 1) ∧ Bornology.IsBounded (closedBall (0 : C(J, ℝ)) 1) ∧
    ¬ IsCompact (closedBall (0 : C(J, ℝ)) 1) := by
  refine ⟨isClosed_closedBall, isBounded_closedBall, fun h ↦ ?_⟩
  obtain ⟨A, hA, hc⟩ := totallyBounded_iff.mp h.totallyBounded (1/2) (by norm_num)
  have hn := radius_test (by norm_num : 0 < (1/2 : ℝ)) |>.mp ⟨A, hA, fun f hf ↦ by
    obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.mp (hc hf)
    exact mem_iUnion₂.mpr ⟨g, hg, (mem_ball.mp hfg).le⟩⟩
  norm_num at hn

-- The unit ball is covered at the critical radius one, even on the infinite interval.
example : ∃ A : Set C(J, ℝ), A.Finite ∧ closedBall (0 : C(J, ℝ)) 1 ⊆ ⋃ g ∈ A, closedBall g 1 :=
  (radius_test zero_lt_one).mpr le_rfl

private noncomputable def decay : C(OnePoint ℕ, ℝ) where
  toFun := OnePoint.rec 0 (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
  continuous_toFun := (OnePoint.continuous_iff_from_nat _).mpr
    tendsto_one_div_add_atTop_nhds_zero_nat

private theorem dec_nonneg (x : OnePoint ℕ) : 0 ≤ decay x := by
  induction x using OnePoint.rec with
  | infty => exact le_rfl
  | coe n => change 0 ≤ 1 / ((n : ℝ) + 1); positivity

private theorem dec_pos (n : ℕ) : 0 < decay (n : OnePoint ℕ) := by
  change 0 < 1 / ((n : ℝ) + 1); positivity

-- Compact even with infinitely many nonzero coordinates: the values 1/(n+1) vanish at infinity.
example : IsCompact (Icc (-decay) decay) ∧ {x | 0 < decay x}.Infinite := by
  constructor
  · apply (isCompact_orderInterval_iff_vanish_nonisolated decay dec_nonneg).mpr
    intro x; induction x using OnePoint.rec with
    | infty => exact fun _ ↦ rfl
    | coe n =>
      intro h
      have hop := OnePoint.isOpenEmbedding_coe.isOpenMap {n} (isOpen_discrete _)
      exact (h (by simpa using hop)).elim
  · apply (infinite_range_of_injective (OnePoint.coe_injective (X := ℕ))).mono
    rintro _ ⟨n, rfl⟩; exact dec_pos n

private noncomputable abbrev raised := (1 : C(OnePoint ℕ, ℝ)) + decay

-- Unlike the constant envelope, the raised envelope admits finite covers at every radius
-- greater than one, but none at radius one itself.
example {r : ℝ} (hr : 0 < r) :
    (∃ A : Set C(OnePoint ℕ, ℝ), A.Finite ∧ Icc (-raised) raised ⊆ ⋃ g ∈ A, closedBall g r) ↔
      1 < r := by
  have hpos (x : OnePoint ℕ) : 0 ≤ raised x := add_nonneg zero_le_one (dec_nonneg x)
  rw [finite_closedBall_cover_orderInterval_iff _ hpos hr]
  constructor
  · intro hF
    by_contra! h
    apply (infinite_range_of_injective (OnePoint.coe_injective (X := ℕ))).not_finite
    apply hF.subset
    rintro _ ⟨n, rfl⟩
    change r < 1 + decay (n : OnePoint ℕ); linarith [dec_pos n]
  · intro h
    have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
      (show 0 < r - 1 by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    apply ((finite_Iio N).image (OnePoint.some : ℕ → OnePoint ℕ)).subset
    intro x; induction x using OnePoint.rec with
    | infty => intro hx; change r < 1 + 0 at hx; linarith
    | coe n =>
      intro hx
      refine ⟨n, ?_, rfl⟩
      change n < N
      change r < 1 + 1 / ((n : ℝ) + 1) at hx
      by_contra! hn
      linarith [hN n hn]

-- Sampling the peak at index zero suffices for error 1/2. Missing it cannot suffice, even
-- for an unrestricted nonlinear recovery rule.
example {T : Set (OnePoint ℕ)} (hT : T.Finite) :
    (∃ R : (T → ℝ) → C(OnePoint ℕ, ℝ), ∀ f ∈ Icc (-decay) decay,
      dist f (R (fun t ↦ f t)) ≤ 1 / 2) ↔ ((0 : ℕ) : OnePoint ℕ) ∈ T := by
  rw [exists_orderInterval_recovery_iff decay dec_nonneg hT (by norm_num)]
  constructor
  · intro h; exact h (by change (1/2 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1); norm_num)
  · intro h x; induction x using OnePoint.rec with
    | infty => intro hx; change (1/2 : ℝ) < 0 at hx; norm_num at hx
    | coe n =>
      intro hx; change (1/2 : ℝ) < 1 / ((n : ℝ) + 1) at hx
      rw [lt_div_iff₀ (by positivity)] at hx
      obtain rfl : n = 0 := by exact_mod_cast (show (n : ℝ) = 0 by
        by_contra hn; have h₁ : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hn)
        linarith [show (1 : ℝ) ≤ n by exact_mod_cast h₁])
      exact h

-- At zero radius the two questions diverge. A single evaluation exactly recovers every
-- function on a singleton, but finitely many zero-radius balls cannot cover its unit interval.
example : (∃ R : (↥(univ : Set Unit) → ℝ) → C(Unit, ℝ), ∀ f ∈ Icc (-(1 : C(Unit, ℝ))) 1,
      dist f (R (fun t ↦ f t)) ≤ 0) ∧
    ¬ ∃ A : Set C(Unit, ℝ), A.Finite ∧ Icc (-(1 : C(Unit, ℝ))) 1 ⊆ ⋃ g ∈ A, closedBall g 0 := by
  constructor
  · exact (exists_orderInterval_recovery_iff 1 (fun _ ↦ zero_le_one) (toFinite univ) le_rfl).mpr
      (subset_univ _)
  · rintro ⟨A, hA, hc⟩
    apply (Icc_infinite (by norm_num : (-1 : ℝ) < 1)).not_finite
    apply (hA.image (fun g ↦ g ())).subset
    intro y hy
    let f := const Unit y
    have hf : f ∈ Icc (-(1 : C(Unit, ℝ))) 1 := ⟨fun _ ↦ hy.1, fun _ ↦ hy.2⟩
    obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.mp (hc hf)
    have he : f = g := dist_le_zero.mp (mem_closedBall.mp hfg)
    exact ⟨f, he ▸ hg, rfl⟩

end ContinuousOrderIntervalNetsTest
