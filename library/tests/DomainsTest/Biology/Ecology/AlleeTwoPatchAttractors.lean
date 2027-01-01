/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.AlleeTwoPatchAttractors
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests for `Domains.Biology.Ecology.AlleeTwoPatchAttractors`.

* `r = 1/2`, `A = 1`, `K = 2`: the carrying capacity `2` is a fixed point of the local map with
  multiplier `1/2`. For weak coupling there are four distinct linearly stable equilibria with both
  coordinates below `3`, and almost every nonnegative initial state converges to one of them.
* Period two: the continuation of extinction is a fixed point, the other four have period two.
* Period three: weak coupling has infinitely many linearly unstable cycles.
-/

open Filter MeasureTheory Set Topology
open WantedExt.Biology.AlleeTwoPatchAttractorsWanted

namespace DomainsTest.Biology.Ecology.AlleeTwoPatchAttractors

private lemma allee_two : alleeMap (1 / 2) 1 2 2 = 2 := by
  norm_num [alleeMap]

private lemma hasDerivAt_allee_two : HasDerivAt (alleeMap (1 / 2) 1 2) (1 / 2) 2 := by
  have h : HasDerivAt (fun x : ℝ => 1 / 2 * (1 - x / 2) * (x / 1 - 1)) (-1 / 4) 2 := by
    refine ((((hasDerivAt_id (2 : ℝ)).div_const 2).const_sub 1).const_mul (1 / 2)).mul
      (((hasDerivAt_id (2 : ℝ)).div_const 1).sub_const 1) |>.congr_deriv ?_
    norm_num
  refine ((hasDerivAt_id (2 : ℝ)).mul h.exp).congr_deriv ?_
  norm_num

private lemma fixed_representative (j : Fin 4) :
    coupledMap (1 / 2) 1 2 0 (uncoupledRepresentative (1 / 2) 1 2 2 1 j) =
      uncoupledRepresentative (1 / 2) 1 2 2 1 j := by
  fin_cases j <;> simp [coupledMap, uncoupledRepresentative, alleeMap]

private lemma representative_lt (j : Fin 4) :
    (uncoupledRepresentative (1 / 2) 1 2 2 1 j).1 < 3 ∧
      (uncoupledRepresentative (1 / 2) 1 2 2 1 j).2 < 3 := by
  fin_cases j <;> norm_num [uncoupledRepresentative]

private lemma mem_periodicOrbit_of_fixed {G : ℝ × ℝ → ℝ × ℝ} {q z : ℝ × ℝ} (h : G q = q) :
    z ∈ Function.periodicOrbit G q ↔ z = q := by
  have hq : q ∈ Function.periodicPts G := ⟨1, one_pos, h⟩
  rw [Function.mem_periodicOrbit_iff hq]
  constructor
  · rintro ⟨i, rfl⟩
    exact Function.iterate_fixed h i
  · rintro rfl
    exact ⟨0, rfl⟩

/-- With `r = 1/2`, `A = 1` and `K = 2`, weak coupling leaves four distinct linearly stable
equilibria with both coordinates below `3`, and almost every nonnegative state converges to one. -/
example : ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < ε → ∃ q : Fin 4 → ℝ × ℝ,
    Function.Injective q ∧
    (∀ j, coupledMap (1 / 2) 1 2 d (q j) = q j ∧
      IsLinearlyStableCycle (coupledMap (1 / 2) 1 2 d) (q j) ∧ (q j).1 < 3 ∧ (q j).2 < 3) ∧
    ∀ᵐ z ∂(volume.restrict quadrant), ∃ j,
      Tendsto (fun t : ℕ => (coupledMap (1 / 2) 1 2 d)^[t] z) atTop (𝓝 (q j)) := by
  have hper : Function.minimalPeriod (alleeMap (1 / 2) 1 2) 2 = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 allee_two
  have hder : |deriv ((alleeMap (1 / 2) 1 2)^[1]) 2| < 1 := by
    rw [Function.iterate_one, hasDerivAt_allee_two.deriv]
    norm_num [abs_of_pos]
  obtain ⟨-, -, ε, hε, -, q, -, h⟩ := weak_coupling_attractors (1 / 2) 1 2 2 1 (by norm_num)
    one_pos one_lt_two two_pos le_rfl hper hder {z | z.1 < 3 ∧ z.2 < 3}
    (((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)).preimage continuous_subtype_val)
    (fun j z hz => by
      rw [(mem_periodicOrbit_of_fixed (fixed_representative j)).1 hz]
      exact representative_lt j)
  refine ⟨ε, hε, fun d hd0 hd => ⟨q d, ?_, fun j => ?_, ?_⟩⟩
  · exact fun j k hjk => (h d hd0 hd).2.1 (congrArg _ hjk)
  · obtain ⟨h1, h2, h3⟩ := (h d hd0 hd).1 j
    have h4 : coupledMap (1 / 2) 1 2 d (q d j) = q d j :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.1 (by simpa using h1)
    exact ⟨h4, h2, (h3 _ ((mem_periodicOrbit_of_fixed h4).2 rfl)).2⟩
  · filter_upwards [(h d hd0 hd).2.2.1] with z ⟨j, hj⟩
    refine ⟨j, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    have h1 := ((h d hd0 hd).1 j).1
    have h4 : coupledMap (1 / 2) 1 2 d (q d j) = q d j :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.1 (by simpa using h1)
    have h5 : {w | w ∈ Function.periodicOrbit (coupledMap (1 / 2) 1 2 d) (q d j)} = {q d j} :=
      Set.ext fun w => mem_periodicOrbit_of_fixed h4
    simpa only [h5, Metric.infDist_singleton] using hj

/-- For a stable cycle of period two, weak coupling has a stable fixed point and four stable cycles
of period two. -/
example (r A K p : ℝ) (hr : 0 < r) (hA : 0 < A) (hAK : A < K) (hp : 0 < p)
    (hperiod : Function.minimalPeriod (alleeMap r A K) p = 2)
    (hstable : |deriv ((alleeMap r A K)^[2]) p| < 1) :
    ∃ d : ℝ, 0 < d ∧ ∃ q : Fin 5 → ℝ × ℝ,
      Function.Injective (fun j => Function.periodicOrbit (coupledMap r A K d) (q j)) ∧
      (∀ j, IsLinearlyStableCycle (coupledMap r A K d) (q j)) ∧
      Function.minimalPeriod (coupledMap r A K d) (q 0) = 1 ∧
      ∀ j ≠ 0, Function.minimalPeriod (coupledMap r A K d) (q j) = 2 := by
  obtain ⟨-, -, ε, hε, -, q, -, h⟩ := weak_coupling_attractors r A K p 2 hr hA hAK hp one_le_two
    hperiod hstable univ isOpen_univ fun _ _ _ => mem_univ _
  obtain ⟨h1, h2, -⟩ := h (ε / 2) (half_pos hε) (half_lt_self hε)
  refine ⟨ε / 2, half_pos hε, q (ε / 2), h2, fun j => (h1 j).2.1, by simpa using (h1 0).1,
    fun j hj => ?_⟩
  have h3 : j.val ≠ 0 := fun h => hj (Fin.ext h)
  simpa [h3] using (h1 j).1

/-- A stable cycle of period three forces infinitely many unstable cycles at weak coupling. -/
example (r A K p : ℝ) (hr : 0 < r) (hA : 0 < A) (hAK : A < K) (hp : 0 < p)
    (hperiod : Function.minimalPeriod (alleeMap r A K) p = 3)
    (hstable : |deriv ((alleeMap r A K)^[3]) p| < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < ε →
      Set.Infinite {C : Cycle (ℝ × ℝ) | ∃ z ∈ quadrant,
        IsLinearlyUnstableCycle (coupledMap r A K d) z ∧
          C = Function.periodicOrbit (coupledMap r A K d) z} := by
  obtain ⟨-, -, ε, hε, -, q, -, h⟩ := weak_coupling_attractors r A K p 3 hr hA hAK hp (by norm_num)
    hperiod hstable univ isOpen_univ fun _ _ _ => mem_univ _
  refine ⟨ε, hε, fun d hd0 hd => (h d hd0 hd).2.2.2 fun k hk => ?_⟩
  rcases k with _ | k
  · norm_num at hk
  · rw [pow_succ] at hk
    omega

end DomainsTest.Biology.Ecology.AlleeTwoPatchAttractors
