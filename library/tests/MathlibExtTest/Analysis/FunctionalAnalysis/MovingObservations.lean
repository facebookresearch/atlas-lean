/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.MovingObservations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UrysohnsLemma

open Set Filter Function Metric MathlibExt.MovingObservations
open scoped Topology

namespace MovingObservationsTest

noncomputable section

private abbrev I := Icc (0 : ℝ) 1
private def left : I := ⟨0, by simp⟩
private def z (n : ℕ) : I := ⟨1/(n+1), by
  constructor; · positivity
  apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
private lemma inj : Injective z := StrictAnti.injective <| strictAnti_nat_of_succ_lt fun n ↦ by
  change 1 / ((n+1 : ℕ) + 1 : ℝ) < 1 / (n + 1 : ℝ)
  apply one_div_lt_one_div_of_lt (by positivity); push_cast; linarith
private lemma escapes {X : Type*} (x : ℕ → X) (hi : Injective x) (s : Finset X) :
    ∀ᶠ n in atTop, x n ∉ s := by
  rw [← Nat.cofinite_eq_atTop]; exact hi.tendsto_cofinite s.finite_toSet.compl_mem_cofinite

-- Even weights tending to zero arbitrarily fast cannot make infinitely many distinct
-- sites harmless, unless the weights eventually vanish. No common input norm is imposed.
example (w : ℕ → ℝ) : (∀ f : ℕ → C(I, ℝ), (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
    Tendsto (fun n ↦ w n * f n (z n)) atTop (𝓝 0)) ↔ ∀ᶠ n in atTop, w n = 0 := by
  rw [weighted_sample_iff]; constructor
  · rintro ⟨s, M, tail⟩; filter_upwards [tail, escapes z inj s] with n hn out
    exact not_not.mp (fun nz ↦ out (hn.2 nz))
  · intro zero; refine ⟨∅, 0, ?_⟩; filter_upwards [zero] with n hn; simp [hn]

-- If the input functions do have a common supremum bound, a vanishing weight suffices
-- for arbitrary moving sites, without even assuming pointwise convergence.
example (x : ℕ → I) (f : ℕ → C(I, ℝ)) (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝 0))
    (M : ℝ) (bounded : ∀ n y, |f n y| ≤ M) : Tendsto (fun n ↦ w n * f n (x n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun n ↦ |w n| * M)
  · intro n; rw [Real.norm_eq_abs, abs_mul]; gcongr; exact bounded n _
  · simpa using hw.abs.mul_const M

-- Sites can escape on all odd steps if the weights there are exactly zero.
example (f : ℕ → C(I, ℝ)) (hf : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (if Even n then (1 : ℝ) else 0) * f n (if Even n then left else z n))
      atTop (𝓝 0) := by
  apply ((weighted_sample_iff (fun n ↦ if Even n then left else z n)
    (fun n ↦ if Even n then (1 : ℝ) else 0)).mpr ?_) f hf
  exact ⟨{left}, 1, Eventually.of_forall fun n ↦ by by_cases h : Even n <;> simp [h]⟩

-- One fixed site is not enough if the weights are unbounded there.
example : ¬ (∀ f : ℕ → C(I, ℝ), (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
    Tendsto (fun n : ℕ ↦ (n : ℝ) * f n left) atTop (𝓝 0)) := by
  rw [weighted_sample_iff]; rintro ⟨_, M, tail⟩; obtain ⟨k, hk⟩ := exists_nat_gt M
  obtain ⟨n, hn, kn⟩ := (tail.and (eventually_ge_atTop k)).exists
  have le : (k : ℝ) ≤ n := by exact_mod_cast kn
  linarith [hn.1, le_abs_self (n : ℝ)]

-- A single fixed sample with bounded vector coefficients works, whether or not the
-- vectors converge. Changing any finite prefix of the linear observations is immaterial.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℕ → E) (M : ℝ)
    (bd : ∀ n, ‖v n‖ ≤ M) (T : ℕ → C(I, ℝ) →ₗ[ℝ] E) (N : ℕ)
    (tail : ∀ n ≥ N, ∀ f : C(I, ℝ), T n f = f left • v n) :
    ∀ f : ℕ → C(I, ℝ), (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
      Tendsto (fun n ↦ T n (f n)) atTop (𝓝 0) := by
  apply (pointwise_test_iff T).mpr
  refine ⟨{left}, fun n _ ↦ v n, M, (norm_nonneg _).trans (bd 0), ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ⟨fun _ ↦ bd n, fun f ↦ by simpa using tail n hn f⟩

-- For the identity observation on an infinite compact metric space, pointwise-null inputs
-- need not be norm-null: one finite set of evaluations cannot determine a continuous function.
example {X : Type*} [MetricSpace X] [CompactSpace X] [Infinite X] :
    ¬ ∀ f : ℕ → C(X, ℝ), (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
      Tendsto f atTop (𝓝 0) := by
  classical
  intro h
  let T (_ : ℕ) : C(X, ℝ) →ₗ[ℝ] C(X, ℝ) := LinearMap.id
  have good := fun (f : ℕ → C(X, ℝ)) (hf : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ↦
    (show Tendsto (fun n ↦ T n (f n)) atTop (𝓝 0) from h f hf)
  obtain ⟨s, v, M, _, tail⟩ := (pointwise_test_iff (X := X) (E := C(X, ℝ)) T).mp good
  obtain ⟨n, _, row⟩ := tail.exists
  obtain ⟨x, hx⟩ := s.exists_notMem
  obtain ⟨g, gz, go, _⟩ := exists_continuous_zero_one_of_isClosed s.finite_toSet.isClosed
    (isClosed_singleton (x := x)) (disjoint_singleton_right.mpr hx)
  have z (i : s) : g i = 0 := gz i.property
  have eq := row g
  change g = ∑ i : s, g i • v n i at eq
  simp only [z, zero_smul, Finset.sum_const_zero] at eq
  have one := go (mem_singleton x)
  rw [eq] at one
  exact zero_ne_one one

private def obs (n : ℕ) : C(I, ℝ) →ₗ[ℝ] ℝ := (ContinuousMap.evalCLM ℝ (z n)).toLinearMap
private lemma no_formula : ¬ HasFiniteSampling obs := by
  intro formula; have good := (pointwise_test_iff obs).mpr formula
  have test : ∀ f : ℕ → C(I, ℝ), (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
      Tendsto (fun n ↦ (1 : ℝ) * f n (z n)) atTop (𝓝 0) := fun f h ↦ by simpa [obs] using good f h
  obtain ⟨s, _, tail⟩ := (weighted_sample_iff z (fun _ ↦ 1)).mp test
  obtain ⟨n, hn, out⟩ := (tail.and (escapes z inj s)).exists; exact out (hn.2 one_ne_zero)

-- Lebl, Basic Analysis I, v6.3, §6.1, Exercise 6.1.10, p. 233. Localized tests for
-- evaluation at 1/(n+1) give continuous pointwise-null peaks of height one at distinct
-- points, without uniform convergence. The prescribed index cutoffs can be arbitrary.
example (L : ℕ → ℕ) : ∃ (φ : ℕ → ℕ) (f : ℕ → C(I, ℝ)), StrictMono φ ∧ Injective (z ∘ φ) ∧
    (∀ j, L j ≤ φ j ∧ f j (z (φ j)) = 1) ∧ (∀ x, Tendsto (fun j ↦ f j x) atTop (𝓝 0)) ∧
    ¬ TendstoUniformly (fun j x ↦ f j x) 0 atTop := by
  let t (j : ℕ) : ℝ := 1/(j+1)
  have ht j : 0 < t j := by dsimp [t]; positivity
  have lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨a, found⟩ := local_witness obs no_formula
  obtain ⟨φ, g, mono, prop⟩ := found t t ht ht L
  let f (j : ℕ) : C(I, ℝ) := ⟨fun x ↦ |g j x|, (g j).continuous.abs⟩
  have peak j : f j (z (φ j)) = 1 := (prop j).2.2.2
  refine ⟨φ, f, mono, inj.comp mono.injective, fun j ↦ ⟨(prop j).1, peak j⟩, ?_, ?_⟩
  · intro x; by_cases e : x = a
    · subst x; exact squeeze_zero (fun j ↦ abs_nonneg _) (fun j ↦ (prop j).2.2.1.le) lim
    · apply tendsto_const_nhds.congr'
      filter_upwards [lim.eventually_lt_const (dist_pos.mpr e)] with j hj
      have gz : g j x = 0 := notMem_support.mp fun hx ↦ hj.not_ge (mem_ball.mp ((prop j).2.1 hx)).le
      simp [f, gz]
  · intro hu; obtain ⟨j, small⟩ := (Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one).exists
    have contra := small (z (φ j)); norm_num [peak] at contra

end

end MovingObservationsTest
