/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.InfiniteWord.ThueMorse
import MathlibExt.Combinatorics.Words.PansiotFactorComplexity
import MathlibExt.Dynamics.EventuallyPeriodicSequence
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Thue–Morse witnesses for the quasi-uniform case

The powers of the substitution give the successive prefixes of the nonperiodic word,
not just words with the right lengths.
-/

public section

namespace MetaMathlibExt

private def tmPrefix (n : ℕ) := List.ofFn fun i : Fin n => thueMorse i

private lemma tmPrefix_succ (n : ℕ) : tmPrefix (n + 1) = tmPrefix n ++ [thueMorse n] := by
  unfold tmPrefix
  simp only [List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]

private lemma tmPrefix_step (n : ℕ) :
    (tmPrefix n).flatMap thueMorseSubstitution = tmPrefix (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : thueMorseSubstitution (thueMorse n) = [thueMorse (2 * n), thueMorse (2 * n + 1)] := by
      rw [thueMorse_double, thueMorse_double_add_one]
      cases thueMorse n <;> rfl
    rw [tmPrefix_succ, List.flatMap_append, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      tmPrefix_succ, tmPrefix_succ (2 * n)]
    simp [hs, List.append_assoc]

private lemma thueMorse_prefix_iterate (k : ℕ) :
    (fun s : List Bool => s.flatMap thueMorseSubstitution)^[k] [false] = tmPrefix (2 ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, tmPrefix_step, pow_succ, Nat.mul_comm]

private lemma thueMorse_no_period : ¬ IsEventuallyPeriodic thueMorse := by
  rintro ⟨p, N, hp, h⟩
  induction p using Nat.strong_induction_on generalizing N with
  | ind p ih =>
    by_cases he : p % 2 = 0
    · refine ih (p / 2) (by omega) N (by omega) (fun n hn => ?_)
      have h2 := h (2 * n) (by omega)
      rw [show 2 * n + p = 2 * (n + p / 2) by omega, thueMorse_double, thueMorse_double] at h2
      exact h2
    · have h1 := h (4 * N + 1) (by omega)
      have h2 := h (4 * N + 2) (by omega)
      let m := 2 * N + (p + 1) / 2
      have hm : 4 * N + 1 + p = 2 * m := by dsimp [m]; omega
      have hm' : 4 * N + 2 + p = 2 * m + 1 := by omega
      rw [hm, thueMorse_double, show 4 * N + 1 = 2 * (2 * N) + 1 by omega,
        thueMorse_double_add_one, thueMorse_double] at h1
      rw [hm', thueMorse_double_add_one, show 4 * N + 2 = 2 * (2 * N + 1) by omega,
        thueMorse_double, thueMorse_double_add_one] at h2
      cases thueMorse m <;> cases thueMorse N <;> simp_all

private lemma tm_length (k : ℕ) (x : Bool) :
    ((fun s : List Bool => s.flatMap thueMorseSubstitution)^[k] [x]).length = 2 ^ k := by
  have he (s : List Bool) : (s.flatMap thueMorseSubstitution).length = 2 * s.length := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ]
      have h : (thueMorseSubstitution b).length = 2 := by cases b <;> rfl
      omega
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', he, ih, pow_succ']

example : Asymptotics.IsBigO Filter.atTop (fun n => (wordFactorComplexity thueMorse n : ℝ))
    (fun n : ℕ => (n : ℝ)) := by
  have growth : Filter.Tendsto (fun k : ℕ => (2:ℕ)^k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have ne (x : Bool) : thueMorseSubstitution x ≠ [] := by cases x <;> decide
  have occ (x : Bool) : ∃ i, thueMorse i = x := by
    cases x with
    | false => exact ⟨0, rfl⟩
    | true => exact ⟨1, rfl⟩
  have allCases := pansiot_factor_complexity_classification thueMorseSubstitution false thueMorse ne
    ⟨fun k => (thueMorse_prefix_iterate k).trans (congrArg tmPrefix (tm_length k false).symm),
      by simpa only [tm_length] using growth⟩ occ thueMorse_no_period
  apply allCases.1
  constructor
  · rintro x ⟨C, h⟩
    obtain ⟨k, hk⟩ := (growth.eventually_gt_atTop C).exists
    exact (not_le.mpr hk) (by simpa only [tm_length] using h k)
  · refine ⟨2, by norm_num, fun x => ?_⟩
    change Asymptotics.IsTheta Filter.atTop (fun k => (((fun s : List Bool =>
      s.flatMap thueMorseSubstitution)^[k] [x]).length : ℝ)) (fun k : ℕ => (2:ℝ)^k)
    simp only [tm_length, Nat.cast_pow, Nat.cast_ofNat]
    exact ⟨Asymptotics.isBigO_refl .., Asymptotics.isBigO_refl ..⟩

end MetaMathlibExt
