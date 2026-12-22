/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finite differences on the circle

Proof support for Bhattacharya's periodic tiling theorem. An integer sequence in the circle
with a vanishing iterated forward difference and infinitely many zeros has a nonzero period.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

open scoped BigOperators

namespace MathlibExt.PeriodicZ2

private lemma diff_zero_of_initial {A : Type*} [AddCommGroup A] (k : ℕ) (f : ℤ → A)
    (hd : (fwdDiff (1 : ℤ))^[k] f = 0)
    (hv : ∀ n : ℕ, n < k → f n = 0) : f = 0 := by
  induction k generalizing f with
  | zero => simpa using hd
  | succ k ih =>
    have hdd : fwdDiff (1 : ℤ) f = 0 := by
      apply ih
      · simpa only [Function.iterate_succ_apply] using hd
      · intro n hn
        simp only [fwdDiff, ← Int.natCast_add_one, hv (n + 1) (by omega),
          hv n (by omega), sub_self]
    have hp : Function.Periodic f 1 := by
      intro x
      exact sub_eq_zero.mp (congrFun hdd x)
    funext z
    have hz := hp.zsmul_eq z
    have hf0 : f 0 = 0 := hv 0 (Nat.zero_lt_succ k)
    simpa [hf0] using hz

private lemma circle_diff_eval (P : Polynomial ℝ) (k : ℕ) (x : ℤ) :
    (fwdDiff (1 : ℤ))^[k] (fun n : ℤ => ((P.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ))) x =
      ((((fwdDiff (1 : ℝ))^[k] P.eval) (x : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  simp only [fwdDiff_iter_eq_sum_shift]
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_add, Int.cast_natCast]
  change _ = (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [zsmul_eq_mul, QuotientAddGroup.mk'_apply] using
    (AddCircle.coe_zsmul (1 : ℝ)
      (n := ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)))
      (x := P.eval ((x : ℝ) + j))).symm

private lemma circle_polynomial_lift (f : ℤ → AddCircle (1 : ℝ)) (k : ℕ)
    (hd : (fwdDiff (1 : ℤ))^[k] f = 0) :
    ∃ P : Polynomial ℝ, ∀ n : ℤ, ((P.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) = f n := by
  classical
  by_cases hk : k = 0
  · subst k
    have hf : f = 0 := by simpa using hd
    exact ⟨0, by simp [hf]⟩
  let v : ℕ → ℝ := fun n => n
  have hv : Set.InjOn v (↑(Finset.range k) : Set ℕ) := by
    intro a ha b hb hab
    exact Nat.cast_injective hab
  have hlift (n : ℕ) : ∃ a : ℝ, (a : AddCircle (1 : ℝ)) = f n :=
    QuotientAddGroup.mk_surjective (f n)
  choose a ha using hlift
  let P := Lagrange.interpolate (Finset.range k) v a
  have hdeg : P.degree < k := by
    simpa only [Finset.card_range] using Lagrange.degree_interpolate_lt a hv
  have hPd : (fwdDiff (1 : ℝ))^[k] P.eval = 0 := by
    by_cases hP : P = 0
    · simp only [hP, Polynomial.eval_zero]
      have he : (fun _ : ℝ => (0 : ℝ)) = (0 : ℝ → ℝ) := rfl
      rw [he]
      simpa only [fwdDiff_aux.coe_fwdDiffₗ_pow] using
        (fwdDiff_aux.fwdDiffₗ ℝ ℝ 1 ^ k).map_zero
    · exact P.fwdDiff_iter_eq_zero_of_degree_lt
        ((Polynomial.natDegree_lt_iff_degree_lt hP).mpr hdeg)
  let d : ℤ → AddCircle (1 : ℝ) := fun n => f n - ((P.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ))
  have hdd : (fwdDiff (1 : ℤ))^[k] d = 0 := by
    change (fwdDiff (1 : ℤ))^[k]
      (f - (fun n : ℤ => ((P.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ)))) = 0
    rw [← fwdDiff_aux.coe_fwdDiffₗ_pow, map_sub]
    simp only [fwdDiff_aux.coe_fwdDiffₗ_pow]
    rw [hd]
    have hPdc : (fwdDiff (1 : ℤ))^[k]
        (fun n : ℤ => ((P.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ))) = 0 := by
      funext n
      rw [circle_diff_eval, hPd]
      rfl
    rw [hPdc, sub_self]
  have hdz : d = 0 := by
    apply diff_zero_of_initial k d hdd
    intro n hn
    dsimp [d]
    have he : P.eval (n : ℝ) = a n :=
      Lagrange.eval_interpolate_at_node a hv (Finset.mem_range.mpr hn)
    simp only [Int.cast_natCast, he, ha, sub_self]
  refine ⟨P, fun n => ?_⟩
  exact (sub_eq_zero.mp (congrFun hdz n)).symm

private lemma rational_polynomial_of_infinite_integral (P : Polynomial ℝ)
    (hP : {n : ℤ | ∃ a : ℤ, P.eval (n : ℝ) = (a : ℝ)}.Infinite) :
    ∃ Q : Polynomial ℚ, Q.map (algebraMap ℚ ℝ) = P := by
  classical
  obtain ⟨s, hs, hcard⟩ := hP.exists_subset_card_eq (P.natDegree + 1)
  have he (n : s) : ∃ a : ℤ, P.eval ((n : ℤ) : ℝ) = (a : ℝ) := hs n.2
  choose a ha using he
  let a' : ℤ → ℚ := fun n => if hn : n ∈ s then a ⟨n, hn⟩ else 0
  let Q := Lagrange.interpolate s (fun n : ℤ => (n : ℚ)) a'
  refine ⟨Q, ?_⟩
  have hvq : Set.InjOn (fun n : ℤ => (n : ℚ)) (s : Set ℤ) := by
    intro n hn m hm hnm
    exact Int.cast_injective hnm
  have hvr : Set.InjOn (fun n : ℤ => (n : ℝ)) (s : Set ℤ) := by
    intro n hn m hm hnm
    exact Int.cast_injective hnm
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq s hvr
  · rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    exact Lagrange.degree_interpolate_lt a' hvq
  · rw [hcard]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  · intro n hn
    change Polynomial.eval (algebraMap ℚ ℝ (n : ℚ)) (Q.map (algebraMap ℚ ℝ)) = _
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply,
      Lagrange.eval_interpolate_at_node a' hvq hn]
    dsimp [a']
    rw [dite_eq_left hn]
    simpa using (ha ⟨n, hn⟩).symm

private lemma finite_range_rational_circle (Q : Polynomial ℚ) :
    (Set.range (fun n : ℤ =>
      (((Q.eval (n : ℚ) : ℚ) : ℝ) : AddCircle (1 : ℝ)))).Finite := by
  obtain ⟨b, hb, he⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors ℤ) Q
  have hb0 : b ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b, hb⟩
  apply (AddCircle.finite_torsion (1 : ℝ) (Int.natAbs_pos.mpr hb0)).subset
  rintro _ ⟨n, rfl⟩
  apply natAbs_nsmul_eq_zero.mpr
  have hval := congrArg (Polynomial.eval (n : ℚ)) he
  rw [Polynomial.eval_map, Polynomial.eval_smul, zsmul_eq_mul] at hval
  have hev : Polynomial.eval₂ (algebraMap ℤ ℚ) (n : ℚ)
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) Q) =
      (((IsLocalization.integerNormalization (nonZeroDivisors ℤ) Q).eval n : ℤ) : ℚ) := by
    simp
  rw [hev] at hval
  rw [← AddCircle.coe_zsmul]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  refine ⟨(IsLocalization.integerNormalization (nonZeroDivisors ℤ) Q).eval n, ?_⟩
  simpa only [zsmul_eq_mul, mul_one, Rat.cast_intCast, Rat.cast_mul] using
    congrArg (fun x : ℚ => (x : ℝ)) hval

private lemma diff_periodic_of_finite_range {A : Type*} [AddCommGroup A]
    (f : ℤ → A) (k : ℕ) (hd : (fwdDiff (1 : ℤ))^[k] f = 0)
    (hf : (Set.range f).Finite) : ∃ t : ℤ, t ≠ 0 ∧ Function.Periodic f t := by
  classical
  let : Finite (Set.range f) := hf.to_subtype
  let state : ℤ → Fin k → Set.range f := fun n j => ⟨f (n + j), n + j, rfl⟩
  obtain ⟨a, b, hab, hs⟩ := Finite.exists_ne_map_eq_of_infinite state
  have he : (fun n : ℤ => f (n + a) - f (n + b)) = 0 := by
    apply diff_zero_of_initial k
    · funext n
      rw [fwdDiff_iter_eq_sum_shift]
      simp only [smul_sub, Finset.sum_sub_distrib]
      change (∑ j ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • f (n + j • (1 : ℤ) + a)) -
        (∑ j ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • f (n + j • (1 : ℤ) + b)) = 0
      simp_rw [add_right_comm n _ a, add_right_comm n _ b,
        ← fwdDiff_iter_eq_sum_shift, hd, Pi.zero_apply, sub_self]
    · intro n hn
      have hh := congrArg Subtype.val (congrFun hs ⟨n, hn⟩)
      exact sub_eq_zero.mpr (by simpa [state, add_comm] using hh)
  refine ⟨a - b, sub_ne_zero.mpr hab, fun x => ?_⟩
  have h := sub_eq_zero.mp (congrFun he (x - b))
  simpa [sub_add_cancel, sub_add_eq_add_sub, add_sub_assoc] using h

/-- A circle-valued sequence with vanishing higher differences and infinitely many zeros is periodic. -/
private lemma circle_diff_periodic_of_infinite_zeros (f : ℤ → AddCircle (1 : ℝ)) (k : ℕ)
    (hd : (fwdDiff (1 : ℤ))^[k] f = 0) (hz : {n : ℤ | f n = 0}.Infinite) :
    ∃ t : ℤ, t ≠ 0 ∧ Function.Periodic f t := by
  obtain ⟨P, hP⟩ := circle_polynomial_lift f k hd
  have hpz : {n : ℤ | ∃ a : ℤ, P.eval (n : ℝ) = (a : ℝ)}.Infinite := by
    apply hz.mono
    intro n hn
    have hh : ((P.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := (hP n).trans hn
    obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hh
    exact ⟨a, by simpa only [zsmul_eq_mul, mul_one] using ha.symm⟩
  obtain ⟨Q, hQ⟩ := rational_polynomial_of_infinite_integral P hpz
  apply diff_periodic_of_finite_range f k hd
  have he : f = fun n : ℤ => (((Q.eval (n : ℚ) : ℚ) : ℝ) : AddCircle (1 : ℝ)) := by
    funext n
    rw [← hP n, ← hQ, Polynomial.eval_map]
    congr 1
    simp
  rw [he]
  exact finite_range_rational_circle Q

end MathlibExt.PeriodicZ2
