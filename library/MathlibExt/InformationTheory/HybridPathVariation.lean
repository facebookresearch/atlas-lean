/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset

private def path {X : Type*} (W : List X → X → ℝ) (n : ℕ) :=
  Nat.rec (motive := fun k => List X → (Fin k → X) → ℝ) (fun _ _ => 1)
    (fun _ f h x => W h (x 0) * f (x 0 :: h) (Fin.tail x)) n

private lemma norm {X : Type*} [Fintype X] (W : List X → X → ℝ) (wn : ∀ h, ∑ x, W h x = 1)
    (n : ℕ) (h : List X) : ∑ w, path W n h w = 1 := by
  induction n generalizing h with
  | zero => simp [path]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp (path W (n+1) h),Fintype.sum_prod_type]
    change (∑ x,∑ w,W h x*path W n (x::h) w)=1; simp_rw [← mul_sum,ih,mul_one,wn]

/-- **Total variation along an adaptive path is bounded by average conditional errors.**
Two sequential laws on a finite alphabet use rows $K(h,\cdot)$ and $L(h,\cdot)$ after
history $h$. For any horizon, the total variation between their word laws is at most the
sum, over steps, of the row total variations averaged over histories from $K$. Equivalently,
accumulate the current row distance plus the $K$-expectation of the remaining cost. The bound
uses the first law's actual prefix probabilities, not suprema over histories. Zero entries
are allowed in either row, and the initial history can be arbitrary (latest letter first).

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.43(b), displayed hybrid-path inequality, p. 183. The
exercise asks for a sum of conditional total variations averaged under prefix laws. The
finite-kernel recursion for any starting history, with both path laws explicitly normalized, is
proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hybrid_path_variation {X : Type*} [Fintype X] (K L : List X → X → ℝ)
    (k0 : ∀ h x, 0 ≤ K h x) (l0 : ∀ h x, 0 ≤ L h x)
    (kn : ∀ h, ∑ x, K h x = 1) (ln : ∀ h, ∑ x, L h x = 1) (n : ℕ) (h : List X) :
    let P := fun (W : List X → X → ℝ) => Nat.rec (motive := fun k => List X → (Fin k → X) → ℝ)
      (fun _ _ => 1) (fun _ f h x => W h (x 0) * f (x 0 :: h) (Fin.tail x)) n h
    let v := fun h => (∑ x, |K h x - L h x|) / 2
    let cost := Nat.rec (motive := fun _ => List X → ℝ) (fun _ => 0)
      (fun _ f h => v h + ∑ x, K h x * f (x::h)) n h
    (∑ w, P K w) = 1 ∧ (∑ w, P L w) = 1 ∧ (∑ w, |P K w - P L w|) / 2 ≤ cost := by
  intro P v cost; refine ⟨norm K kn n h,norm L ln n h,?_⟩
  let R k := Nat.rec (motive := fun _ => List X → ℝ) (fun _ => 0)
    (fun _ f h => v h+∑ x,K h x*f (x::h)) k
  have pos k h w : 0≤path L k h w := by
    induction k generalizing h with
    | zero => exact zero_le_one
    | succ k ih => exact mul_nonneg (l0 _ _) (ih _ _)
  have bd k h : (∑ w, |path K k h w-path L k h w|) ≤ 2*R k h := by
    induction k generalizing h with
    | zero => simp [path,R]
    | succ k ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (k+1) => X)).sum_comp
        (fun w => |path K (k+1) h w-path L (k+1) h w|), Fintype.sum_prod_type]
      change (∑ x,∑ w, |K h x*path K k (x::h) w-L h x*path L k (x::h) w|) ≤ _
      have step x w : |K h x*path K k (x::h) w-L h x*path L k (x::h) w| ≤
          K h x*|path K k (x::h) w-path L k (x::h) w|+|K h x-L h x| * path L k (x::h) w := by
        rw [show K h x*path K k (x::h) w-L h x*path L k (x::h) w =
          K h x*(path K k (x::h) w-path L k (x::h) w)+(K h x-L h x)*path L k (x::h) w by ring]
        simpa only [abs_mul,abs_of_nonneg (k0 h x),abs_of_nonneg (pos _ _ w)] using
          abs_add_le (K h x*(path K k (x::h) w-path L k (x::h) w))
            ((K h x-L h x)*path L k (x::h) w)
      have row x := sum_le_sum (s := univ) fun w _ => step x w
      simp only [sum_add_distrib,← mul_sum,norm L ln,mul_one] at row
      have tot := sum_le_sum (s := univ) fun x _ =>
        (row x).trans (add_le_add (mul_le_mul_of_nonneg_left (ih (x::h)) (k0 h x))
          (le_refl |K h x-L h x|))
      rw [sum_add_distrib] at tot
      change _ ≤ 2*(v h+∑ x,K h x*R k (x::h))
      dsimp only [v]
      linarith [show (∑ x,K h x*(2*R k (x::h)))=2*∑ x,K h x*R k (x::h) by
        simp_rw [mul_left_comm (K _ _) 2,← mul_sum]]
  change (∑ w, |path K n h w-path L n h w|)/2≤R n h; linarith [bd n h]

end InformationTheory
