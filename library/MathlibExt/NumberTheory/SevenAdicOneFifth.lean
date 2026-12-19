/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.Digits
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# An explicit expansion in the seven-adic integers

## References

* A. Sutherland, *18.785 Number Theory I*, Fall 2025, Lecture 8, Example 8.18.
-/

namespace PadicInt

private def digit5 (k : ℕ) : ℕ := [1,4,5,2].getD (k % 4) 0
private def carry5 (k : ℕ) : ℕ := [2,1,3,4].getD (k % 4) 0
private def approx5 : ℕ → ℕ
  | 0 => 3
  | k+1 => approx5 k + digit5 k * 7^(k+1)

private lemma carry_step (k : ℕ) : carry5 k + 5 * digit5 k = 7 * carry5 (k+1) := by
  have eqn : (k+1)%4 = (k%4+1)%4 := by omega
  simp only [carry5,digit5,eqn]; have h : k%4 < 4 := Nat.mod_lt _ (by decide)
  generalize k%4 = r at *; interval_cases r <;> decide

private lemma cert5 (k : ℕ) : 5 * approx5 k = 1 + carry5 k * 7^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 5*(approx5 k + digit5 k*7^(k+1)) = 1+carry5 (k+1)*7^(k+1+1)
    rw [Nat.mul_add,ih,pow_succ (n := k+1)]
    nlinarith only [congrArg (· * 7^(k+1)) (carry_step k)]

/-- **The exact seven-adic digits of one fifth.**
Let $x$ be the seven-adic integer with $5x=1$, and let $d_n$ be its base-seven digit at
$7^n$, starting with $n=0$. Then $d_0=3$, and $d_{k+1}$ is entry $k\bmod 4$ of the
zero-indexed list $(1,4,5,2)$. The tail beginning with $d_1$ has least positive period four.

Source: A. Sutherland, [*18.785 Number Theory I*, Lecture 8](https://math.mit.edu/classes/18.785/2025/LectureNotes8.pdf), Fall 2025, Proposition 8.17 and Example 8.18, p. 8. The all-index and least-period statements are verified here for this particular expansion. -/
public theorem seven_adic_one_fifth_digits :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ x : ℤ_[7], 5 * x = 1 ∧ x.padicDigit 0 = 3 ∧
      (∀ k : ℕ, x.padicDigit (k+1) = [1,4,5,2].getD (k % 4) 0) ∧
      IsLeast {s : ℕ | 0 < s ∧ ∀ k : ℕ, x.padicDigit (k+1+s) = x.padicDigit (k+1)} 4 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hu : IsUnit (5 : ℤ_[7]) := isUnit_iff.mpr
    (norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 7 5))
  let v := hu.unit
  have hv : (v : ℤ_[7]) = 5 := hu.unit_spec
  let x : ℤ_[7] := ↑v⁻¹
  have hx : 5*x=1 := by rw [←hv]; exact v.mul_inv
  have ha (k : ℕ) : x.appr (k+1) = approx5 k := by
    let q := 7^(k+1)
    let g := toZModPow (p := 7) (k+1)
    have hq : 1 < q := Nat.one_lt_pow (by omega) (by decide)
    have hc : carry5 k ≤ 4 := by
      unfold carry5; have := Nat.mod_lt k (by decide : 0<4); generalize k%4=r at *
      interval_cases r <;> decide
    have hl : approx5 k < q := by have H := cert5 k; change 5*_ = 1+_*q at H; nlinarith
    have hh : 5*(approx5 k : ZMod q)=1 := by
      have H := congrArg (Nat.cast : ℕ → ZMod q) (cert5 k)
      change ((5*approx5 k : ℕ) : ZMod q) = ((1+carry5 k*q : ℕ) : ZMod q) at H
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,ZMod.natCast_self,
        mul_zero,add_zero] using H
    have hmap := congrArg g hx
    rw [map_mul,map_one] at hmap
    have g5 : g 5 = (5 : ZMod q) := map_natCast g 5
    rw [g5] at hmap
    have e : g x = (approx5 k : ZMod q) := by
      apply (hu.map g).mul_right_inj.mp; rw [g5,hmap,hh]
    change ((x.appr (k+1) : ℕ) : ZMod (7^(k+1))) = _ at e
    have H := congrArg ZMod.val e
    simpa only [ZMod.val_natCast_of_lt (appr_lt x _),ZMod.val_natCast_of_lt hl] using H
  have hd (k : ℕ) : x.padicDigit (k+1) = digit5 k := by
    rw [padicDigit,ha (k+1),ha k,approx5,Nat.add_sub_cancel_left,
      Nat.mul_div_cancel _ (by positivity)]
  refine ⟨x,hx,?_,hd,⟨by decide,?_⟩,?_⟩
  · change (x.appr 1 - 0) / 1 = 3; rw [ha 0]; decide
  · intro k; rw [show k+1+4=k+4+1 by omega,hd,hd]; simp [digit5]
  · rintro s ⟨hs,he⟩; have H := he 0
    rw [show 0+1+s=s+1 by omega,hd,hd] at H
    by_contra! h; interval_cases s <;> norm_num [digit5,List.getD] at H

end PadicInt
