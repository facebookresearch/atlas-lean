/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Insert
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small norms next to a square

## References

* P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
  author's 2017 draft, Chapter 3, Exercise 4, p. 25; Chapter 8, Exercise 6, p. 78.
-/

namespace MetaMathlibExt

private def form (n x y : ℤ) := x ^ 2 - (n ^ 2 + 1) * y ^ 2

private lemma reduce {n x y : ℤ} (hn : 1 ≤ n) :
    ∃ a b : ℕ, |form n x y| = |form n a b| ∧ 2*n*(b:ℤ)^2 ≤ |form n a b| := by
  classical
  let P (b : ℕ) := ∃ a : ℕ, |form n x y| = |form n a b|
  have hP : ∃ b, P b := ⟨y.natAbs,x.natAbs,by simp [form,sq_abs]⟩
  let b := Nat.find hP
  obtain ⟨a,ha⟩ := Nat.find_spec hP
  change |form n x y| = |form n a b| at ha
  let u := n*(a:ℤ) - (n^2+1)*b; let v := (a:ℤ)-n*b
  have hv : form n u v = -form n a b := by dsimp [form,u,v]; ring
  have hm : b ≤ v.natAbs := Nat.find_min' hP ⟨u.natAbs,by
    rw [ha]; simp only [form,Int.natCast_natAbs,sq_abs]
    simpa only [form,abs_neg] using (congrArg abs hv).symm⟩
  have h' : (b:ℤ) ≤ |v| := by rw [← Int.natCast_natAbs]; exact_mod_cast hm
  have hb : (0:ℤ) ≤ b := by positivity
  have hbase : 0 ≤ (n-1)*(b:ℤ) := mul_nonneg (by omega) hb
  refine ⟨a,b,ha,?_⟩
  rw [le_abs] at h'; rcases h' with H|H
  · have hl : (n+1)*(b:ℤ) ≤ a := by dsimp [v] at H; linarith
    have hs := mul_self_le_mul_self (by nlinarith : 0 ≤ (n+1)*(b:ℤ)) hl
    exact (show 2*n*(b:ℤ)^2 ≤ form n a b by dsimp [form,sq_abs]; nlinarith).trans (le_abs_self _)
  · have hl : (a:ℤ) ≤ (n-1)*b := by dsimp [v] at H; linarith
    have hs := mul_self_le_mul_self (by positivity : (0:ℤ) ≤ a) hl
    exact (show 2*n*(b:ℤ)^2 ≤ -form n a b by dsimp [form,sq_abs]; nlinarith).trans (neg_le_abs _)

/-- **Davenport–Chowla gap for quadratic norms.**
For integers $n\ge1,x,y$, the absolute norm $|x^2-(n^2+1)y^2|$ is either an integer square
or at least $2n$.

Source: posed as an exercise in P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
author's draft, Chapter 3, Exercise 4 (Davenport–Chowla), p. 25. -/
public theorem davenport_chowla_norm_gap (n x y : ℤ) (hn : 1 ≤ n) :
    IsSquare |x^2-(n^2+1)*y^2| ∨ 2*n ≤ |x^2-(n^2+1)*y^2| := by
  obtain ⟨a,b,h,hle⟩ := reduce (x := x) (y := y) hn
  change IsSquare |form n x y| ∨ _; change _ ∨ 2*n ≤ |form n x y|
  rw [h]; cases b with
  | zero => left; exact ⟨a,by simp [form,sq,abs_of_nonneg (Int.natCast_nonneg a)]⟩
  | succ b => right; apply le_trans _ hle
              have hb : (1:ℤ) ≤ b.succ := by omega
              have ht : 0 ≤ 2*n := by omega
              nlinarith [mul_le_mul_of_nonneg_left (mul_self_le_mul_self zero_le_one hb) ht]

/-- **Least real unit greater than one in the order of radicand 82.**
The least real number $a+b\sqrt{82}>1$ with integers $a,b$ and norm $a^2-82b^2=\pm1$ is
$9+\sqrt{82}$.

Source: posed as an exercise in P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
author's draft, Chapter 8, Exercise 6, p. 78. -/
public theorem least_norm_unit_sqrt_eighty_two :
    IsLeast {x : ℝ | 1 < x ∧ ∃ a b : ℤ, x = (a:ℝ)+(b:ℝ)*Real.sqrt 82 ∧ |a^2-82*b^2|=1}
      (9+Real.sqrt 82) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 82)
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 82)
  refine ⟨⟨by linarith,9,1,by norm_num,by norm_num⟩,?_⟩
  rintro z ⟨hz,a,b,he,hN⟩
  let z' := (a:ℝ)-b*Real.sqrt 82
  have hh : z*z' = ((a^2-82*b^2:ℤ):ℝ) := by
    rw [he]; dsimp [z']; push_cast; linear_combination -(b:ℝ)^2*hs
  have H : z*z'=1 ∨ z*z'= -1 := by rw [hh]; exact_mod_cast (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hN
  have lo : -1 ≤ z*z' := by rcases H with h|h <;> linarith
  have up : z*z' ≤ 1 := by rcases H with h|h <;> linarith
  have hb' : -1 ≤ z' ∧ z' ≤ 1 := by
    constructor
    · by_contra! h; nlinarith [mul_pos (by linarith : 0<z-1) (by linarith : 0 < -z'-1)]
    · by_contra! h; nlinarith [mul_pos (by linarith : 0<z-1) (by linarith : 0 < z'-1)]
  have hA : 0 < (a:ℝ) := by dsimp [z'] at hb'; linarith
  have hB : 0 < (b:ℝ) := pos_of_mul_pos_left
    (by dsimp [z'] at hb'; linarith : 0 < (b:ℝ)*Real.sqrt 82) hp.le
  have ha : 1 ≤ a := by exact_mod_cast hA
  have hb : 1 ≤ b := by exact_mod_cast hB
  have h9 : 9 ≤ a := by
    by_contra! h; have := mul_self_le_mul_self (by omega : 0 ≤ a) (by omega : a ≤ 8)
    have := mul_self_le_mul_self zero_le_one hb
    have := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hN; rcases this with h|h <;> nlinarith
  rw [he]; have h₁ : (9:ℝ) ≤ a := by exact_mod_cast h9
  have h₂ : (1:ℝ) ≤ b := by exact_mod_cast hb
  linarith [mul_le_mul_of_nonneg_right h₂ hp.le]

/-- **Positive norms through one hundred in the order of radicand 82.**
For an integer $m$ between $1$ and $100$ inclusive, $m=x^2-82y^2$ has an integer solution
exactly when $m$ is one of $1,4,9,16,18,25,33,36,39,46,49,57,62,64,66,72,73,78,81,82,87,100$.

Source: posed as an exercise in P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
author's draft, Chapter 8, Exercise 6, p. 78. The enumerated list is derived here. -/
public theorem sqrt_eighty_two_norms_through_hundred {m : ℤ} (hm : 1 ≤ m) (hM : m ≤ 100) :
    (∃ x y : ℤ, x^2-82*y^2=m) ↔
      m ∈ ({1,4,9,16,18,25,33,36,39,46,49,57,62,64,66,72,73,78,81,82,87,100} : Finset ℤ) := by
  let S : Finset ℤ := {1,4,9,16,18,25,33,36,39,46,49,57,62,64,66,72,73,78,81,82,87,100}
  have table : ∀ q : Fin 101, 0 < q.val → ((q.val:ℤ) ∈ S ↔ ∃ a : Fin 22, ∃ b : Fin 3,
      |(a.val:ℤ)^2-82*(b.val:ℤ)^2|=(q.val:ℤ)) := by dsimp only [S]; decide +kernel
  change _ ↔ m ∈ S
  constructor
  · rintro ⟨x,y,he⟩; obtain ⟨a,b,h,hle⟩ := reduce (x := x) (y := y) (n := 9) (by decide)
    change |x^2-82*y^2|=|(a:ℤ)^2-82*(b:ℤ)^2| at h
    rw [he,abs_of_nonneg (by omega)] at h
    change 18*(b:ℤ)^2 ≤ |(a:ℤ)^2-82*(b:ℤ)^2| at hle
    rw [← h] at hle
    have hb : b < 3 := by
      by_contra! H; have hz : (3:ℤ) ≤ b := by exact_mod_cast H
      nlinarith [mul_self_le_mul_self (by decide : (0:ℤ) ≤ 3) hz]
    have ha : a < 22 := by
      have Hb := mul_self_le_mul_self (by positivity : (0:ℤ) ≤ b) (by omega : (b:ℤ) ≤ 2)
      have hh := le_abs_self ((a:ℤ)^2-82*(b:ℤ)^2)
      rw [← h] at hh; by_contra! H; have Hz : (22:ℤ) ≤ a := by exact_mod_cast H
      nlinarith [mul_self_le_mul_self (by decide : (0:ℤ) ≤ 22) Hz]
    have := (table ⟨m.toNat,by omega⟩ (by dsimp; omega)).2 ⟨⟨a,ha⟩,⟨b,hb⟩,by dsimp; omega⟩
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ m)] using this
  · intro h
    have ht := (table ⟨m.toNat,by omega⟩ (by dsimp; omega)).1
      (by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ m)] using h)
    obtain ⟨a,b,he⟩ := ht; change |(a.val:ℤ)^2-82*(b.val:ℤ)^2| = (m.toNat:ℤ) at he
    rw [Int.toNat_of_nonneg (by omega)] at he
    rcases (abs_eq (by omega : 0 ≤ m)).mp he with h|h
    · exact ⟨a.val,b.val,h⟩
    · refine ⟨9*(a.val:ℤ)+82*b.val,(a.val:ℤ)+9*b.val,?_⟩; linear_combination -h

end MetaMathlibExt
