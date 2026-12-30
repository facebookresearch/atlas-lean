/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.HeavyFamilies
public import MathlibExt.Geometry.MotionIncidences.Forms
import MathlibExt.Geometry.MotionIncidences.Bisection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Partition into strict sign cells

Bisect all current sign cells simultaneously three times at a common
degree before doubling that degree. At scale `s = 2^r`, the product
has degree `9(s-1)` and each strict cell contains at most a fraction
`1/s³` of the original sample, counted with multiplicity.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "V" => (Fin 4 → ℝ)
local notation "Poly" => MvPolynomial (Fin 4) ℝ

variable {α : Type}

/-- The list of positivity tests of the forms at a vector. -/
@[expose] public noncomputable def pattern (fs : List Poly) (x : V) : List Bool :=
  fs.map fun F => decide (0 < MvPolynomial.eval x F)

/-- Sample elements at which the product is nonzero and the list of
positivity tests agrees with `s`. -/
@[expose] public noncomputable def cell (E : Finset α) (x : α → V)
    (fs : List Poly) (s : List Bool) :=
  traceOn E {a | MvPolynomial.eval (x a) fs.prod ≠ 0 ∧ pattern fs (x a) = s}

variable {E : Finset α} {x : α → V} {fs : List Poly} {s : List Bool} {a : α}

/-- Membership in a strict sign cell includes membership in the original sample. -/
public theorem mem_cell : a ∈ cell E x fs s ↔
    a ∈ E ∧ MvPolynomial.eval (x a) fs.prod ≠ 0 ∧ pattern fs (x a) = s :=
  mem_traceOn

private theorem split {F : Poly} {b : Bool} (h : a ∈ cell E x (F :: fs) (b :: s)) :
    a ∈ cell E x fs s ∧ MvPolynomial.eval (x a) F ≠ 0 ∧
      decide (0 < MvPolynomial.eval (x a) F) = b := by
  obtain ⟨ha, hn, hs⟩ := mem_cell.mp h
  rw [List.prod_cons, map_mul, mul_ne_zero_iff] at hn
  simp only [pattern, List.map_cons, List.cons.injEq] at hs
  exact ⟨mem_cell.mpr ⟨ha, hn.2, hs.2⟩, hn.1, hs.1⟩

private def Balanced (E : Finset α) (x : α → V) (fs : List Poly) :=
  ∀ s, 2 ^ fs.length * (cell E x fs s).card ≤ E.card

private theorem grow (h : Balanced E x fs) (d : ℕ)
    (hd : 2 ^ fs.length < Module.finrank ℝ (Forms 4 d)) :
    ∃ F : Poly, F.IsHomogeneous d ∧ F ≠ 0 ∧ Balanced E x (F :: fs) := by
  let S := fun s : List.Vector Bool fs.length => cell E x fs s.val
  obtain ⟨F, hF, hf, hb⟩ := bisect S x d (by simpa using hd)
  refine ⟨F, hF, hf, ?_⟩
  intro w
  by_cases ht : (cell E x (F :: fs) w).Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
  obtain ⟨a, ha⟩ := ht
  obtain rfl := (mem_cell.mp ha).2.2.symm
  let s := pattern fs (x a)
  let b := decide (0 < MvPolynomial.eval (x a) F)
  let T := cell E x (F :: fs) (b :: s)
  have hs : s.length = fs.length := List.length_map _
  have hc : 2 * T.card ≤ (cell E x fs s).card := by
    refine hb ⟨s, hs⟩ T (fun _ h => (split h).1) ?_
    cases he : b
    · right
      intro y hy
      obtain ⟨_, hn, hp⟩ := split hy
      exact lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false (hp.trans he))) hn
    · left
      exact fun y hy => of_decide_eq_true ((split hy).2.2.trans he)
  change 2 ^ (fs.length + 1) * T.card ≤ E.card
  rw [pow_succ, mul_assoc]
  exact (Nat.mul_le_mul_left _ hc).trans (h s)

private theorem room (n : ℕ) : 4 * n ^ 3 < Module.finrank ℝ (Forms 4 (3 * n)) := by
  have he := six_finrank_forms (3 * n)
  nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]

/-- At scale `2^r`, every finite sample in four-space admits a list of
`3r` polynomials whose product is nonzero and homogeneous of degree
`9(2^r - 1)` and whose strict sign cells each contain at most
`1/(2^r)^3` of the sample. -/
public theorem partition (E : Finset α) (x : α → V) (r : ℕ) :
    ∃ fs : List Poly, fs.length = 3 * r ∧ fs.prod.IsHomogeneous (9 * (2 ^ r - 1)) ∧
      fs.prod ≠ 0 ∧ ∀ s, (2 ^ r) ^ 3 * (cell E x fs s).card ≤ E.card := by
  induction r with
  | zero =>
    refine ⟨[], rfl, MvPolynomial.isHomogeneous_one _ _, one_ne_zero, ?_⟩
    intro s
    simp only [pow_zero, one_pow, one_mul]
    exact Finset.card_le_card fun _ h => (mem_cell.mp h).1
  | succ r ih =>
    obtain ⟨fs, hl, hF, hn, hb⟩ := ih
    have he : 2 ^ fs.length = (2 ^ r) ^ 3 := by rw [hl, mul_comm, pow_mul]
    have h : Balanced E x fs := by unfold Balanced; rw [he]; exact hb
    let d := 3 * 2 ^ r
    have hd : 4 * 2 ^ fs.length < Module.finrank ℝ (Forms 4 d) := by
      rw [he]; exact room _
    obtain ⟨A, ha, ha', h₁⟩ := grow h d (by omega)
    obtain ⟨B, hb, hb', h₂⟩ := grow h₁ d (by rw [List.length_cons, pow_succ]; omega)
    obtain ⟨C, hc, hc', h₃⟩ := grow h₂ d (by
      simp only [List.length_cons, pow_succ]
      omega)
    have hl' : (C :: B :: A :: fs).length = 3 * (r + 1) := by
      simp only [List.length_cons]; omega
    refine ⟨C :: B :: A :: fs, hl', ?_, ?_, ?_⟩
    · have hp : 0 < (2 : ℕ) ^ r := by positivity
      have he' : 9 * (2 ^ (r + 1) - 1) = d + (d + (d + 9 * (2 ^ r - 1))) := by
        unfold d; rw [pow_succ]; omega
      rw [he', List.prod_cons, List.prod_cons, List.prod_cons]
      exact hc.mul (hb.mul (ha.mul hF))
    · exact mul_ne_zero hc' (mul_ne_zero hb' (mul_ne_zero ha' hn))
    · unfold Balanced at h₃
      rw [hl', mul_comm, pow_mul] at h₃
      exact h₃

end MathlibExt.Geometry.MotionIncidences
