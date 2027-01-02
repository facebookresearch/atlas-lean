/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Spacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Two progressions for even cofactors

Fix an odd `l` and consider natural numbers `v` congruent to ±2
modulo sixteen. Below `16 * l` there are at most two with `v ≡ 1`
modulo `l`. Only `l + 1` needs a larger allowance. For `v` between
`16 * l` and `16 * l * p` satisfying `a * v ≡ 1` modulo `l` with
fixed `a` and positive `p`, bound each class by a logarithmic sum.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

variable {l p a : ℕ}

private theorem short_card (hl : Odd l) (s : Finset ℕ)
    (hs : ∀ v ∈ s, v < 16 * l ∧ v ≡ 1 [MOD l] ∧ (v % 16 = 2 ∨ v % 16 = 14)) :
    s.card ≤ 2 := by
  have h (x) (hx : x ∈ s) (y) (hy : y ∈ s) (he : x % 16 = y % 16) (hlt : x < y) :
      False := by
    have g := separated (a := 1) hl (by simpa using (hs x hx).2.1)
      (by simpa using (hs y hy).2.1) he hlt
    have := (hs y hy).1
    omega
  have he : s.card ≤ ({2, 14} : Finset ℕ).card := by
    apply card_le_card_of_injOn (fun v => v % 16)
    · intro v hv
      simpa using (hs v hv).2.2
    intro x hx y hy he
    exact le_antisymm (le_of_not_gt (h y hy x hx he.symm)) (le_of_not_gt (h x hx y hy he))
  exact he.trans (by decide)

/-- For odd `l`, sum over a finite set of positive integers below
`16 * l` congruent to one modulo `l` and to ±2 modulo sixteen.
Their reciprocals sum to at most `(4 / 3) / l`. -/
theorem short_sum (hl : Odd l) (s : Finset ℕ)
    (hs : ∀ v ∈ s, v < 16 * l ∧ v ≡ 1 [MOD l] ∧ (v % 16 = 2 ∨ v % 16 = 14)) :
    (∑ v ∈ s, 1 / (v : ℝ)) ≤ (4 / 3) / l := by
  have hc : (s.card : ℝ) ≤ 2 := by exact_mod_cast short_card hl s hs
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have hv (v) (h : v ∈ s) : 1 / (v : ℝ) ≤ 1 / (3 * l : ℝ) +
      (if v = l + 1 then 2 / (3 * l : ℝ) else 0) := by
    obtain ⟨_, hm, hr⟩ := hs v h
    split
    · next he =>
        have hle : (l : ℝ) ≤ v := by exact_mod_cast (show l ≤ v by omega)
        refine (one_div_le_one_div_of_le hl' hle).trans_eq ?_
        field_simp
        ring
    · next he =>
        obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ v by omega)).mp hm.symm
        have h3 : 3 ≤ k := by
          by_contra! h'
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
            norm_num at hk <;> omega
        have hle : 3 * l ≤ v := by have := Nat.mul_le_mul_left l h3; omega
        rw [add_zero]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)
  refine (sum_le_sum hv).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
  have e : (4 / 3 : ℝ) / l = 2 * (1 / (3 * l : ℝ)) + 2 / (3 * l : ℝ) := by
    field_simp
    ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
    (by split <;> first | exact le_rfl | positivity)

/-- Given an odd `l` and positive integer `p`, sum over a finite set
of solutions of `a * v ≡ 1` modulo `l` in `[16 * l, 16 * l * p]` with
residues ±2 modulo sixteen. Their reciprocals sum to at most
`(1 + log p) / (8 * l)`. -/
theorem long_sum (hl : Odd l) (hp : 0 < p) (s : Finset ℕ)
    (hs : ∀ v ∈ s, 16 * l ≤ v ∧ v ≤ 16 * l * p ∧ a * v ≡ 1 [MOD l] ∧
      (v % 16 = 2 ∨ v % 16 = 14)) :
    (∑ v ∈ s, 1 / (v : ℝ)) ≤ (1 + log p) / (8 * l) := by
  have hl' := hl.pos
  have one (t : Finset ℕ) (ht : t ⊆ s) (r : ℕ) (hr : ∀ v ∈ t, v % 16 = r) :
      16 * (l : ℝ) * (∑ v ∈ t, 1 / (v : ℝ)) ≤ 1 + log p := by
    have h := spaced t (16 * l) (by positivity) (fun v hv => (hs v (ht hv)).1)
      (fun x hx y hy => separated hl (hs x (ht hx)).2.2.1 (hs y (ht hy)).2.2.1
        ((hr x hx).trans (hr y hy).symm)) (16 * l * p)
      (Nat.le_mul_of_pos_right _ hp) (fun v hv => (hs v (ht hv)).2.1)
    push_cast at h
    rw [log_mul (by positivity) (by positivity)] at h
    linarith
  rw [← sum_filter_add_sum_filter_not s (fun v => v % 16 = 2)]
  have h₂ := one _ (filter_subset (fun v => v % 16 = 2) s) 2 fun _ h => (mem_filter.mp h).2
  have h₁₄ := one _ (filter_subset (fun v => ¬v % 16 = 2) s) 14 fun v h =>
    (hs v (mem_filter.mp h).1).2.2.2.resolve_left (mem_filter.mp h).2
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₂, h₁₄]

end MathlibExt.NumberTheory.EvenPseudoprimeSum
