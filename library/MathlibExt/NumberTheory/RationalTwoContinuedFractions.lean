/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ContinuedFractions.Folding
import Mathlib.Tactic

/-!
# The two finite simple continued fractions of a rational number

## References

* W. Stein, [*Elementary Number Theory: Primes, Congruences, and Secrets*](https://wstein.org/ent/ent.pdf#page=128),
  January 23, 2017, Exercise 5.2, p. 121, and the discussion after Proposition 5.2.14, p. 101.
-/

namespace MetaMathlibExt

/-- **Finite simple continued-fraction representation.** The list is nonempty, its first digit
is integral, all subsequent digits are positive integers, and its value is the rational $x$.

Source: posed as an exercise in W. Stein, [*Elementary Number Theory*](https://wstein.org/ent/ent.pdf#page=128),
January 23, 2017, Exercise 5.2, p. 121, using the finite simple fractions of §5.2. -/
@[expose] public def IsFiniteSimpleExpansion (x : ℚ) (l : List ℤ) : Prop :=
  l ≠ [] ∧ (∀ b ∈ l.tail, 1 ≤ b) ∧ finiteContFrac l = x

private theorem tail_bounds (t : List ℤ) (h : ∀ b ∈ t, 1 ≤ b) :
    0 ≤ (finiteContFrac t)⁻¹ ∧ (finiteContFrac t)⁻¹ ≤ 1 ∧
      ((finiteContFrac t)⁻¹ = 0 ↔ t = []) ∧ ((finiteContFrac t)⁻¹ = 1 ↔ t = [1]) := by
  cases t with
  | nil => norm_num [finiteContFrac]
  | cons a t =>
    have ha := h a (.head _)
    have h' : ∀ b ∈ t, 1 ≤ b := fun b hb ↦ h b (.tail _ hb)
    have hx := finiteContFrac_neg_block.pos _ h (by simp)
    have ht : 0 ≤ (finiteContFrac t)⁻¹ := by
      by_cases E : t = []
      · simp [E, finiteContFrac]
      · exact (inv_pos.mpr (finiteContFrac_neg_block.pos _ h' E)).le
    have h₁ : (1 : ℚ) ≤ a := by exact_mod_cast ha
    refine ⟨(inv_pos.mpr hx).le, (inv_le_one₀ hx).mpr ?_, by simp [hx.ne'], ?_⟩
    · rw [finiteContFrac_cons]; linarith
    · constructor
      · intro E; rw [inv_eq_one, finiteContFrac_cons] at E
        have ha₁ : a = 1 := by exact_mod_cast (show (a : ℚ) = 1 by linarith)
        subst a
        have h₀ : (finiteContFrac t)⁻¹ = 0 := by push_cast at E; linarith
        by_contra hh
        have hp := finiteContFrac_neg_block.pos _ h' (by aesop : t ≠ [])
        exact (inv_pos.mpr hp).ne' h₀
      · intro E; rw [E, finiteContFrac_singleton]; norm_num

private theorem integer_reps (a : ℤ) (l : List ℤ) :
    IsFiniteSimpleExpansion a l ↔ l = [a] ∨ l = [a - 1, 1] := by
  constructor
  · rintro ⟨hne, hp, he⟩
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨h₀, h₁, hz, ho⟩ := tail_bounds t hp
    rw [finiteContFrac_cons] at he
    have hb₀ : b ≤ a := by exact_mod_cast (show (b : ℚ) ≤ a by linarith)
    have hb₁ : a ≤ b + 1 := by exact_mod_cast (show (a : ℚ) ≤ b + 1 by linarith)
    rcases eq_or_lt_of_le hb₀ with rfl | H
    · left; rw [hz.mp (by linarith)]
    · have E : b = a - 1 := by omega
      subst b; push_cast at he
      right; rw [ho.mp (by linarith)]
  · rintro (rfl | rfl)
    · simp [IsFiniteSimpleExpansion, finiteContFrac_singleton]
    · simp [IsFiniteSimpleExpansion, finiteContFrac]

private theorem prepend_iff (a : ℤ) {y : ℚ} (hy : 1 < y) (l : List ℤ) :
    IsFiniteSimpleExpansion (a + y⁻¹) l ↔ ∃ t, l = a :: t ∧ IsFiniteSimpleExpansion y t := by
  have hpos := inv_pos.mpr (lt_trans zero_lt_one hy)
  have hlt := inv_lt_one_of_one_lt₀ hy
  constructor
  · rintro ⟨hne, hp, he⟩
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨h₀, h₁, hz, _⟩ := tail_bounds t hp
    rw [finiteContFrac_cons] at he
    have E : b = a := by
      have H₀ : b < a + 1 := by exact_mod_cast (show (b:ℚ) < a + 1 by linarith)
      have H₁ : a < b + 1 := by exact_mod_cast (show (a:ℚ) < b + 1 by linarith)
      omega
    subst b; have e := add_left_cancel he
    refine ⟨t, rfl, fun ht ↦ hpos.ne' (e ▸ hz.mpr ht), ?_, inv_injective e⟩
    exact fun j hj ↦ hp j (List.mem_of_mem_tail hj)
  · rintro ⟨t, rfl, hne, hp, he⟩
    obtain ⟨b, s, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨_, hs, _, _⟩ := tail_bounds s hp
    have hb : 1 ≤ b := by
      rw [finiteContFrac_cons] at he
      have : 0 < (b:ℚ) := by linarith
      exact_mod_cast (show (0 : ℤ) < b by exact_mod_cast this)
    refine ⟨by simp, ?_, by rw [finiteContFrac_cons, he]⟩
    simpa only [List.tail_cons, List.forall_mem_cons] using And.intro hb hp

private theorem two_reps (d : ℕ) (hd : 0 < d) (z : ℤ) : ∃ (pre : List ℤ) (c : ℤ),
    ∀ l, IsFiniteSimpleExpansion ((z : ℚ) / d) l ↔ l = pre ++ [c] ∨ l = pre ++ [c - 1, 1] := by
  induction d using Nat.strong_induction_on generalizing z with
  | ind d ih =>
    let a := z / (d : ℤ)
    let r := (z % (d : ℤ)).toNat
    have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
    have hr : (r : ℤ) = z % d := Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne')
    have hrlt : r < d := by have := Int.emod_lt_of_pos z hd'; omega
    have hEq : (r : ℤ) + d * a = z := by rw [hr]; exact Int.emod_add_mul_ediv ..
    have e : (r : ℚ) + d * (a : ℚ) = z := by exact_mod_cast hEq
    have dq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    by_cases h₀ : r = 0
    · have h : (z : ℚ) / d = a := by
        rw [div_eq_iff dq]; rw [h₀] at e; push_cast at e; linarith
      refine ⟨[], a,?_⟩; intro l; rw [h]; exact integer_reps ..
    · have H : (1 : ℚ) < (d:ℚ) / r := (one_lt_div (by exact_mod_cast Nat.pos_of_ne_zero h₀)).mpr
        (by exact_mod_cast hrlt)
      have he : (z : ℚ) / d = (a : ℚ) + ((d:ℚ) / r)⁻¹ := by
        rw [inv_div]; field_simp; linarith
      obtain ⟨pre, c, hp⟩ := ih r hrlt (Nat.pos_of_ne_zero h₀) (d : ℤ)
      push_cast at hp
      refine ⟨a::pre, c,?_⟩; intro l
      rw [he, prepend_iff a H l]; simp_rw [hp]; aesop

/-- **Exactly two finite simple continued fractions of a rational.** For every rational $x$,
there are a prefix and a final integer $c$ such that the valid representations of $x$ are
precisely the prefix followed by $c$, or the same prefix followed by $c-1,1$. These lists have
different lengths.

Source: posed as an exercise in W. Stein, [*Elementary Number Theory*](https://wstein.org/ent/ent.pdf#page=128),
January 23, 2017, Exercise 5.2, p. 121; see also p. 101 after Proposition 5.2.14.
The exercise asks for nonzero rationals; the case $x=0$ is derived here. -/
public theorem finite_simple_expansions_eq_two (x : ℚ) : ∃ (pre : List ℤ) (c : ℤ),
    ∀ l, IsFiniteSimpleExpansion x l ↔ l = pre ++ [c] ∨ l = pre ++ [c - 1, 1] := by
  simpa only [Rat.num_div_den] using two_reps x.den x.den_pos x.num

end MetaMathlibExt
