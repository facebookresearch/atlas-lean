/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt

/-- For `d ≤ 9`, the number whose decimal string is `n` copies of the digit `d`, with zero for the
empty string. For larger `d` this is only the recurrence `x ↦ 10 * x + d` started at zero. -/
public def repeatedDecimalDigit (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 10 * repeatedDecimalDigit d n + d

private lemma multiple (d n : ℕ) : repeatedDecimalDigit d n = d * repeatedDecimalDigit 1 n := by
  induction n with
  | zero => simp [repeatedDecimalDigit]
  | succ n ih => simp only [repeatedDecimalDigit,ih]; ring
private lemma stable (n : ℕ) : (repeatedDecimalDigit 1 (n+4) : ZMod 80) = 71 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change ((10 * repeatedDecimalDigit 1 (n+4) + 1 : ℕ) : ZMod 80) = 71
    push_cast; rw [ih]; decide
private lemma four (n : ℕ) : repeatedDecimalDigit 1 (n+2) % 4 = 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (10 * repeatedDecimalDigit 1 (n+2) + 1) % 4 = 3
    omega
private lemma avoid (n d : ℕ) (hn : 2 ≤ n) (hd : d ∈ Finset.Icc 1 9) :
    ∀ x : ZMod 80, x^2 ≠ (repeatedDecimalDigit d n : ZMod 80) := by
  have dh := Finset.mem_Icc.mp hd
  have rep : (repeatedDecimalDigit 1 n : ZMod 80)=11 ∨
      (repeatedDecimalDigit 1 n : ZMod 80)=31 ∨ (repeatedDecimalDigit 1 n : ZMod 80)=71 := by
    rcases (show n=2 ∨ n=3 ∨ 4≤n by omega) with rfl|rfl|h
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inr (by simpa only [show n-4+4=n by omega] using stable (n-4)))
  intro x; rw [multiple,Nat.cast_mul]
  have tests : ∀ j : Fin 10, 0 < j.val → ∀ x : ZMod 80,
      x^2≠j.val*11 ∧ x^2≠j.val*31 ∧ x^2≠j.val*71 := by decide +kernel
  have H := tests ⟨d,by omega⟩ dh.1 x
  rcases rep with a|a|a
  · rw [a]; exact H.1
  · rw [a]; exact H.2.1
  · rw [a]; exact H.2.2
private lemma smallMod (m : ℕ) (pos : 0 < m) (hm : m < 80) :
    ∃ (d k x : ℕ), d ∈ Finset.Icc 1 9 ∧ (k=2 ∨ k=3) ∧ x<m ∧
      x^2 % m = repeatedDecimalDigit d k % m := by
  have H : ∀ j : Fin 80, 0 < j.val → ∃ d : Fin 10, ∃ n : Fin 2, ∃ x : Fin 80,
      0 < d.val ∧ x.val < j.val ∧ x.val^2%j.val=repeatedDecimalDigit d.val (n.val+2)%j.val := by
    decide +kernel
  obtain ⟨d,k,x,hd,hx,h⟩ := H ⟨m,hm⟩ pos
  exact ⟨d.val,k.val+2,x.val,Finset.mem_Icc.mpr ⟨hd,by omega⟩,by omega,hx,h⟩

/-- **Eighty is the least modulus excluding squares among nonzero-digit repdigits of length ≥ 2.**
Every decimal string of at least two ones is three modulo four. More generally, no nonzero
decimal digit repeated at least twice gives a square, even modulo eighty. Every smaller
positive modulus admits a square residue represented by a repeated nonzero digit of length two or
three.

Source: posed as an exercise in William Stein, *Elementary Number Theory: Primes,
Congruences, and Secrets*, §1.3, Exercise 1.13(a,b), p. 20,
<https://wstein.org/ent/ent.pdf#page=27>. The all-ones obstruction is asked for; the uniform
statement for all nine digits and the least modulus are derived. -/
public theorem least_universal_square_obstruction_for_decimal_repdigits :
    (∀ z : ℤ, z^2 % 4 ≠ 3) ∧ (∀ k ≥ 2, repeatedDecimalDigit 1 k % 4 = 3) ∧
    (∀ d ∈ Finset.Icc 1 9, ∀ k ≥ 2, (¬IsSquare (repeatedDecimalDigit d k)) ∧
      ∀ x : ZMod 80, x^2 ≠ repeatedDecimalDigit d k) ∧
    ∀ m : ℕ, 0 < m → m < 80 → ∃ d k x : ℕ, d∈Finset.Icc 1 9 ∧ (k=2 ∨ k=3) ∧
      x<m ∧ x^2%m=repeatedDecimalDigit d k%m := by
  refine ⟨?_,?_,?_,smallMod⟩
  · intro z; rw [pow_two,Int.mul_emod]
    rcases (show z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 by omega) with e|e|e|e <;> rw [e] <;> decide
  · intro k hk; simpa only [show k-2+2=k by omega] using four (k-2)
  · intro d hd k hk; refine ⟨?_,avoid k d hk hd⟩
    rintro ⟨x,h⟩; apply avoid k d hk hd (x:ZMod 80)
    rw [← Nat.cast_pow,(pow_two x).trans h.symm]

end MetaMathlibExt
