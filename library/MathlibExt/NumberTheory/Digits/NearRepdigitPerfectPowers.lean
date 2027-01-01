/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Finite.Basic

import MathlibExt.NumberTheory.Digits.RepdigitLargePosition
import MathlibExt.NumberTheory.Digits.RepdigitSmallPosition
import Mathlib.Tactic

/-!
# Near-repdigit perfect powers

Use the location of the single exceptional digit to choose between real
approximation and congruences. A repeated zero gives a monomial, which can
be classified directly by removing the largest possible power of ten.
-/

namespace MetaMathlibExt

open MathlibExt.NumberTheory.NearRepdigit

private lemma digit_equation (c : ℕ) (L : List ℕ)
    (h : (L.filter (fun a ↦ a != c)).length = 1) :
    ∃ d ∈ L, d ≠ c ∧ ∃ n < L.length, 9 * ((Nat.ofDigits 10 L : ℕ) : ℤ) + c =
      c * 10 ^ L.length + 9 * ((d : ℤ) - c) * 10 ^ n := by
  induction L with
  | nil => simp at h
  | cons d L ih =>
    by_cases hd : d = c
    · subst d
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨d, hd, hne, n, hn, he⟩ := ih h
      refine ⟨d, List.mem_cons_of_mem _ hd, hne, n + 1, by simpa, ?_⟩
      rw [Nat.ofDigits_cons, List.length_cons, pow_succ, pow_succ]
      push_cast at he ⊢
      linear_combination 10 * he
    · have htail : ∀ a ∈ L, a = c := by simpa [hd] using h
      refine ⟨d, by simp, hd, 0, by simp, ?_⟩
      -- Once the head differs, every remaining digit equals c.
      have he : 9 * ((Nat.ofDigits 10 L : ℕ) : ℤ) + c = c * 10 ^ L.length := by
        clear ih h
        induction L with
        | nil => simp
        | cons a L ih =>
          obtain ⟨rfl, hL⟩ := List.forall_mem_cons.mp htail
          specialize ih hL
          rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
          push_cast at ih ⊢
          linear_combination 10 * ih
      rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
      push_cast at he ⊢
      linear_combination 10 * he

private lemma short_monomial {x r d l : ℕ} (hl : 3 ≤ l) (hr : r < l) (hd : 0 < d)
    (hu : d < 10) (hx : x ^ l = d * 10 ^ r) : r = 0 ∧ (d = 1 ∨ d = 8 ∧ l = 3) := by
  have hp : 0 < x := by
    by_contra! h
    rw [show x = 0 by omega, zero_pow (by omega : l ≠ 0)] at hx
    exact (by positivity : 0 < d * 10 ^ r).ne hx
  have hz : r = 0 := by
    by_contra h
    have ht : 10 ∣ x ^ l := hx.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self 10 h) d
    have h2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 10) ht)
    have h5 : 5 ∣ x :=
      (by decide : Nat.Prime 5).dvd_of_dvd_pow (dvd_trans (by decide : 5 ∣ 10) ht)
    have hm : 10 ≤ x :=
      Nat.le_of_dvd hp ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5)
    have ht' : d * 10 ^ r < 10 ^ l := by
      calc
        _ < 10 * 10 ^ r := Nat.mul_lt_mul_of_pos_right hu (by positivity)
        _ = 10 ^ (r + 1) := by ring
        _ ≤ 10 ^ l := Nat.pow_le_pow_right (by decide) hr
    exact ht'.not_ge ((Nat.pow_le_pow_left hm l).trans hx.le)
  rw [hz, pow_zero, mul_one] at hx
  have h3 : x ^ 3 ≤ d := (Nat.pow_le_pow_right hp hl).trans hx.le
  have hb : x < 3 := by
    by_contra! h
    have ht := (Nat.pow_le_pow_left h 3).trans h3
    norm_num at ht
    omega
  refine ⟨hz, ?_⟩
  interval_cases x
  · left
    simpa using hx.symm
  · right
    have he : l = 3 := by
      by_contra e
      have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ l by omega)).trans hx.le
      norm_num at ht
      omega
    exact ⟨by rw [← hx, he]; norm_num, he⟩

private lemma zero_digit {x n d l : ℕ} (hl : 3 ≤ l) (hd : 0 < d) (hu : d < 10)
    (hx : x ^ l = d * 10 ^ n) :
    (∃ t : ℕ, x ^ l = 10 ^ (l * t)) ∨ (l = 3 ∧ ∃ t : ℕ, x ^ l = 8 * 10 ^ (3 * t)) := by
  let t := n / l
  let r := n % l
  have he : n = l * t + r := (Nat.div_add_mod _ _).symm
  have hp : x ^ l = (10 ^ t) ^ l * (d * 10 ^ r) := by
    rw [hx, he, pow_add, mul_comm l, pow_mul]
    ring
  have hdvd : 10 ^ t ∣ x :=
    (Nat.pow_dvd_pow_iff (by omega : l ≠ 0)).mp (hp.symm ▸ dvd_mul_right _ _)
  obtain ⟨z, hz⟩ := hdvd
  have hz' : z ^ l = d * 10 ^ r := by
    rw [hz, mul_pow] at hp
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hp
  obtain ⟨hr, hcase⟩ := short_monomial hl (Nat.mod_lt _ (by omega)) hd hu hz'
  change r = 0 at hr
  rw [hr, add_zero] at he
  rcases hcase with hd' | ⟨hd', hl'⟩
  · exact Or.inl ⟨t, by rw [hx, he, hd', one_mul]⟩
  · exact Or.inr ⟨hl', t, by rw [hx, he, hd', hl']⟩

private lemma finite_digit_pairs {l : ℕ} (hl : 3 ≤ l) :
    Set.Finite {x : ℕ | ∃ c d : ℕ, 0 < c ∧ c < 10 ∧ d < 10 ∧
      ∃ m n : ℕ, n < m ∧ x ^ l < 10 ^ m ∧
        9 * (x : ℤ) ^ l + c = c * 10 ^ m + 9 * ((d : ℤ) - c) * 10 ^ n} := by
  have hf (c d : Fin 10) :=
    (finite_small_positions hl (Nat.zero_lt_succ c.val) d.isLt).union
      (finite_large_positions hl (Nat.zero_lt_succ c.val))
  apply (Set.finite_iUnion fun c ↦ Set.finite_iUnion (hf c)).subset
  rintro x ⟨c, d, hc, hc', hd, m, n, hn, hx, he⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  refine Set.mem_iUnion.mpr ⟨⟨c, by omega⟩, Set.mem_iUnion.mpr ⟨⟨d, hd⟩, ?_⟩⟩
  rcases lt_or_ge (n + n) m with h | h
  · exact Or.inl ⟨m, n, h, hx, he⟩
  refine Or.inr ⟨m, n, h, hx, ?_⟩
  change (10 : ℤ) ^ n ∣ 9 * (x : ℤ) ^ l + (c.succ : ℤ)
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow _ hn.le) _) (dvd_mul_left _ _)

/-- **Perfect powers with all decimal digits equal but one (Kihel–Luca).** Fix a natural number
$l \ge 3$. There are only finitely many perfect $l$-th powers $y = x^l$ ($x \in \mathbb{N}$) whose
decimal digits are all equal but one, that is, some digit $c$ occurs in the decimal
representation of $y$ and exactly one digit position of $y$ holds a digit other than $c$, apart
from the powers $10^{ln}$ ($n \in \mathbb{N}$) and, when $l = 3$, the cubes $8 \cdot 10^{3n}$
($n \in \mathbb{N}$).

Source: Omar Kihel and Florian Luca, "Perfect Powers with All Equal Digits
but One," Journal of Integer Sequences 8 (2005), Article 05.5.7, Theorem 1
(label thm:1), lines 134–140,
https://cs.uwaterloo.ca/journals/JIS/VOL8/Kihel/kihel7.tex. -/
public theorem finite_near_repdigit_perfect_powers (l : ℕ) (hl : 3 ≤ l) :
  Set.Finite
    { y : ℕ | (∃ x : ℕ, y = x ^ l) ∧
    (∃ c : ℕ, c < 10 ∧ c ∈ Nat.digits 10 y ∧
    (List.filter (fun a => a != c) (Nat.digits 10 y)).length = 1) ∧ ¬
    ((∃ n : ℕ, y = 10 ^ (l * n)) ∨ (l = 3 ∧ ∃ n : ℕ, y = 8 * 10 ^ (3 * n))) } := by
  apply ((finite_digit_pairs hl).image (fun x ↦ x ^ l)).subset
  rintro _ ⟨⟨x, rfl⟩, ⟨c, hc, _, hfilter⟩, hne⟩
  obtain ⟨d, hd, hdc, n, hn, he⟩ := digit_equation c (Nat.digits 10 (x ^ l)) hfilter
  rw [Nat.ofDigits_digits, Nat.cast_pow] at he
  have hd' := Nat.digits_lt_base (by decide : 1 < 10) hd
  rcases Nat.eq_zero_or_pos c with rfl | hc'
  · have hz : (x : ℤ) ^ l = d * 10 ^ n := by
      push_cast at he
      linarith
    exact (hne (zero_digit hl (Nat.pos_of_ne_zero hdc) hd' (n := n)
      (by exact_mod_cast hz))).elim
  exact ⟨x, ⟨c, d, hc', hc, hd', _, n, hn, Nat.lt_base_pow_length_digits (by decide), he⟩, rfl⟩

end MetaMathlibExt
