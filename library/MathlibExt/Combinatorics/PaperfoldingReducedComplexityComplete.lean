/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PaperfoldingReducedComplexity
import Mathlib.Data.List.Iterate

/-!
# Remaining reduced complexities of the paperfolding word

Proves the remaining four statements from John M. Campbell, James D. Currie, and Narad Rampersad,
*Reduced Complexities for Sequences Over Finite Alphabets*, INTEGERS 26 (2026), Article A34:

* `rhoRed_paperfolding_eight_mul_add_three` (Lemma 7): `ρ^red_f(8n + 3) = 6` for all `n : ℕ`.
* `rhoRed_paperfolding_eight_mul_add_five` (Lemma 8): `ρ^red_f(8n + 5) = 6` for all `n : ℕ`.
* `rhoRed_paperfolding_eight_mul_add_seven` (Lemma 9): `ρ^red_f(8n + 7) = 6` for all `n : ℕ`.
* `rhoRed_paperfolding_mod_eight` (Theorem 2): for every `n ≥ 2`, `ρ^red_f(n) = 4` when
  `n % 8 ∈ {0, 1, 2, 4, 6}` and `ρ^red_f(n) = 6` when `n % 8 ∈ {3, 5, 7}`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.ReducedComplexitiesWanted

open InfiniteWord

private theorem altWord_injective (base : ℕ) (hbase : 1 ≤ base) :
    Function.Injective (fun p : Bool × Fin 3 => List.iterate Bool.not p.1 (base + p.2.val)) := by
  rintro ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ h
  have hlen : base + r₁.val = base + r₂.val := by
    have := congrArg List.length h
    simpa [List.length_iterate] using this
  have hr : r₁ = r₂ := Fin.ext (by omega)
  subst hr
  have hhead : a₁ = a₂ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : base + r₁.val ≠ 0)
    dsimp only at h
    rw [hm] at h
    simp only [List.iterate] at h
    exact (List.cons.inj h).1
  subst hhead
  rfl

private theorem exists_letter_mod_two (N : ℕ) (a b : Bool) :
    ∃ i, N ≤ i ∧ i % 2 = a.toNat ∧ paperfoldingSeq i = b := by
  cases a
  · refine ⟨2 * (2 * N + b.toNat), by omega, by simp, ?_⟩
    rw [paperfoldingSeq_even]
    cases b <;> simp
  · refine ⟨2 * (2 * (2 * N + b.toNat)) + 1, by omega, by simp, ?_⟩
    rw [paperfoldingSeq_odd, paperfoldingSeq_even]
    cases b <;> simp

private theorem equal_endpoints_mod_four_three (m : ℕ) (a b : Bool) :
    ∃ j, paperfoldingSeq j = b ∧ paperfoldingSeq (2 * (j + 1)) = a ∧
      paperfoldingSeq (j + 2 * m + 1) = b := by
  have hpar : m % 2 = 0 ∨ m % 2 = 1 := by omega
  cases a
  · let p := decide (m % 2 = b.toNat)
    obtain ⟨t, _, ht, hb⟩ := exists_letter_mod_two 0 p b
    refine ⟨2 * t + 1, (paperfoldingSeq_odd t).trans hb, ?_, ?_⟩
    · rw [paperfoldingSeq_even]
      simp [show (2 * t + 1 + 1) % 2 = 0 by omega]
    · rw [show 2 * t + 1 + 2 * m + 1 = 2 * (t + m + 1) by omega, paperfoldingSeq_even]
      dsimp [p] at ht
      cases b <;> rcases hpar with hm | hm <;> simp [hm] at ht ⊢ <;> omega
  · let p := decide (m % 2 ≠ b.toNat)
    obtain ⟨s, hs, hp, hb⟩ := exists_letter_mod_two m p b
    let t := s - m
    have ht : t + m = s := by dsimp [t]; omega
    refine ⟨2 * t, ?_, ?_, ?_⟩
    · rw [paperfoldingSeq_even]
      dsimp [p] at hp
      cases b <;> rcases hpar with hm | hm <;> simp [hm] at hp ⊢ <;> omega
    · rw [paperfoldingSeq_even]
      simp [show (2 * t + 1) % 2 = 1 by omega]
    · rwa [show 2 * t + 2 * m + 1 = 2 * s + 1 by omega, paperfoldingSeq_odd]

open rhoRed_paperfolding_two_mul in
private theorem red_mod_four_three_even_start (m j : ℕ) :
    redWord (factorList paperfoldingSeq (4 * m + 3) (2 * j)) =
      List.iterate Bool.not (paperfoldingSeq (2 * j)) (2 * m + 2) := by
  have h := red_factor_even_start (2 * m + 1) j 0 1 (red_factor_one _)
  simpa only [show 2 * (2 * m + 1) + 0 + 1 = 4 * m + 3 by omega,
    show 1 + (2 * m + 1) = 2 * m + 2 by omega] using h

open rhoRed_paperfolding_two_mul in
private theorem red_mod_four_three_odd_start (m j : ℕ) :
    redWord (factorList paperfoldingSeq (4 * m + 3) (2 * j + 1)) =
      List.iterate Bool.not (paperfoldingSeq j)
        (2 * m + 1 +
          (decide (paperfoldingSeq (2 * (j + 1)) ≠ paperfoldingSeq (j + 2 * m + 1))).toNat +
          (decide (paperfoldingSeq j ≠ paperfoldingSeq (2 * (j + 1)))).toNat) := by
  have hlast : paperfoldingSeq (2 * (j + 1 + 2 * m)) = paperfoldingSeq (2 * (j + 1)) := by
    have hp : (j + 1 + 2 * m) % 2 = (j + 1) % 2 := by omega
    simp only [paperfoldingSeq_even, hp]
  have htail := red_even_length_even_start (2 * m) (j + 1)
  simp only [reducedWord, firstLetterAndChange] at htail
  rw [Nat.add_right_comm (2 * m) _ 1, hlast,
    show 2 * (j + 1 + 2 * m) + 1 = 2 * (j + 2 * m + 1) + 1 by omega,
    paperfoldingSeq_odd] at htail
  have hred := red_factor_succ (4 * m + 1) (2 * j + 1) _ (by
    simpa only [show 4 * m + 1 + 1 = 2 * (2 * m + 1) by omega,
      show 2 * j + 1 + 1 = 2 * (j + 1) by omega] using htail)
  simpa only [show 4 * m + 1 + 1 + 1 = 4 * m + 3 by omega,
    show 2 * j + 1 + 1 = 2 * (j + 1) by omega, paperfoldingSeq_odd] using hred

/-- For length `n` and positive `base` (`hbase`), suppose reductions alternate from the first
letter, with length `base + 1` at even starts (`heven`) and `base` plus two Boolean increments
at odd starts (`hodd`). If each first letter occurs at lengths `base` and `base + 2`
(`hextreme`), there are six distinct reductions. -/
private theorem rhoRed_paperfolding_eq_six {n base : ℕ} (hbase : 1 ≤ base)
    (heven : ∀ j, redWord (factorList paperfoldingSeq n (2 * j)) =
      List.iterate Bool.not (paperfoldingSeq (2 * j)) (base + 1))
    (hodd : ∀ j, ∃ b c : Bool, redWord (factorList paperfoldingSeq n (2 * j + 1)) =
      List.iterate Bool.not (paperfoldingSeq j) (base + b.toNat + c.toNat))
    (hextreme : ∀ a b : Bool, ∃ i, redWord (factorList paperfoldingSeq n i) =
      List.iterate Bool.not a (base + 2 * b.toNat)) :
    rhoRed paperfoldingSeq n = 6 := by
  have hrange :
      Set.range (fun i => redWord (factorList paperfoldingSeq n i)) =
        Set.range (fun p : Bool × Fin 3 => List.iterate Bool.not p.1 (base + p.2.val)) := by
    ext w
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
      · exact ⟨⟨paperfoldingSeq (2 * j), 1⟩, (heven j).symm⟩
      · obtain ⟨b, c, hj⟩ := hodd j
        have hbc : b.toNat + c.toNat < 3 :=
          Nat.lt_succ_of_le (Nat.add_le_add b.toNat_le c.toNat_le)
        exact ⟨⟨paperfoldingSeq j, ⟨_, hbc⟩⟩, by rw [hj, Nat.add_assoc]⟩
    · rintro ⟨⟨a, ⟨r, hr⟩⟩, rfl⟩
      rcases r with _ | _ | _ | r
      · exact hextreme a false
      · refine ⟨2 * a.toNat, ?_⟩
        rw [heven, paperfoldingSeq_even]
        cases a <;> simp
      · exact hextreme a true
      · omega
  rw [rhoRed_eq_ncard_range, hrange, Set.ncard_range_of_injective (altWord_injective base hbase)]
  simp [Nat.card_eq_fintype_card]

private theorem rhoRed_paperfolding_four_mul_add_three (m : ℕ) :
    rhoRed paperfoldingSeq (4 * m + 3) = 6 := by
  refine rhoRed_paperfolding_eq_six (base := 2 * m + 1) (by omega)
    (red_mod_four_three_even_start m) (fun j => ⟨_, _, red_mod_four_three_odd_start m j⟩) ?_
  intro a b
  obtain ⟨j, hj, ha, hr⟩ := equal_endpoints_mod_four_three m (if b then !a else a) a
  refine ⟨2 * j + 1, ?_⟩
  rw [red_mod_four_three_odd_start, hj, ha, hr]
  cases a <;> cases b <;> simp

private theorem red_eight_mul_add_five_even_start (n j : ℕ) :
    redWord (factorList paperfoldingSeq (8 * n + 5) (2 * j)) =
      List.iterate Bool.not (paperfoldingSeq (2 * j)) (4 * n + 3) := by
  simpa only [show 4 * (2 * n + 1) + 1 = 8 * n + 5 by omega,
    show 2 * (2 * n + 1) + 1 = 4 * n + 3 by omega] using
    red_paperfolding_mod_four_one_even_start (2 * n + 1) j

private theorem red_eight_mul_add_five_odd_start (n j : ℕ) :
    redWord (factorList paperfoldingSeq (8 * n + 5) (2 * j + 1)) =
      List.iterate Bool.not (paperfoldingSeq j)
        (4 * n + 2 +
          (decide (paperfoldingSeq (2 * j) ≠ paperfoldingSeq (j + 4 * n + 2))).toNat +
          (decide (paperfoldingSeq j ≠ !paperfoldingSeq (2 * j))).toNat) := by
  simpa only [show 4 * (2 * n + 1) + 1 = 8 * n + 5 by omega,
    show 2 * (2 * n + 1) = 4 * n + 2 by omega, Nat.add_assoc j (4 * n) 2] using
    red_paperfolding_mod_four_one_odd_start (2 * n + 1) j (by omega)

private theorem exists_odd_pair_eight_mul_add_five (n : ℕ) (a : Bool) :
    ∃ t, paperfoldingSeq t = a ∧ paperfoldingSeq (t + (2 * n + 1)) = !a := by
  -- Choose `i` with letter `!a` so that the parity of `i - n` gives the first letter `a`.
  obtain ⟨i, hi, hp, ha⟩ := exists_letter_mod_two n (decide ((n + a.toNat) % 2 = 1)) (!a)
  refine ⟨2 * (i - n), ?_, ?_⟩
  · rw [paperfoldingSeq_even]
    by_cases h : (n + a.toNat) % 2 = 1 <;> simp [h] at hp <;>
      cases a <;> simp at h ⊢ <;> omega
  · rwa [show 2 * (i - n) + (2 * n + 1) = 2 * i + 1 by omega, paperfoldingSeq_odd]

/-- **Reduced complexity of the paperfolding word at lengths 8n + 3.** Let $f$ be the regular
paperfolding sequence and let $\rho^{\mathrm{red}}_f(n)$ be the number of distinct reductions of
length-$n$ factors of $f$. For every natural number $n$, $\rho^{\mathrm{red}}_f(8n+3) = 6$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Lemma 7. -/
theorem rhoRed_paperfolding_eight_mul_add_three (n : ℕ) :
    rhoRed paperfoldingSeq (8 * n + 3) = 6 := by
  simpa only [show 4 * (2 * n) + 3 = 8 * n + 3 by omega] using
    rhoRed_paperfolding_four_mul_add_three (2 * n)

/-- **Reduced complexity of the paperfolding word at lengths 8n + 5.** Let $f$ be the regular
paperfolding sequence and let $\rho^{\mathrm{red}}_f(n)$ be the number of distinct reductions of
length-$n$ factors of $f$. For every natural number $n$, $\rho^{\mathrm{red}}_f(8n+5) = 6$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Lemma 8. -/
theorem rhoRed_paperfolding_eight_mul_add_five (n : ℕ) :
    rhoRed paperfoldingSeq (8 * n + 5) = 6 := by
  refine rhoRed_paperfolding_eq_six (base := 4 * n + 2) (by omega)
    (red_eight_mul_add_five_even_start n) (fun j => ⟨_, _, red_eight_mul_add_five_odd_start n j⟩) ?_
  intro a b
  by_cases hab : a = b
  · subst b
    obtain ⟨t, ht1, ht2⟩ := exists_odd_pair_eight_mul_add_five n a
    refine ⟨2 * (2 * t + 1) + 1, ?_⟩
    rw [red_eight_mul_add_five_odd_start, paperfoldingSeq_odd, ht1,
      show 2 * t + 1 + 4 * n + 2 = 2 * (t + (2 * n + 1)) + 1 by omega,
      paperfoldingSeq_odd, ht2, paperfoldingSeq_even]
    cases a <;> simp [show (2 * t + 1) % 2 = 1 by omega]
  · refine ⟨2 * (2 * a.toNat) + 1, ?_⟩
    have h : paperfoldingSeq (2 * a.toNat + 4 * n + 2) = !a := by
      rw [show 2 * a.toNat + 4 * n + 2 = 2 * (a.toNat + 2 * n + 1) by omega, paperfoldingSeq_even]
      cases a <;> simp
      omega
    rw [red_eight_mul_add_five_odd_start, h, paperfoldingSeq_even, paperfoldingSeq_even,
      Bool.eq_not_of_ne (Ne.symm hab)]
    cases a <;> rfl

/-- **Reduced complexity of the paperfolding word at lengths 8n + 7.** Let $f$ be the regular
paperfolding sequence and let $\rho^{\mathrm{red}}_f(n)$ be the number of distinct reductions of
length-$n$ factors of $f$. For every natural number $n$, $\rho^{\mathrm{red}}_f(8n+7) = 6$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Lemma 9. -/
theorem rhoRed_paperfolding_eight_mul_add_seven (n : ℕ) :
    rhoRed paperfoldingSeq (8 * n + 7) = 6 := by
  simpa only [show 4 * (2 * n + 1) + 3 = 8 * n + 7 by omega] using
    rhoRed_paperfolding_four_mul_add_three (2 * n + 1)

/-- **Reduced complexity of the paperfolding word.** Let $f$ be the regular paperfolding
sequence and let $\rho^{\mathrm{red}}_f(n)$ be the number of distinct reductions of length-$n$
factors of $f$. For every $n \ge 2$, $\rho^{\mathrm{red}}_f(n) = 4$ if $n \equiv 0, 1, 2, 4$ or
$6 \pmod 8$, and $\rho^{\mathrm{red}}_f(n) = 6$ if $n \equiv 3, 5$ or $7 \pmod 8$.

The bound $n \ge 2$ is needed: $\rho^{\mathrm{red}}_f(1) = 2$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Theorem 2. -/
theorem rhoRed_paperfolding_mod_eight (n : ℕ) (hn : 2 ≤ n) :
    (n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 6 →
      rhoRed paperfoldingSeq n = 4) ∧
    (n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 →
      rhoRed paperfoldingSeq n = 6) := by
  constructor
  · rintro (h | h | h | h | h)
    · rw [show n = 2 * (n / 2) by omega]
      exact rhoRed_paperfolding_two_mul (n / 2) (by omega)
    · rw [show n = 8 * (n / 8) + 1 by omega]
      exact rhoRed_paperfolding_eight_mul_add_one (n / 8) (by omega)
    · rw [show n = 2 * (n / 2) by omega]
      exact rhoRed_paperfolding_two_mul (n / 2) (by omega)
    · rw [show n = 2 * (n / 2) by omega]
      exact rhoRed_paperfolding_two_mul (n / 2) (by omega)
    · rw [show n = 2 * (n / 2) by omega]
      exact rhoRed_paperfolding_two_mul (n / 2) (by omega)
  · rintro (h | h | h)
    · rw [show n = 8 * (n / 8) + 3 by omega]
      exact rhoRed_paperfolding_eight_mul_add_three (n / 8)
    · rw [show n = 8 * (n / 8) + 5 by omega]
      exact rhoRed_paperfolding_eight_mul_add_five (n / 8)
    · rw [show n = 8 * (n / 8) + 7 by omega]
      exact rhoRed_paperfolding_eight_mul_add_seven (n / 8)

end MathlibExt.Combinatorics.ReducedComplexitiesWanted
