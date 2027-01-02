/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RightSpecialFactors
public import MathlibExt.Combinatorics.Words.ThueMorseQuarto

/-!
# Factor complexity and right-special factors of the Thue–Morse Quarto word

Binary morphism rules and the unique initial prefix give a recurrence for factor complexity.
A finite transition certificate establishes the initial counts, and strong induction proves
the four complexity formulas. Their first differences give the right-special counts,
including the transitions between dyadic intervals.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Proposition 33 (`jis-2026-26.4.1-prop-33`).
-/

namespace MetaMathlibExt

private theorem quarto_binary_step (m : ℕ) (hm : 0 < m) :
    thueMorseQuarto (2 * m) = !thueMorseQuarto m ∧
      thueMorseQuarto (2 * m + 1) = thueMorseQuarto m := by
  have parity (k : ℕ) : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
    simp only [← decide_not, decide_eq_decide]
    omega
  have he : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
    have h := Nat.log_two_bit (b := false) hm.ne'
    simpa only [Nat.bit_val, Bool.toNat_false, Nat.add_zero] using h
  have ho : Nat.log 2 (2 * m + 1) = Nat.log 2 m + 1 := by
    have h := Nat.log_two_bit (b := true) hm.ne'
    simpa only [Nat.bit_val, Bool.toNat_true, Nat.add_comm] using h
  simp only [thueMorseQuarto_eq_xor, thueMorse_double, thueMorse_double_add_one,
    he, ho, parity]
  cases thueMorse m <;> cases decide (Nat.log 2 m % 2 = 1) <;> decide +kernel

private theorem quarto_pair (m : ℕ) :
    thueMorseQuarto (2 * m + 1) = !thueMorseQuarto (2 * m) := by
  cases m with
  | zero => decide +kernel
  | succ m =>
    obtain ⟨he, ho⟩ := quarto_binary_step (m + 1) (by omega)
    rw [he, ho, Bool.not_not]

private theorem quarto_equal_adjacent_parity (s : ℕ)
    (h : thueMorseQuarto s = thueMorseQuarto (s + 1)) : s % 2 = 1 := by
  by_contra hs
  have he : s = 2 * (s / 2) := by omega
  have hp := quarto_pair (s / 2)
  rw [← he] at hp
  rw [← h] at hp
  cases hq : thueMorseQuarto s <;>
    simp only [hq, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false] at hp

private theorem quarto_no_constant_triple (s : ℕ) :
    ¬ (thueMorseQuarto s = thueMorseQuarto (s + 1) ∧
      thueMorseQuarto (s + 1) = thueMorseQuarto (s + 2)) := by
  rintro ⟨h₁, h₂⟩
  have hp₁ := quarto_equal_adjacent_parity s h₁
  have hp₂ := quarto_equal_adjacent_parity (s + 1) (by simpa only [Nat.add_assoc] using h₂)
  omega

private theorem quarto_prefix_unique (s : ℕ)
    (h : ∀ j : Fin 9, thueMorseQuarto (s + j) = thueMorseQuarto j) : s = 0 := by
  -- The equal letters at `s + 3` make `s` even. The halved position then repeats a letter
  -- both at `m` and at `m + 3`, and those two positions cannot both be odd.
  have hodd := quarto_equal_adjacent_parity (s + 3)
    ((h 3).trans (.trans (by decide +kernel) (h 4).symm))
  by_contra hs
  obtain ⟨m, rfl⟩ : ∃ m, s = 2 * m := ⟨s / 2, by omega⟩
  have half (i : ℕ) (hi : i < 5) : thueMorseQuarto (m + i) = !thueMorseQuarto (2 * i) := by
    rw [← h ⟨2 * i, by omega⟩, ← Nat.mul_add, (quarto_binary_step (m + i) (by omega)).1,
      Bool.not_not]
  have hp₀ := quarto_equal_adjacent_parity m
    ((half 0 (by decide)).trans (.trans (by decide +kernel) (half 1 (by decide)).symm))
  have hp₃ := quarto_equal_adjacent_parity (m + 3)
    ((half 3 (by decide)).trans (.trans (by decide +kernel) (half 4 (by decide)).symm))
  omega

private def evenLift (n : ℕ) (r : Fin 2) (v : Fin (n + r) → Bool) :
    Fin (2 * n + r) → Bool := fun j =>
  if j.val % 2 = 0 then !v ⟨j.val / 2, by omega⟩ else v ⟨j.val / 2, by omega⟩

private def oddLift (n : ℕ) (r : Fin 2) (v : Fin (n + 1) → Bool) :
    Fin (2 * n + r) → Bool := fun j =>
  if h : j.val % 2 = 0 then v ⟨j.val / 2, by omega⟩
  else !v ⟨j.val / 2 + 1, by omega⟩

private theorem evenLift_injective (n : ℕ) (r : Fin 2) :
    Function.Injective (evenLift n r) := by
  intro u v h
  funext j
  have he := congrFun h ⟨2 * j.val, by omega⟩
  have hmod : (2 * j.val) % 2 = 0 := by omega
  have hdiv : (2 * j.val) / 2 = j.val := by omega
  simp only [evenLift, hmod, ite_true, hdiv] at he
  simpa only [Bool.not_not] using congrArg Bool.not he

private theorem oddLift_injective (n : ℕ) (hn : 1 ≤ n) (r : Fin 2) :
    Function.Injective (oddLift n r) := by
  intro u v h
  funext j
  by_cases hj : j.val = 0
  · have he := congrFun h ⟨0, by omega⟩
    have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hj']
    simpa [oddLift] using he
  · have he := congrFun h ⟨2 * j.val - 1, by omega⟩
    have hmod : (2 * j.val - 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * j.val - 1) / 2 + 1 = j.val := by omega
    simp only [oddLift, hmod, dite_false, hdiv] at he
    simpa only [Bool.not_not] using congrArg Bool.not he

private theorem evenLift_factor (w t : ℕ → Bool)
    (he : ∀ m, t (2 * m) = !w m) (ho : ∀ m, t (2 * m + 1) = w m)
    (n s : ℕ) (r : Fin 2) :
    evenLift n r (InfiniteWord.factor w (n + r) s) =
      InfiniteWord.factor t (2 * n + r) (2 * s) := by
  funext j
  simp only [evenLift, InfiniteWord.factor_apply]
  by_cases hj : j.val % 2 = 0
  · rw [ite_eq_left hj, show 2 * s + j.val = 2 * (s + j.val / 2) by omega, he]
  · rw [ite_eq_right hj, show 2 * s + j.val = 2 * (s + j.val / 2) + 1 by omega, ho]

private theorem oddLift_factor (w t : ℕ → Bool)
    (he : ∀ m, t (2 * m) = !w m) (ho : ∀ m, t (2 * m + 1) = w m)
    (n s : ℕ) (r : Fin 2) :
    oddLift n r (InfiniteWord.factor w (n + 1) s) =
      InfiniteWord.factor t (2 * n + r) (2 * s + 1) := by
  funext j
  simp only [oddLift, InfiniteWord.factor_apply]
  by_cases hj : j.val % 2 = 0
  · rw [dite_eq_left hj, show 2 * s + 1 + j.val = 2 * (s + j.val / 2) + 1 by omega, ho]
  · rw [dite_eq_right hj, show 2 * s + 1 + j.val = 2 * (s + (j.val / 2 + 1)) by omega, he]

private theorem lifted_factorSet (w t : ℕ → Bool)
    (he : ∀ m, t (2 * m) = !w m) (ho : ∀ m, t (2 * m + 1) = w m)
    (n : ℕ) (r : Fin 2) :
    InfiniteWord.factorSet t (2 * n + r) =
      evenLift n r '' InfiniteWord.factorSet w (n + r) ∪
        oddLift n r '' InfiniteWord.factorSet w (n + 1) := by
  ext v
  constructor
  · rintro ⟨s, rfl⟩
    by_cases hs : s % 2 = 0
    · left
      refine ⟨InfiniteWord.factor w (n + r) (s / 2), ⟨s / 2, rfl⟩, ?_⟩
      rw [evenLift_factor w t he ho, show 2 * (s / 2) = s by omega]
    · right
      refine ⟨InfiniteWord.factor w (n + 1) (s / 2), ⟨s / 2, rfl⟩, ?_⟩
      rw [oddLift_factor w t he ho, show 2 * (s / 2) + 1 = s by omega]
  · rintro (⟨u, ⟨s, rfl⟩, rfl⟩ | ⟨u, ⟨s, rfl⟩, rfl⟩)
    · exact ⟨2 * s, (evenLift_factor w t he ho n s r).symm⟩
    · exact ⟨2 * s + 1, (oddLift_factor w t he ho n s r).symm⟩

private theorem lifted_factorSet_disjoint (w : ℕ → Bool)
    (htriple : ∀ s, ¬ (w s = w (s + 1) ∧ w (s + 1) = w (s + 2)))
    (n : ℕ) (hn : 2 ≤ n) (r : Fin 2) :
    Disjoint (evenLift n r '' InfiniteWord.factorSet w (n + r))
      (oddLift n r '' InfiniteWord.factorSet w (n + 1)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, _, rfl⟩ ⟨v, ⟨s, rfl⟩, h⟩
  have h₀ := congrFun h ⟨0, by omega⟩
  have h₁ := congrFun h ⟨1, by omega⟩
  have h₂ := congrFun h ⟨2, by omega⟩
  have h₃ := congrFun h ⟨3, by omega⟩
  simp [evenLift, oddLift, InfiniteWord.factor_apply] at h₀ h₁ h₂ h₃
  apply htriple s
  constructor
  · exact h₀.trans h₁.symm
  · exact h₂.trans h₃.symm

private theorem complexity_binary_morphism (w t : ℕ → Bool)
    (he : ∀ m, t (2 * m) = !w m) (ho : ∀ m, t (2 * m + 1) = w m)
    (htriple : ∀ s, ¬ (w s = w (s + 1) ∧ w (s + 1) = w (s + 2)))
    (n : ℕ) (hn : 2 ≤ n) (r : Fin 2) :
    wordFactorComplexity t (2 * n + r) =
      wordFactorComplexity w (n + r) + wordFactorComplexity w (n + 1) := by
  rw [wordFactorComplexity, lifted_factorSet w t he ho n r,
    Set.ncard_union_eq (lifted_factorSet_disjoint w htriple n hn r),
    Set.ncard_image_of_injective _ (evenLift_injective n r),
    Set.ncard_image_of_injective _ (oddLift_injective n (by omega) r)]
  rfl

private def quartoChanged (m : ℕ) : Bool := if m = 0 then true else thueMorseQuarto m

private theorem quartoChanged_step (m : ℕ) :
    thueMorseQuarto (2 * m) = !quartoChanged m ∧
      thueMorseQuarto (2 * m + 1) = quartoChanged m := by
  cases m with
  | zero => decide +kernel
  | succ m => simpa only [quartoChanged, Nat.succ_ne_zero, ite_false] using
      quarto_binary_step (m + 1) (by omega)

private theorem quartoChanged_no_triple (s : ℕ) :
    ¬ (quartoChanged s = quartoChanged (s + 1) ∧
      quartoChanged (s + 1) = quartoChanged (s + 2)) := by
  cases s with
  | zero => decide +kernel
  | succ s =>
    simpa only [quartoChanged, Nat.succ_ne_zero, ite_false,
      Nat.succ_add, Nat.add_succ] using quarto_no_constant_triple (s + 1)

private theorem quartoChanged_prefix_not_factor (n : ℕ) (hn : 5 ≤ n) :
    InfiniteWord.factor quartoChanged n 0 ∉ InfiniteWord.factorSet thueMorseQuarto n := by
  rintro ⟨s, hs⟩
  have h (i : ℕ) (hi : i < 5) : thueMorseQuarto (s + i) = quartoChanged i := by
    simpa only [InfiniteWord.factor_apply, Nat.zero_add] using congrFun hs ⟨i, by omega⟩
  have hp₀ := quarto_equal_adjacent_parity s
    ((h 0 (by decide)).trans (.trans (by decide +kernel) (h 1 (by decide)).symm))
  have hp₃ := quarto_equal_adjacent_parity (s + 3)
    ((h 3 (by decide)).trans (.trans (by decide +kernel) (h 4 (by decide)).symm))
  omega

private theorem quartoChanged_factor_pos (n s : ℕ) (hs : 0 < s) :
    InfiniteWord.factor quartoChanged n s = InfiniteWord.factor thueMorseQuarto n s := by
  funext j
  simp only [InfiniteWord.factor_apply, quartoChanged]
  rw [ite_eq_right (by omega)]

private theorem quartoChanged_complexity (n : ℕ) (hn : 9 ≤ n) :
    wordFactorComplexity quartoChanged n = wordFactorComplexity thueMorseQuarto n := by
  have htail : InfiniteWord.factor quartoChanged n ∘ Nat.succ =
      InfiniteWord.factor thueMorseQuarto n ∘ Nat.succ :=
    funext fun s => quartoChanged_factor_pos n (s + 1) s.succ_pos
  simp only [wordFactorComplexity, InfiniteWord.factorSet]
  rw [← Nat.range_of_succ, ← Nat.range_of_succ (InfiniteWord.factor thueMorseQuarto n), htail,
    Set.singleton_union, Set.singleton_union, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem]
  · rintro ⟨s, hs⟩
    exact s.succ_ne_zero (quarto_prefix_unique (s + 1) fun j => by
      simpa only [Function.comp_apply, InfiniteWord.factor_apply, Nat.zero_add] using
        congrFun hs ⟨j, by omega⟩)
  · rintro ⟨s, hs⟩
    exact quartoChanged_prefix_not_factor n (by omega) ⟨s + 1, hs⟩

private theorem quarto_complexity_recurrence (n : ℕ) (hn : 9 ≤ n) (r : Fin 2) :
    wordFactorComplexity thueMorseQuarto (2 * n + r) =
      wordFactorComplexity thueMorseQuarto (n + r) +
        wordFactorComplexity thueMorseQuarto (n + 1) := by
  rw [complexity_binary_morphism quartoChanged thueMorseQuarto
    (fun m => (quartoChanged_step m).1) (fun m => (quartoChanged_step m).2)
    quartoChanged_no_triple n (by omega) r,
    quartoChanged_complexity (n + r) (by omega),
    quartoChanged_complexity (n + 1) (by omega)]

private def quartoWindowSamples : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 36,
    37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52,
    53, 54, 55]

private def quartoWindows : Finset (Fin 17 → Bool) :=
  quartoWindowSamples.toFinset.image (InfiniteWord.factor thueMorseQuarto 17)

private def truncateWindow (n : ℕ) (hn : n ≤ 17) (v : Fin 17 → Bool) : Fin n → Bool :=
  fun j => v ⟨j.val, by omega⟩

private def liftWindowEven (v : Fin 17 → Bool) : Fin 17 → Bool :=
  evenLift 8 ⟨1, by decide⟩ (truncateWindow 9 (by decide) v)

private def liftWindowOdd (v : Fin 17 → Bool) : Fin 17 → Bool :=
  oddLift 8 ⟨1, by decide⟩ (truncateWindow 9 (by decide) v)

private theorem quartoWindows_closed_even : quartoWindowSamples.all
    (fun s => decide (liftWindowEven (InfiniteWord.factor thueMorseQuarto 17 s) ∈
      quartoWindows)) = true := by
  decide +kernel

private theorem quartoWindows_closed_odd : quartoWindowSamples.all
    (fun s => decide (liftWindowOdd (InfiniteWord.factor thueMorseQuarto 17 s) ∈
      quartoWindows)) = true := by
  decide +kernel

private theorem quartoWindows_lift_even (v : Fin 17 → Bool) (hv : v ∈ quartoWindows) :
    liftWindowEven v ∈ quartoWindows := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
  exact of_decide_eq_true ((List.all_eq_true.mp quartoWindows_closed_even) s
    (List.mem_toFinset.mp hs))

private theorem quartoWindows_lift_odd (v : Fin 17 → Bool) (hv : v ∈ quartoWindows) :
    liftWindowOdd v ∈ quartoWindows := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
  exact of_decide_eq_true ((List.all_eq_true.mp quartoWindows_closed_odd) s
    (List.mem_toFinset.mp hs))

private theorem quartoWindows_all (s : ℕ) (hs : 0 < s) :
    InfiniteWord.factor thueMorseQuarto 17 s ∈ quartoWindows := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hs₁ : s = 1
    · subst s
      decide +kernel
    let m := s / 2
    have hm : 0 < m := by dsimp [m]; omega
    have hms : m < s := by dsimp [m]; omega
    have hv := ih m hms hm
    have hc := quartoChanged_factor_pos 9 m hm
    by_cases he : s % 2 = 0
    · have hsm : 2 * m = s := by dsimp [m]; omega
      have hf := evenLift_factor quartoChanged thueMorseQuarto
        (fun i => (quartoChanged_step i).1) (fun i => (quartoChanged_step i).2)
        8 m ⟨1, by decide⟩
      change evenLift 8 ⟨1, by decide⟩ (InfiniteWord.factor quartoChanged 9 m) =
        InfiniteWord.factor thueMorseQuarto 17 (2 * m) at hf
      rw [hc, hsm] at hf
      rw [← hf]
      exact quartoWindows_lift_even _ hv
    · have hsm : 2 * m + 1 = s := by dsimp [m]; omega
      have hf := oddLift_factor quartoChanged thueMorseQuarto
        (fun i => (quartoChanged_step i).1) (fun i => (quartoChanged_step i).2)
        8 m ⟨1, by decide⟩
      change oddLift 8 ⟨1, by decide⟩ (InfiniteWord.factor quartoChanged 9 m) =
        InfiniteWord.factor thueMorseQuarto 17 (2 * m + 1) at hf
      rw [hc, hsm] at hf
      rw [← hf]
      exact quartoWindows_lift_odd _ hv

private def quartoAllWindows : Finset (Fin 17 → Bool) :=
  insert (InfiniteWord.factor thueMorseQuarto 17 0) quartoWindows

private theorem quarto_factorSet_small (n : ℕ) (hn : n ≤ 17) :
    InfiniteWord.factorSet thueMorseQuarto n =
      (quartoAllWindows.image (truncateWindow n hn) : Set (Fin n → Bool)) := by
  ext v
  constructor
  · rintro ⟨s, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨InfiniteWord.factor thueMorseQuarto 17 s, ?_, rfl⟩
    by_cases hs : s = 0
    · subst s
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (quartoWindows_all s (by omega))
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain rfl | hu := Finset.mem_insert.mp hu
    · exact ⟨0, rfl⟩
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨s, rfl⟩

private def dyadicValue (b m : ℤ) : ℤ :=
  if m = 4 * b then 13 * b - 2 else
  if m ≤ 6 * b then 4 * m - 3 * b - 4 else
  if m ≤ 7 * b then 3 * m + 3 * b - 3 else 2 * m + 10 * b - 2

private theorem dyadicValue_even (b m : ℤ) (hm : 4 * b ≤ m) (hm' : m < 8 * b) :
    dyadicValue (2 * b) (2 * m) = dyadicValue b m + dyadicValue b (m + 1) := by
  unfold dyadicValue
  split_ifs <;> omega

private theorem dyadicValue_odd (b m : ℤ) (hm : 4 * b ≤ m) :
    dyadicValue (2 * b) (2 * m + 1) = 2 * dyadicValue b (m + 1) := by
  unfold dyadicValue
  split_ifs <;> omega

private def quartoValue (n : ℕ) : ℤ := dyadicValue (2 ^ (Nat.log 2 n - 2)) n

-- Use the same dyadic scale at n and n + 1: at the upper endpoint the two formulas agree.
private theorem quartoValue_dyadic (n : ℕ) (hn : 4 ≤ n) :
    ∃ k : ℕ, Nat.log 2 n = k + 2 ∧ 4 * 2 ^ k ≤ n ∧ n < 8 * 2 ^ k ∧
      quartoValue (n + 1) = dyadicValue (2 ^ k) (n + 1) := by
  have hmin : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hmin
  obtain ⟨hlo, hhi⟩ := (Nat.log_eq_iff (m := k + 2) (.inl (by omega))).mp hk
  have hpow : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add, Nat.mul_comm]; rfl
  have hpow' : 2 ^ (k + 2 + 1) = 8 * 2 ^ k := by rw [pow_succ', hpow]; omega
  refine ⟨k, hk, by rwa [← hpow], by rwa [← hpow'], ?_⟩
  rcases (Nat.add_one_le_of_lt hhi).lt_or_eq with h | h
  · have hlog := Nat.log_eq_of_pow_le_of_lt_pow (hlo.trans (Nat.le_succ n)) h
    rw [quartoValue, hlog, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  · have hlog : Nat.log 2 (n + 1) = k + 2 + 1 := by rw [h, Nat.log_pow (by decide)]
    rw [hpow'] at h
    have he : (n : ℤ) + 1 = 8 * 2 ^ k := by exact_mod_cast h
    rw [quartoValue, hlog, show k + 2 + 1 - 2 = k + 1 by omega, pow_succ', Nat.cast_add,
      Nat.cast_one]
    unfold dyadicValue
    split_ifs <;> omega

private theorem quartoValue_recurrence (n : ℕ) (hn : 9 ≤ n) (r : Fin 2) :
    quartoValue (2 * n + r) = quartoValue (n + r) + quartoValue (n + 1) := by
  obtain ⟨k, hk, hlo, hhi, hnext⟩ := quartoValue_dyadic n (by omega)
  have hl : 4 * (2 : ℤ) ^ k ≤ n := by exact_mod_cast hlo
  have hlog : Nat.log 2 (2 * n + r) = k + 2 + 1 := by
    rw [Nat.log_of_one_lt_of_le (by decide) (by omega), show (2 * n + r) / 2 = n by omega, hk]
  conv_lhs => rw [quartoValue, hlog, show k + 2 + 1 - 2 = k + 1 by omega, pow_succ']
  rcases show r.val = 0 ∨ r.val = 1 by omega with hr | hr
  · simp only [hr, Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat]
    rw [hnext, quartoValue, hk, Nat.add_sub_cancel]
    exact dyadicValue_even _ _ hl (by exact_mod_cast hhi)
  · simp only [hr, hnext, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [← two_mul]
    exact dyadicValue_odd _ _ hl

private theorem quarto_complexity_value (n : ℕ) (hn : 9 ≤ n) :
    (wordFactorComplexity thueMorseQuarto n : ℤ) = quartoValue n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n ≤ 17
    · -- One kernel check for all nine lengths evaluates the windows only once.
      have small : ∀ (m : ℕ) (hm : m ≤ 17), 9 ≤ m →
          ((quartoAllWindows.image (truncateWindow m hm)).card : ℤ) = quartoValue m := by
        decide +kernel
      rw [wordFactorComplexity, quarto_factorSet_small n hs, Set.ncard_coe_finset, small n hs hn]
    · let m := n / 2
      let r : Fin 2 := ⟨n % 2, by omega⟩
      have hm : 9 ≤ m := by dsimp [m]; omega
      have hr : r.val < 2 := r.isLt
      have he : n = 2 * m + r := by dsimp [m, r]; omega
      have hi₁ := ih (m + r) (by omega) (by omega)
      have hi₂ := ih (m + 1) (by omega) (by omega)
      rw [he, quarto_complexity_recurrence m hm r, Nat.cast_add, hi₁, hi₂,
        quartoValue_recurrence m hm r]

/-- **Factor complexity and right-special factors of the Thue–Morse Quarto word.** Let
$\mathcal{Q}$ be the Thue–Morse Quarto sequence, $p_{\mathcal{Q}}$ its factor complexity and
$\mathrm{RS}_{\mathcal{Q}}(n)$ its set of right-special factors of length $n$. Let $n \ge 16$ and
$k = \lfloor \log_2 n \rfloor$, so that $2^k \le n < 2^{k+1}$. Then
$p_{\mathcal{Q}}(n) = 13 \cdot 2^{k-2} - 2$ if $n = 2^k$,
$p_{\mathcal{Q}}(n) = 4n - 3 \cdot 2^{k-2} - 4$ if $2^k < n \le 2^k + 2^{k-1}$,
$p_{\mathcal{Q}}(n) = 3n + 3 \cdot 2^{k-2} - 3$ if $2^k + 2^{k-1} < n \le 2^k + 3 \cdot 2^{k-2}$,
and $p_{\mathcal{Q}}(n) = 2n + 5 \cdot 2^{k-1} - 2$ if $2^k + 3 \cdot 2^{k-2} < n$. Moreover
$\#\mathrm{RS}_{\mathcal{Q}}(n) = p_{\mathcal{Q}}(n+1) - p_{\mathcal{Q}}(n)$, and
$\#\mathrm{RS}_{\mathcal{Q}}(n)$ equals $4$ if $2^k < n \le 3 \cdot 2^{k-1}$, $3$ if
$3 \cdot 2^{k-1} < n \le 7 \cdot 2^{k-2}$, and $2$ if $7 \cdot 2^{k-2} < n$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Proposition 33 (`jis-2026-26.4.1-prop-33`). -/
public theorem thueMorseQuarto_complexity_formula (n : ℕ) (hn : 16 ≤ n) :
    (n = 2 ^ Nat.log 2 n →
        (wordFactorComplexity thueMorseQuarto n : ℤ) = 13 * 2 ^ (Nat.log 2 n - 2) - 2) ∧
      (2 ^ Nat.log 2 n < n ∧ n ≤ 2 ^ Nat.log 2 n + 2 ^ (Nat.log 2 n - 1) →
        (wordFactorComplexity thueMorseQuarto n : ℤ) =
          4 * n - 3 * 2 ^ (Nat.log 2 n - 2) - 4) ∧
      (2 ^ Nat.log 2 n + 2 ^ (Nat.log 2 n - 1) < n ∧
          n ≤ 2 ^ Nat.log 2 n + 3 * 2 ^ (Nat.log 2 n - 2) →
        (wordFactorComplexity thueMorseQuarto n : ℤ) =
          3 * n + 3 * 2 ^ (Nat.log 2 n - 2) - 3) ∧
      (2 ^ Nat.log 2 n + 3 * 2 ^ (Nat.log 2 n - 2) < n →
        (wordFactorComplexity thueMorseQuarto n : ℤ) =
          2 * n + 5 * 2 ^ (Nat.log 2 n - 1) - 2) ∧
      ((rightSpecialFactors thueMorseQuarto n).ncard : ℤ) =
        wordFactorComplexity thueMorseQuarto (n + 1) - wordFactorComplexity thueMorseQuarto n ∧
      (2 ^ Nat.log 2 n < n ∧ n ≤ 3 * 2 ^ (Nat.log 2 n - 1) →
        (rightSpecialFactors thueMorseQuarto n).ncard = 4) ∧
      (3 * 2 ^ (Nat.log 2 n - 1) < n ∧ n ≤ 7 * 2 ^ (Nat.log 2 n - 2) →
        (rightSpecialFactors thueMorseQuarto n).ncard = 3) ∧
      (7 * 2 ^ (Nat.log 2 n - 2) < n → (rightSpecialFactors thueMorseQuarto n).ncard = 2) := by
  obtain ⟨k, hk, _, _, hnext⟩ := quartoValue_dyadic n (by omega)
  have hp := quarto_complexity_value n (by omega)
  rw [quartoValue, hk, Nat.add_sub_cancel] at hp
  have hs := (quarto_complexity_value (n + 1) (by omega)).trans hnext
  have hd := wordFactorComplexity_succ_eq_add_ncard_rightSpecialFactors thueMorseQuarto n
  have hcast : (2 : ℤ) ^ k = ↑(2 ^ k : ℕ) := by simp
  simp only [hk, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, pow_add, pow_one,
    show (2 : ℕ) ^ 2 = 4 by decide, hcast] at hp hs ⊢
  unfold dyadicValue at hp hs
  split_ifs at hp hs <;> omega

end MetaMathlibExt
