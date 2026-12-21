/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RightSpecialFactors
public import MathlibExt.Combinatorics.Words.ThueMorseQuarto
import Mathlib.Tactic.NormNum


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
  by_contra hs
  have q₀ : thueMorseQuarto 0 = false := by decide +kernel
  have q₁ : thueMorseQuarto 1 = true := by decide +kernel
  have q₂ : thueMorseQuarto 2 = false := by decide +kernel
  have q₃ : thueMorseQuarto 3 = true := by decide +kernel
  have q₄ : thueMorseQuarto 4 = true := by decide +kernel
  have q₆ : thueMorseQuarto 6 = false := by decide +kernel
  have q₈ : thueMorseQuarto 8 = false := by decide +kernel
  have hp₀ : thueMorseQuarto s = false := by
    simpa only [Fin.val_mk, Nat.add_zero, q₀] using h ⟨0, by decide⟩
  have hp₁ : thueMorseQuarto (s + 1) = true := by
    simpa only [Fin.val_mk, q₁] using h ⟨1, by decide⟩
  have hp₂ : thueMorseQuarto (s + 2) = false := by
    simpa only [Fin.val_mk, q₂] using h ⟨2, by decide⟩
  have hp₃ : thueMorseQuarto (s + 3) = true := by
    simpa only [Fin.val_mk, q₃] using h ⟨3, by decide⟩
  have hp₄ : thueMorseQuarto (s + 4) = true := by
    simpa only [Fin.val_mk, q₄] using h ⟨4, by decide⟩
  have hp₆ : thueMorseQuarto (s + 6) = false := by
    simpa only [Fin.val_mk, q₆] using h ⟨6, by decide⟩
  have hp₈ : thueMorseQuarto (s + 8) = false := by
    simpa only [Fin.val_mk, q₈] using h ⟨8, by decide⟩
  let m := s / 2
  by_cases he : s % 2 = 0
  · have hsm : s = 2 * m := by dsimp [m]; omega
    have hm : 0 < m := by omega
    have q₀ := (quarto_binary_step m hm).1
    have q₁ := (quarto_binary_step (m + 1) (by omega)).1
    have q₃ := (quarto_binary_step (m + 3) (by omega)).1
    have q₄ := (quarto_binary_step (m + 4) (by omega)).1
    have h₀ : thueMorseQuarto m = true := by
      rw [← hsm, hp₀] at q₀
      simpa only [Bool.not_false, Bool.not_not] using (congrArg Bool.not q₀).symm
    have h₁ : thueMorseQuarto (m + 1) = true := by
      rw [show 2 * (m + 1) = s + 2 by omega, hp₂] at q₁
      simpa only [Bool.not_false, Bool.not_not] using (congrArg Bool.not q₁).symm
    have h₃ : thueMorseQuarto (m + 3) = true := by
      rw [show 2 * (m + 3) = s + 6 by omega, hp₆] at q₃
      simpa only [Bool.not_false, Bool.not_not] using (congrArg Bool.not q₃).symm
    have h₄ : thueMorseQuarto (m + 4) = true := by
      rw [show 2 * (m + 4) = s + 8 by omega, hp₈] at q₄
      simpa only [Bool.not_false, Bool.not_not] using (congrArg Bool.not q₄).symm
    have hpar₀ := quarto_equal_adjacent_parity m (h₀.trans h₁.symm)
    have hpar₃ := quarto_equal_adjacent_parity (m + 3)
      (by rw [h₃, show m + 3 + 1 = m + 4 by omega, h₄])
    omega
  · have hsm : s = 2 * m + 1 := by dsimp [m]; omega
    have hm : 0 < m := by
      by_contra hm
      have hso : s = 1 := by omega
      rw [hso, q₁] at hp₀
      contradiction
    have q₀ := (quarto_binary_step m hm).2
    have q₁ := (quarto_binary_step (m + 1) (by omega)).2
    have q₂ := (quarto_binary_step (m + 2) (by omega)).1
    have h₀ : thueMorseQuarto m = false := by rw [← q₀, ← hsm, hp₀]
    have h₁ : thueMorseQuarto (m + 1) = false := by
      rw [← q₁, show 2 * (m + 1) + 1 = s + 2 by omega, hp₂]
    have h₂ : thueMorseQuarto (m + 2) = false := by
      rw [show 2 * (m + 2) = s + 3 by omega, hp₃] at q₂
      simpa only [Bool.not_true, Bool.not_not] using (congrArg Bool.not q₂).symm
    exact quarto_no_constant_triple m ⟨h₀.trans h₁.symm, h₁.trans h₂.symm⟩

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
  have qc₀ : quartoChanged 0 = true := by decide +kernel
  have qc₁ : quartoChanged 1 = true := by decide +kernel
  have qc₃ : quartoChanged 3 = true := by decide +kernel
  have qc₄ : quartoChanged 4 = true := by decide +kernel
  have h₀ : thueMorseQuarto s = true := by
    simpa only [InfiniteWord.factor_apply, Fin.val_mk, Nat.add_zero, Nat.zero_add, qc₀]
      using congrFun hs ⟨0, by omega⟩
  have h₁ : thueMorseQuarto (s + 1) = true := by
    simpa only [InfiniteWord.factor_apply, Fin.val_mk, Nat.zero_add, qc₁]
      using congrFun hs ⟨1, by omega⟩
  have h₃ : thueMorseQuarto (s + 3) = true := by
    simpa only [InfiniteWord.factor_apply, Fin.val_mk, Nat.zero_add, qc₃]
      using congrFun hs ⟨3, by omega⟩
  have h₄ : thueMorseQuarto (s + 4) = true := by
    simpa only [InfiniteWord.factor_apply, Fin.val_mk, Nat.zero_add, qc₄]
      using congrFun hs ⟨4, by omega⟩
  have hp₀ := quarto_equal_adjacent_parity s (h₀.trans h₁.symm)
  have hp₃ := quarto_equal_adjacent_parity (s + 3)
    (by simpa only [Nat.add_assoc] using h₃.trans h₄.symm)
  omega

private theorem quartoChanged_factor_pos (n s : ℕ) (hs : 0 < s) :
    InfiniteWord.factor quartoChanged n s = InfiniteWord.factor thueMorseQuarto n s := by
  funext j
  simp only [InfiniteWord.factor_apply, quartoChanged]
  rw [ite_eq_right (by omega)]

private theorem quartoChanged_complexity (n : ℕ) (hn : 9 ≤ n) :
    wordFactorComplexity quartoChanged n = wordFactorComplexity thueMorseQuarto n := by
  let tail := Set.range (fun s => InfiniteWord.factor thueMorseQuarto n (s + 1))
  have hq : InfiniteWord.factorSet thueMorseQuarto n =
      insert (InfiniteWord.factor thueMorseQuarto n 0) tail := by
    ext v
    constructor
    · rintro ⟨s, rfl⟩
      cases s with
      | zero => exact Or.inl rfl
      | succ s => exact Or.inr ⟨s, rfl⟩
    · rintro (rfl | ⟨s, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨s + 1, rfl⟩
  have hc : InfiniteWord.factorSet quartoChanged n =
      insert (InfiniteWord.factor quartoChanged n 0) tail := by
    ext v
    constructor
    · rintro ⟨s, rfl⟩
      cases s with
      | zero => exact Or.inl rfl
      | succ s => exact Or.inr ⟨s, (quartoChanged_factor_pos n (s + 1) (Nat.succ_pos s)).symm⟩
    · rintro (rfl | ⟨s, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨s + 1, quartoChanged_factor_pos n (s + 1) (Nat.succ_pos s)⟩
  have hnq : InfiniteWord.factor thueMorseQuarto n 0 ∉ tail := by
    rintro ⟨s, hs⟩
    have hsu := quarto_prefix_unique (s + 1) (fun j => by
      simpa only [InfiniteWord.factor_apply, Nat.zero_add] using
        congrFun hs ⟨j.val, by omega⟩)
    omega
  have hnc : InfiniteWord.factor quartoChanged n 0 ∉ tail := by
    intro h
    exact quartoChanged_prefix_not_factor n (by omega) (hq.symm ▸ Or.inr h)
  rw [wordFactorComplexity, wordFactorComplexity, hq, hc,
    Set.ncard_insert_of_notMem hnc tail.toFinite,
    Set.ncard_insert_of_notMem hnq tail.toFinite]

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

private theorem quarto_complexity_small :
    wordFactorComplexity thueMorseQuarto 9 = 26 ∧
      wordFactorComplexity thueMorseQuarto 10 = 30 ∧
      wordFactorComplexity thueMorseQuarto 11 = 34 ∧
      wordFactorComplexity thueMorseQuarto 12 = 38 ∧
      wordFactorComplexity thueMorseQuarto 13 = 42 ∧
      wordFactorComplexity thueMorseQuarto 14 = 45 ∧
      wordFactorComplexity thueMorseQuarto 15 = 48 ∧
      wordFactorComplexity thueMorseQuarto 16 = 50 ∧
      wordFactorComplexity thueMorseQuarto 17 = 52 := by
  simp only [wordFactorComplexity]
  rw [quarto_factorSet_small 9 (by decide),
    quarto_factorSet_small 10 (by decide),
    quarto_factorSet_small 11 (by decide),
    quarto_factorSet_small 12 (by decide),
    quarto_factorSet_small 13 (by decide),
    quarto_factorSet_small 14 (by decide),
    quarto_factorSet_small 15 (by decide),
    quarto_factorSet_small 16 (by decide),
    quarto_factorSet_small 17 (by decide)]
  simp only [Set.ncard_coe_finset]
  decide +kernel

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

private theorem quartoValue_recurrence (n : ℕ) (hn : 9 ≤ n) (r : Fin 2) :
    quartoValue (2 * n + r) = quartoValue (n + r) + quartoValue (n + 1) := by
  let k := Nat.log 2 n
  let b : ℕ := 2 ^ (k - 2)
  have hk : 3 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlog : Nat.log 2 n = k := rfl
  have hb : 0 < b := by dsimp [b]; positivity
  have hbCast : (2 : ℤ) ^ (k - 2) = (b : ℤ) := by simp [b]
  have hpow₁ : 2 ^ (k - 1) = 2 * b := by
    have he : k - 1 = (k - 2) + 1 := by omega
    rw [he, pow_add]
    simp [b, Nat.mul_comm]
  have hpow₂ : 2 ^ k = 4 * b := by
    have he : k = (k - 2) + 2 := by omega
    conv_lhs => rw [he, pow_add]
    norm_num
    omega
  have hpow₃ : 2 ^ (k + 1) = 8 * b := by
    have he : k + 1 = (k - 2) + 3 := by omega
    conv_lhs => rw [he, pow_add]
    norm_num
    omega
  have hpowCast₁ : (2 : ℤ) ^ (k - 1) = 2 * (b : ℤ) := by exact_mod_cast hpow₁
  have hlower : 4 * b ≤ n := by
    have h := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    simpa only [hlog, hpow₂] using h
  have hupper : n < 8 * b := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    change n < 2 ^ (k + 1) at h
    rwa [hpow₃] at h
  have hlowerCast : 4 * (b : ℤ) ≤ n := by exact_mod_cast hlower
  have hupperCast : (n : ℤ) < 8 * (b : ℤ) := by exact_mod_cast hupper
  have hsub : k + 1 - 2 = k - 1 := by omega
  have hnext : quartoValue (n + 1) = dyadicValue b ((n : ℤ) + 1) := by
    by_cases hc : n + 1 < 8 * b
    · have hl : Nat.log 2 (n + 1) = k :=
        Nat.log_eq_of_pow_le_of_lt_pow (by rw [hpow₂]; omega) (by rwa [hpow₃])
      simp only [quartoValue, hl, hbCast, Nat.cast_add, Nat.cast_one]
    · have he : n + 1 = 8 * b := by omega
      have heCast : (n : ℤ) + 1 = 8 * (b : ℤ) := by exact_mod_cast he
      have hl : Nat.log 2 (n + 1) = k + 1 := by
        rw [← hpow₃] at he
        rw [he, Nat.log_pow (by decide)]
      simp only [quartoValue, hl, hsub, hpowCast₁, Nat.cast_add, Nat.cast_one]
      unfold dyadicValue
      split_ifs <;> omega
  have hr : r.val = 0 ∨ r.val = 1 := by omega
  rcases hr with hr | hr
  · have hl : Nat.log 2 (2 * n) = k + 1 := by
      have h := Nat.log_two_bit (b := false) (by omega : n ≠ 0)
      simpa only [Nat.bit_val, Bool.toNat_false, Nat.add_zero] using h
    simp only [hr, Nat.add_zero]
    rw [hnext]
    simp only [quartoValue, hl, hsub, hpowCast₁, hlog, hbCast, Nat.cast_mul, Nat.cast_ofNat]
    exact dyadicValue_even b n hlowerCast hupperCast
  · have hl : Nat.log 2 (2 * n + 1) = k + 1 := by
      have h := Nat.log_two_bit (b := true) (by omega : n ≠ 0)
      simpa only [Nat.bit_val, Bool.toNat_true, Nat.add_comm] using h
    simp only [hr]
    rw [hnext]
    simp only [quartoValue, hl, hsub, hpowCast₁, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    simpa only [Nat.cast_one, two_mul] using dyadicValue_odd b n hlowerCast

private theorem quarto_complexity_value (n : ℕ) (hn : 9 ≤ n) :
    (wordFactorComplexity thueMorseQuarto n : ℤ) = quartoValue n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n ≤ 17
    · obtain ⟨h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇⟩ := quarto_complexity_small
      have hc : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
          n = 16 ∨ n = 17 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | rw [h₉]
        | rw [h₁₀]
        | rw [h₁₁]
        | rw [h₁₂]
        | rw [h₁₃]
        | rw [h₁₄]
        | rw [h₁₅]
        | rw [h₁₆]
        | rw [h₁₇]
      all_goals decide +kernel
    · let m := n / 2
      let r : Fin 2 := ⟨n % 2, by omega⟩
      have hm : 9 ≤ m := by dsimp [m]; omega
      have hr : r.val < 2 := r.isLt
      have he : n = 2 * m + r := by dsimp [m, r]; omega
      have hi₁ := ih (m + r) (by omega) (by omega)
      have hi₂ := ih (m + 1) (by omega) (by omega)
      rw [he, quarto_complexity_recurrence m hm r, Nat.cast_add, hi₁, hi₂,
        quartoValue_recurrence m hm r]

private theorem quarto_complexity_cases (n : ℕ) (hn : 16 ≤ n) :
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
          2 * n + 5 * 2 ^ (Nat.log 2 n - 1) - 2) := by
  have hp := quarto_complexity_value n (by omega)
  let k := Nat.log 2 n
  let b : ℕ := 2 ^ (k - 2)
  have hk : 4 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hbCast : (2 : ℤ) ^ (k - 2) = (b : ℤ) := by simp [b]
  have hpow₁ : 2 ^ (k - 1) = 2 * b := by
    have he : k - 1 = (k - 2) + 1 := by omega
    rw [he, pow_add]
    simp [b, Nat.mul_comm]
  have hpow₂ : 2 ^ k = 4 * b := by
    have he : k = (k - 2) + 2 := by omega
    conv_lhs => rw [he, pow_add]
    norm_num
    omega
  have hpowCast₁ : (2 : ℤ) ^ (k - 1) = 2 * (b : ℤ) := by exact_mod_cast hpow₁
  have hlog : Nat.log 2 n = k := rfl
  simp only [quartoValue, hlog, hbCast] at hp
  unfold dyadicValue at hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have he : n = 4 * b := by simpa only [hlog, hpow₂] using h
    have heCast : (n : ℤ) = 4 * (b : ℤ) := by exact_mod_cast he
    simp only [heCast, ite_true] at hp
    simpa only [hlog, hbCast] using hp
  · intro h
    simp only [hlog, hpow₁, hpow₂] at h
    have hlo : 4 * (b : ℤ) < n := by exact_mod_cast h.1
    have hhi : (n : ℤ) ≤ 6 * (b : ℤ) := by
      have ht : n ≤ 6 * b := by omega
      exact_mod_cast ht
    simp only [ite_eq_right (by omega : (n : ℤ) ≠ 4 * (b : ℤ)), ite_eq_left hhi] at hp
    simpa only [hlog, hbCast] using hp
  · intro h
    have hbNat : 2 ^ (k - 2) = b := rfl
    simp only [hlog, hpow₁, hpow₂, hbNat] at h
    have hlo : 6 * (b : ℤ) < n := by
      have ht : 6 * b < n := by omega
      exact_mod_cast ht
    have hhi : (n : ℤ) ≤ 7 * (b : ℤ) := by
      have ht : n ≤ 7 * b := by omega
      exact_mod_cast ht
    simp only [ite_eq_right (by omega : (n : ℤ) ≠ 4 * (b : ℤ)),
      ite_eq_right (by omega : ¬ (n : ℤ) ≤ 6 * (b : ℤ)), ite_eq_left hhi] at hp
    simpa only [hlog, hbCast] using hp
  · intro h
    have hbNat : 2 ^ (k - 2) = b := rfl
    simp only [hlog, hpow₂, hbNat] at h
    have hlo : 7 * (b : ℤ) < n := by
      have ht : 7 * b < n := by omega
      exact_mod_cast ht
    simp only [ite_eq_right (by omega : (n : ℤ) ≠ 4 * (b : ℤ)),
      ite_eq_right (by omega : ¬ (n : ℤ) ≤ 6 * (b : ℤ)),
      ite_eq_right (by omega : ¬ (n : ℤ) ≤ 7 * (b : ℤ))] at hp
    simp only [hlog, hpowCast₁]
    omega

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
  obtain ⟨h₀, h₁, h₂, h₃⟩ := quarto_complexity_cases n hn
  have hd : ((rightSpecialFactors thueMorseQuarto n).ncard : ℤ) =
      wordFactorComplexity thueMorseQuarto (n + 1) - wordFactorComplexity thueMorseQuarto n := by
    have h := wordFactorComplexity_succ_eq_add_rightSpecial thueMorseQuarto n (by omega)
    have hi : (wordFactorComplexity thueMorseQuarto (n + 1) : ℤ) =
        wordFactorComplexity thueMorseQuarto n + (rightSpecialFactors thueMorseQuarto n).ncard := by
      exact_mod_cast h
    omega
  let k := Nat.log 2 n
  let b : ℕ := 2 ^ (k - 2)
  have hk : 4 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hb : 0 < b := by dsimp [b]; positivity
  have hpow₁ : 2 ^ (k - 1) = 2 * b := by
    have he : k - 1 = (k - 2) + 1 := by omega
    rw [he, pow_add]
    simp [b, Nat.mul_comm]
  have hpow₂ : 2 ^ k = 4 * b := by
    have he : k = (k - 2) + 2 := by omega
    conv_lhs => rw [he, pow_add]
    norm_num
    omega
  have hpow₃ : 2 ^ (k + 1) = 8 * b := by
    have he : k + 1 = (k - 2) + 3 := by omega
    conv_lhs => rw [he, pow_add]
    norm_num
    omega
  have hbNat : 2 ^ (k - 2) = b := rfl
  have hbCast : (2 : ℤ) ^ (k - 2) = (b : ℤ) := by simp [b]
  have hpowCast₁ : (2 : ℤ) ^ (k - 1) = 2 * (b : ℤ) := by exact_mod_cast hpow₁
  have hlog : Nat.log 2 n = k := rfl
  have hupper : n < 8 * b := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    change n < 2 ^ (k + 1) at h
    rwa [hpow₃] at h
  have hnext (hm : n + 1 < 8 * b) : Nat.log 2 (n + 1) = k := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · have h := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      change 2 ^ k ≤ n at h
      omega
    · rwa [hpow₃]
  refine ⟨h₀, h₁, h₂, h₃, hd, ?_, ?_, ?_⟩
  · intro h
    have hr : 4 * b < n ∧ n ≤ 6 * b := by
      simp only [hlog, hpow₁, hpow₂] at h
      omega
    have hp := h₁ (by simp only [hlog, hpow₁, hpow₂]; omega)
    obtain ⟨_, hs₁, hs₂, _⟩ := quarto_complexity_cases (n + 1) (by omega)
    have hl := hnext (by omega)
    have hs : (wordFactorComplexity thueMorseQuarto (n + 1) : ℤ) =
        4 * (n + 1) - 3 * (b : ℤ) - 4 := by
      by_cases hc : n + 1 ≤ 6 * b
      · have ht := hs₁ (by simp only [hl, hpow₁, hpow₂]; omega)
        simp only [hl, hbCast, Nat.cast_add, Nat.cast_one] at ht
        omega
      · have ht := hs₂ (by simp only [hl, hpow₁, hpow₂, hbNat]; omega)
        simp only [hl, hbCast, Nat.cast_add, Nat.cast_one] at ht
        have he : n = 6 * b := by omega
        have he' : (n : ℤ) = 6 * (b : ℤ) := by exact_mod_cast he
        omega
    simp only [hlog, hbCast] at hp
    have hrCast : ((rightSpecialFactors thueMorseQuarto n).ncard : ℤ) = 4 := by omega
    exact_mod_cast hrCast
  · intro h
    have hr : 6 * b < n ∧ n ≤ 7 * b := by
      simp only [hlog, hpow₁, hbNat] at h
      omega
    have hp := h₂ (by simp only [hlog, hpow₁, hpow₂, hbNat]; omega)
    obtain ⟨_, _, hs₂, hs₃⟩ := quarto_complexity_cases (n + 1) (by omega)
    have hl := hnext (by omega)
    have hs : (wordFactorComplexity thueMorseQuarto (n + 1) : ℤ) =
        3 * (n + 1) + 3 * (b : ℤ) - 3 := by
      by_cases hc : n + 1 ≤ 7 * b
      · have ht := hs₂ (by simp only [hl, hpow₁, hpow₂, hbNat]; omega)
        simpa only [hl, hbCast, Nat.cast_add, Nat.cast_one] using ht
      · have ht := hs₃ (by simp only [hl, hpow₂, hbNat]; omega)
        simp only [hl, hpowCast₁, Nat.cast_add, Nat.cast_one] at ht
        have he : n = 7 * b := by omega
        have he' : (n : ℤ) = 7 * (b : ℤ) := by exact_mod_cast he
        omega
    simp only [hlog, hbCast] at hp
    have hrCast : ((rightSpecialFactors thueMorseQuarto n).ncard : ℤ) = 3 := by omega
    exact_mod_cast hrCast
  · intro h
    have hr : 7 * b < n := by simpa only [hlog, hbNat] using h
    have hp := h₃ (by simp only [hlog, hpow₂, hbNat]; omega)
    obtain ⟨hs₀, _, _, hs₃⟩ := quarto_complexity_cases (n + 1) (by omega)
    have hs : (wordFactorComplexity thueMorseQuarto (n + 1) : ℤ) =
        2 * (n + 1) + 10 * (b : ℤ) - 2 := by
      by_cases hc : n + 1 < 8 * b
      · have hl := hnext hc
        have ht := hs₃ (by simp only [hl, hpow₂, hbNat]; omega)
        simp only [hl, hpowCast₁, Nat.cast_add, Nat.cast_one] at ht
        omega
      · have he : n + 1 = 8 * b := by omega
        have hl : Nat.log 2 (n + 1) = k + 1 := by
          rw [← hpow₃] at he
          rw [he, Nat.log_pow (by decide)]
        have ht := hs₀ (by simpa only [hl, hpow₃] using he)
        have hsub : k + 1 - 2 = k - 1 := by omega
        simp only [hl, hsub, hpowCast₁] at ht
        have he' : (n : ℤ) + 1 = 8 * (b : ℤ) := by exact_mod_cast he
        omega
    simp only [hlog, hpowCast₁] at hp
    have hrCast : ((rightSpecialFactors thueMorseQuarto n).ncard : ℤ) = 2 := by omega
    exact_mod_cast hrCast

end MetaMathlibExt
