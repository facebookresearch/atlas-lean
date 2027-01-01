/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Kolmogorov.UniversalSampler

/-!
# Tests for the universal time-bounded sampler

Interfaces for which the output distribution is known; an interface for which the lower bound by
`pK^t` fails because the sampler draws no program that is long enough; and the bounds for an
interface that is time-efficiently universal.
-/

open Cslib.Kolmogorov
open Cslib.Turing (RandomTapeTM)
open Cslib.ProbabilisticTimeBoundedKolmogorovComplexityWanted
open scoped ENNReal

namespace CSLibExtTest.Computability.Kolmogorov.UniversalSampler

theorem map_fun_const {α β : Type*} (p : PMF α) (b : β) : (p.map fun _ ↦ b) = PMF.pure b :=
  PMF.map_const p b

/-! ### Known output distributions -/

/-- An interface that prints `1` whatever it runs: the sampler outputs `1`. -/
example (t : ℕ) (y : List Bool) :
    universalSampler (fun _ _ _ _ ↦ some [true]) 1 t y = PMF.pure [true] := by
  have h : RandomTapeTM.firstBits 1 (some [true]) = [true] := rfl
  simp [universalSampler, h, map_fun_const, PMF.bind_const]

/-- An interface that prints nothing: the sampler outputs zeros. -/
example (n t : ℕ) (y : List Bool) :
    universalSampler (fun _ _ _ _ ↦ none) n t y = PMF.pure (List.replicate n false) := by
  have h : RandomTapeTM.firstBits n none = List.replicate n false := by
    simp [RandomTapeTM.firstBits]
  simp [universalSampler, h, map_fun_const, PMF.bind_const]

/-- Strings of another length than `n` have probability zero. -/
example (U : List Bool → List Bool → List Bool → ℕ → Option (List Bool)) (t : ℕ)
    (y : List Bool) : universalSampler U 1 t y [] = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro h
  simpa using length_eq_of_mem_support_universalSampler h

/-! ### The programs have to be long enough -/

/-- An interface that prints `1` from the programs of length `2` only. -/
def longPrograms (p _ _ : List Bool) (_ : ℕ) : Option (List Bool) :=
  if p.length = 2 then some [true] else none

/-- With `n = 1` the sampler draws programs of length at most `1`. So it never outputs `1`,
although `pK^t(1 | y) ≤ 2`: the condition `pK^t(x | y) ≤ n` cannot be dropped. -/
example (t : ℕ) (y : List Bool) :
    (probabilisticTimeBoundedKolmogorovComplexity longPrograms).1.1 t [true] y ≤ 2 ∧
      universalSampler longPrograms 1 t y [true] = 0 := by
  constructor
  · rw [(probabilisticTimeBoundedKolmogorovComplexity longPrograms).2.1]
    refine sInf_le ⟨2, rfl, ?_⟩
    have h : ∃ p : List Bool, p.length ≤ 2 ∧ p.length = 2 := ⟨[true, true], by simp, rfl⟩
    simp only [publicRandomSuccessCount, longPrograms, Option.ite_none_right_eq_some, and_true, h]
    simp
  · rw [PMF.apply_eq_zero_iff]
    intro h
    simp only [universalSampler, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨j, -, p, -, w, -, h⟩ := h
    have hj : j.val ≠ 2 := by
      have h1 := j.isLt
      have h2 : 2 ^ Nat.size 1 = 2 := by rw [Nat.size_one]; rfl
      omega
    simp [longPrograms, hj, RandomTapeTM.firstBits] at h

/-! ### The condition `pK^t(x | y) ≤ n` is needed for universal interfaces too -/

/-- A universal interface `U₀` changed in two ways: the programs `1^m` with `m ≥ 1` print
`1^⌊log₂ m⌋` at once, and every other program runs, after its first bit, as a program of `U₀`
when at least two steps are allowed. -/
noncomputable def withShortcut (U₀ : List Bool → List Bool → List Bool → ℕ → Option (List Bool))
    (p y w : List Bool) (t : ℕ) : Option (List Bool) :=
  if p ≠ [] ∧ p.all id then some (List.replicate (Nat.log 2 p.length) true)
  else if t ≤ 1 then none else U₀ p.tail y w t

theorem withShortcut_universal {U₀ : List Bool → List Bool → List Bool → ℕ → Option (List Bool)}
    (hU₀ : IsTimeEfficientlyUniversal U₀) : IsTimeEfficientlyUniversal (withShortcut U₀) := by
  intro k s M
  obtain ⟨d, q, h⟩ := hU₀ k s M
  refine ⟨d + 1, q + 2, fun p ↦ ?_⟩
  obtain ⟨p', hp', hsim⟩ := h p
  refine ⟨false :: p', by simp only [List.length_cons]; omega, fun y w z t T hT hz ↦ ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_ofNat] at hT
  simp only [withShortcut, List.all_cons, id, Bool.false_and, Bool.false_eq_true, and_false,
    ite_false, show ¬ T ≤ 1 by omega, List.tail_cons]
  exact hsim y w z t T (by omega) hz

/-- For a universal interface with this shortcut, `pK^1(11 | y) ≤ 4`, while the sampler with
`n = 2` never outputs `11` with the time bound `1`: it draws programs of at most `3` bits. So
the lower bound fails for `k = 4` without the condition `pK^t(x | y) ≤ n`. -/
example : ∃ U : List Bool → List Bool → List Bool → ℕ → Option (List Bool),
    IsTimeEfficientlyUniversal U ∧ ∀ y : List Bool,
      (probabilisticTimeBoundedKolmogorovComplexity U).1.1 1 [true, true] y ≤ 4 ∧
      universalSampler U 2 1 y [true, true] = 0 := by
  obtain ⟨U₀, hU₀⟩ := exists_isTimeEfficientlyUniversal
  refine ⟨withShortcut U₀, withShortcut_universal hU₀, fun y ↦ ⟨?_, ?_⟩⟩
  · rw [(probabilisticTimeBoundedKolmogorovComplexity _).2.1]
    refine sInf_le ⟨4, rfl, ?_⟩
    have hall : ∀ w : Fin 1 → Bool, ∃ p : List Bool, p.length ≤ 4 ∧
        withShortcut U₀ p y (List.ofFn w) 1 = some [true, true] := fun w ↦
      ⟨[true, true, true, true], by simp, by
        simp [withShortcut, show Nat.log 2 4 = 2 from Nat.log_pow (by norm_num) 2]⟩
    rw [publicRandomSuccessCount, Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
    simp
  · rw [PMF.apply_eq_zero_iff]
    intro h
    simp only [universalSampler, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨j, -, p, -, w, -, h⟩ := h
    have hj : (List.ofFn p).length ≤ 3 := by
      have h1 := j.isLt
      have h2 : 2 ^ Nat.size 2 ≤ 2 ^ 2 :=
        Nat.pow_le_pow_right (by norm_num) (Nat.size_le.2 (by norm_num))
      simp only [List.length_ofFn]
      omega
    have hlog : Nat.log 2 (List.ofFn p).length ≤ 1 :=
      (Nat.log_mono_right hj).trans (Nat.lt_succ_iff.1
        (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num : 3 < 2 ^ 2)))
    unfold withShortcut at h
    split_ifs at h with hp ht
    · simp only [RandomTapeTM.firstBits, List.length_replicate,
        show ¬ 2 ≤ Nat.log 2 (List.ofFn p).length by omega, ite_false] at h
      simp at h
    · simp [RandomTapeTM.firstBits] at h
    · exact absurd le_rfl ht

/-! ### Universal interfaces -/

/-- There are interfaces to which the two bounds for universal interfaces apply. -/
example : ∃ U : List Bool → List Bool → List Bool → ℕ → Option (List Bool),
    (∃ (d : ℕ) (q : Polynomial ℕ), ∀ (t : ℕ) (x y : List Bool), q.eval x.length ≤ t →
      (probabilisticTimeBoundedKolmogorovComplexity U).1.1 t x y ≤ (x.length + d : ℕ)) ∧
    ∀ {k s : ℕ} (S : RandomTapeTM k s), ∃ (n₀ : ℕ) (q : Polynomial ℕ), ∀ n ≥ n₀,
      ∀ (t T : ℕ) (x y : List Bool), x.length = n → q.eval (n + t) ≤ T →
        printLaw S (List.replicate n true ++ false :: y) (n + t) (some x) ≤
          n ^ 4 * universalSampler U n T y x := by
  obtain ⟨U, hU⟩ := exists_isTimeEfficientlyUniversal
  refine ⟨U, exists_pK_le_length_add hU, fun S ↦ ?_⟩
  simpa using exists_printLaw_le_universalSampler hU S Polynomial.X

/-- An interface that prints nothing is not universal. -/
example : ¬ IsTimeEfficientlyUniversal fun _ _ _ _ ↦ none := by
  intro h
  obtain ⟨M, hM⟩ := RandomTapeTM.exists_printBlock
  obtain ⟨d, q, hq⟩ := h 1 2 M
  obtain ⟨p', -, hp'⟩ := hq []
  exact absurd (hp' [] [] [] 2 _ le_rfl (hM [] [] [] 2 le_rfl)) (by simp)

/-! ### The law of what a machine prints -/

/-- Before its first step a machine has printed nothing. -/
example {k s : ℕ} (M : RandomTapeTM k s) (x : List Bool) : printLaw M x 0 = PMF.pure none := by
  have h : ∀ w : List Bool, M.printWithin x w 0 = none := fun _ ↦ rfl
  simp [printLaw, h, map_fun_const]

/-- The machine that prints the delimited block prints it with probability one. -/
example : ∃ M : RandomTapeTM 1 2, ∀ p y : List Bool,
    printLaw M (pairDescribe p y) (2 * p.length + 2) = PMF.pure (some p) := by
  obtain ⟨M, hM⟩ := RandomTapeTM.exists_printBlock
  refine ⟨M, fun p y ↦ ?_⟩
  have h : ∀ w : List Bool, M.printWithin (pairDescribe p y) w (2 * p.length + 2) = some p :=
    fun w ↦ hM p y w _ le_rfl
  simp [printLaw, h, map_fun_const]

/-! ### The sampler of a universal machine -/

/-- The bound at `k = pK^t(x | y)`, for a machine that is assumed to be universal. -/
example {k s : ℕ} (U : RandomTapeTM k s) (hU : IsTimeEfficientlyUniversal (programRun U))
    (n t j : ℕ) (x y : List Bool) (hn : 1 ≤ n) (hx : x.length = n)
    (hj : (probabilisticTimeBoundedKolmogorovComplexity (programRun U)).1.1 t x y = j)
    (hjn : j ≤ n) :
    1 / (3 * n * 2 ^ j) ≤ universalSampler (programRun U) n t y x := by
  obtain ⟨-, h, -⟩ := universalSampler_bounds U hU
  exact h n t j x y hn hx (by rw [hj]; exact_mod_cast hjn) hj.le

/-- The sampler of any machine, run with fair random bits, has exactly the law of the universal
time-bounded sampler; here with `n = 1` and `t = 0`, within `81` steps. -/
example {k s : ℕ} (M : RandomTapeTM k s) : ∃ N : RandomTapeTM (k + 8) (s + 31),
    printLaw N (RandomTapeTM.clockedInput 1 0 []) 81 =
      (universalSampler (programRun M) 1 0 []).map some := by
  obtain ⟨N, hN⟩ := printLaw_sampler M
  exact ⟨N, hN 1 0 [] 81 (by norm_num)⟩

end CSLibExtTest.Computability.Kolmogorov.UniversalSampler
