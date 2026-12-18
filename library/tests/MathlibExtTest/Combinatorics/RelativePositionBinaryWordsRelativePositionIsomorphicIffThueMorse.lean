/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RelativePositionBinaryWordsRelativePositionIsomorphicIffThueMorse

/-!
# Tests for the Thue–Morse characterization among words starting with `abba`

The periodic word `(abba)^ω` starts with `abba` but is not the Thue–Morse word, so no
injective map codes its relative positions; among these words, any word admitting such an
injective coding has fifth letter `b`; and the Thue–Morse word itself satisfies the
characterization.

Statements from Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position
in Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 71
(`jis-2025-25.1.5-cor-71`).
-/

namespace MathlibExtTest.Combinatorics.RelativePositionBinaryWordsRelativePositionIsomorphicIffThueMorse

private def abbaPeriodic (i : ℕ) : Bool := decide (i % 4 = 0 ∨ i % 4 = 3)

private theorem abbaPeriodic_infinite : MetaMathlibExt.BothLettersInfinite abbaPeriodic := by
  constructor <;> apply Set.infinite_of_forall_exists_gt <;> intro n
  · exact ⟨4 * (n + 1), by simp [abbaPeriodic], by omega⟩
  · exact ⟨4 * (n + 1) + 1, by simp [abbaPeriodic, Nat.add_mod], by omega⟩

private theorem bit_one : MetaMathlibExt.thueMorse 1 = !MetaMathlibExt.thueMorse 0 :=
  MetaMathlibExt.thueMorse_double_add_one 0

private theorem bit_two : MetaMathlibExt.thueMorse 2 = MetaMathlibExt.thueMorse 1 :=
  MetaMathlibExt.thueMorse_double 1

private theorem bit_three : MetaMathlibExt.thueMorse 3 = !MetaMathlibExt.thueMorse 1 :=
  MetaMathlibExt.thueMorse_double_add_one 1

private theorem bit_four : MetaMathlibExt.thueMorse 4 = MetaMathlibExt.thueMorse 2 :=
  MetaMathlibExt.thueMorse_double 2

-- The periodic word agrees with the Thue–Morse word on `abba` but differs at index four.
private theorem abbaPeriodic_ne_thueMorse :
    abbaPeriodic ≠ (fun i => !MetaMathlibExt.thueMorse i) := by
  intro h
  have h0 : abbaPeriodic 0 = !MetaMathlibExt.thueMorse 0 := congrFun h 0
  have h4 : abbaPeriodic 4 = !MetaMathlibExt.thueMorse 4 := congrFun h 4
  have w0 : abbaPeriodic 0 = true := by decide
  have w4 : abbaPeriodic 4 = true := by decide
  have e4 : MetaMathlibExt.thueMorse 4 = !MetaMathlibExt.thueMorse 0 := by
    rw [bit_four, bit_two, bit_one]
  rw [w0] at h0
  rw [w4, e4] at h4
  cases ht : MetaMathlibExt.thueMorse 0
  case false =>
    rw [ht] at h4
    simp at h4
  case true =>
    rw [ht] at h0
    simp at h0

-- For `(abba)^ω`, no injective map codes the relative positions by the letters.
example : ¬∃ σ : Bool → ℤ, Function.Injective σ ∧
    ∀ n, 1 ≤ n → MetaMathlibExt.relativePosition abbaPeriodic n = σ (abbaPeriodic (n - 1)) := by
  intro h
  have w0 : abbaPeriodic 0 = true := by decide
  have w1 : abbaPeriodic 1 = false := by decide
  have w2 : abbaPeriodic 2 = false := by decide
  have w3 : abbaPeriodic 3 = true := by decide
  have heq :=
    (MetaMathlibExt.relativePosition_isomorphic_iff_thueMorse abbaPeriodic_infinite w0 w1 w2 w3).mp
      h
  exact abbaPeriodic_ne_thueMorse heq

-- Client check: the isomorphism and the `abba` prefix determine the fifth letter.
example {w : ℕ → Bool} (hw : MetaMathlibExt.BothLettersInfinite w) (h₀ : w 0 = true)
    (h₁ : w 1 = false) (h₂ : w 2 = false) (h₃ : w 3 = true)
    (h : ∃ σ : Bool → ℤ, Function.Injective σ ∧
      ∀ n, 1 ≤ n → MetaMathlibExt.relativePosition w n = σ (w (n - 1))) : w 4 = false := by
  have heq := (MetaMathlibExt.relativePosition_isomorphic_iff_thueMorse hw h₀ h₁ h₂ h₃).mp h
  have ht : MetaMathlibExt.thueMorse 0 = false := by
    have h0' := (congrFun heq 0).symm.trans h₀
    cases htm : MetaMathlibExt.thueMorse 0 <;> simp_all
  have e4 : MetaMathlibExt.thueMorse 4 = true := by
    rw [bit_four, bit_two, bit_one, ht, Bool.not_false]
  calc w 4 = !MetaMathlibExt.thueMorse 4 := congrFun heq 4
    _ = false := by rw [e4, Bool.not_true]

private theorem thueMorse_zero : MetaMathlibExt.thueMorse 0 = false := by
  simp only [MetaMathlibExt.thueMorse, Nat.digits_zero, List.count_nil]
  decide

private theorem thueMorse_one : MetaMathlibExt.thueMorse 1 = true := by
  rw [bit_one, thueMorse_zero, Bool.not_false]

private theorem thueMorse_two : MetaMathlibExt.thueMorse 2 = true := by
  rw [bit_two, thueMorse_one]

private theorem thueMorse_three : MetaMathlibExt.thueMorse 3 = false := by
  rw [bit_three, thueMorse_one, Bool.not_true]

private theorem bothInfinite_of_dimers {w : ℕ → Bool}
    (hd : ∀ i, w (2 * i) ≠ w (2 * i + 1)) : MetaMathlibExt.BothLettersInfinite w := by
  have htrue : {i | w i = true}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    by_cases h : w (2 * (n + 1)) = true
    · exact ⟨2 * (n + 1), h, by omega⟩
    · have h' : w (2 * (n + 1)) = false := by
        cases ht : w (2 * (n + 1)) <;> simp_all
      have h'' : w (2 * (n + 1) + 1) = true := by
        cases ht : w (2 * (n + 1) + 1)
        case false => exact absurd (h'.trans ht.symm) (hd (n + 1))
        case true => rfl
      exact ⟨2 * (n + 1) + 1, h'', by omega⟩
  have hfalse : {i | w i = false}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    by_cases h : w (2 * (n + 1)) = false
    · exact ⟨2 * (n + 1), h, by omega⟩
    · have h' : w (2 * (n + 1)) = true := by
        cases ht : w (2 * (n + 1)) <;> simp_all
      have h'' : w (2 * (n + 1) + 1) = false := by
        cases ht : w (2 * (n + 1) + 1)
        case false => rfl
        case true => exact absurd (h'.trans ht.symm) (hd (n + 1))
      exact ⟨2 * (n + 1) + 1, h'', by omega⟩
  exact ⟨htrue, hfalse⟩

-- The Thue–Morse word itself starts with `abba` and satisfies the characterization.
example : ∃ σ : Bool → ℤ, Function.Injective σ ∧ ∀ n, 1 ≤ n →
    MetaMathlibExt.relativePosition (fun i => !MetaMathlibExt.thueMorse i) n =
      σ ((fun i => !MetaMathlibExt.thueMorse i) (n - 1)) := by
  have hd : ∀ i, (!MetaMathlibExt.thueMorse (2 * i)) ≠ (!MetaMathlibExt.thueMorse (2 * i + 1)) := by
    intro i
    rw [MetaMathlibExt.thueMorse_double, MetaMathlibExt.thueMorse_double_add_one]
    cases MetaMathlibExt.thueMorse i <;> decide
  have hw : MetaMathlibExt.BothLettersInfinite (fun i => !MetaMathlibExt.thueMorse i) :=
    bothInfinite_of_dimers (w := fun i => !MetaMathlibExt.thueMorse i) hd
  have h₀ : (fun i => !MetaMathlibExt.thueMorse i) 0 = true := by simp [thueMorse_zero]
  have h₁ : (fun i => !MetaMathlibExt.thueMorse i) 1 = false := by simp [thueMorse_one]
  have h₂ : (fun i => !MetaMathlibExt.thueMorse i) 2 = false := by simp [thueMorse_two]
  have h₃ : (fun i => !MetaMathlibExt.thueMorse i) 3 = true := by simp [thueMorse_three]
  exact (MetaMathlibExt.relativePosition_isomorphic_iff_thueMorse hw h₀ h₁ h₂ h₃).mpr rfl

end MathlibExtTest.Combinatorics.RelativePositionBinaryWordsRelativePositionIsomorphicIffThueMorse
