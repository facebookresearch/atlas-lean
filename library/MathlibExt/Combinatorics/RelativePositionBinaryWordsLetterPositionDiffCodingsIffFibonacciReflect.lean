/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import MathlibExt.Combinatorics.Words.LetterPositionReconstruction
import MathlibExt.Combinatorics.Words.RelativePositionInjective
import MathlibExt.Combinatorics.Words.FibonacciDeletion

/-!
# Gap codings of words starting with b

For infinite binary words in which both letters occur infinitely often and which start with b,
the two letter-position gap codings characterize the reflected Fibonacci word and the
alternating word. Injective codings characterize the reflected Fibonacci word alone.

Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5
(arXiv:2410.12173, TeX source read for the definitions).
-/

namespace MetaMathlibExt

private theorem coding_false_ne_one {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = false) (σ : Bool → ℕ)
    (h : ∀ n, 1 ≤ n → letterPosition w false (n + 1) -
      letterPosition w false n = σ (w (n - 1))) : σ false ≠ 1 := by
  intro hs
  have hp (n : ℕ) : letterPosition w false (n + 1) = n := by
    induction n with
    | zero => exact letterPosition_one_of_head h₀
    | succ n ih =>
      have hm : w n = false := by
        have hm := Nat.nth_mem_of_infinite hw.2 n
        change w (letterPosition w false (n + 1)) = false at hm
        rwa [ih] at hm
      have hg := h (n + 1) (by omega)
      simp only [Nat.add_sub_cancel, hm, hs] at hg
      omega
  obtain ⟨i, hi⟩ := hw.1.nonempty
  have hm := Nat.nth_mem_of_infinite hw.2 i
  change w (letterPosition w false (i + 1)) = false at hm
  rw [hp i, hi] at hm
  cases hm

private theorem coding_head {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = false) (σ : Bool → ℕ)
    (h : ∀ n, 1 ≤ n → letterPosition w false (n + 1) -
      letterPosition w false n = σ (w (n - 1))) : w 1 = true := by
  cases h₁ : w 1 with
  | true => rfl
  | false =>
    have p₁ := letterPosition_one_of_head h₀
    have p₂ : letterPosition w false 2 = 1 := by
      simpa [letterPosition, Nat.count_succ, *] using
        Nat.nth_count (p := fun i => w i = false) h₁
    have hg := h 1 le_rfl
    have hs : σ false = 1 := by simpa [p₁, p₂, h₀] using hg.symm
    exact (coding_false_ne_one hw h₀ σ h hs).elim

private theorem coding_true_not_both_one {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = false) (σ : Bool → ℕ)
    (h : ∀ n, 1 ≤ n → letterPosition w true (n + 1) -
      letterPosition w true n = σ (w (n - 1))) : ¬ (σ false = 1 ∧ σ true = 1) := by
  rintro ⟨hf, ht⟩
  let v := fun i => !w i
  have hv : BothLettersInfinite v := by
    simpa [BothLettersInfinite, v] using And.intro hw.2 hw.1
  have hinf := ((exists_word_letterPosition_eq_iff (letterPosition v false)).2.mp
    ⟨v, hv, by simp [v, h₀], fun _ _ => rfl⟩).2.2
  have hg (n : ℕ) (hn : 1 ≤ n) :
      letterPosition v false (n + 1) - letterPosition v false n = 1 := by
    have hg := h n hn
    cases hh : w (n - 1) <;> simpa [letterPosition, v, hh, hf, ht] using hg
  have he : {n | 1 ≤ n ∧ 1 < letterPosition v false (n + 1) -
      letterPosition v false n} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hn
    rw [hg n hn]
    omega
  rw [he] at hinf
  exact Set.finite_empty.not_infinite hinf

private theorem coding_values {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = false) (σa σb : Bool → ℕ)
    (h : ∀ n, 1 ≤ n →
      letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
      letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) :
    (σa false = 3 ∧ σa true = 2 ∧ σb false = 2 ∧ σb true = 1) ∨
      (σa false = 2 ∧ σa true = 2 ∧ σb false = 2 ∧ σb true = 2) := by
  have h₁ := coding_head hw h₀ σb (fun n hn => (h n hn).2)
  have hb := coding_false_ne_one hw h₀ σb (fun n hn => (h n hn).2)
  have ha := coding_true_not_both_one hw h₀ σa (fun n hn => (h n hn).1)
  have p₀ : letterPosition w false 1 = 0 := letterPosition_one_of_head h₀
  have p₁ : letterPosition w true 1 = 1 := by
    simpa [letterPosition, Nat.count_succ, *] using
      Nat.nth_count (p := fun i => w i = true) h₁
  cases h2 : w 2 with
  | false =>
    have p2 : letterPosition w false 2 = 2 := by
      simpa [letterPosition, Nat.count_succ, *] using
        Nat.nth_count (p := fun i => w i = false) h2
    have c2 : σb false = 2 := by
      simpa [p₀, p2, h₀] using ((h 1 (by decide)).2).symm
    cases h3 : w 3 with
    | false =>
      have p3 : letterPosition w false 3 = 3 := by
        simpa [letterPosition, Nat.count_succ, *] using
          Nat.nth_count (p := fun i => w i = false) h3
      have c3 : σb true = 1 := by
        simpa [p2, p3, h₁] using ((h 2 (by decide)).2).symm
      cases h4 : w 4 with
      | false =>
        have p4 : letterPosition w false 4 = 4 := by
          simpa [letterPosition, Nat.count_succ, *] using
            Nat.nth_count (p := fun i => w i = false) h4
        have c4 : σb false = 1 := by
          simpa [p3, p4, h2] using ((h 3 (by decide)).2).symm
        omega
      | true =>
        have p4 : letterPosition w true 2 = 4 := by
          simpa [letterPosition, Nat.count_succ, *] using
            Nat.nth_count (p := fun i => w i = true) h4
        have c4 : σa false = 3 := by
          simpa [p₁, p4, h₀] using ((h 1 (by decide)).1).symm
        cases h5 : w 5 with
        | false =>
          have p5 : letterPosition w false 4 = 5 := by
            simpa [letterPosition, Nat.count_succ, *] using
              Nat.nth_count (p := fun i => w i = false) h5
          have c5 : σb false = 2 := by
            simpa [p3, p5, h2] using ((h 3 (by decide)).2).symm
          cases h6 : w 6 with
          | false =>
            have p6 : letterPosition w false 5 = 6 := by
              simpa [letterPosition, Nat.count_succ, *] using
                Nat.nth_count (p := fun i => w i = false) h6
            have c6 : σb false = 1 := by
              simpa [p5, p6, h3] using ((h 4 (by decide)).2).symm
            omega
          | true =>
            have p6 : letterPosition w true 3 = 6 := by
              simpa [letterPosition, Nat.count_succ, *] using
                Nat.nth_count (p := fun i => w i = true) h6
            have c6 : σa true = 2 := by
              simpa [p4, p6, h₁] using ((h 2 (by decide)).1).symm
            omega
        | true =>
          have p5 : letterPosition w true 3 = 5 := by
            simpa [letterPosition, Nat.count_succ, *] using
              Nat.nth_count (p := fun i => w i = true) h5
          have c5 : σa true = 1 := by
            simpa [p4, p5, h₁] using ((h 2 (by decide)).1).symm
          cases h6 : w 6 with
          | false =>
            have p6 : letterPosition w false 4 = 6 := by
              simpa [letterPosition, Nat.count_succ, *] using
                Nat.nth_count (p := fun i => w i = false) h6
            have c6 : σb false = 3 := by
              simpa [p3, p6, h2] using ((h 3 (by decide)).2).symm
            omega
          | true =>
            have p6 : letterPosition w true 4 = 6 := by
              simpa [letterPosition, Nat.count_succ, *] using
                Nat.nth_count (p := fun i => w i = true) h6
            have c6 : σa false = 1 := by
              simpa [p5, p6, h2] using ((h 3 (by decide)).1).symm
            omega
    | true =>
      have p3 : letterPosition w true 2 = 3 := by
        simpa [letterPosition, Nat.count_succ, *] using
          Nat.nth_count (p := fun i => w i = true) h3
      have c3 : σa false = 2 := by
        simpa [p₁, p3, h₀] using ((h 1 (by decide)).1).symm
      cases h4 : w 4 with
      | false =>
        have p4 : letterPosition w false 3 = 4 := by
          simpa [letterPosition, Nat.count_succ, *] using
            Nat.nth_count (p := fun i => w i = false) h4
        have c4 : σb true = 2 := by
          simpa [p2, p4, h₁] using ((h 2 (by decide)).2).symm
        cases h5 : w 5 with
        | false =>
          have p5 : letterPosition w false 4 = 5 := by
            simpa [letterPosition, Nat.count_succ, *] using
              Nat.nth_count (p := fun i => w i = false) h5
          have c5 : σb false = 1 := by
            simpa [p4, p5, h2] using ((h 3 (by decide)).2).symm
          omega
        | true =>
          have p5 : letterPosition w true 3 = 5 := by
            simpa [letterPosition, Nat.count_succ, *] using
              Nat.nth_count (p := fun i => w i = true) h5
          have c5 : σa true = 2 := by
            simpa [p3, p5, h₁] using ((h 2 (by decide)).1).symm
          omega
      | true =>
        have p4 : letterPosition w true 3 = 4 := by
          simpa [letterPosition, Nat.count_succ, *] using
            Nat.nth_count (p := fun i => w i = true) h4
        have c4 : σa true = 1 := by
          simpa [p3, p4, h₁] using ((h 2 (by decide)).1).symm
        cases h5 : w 5 with
        | false =>
          have p5 : letterPosition w false 3 = 5 := by
            simpa [letterPosition, Nat.count_succ, *] using
              Nat.nth_count (p := fun i => w i = false) h5
          have c5 : σb true = 3 := by
            simpa [p2, p5, h₁] using ((h 2 (by decide)).2).symm
          cases h6 : w 6 with
          | false =>
            have p6 : letterPosition w false 4 = 6 := by
              simpa [letterPosition, Nat.count_succ, *] using
                Nat.nth_count (p := fun i => w i = false) h6
            have c6 : σb false = 1 := by
              simpa [p5, p6, h2] using ((h 3 (by decide)).2).symm
            omega
          | true =>
            have p6 : letterPosition w true 4 = 6 := by
              simpa [letterPosition, Nat.count_succ, *] using
                Nat.nth_count (p := fun i => w i = true) h6
            have c6 : σa false = 2 := by
              simpa [p4, p6, h2] using ((h 3 (by decide)).1).symm
            cases h7 : w 7 with
            | false =>
              have p7 : letterPosition w false 4 = 7 := by
                simpa [letterPosition, Nat.count_succ, *] using
                  Nat.nth_count (p := fun i => w i = false) h7
              have c7 : σb false = 2 := by
                simpa [p5, p7, h2] using ((h 3 (by decide)).2).symm
              cases h8 : w 8 with
              | false =>
                have p8 : letterPosition w false 5 = 8 := by
                  simpa [letterPosition, Nat.count_succ, *] using
                    Nat.nth_count (p := fun i => w i = false) h8
                have c8 : σb true = 1 := by
                  simpa [p7, p8, h3] using ((h 4 (by decide)).2).symm
                omega
              | true =>
                have p8 : letterPosition w true 5 = 8 := by
                  simpa [letterPosition, Nat.count_succ, *] using
                    Nat.nth_count (p := fun i => w i = true) h8
                have c8 : σa true = 2 := by
                  simpa [p6, p8, h3] using ((h 4 (by decide)).1).symm
                omega
            | true =>
              have p7 : letterPosition w true 5 = 7 := by
                simpa [letterPosition, Nat.count_succ, *] using
                  Nat.nth_count (p := fun i => w i = true) h7
              have c7 : σa true = 1 := by
                simpa [p6, p7, h3] using ((h 4 (by decide)).1).symm
              cases h8 : w 8 with
              | false =>
                have p8 : letterPosition w false 4 = 8 := by
                  simpa [letterPosition, Nat.count_succ, *] using
                    Nat.nth_count (p := fun i => w i = false) h8
                have c8 : σb false = 3 := by
                  simpa [p5, p8, h2] using ((h 3 (by decide)).2).symm
                omega
              | true =>
                have p8 : letterPosition w true 6 = 8 := by
                  simpa [letterPosition, Nat.count_succ, *] using
                    Nat.nth_count (p := fun i => w i = true) h8
                have c8 : σa true = 1 := by
                  simpa [p7, p8, h4] using ((h 5 (by decide)).1).symm
                cases h9 : w 9 with
                | false =>
                  have p9 : letterPosition w false 4 = 9 := by
                    simpa [letterPosition, Nat.count_succ, *] using
                      Nat.nth_count (p := fun i => w i = false) h9
                  have c9 : σb false = 4 := by
                    simpa [p5, p9, h2] using ((h 3 (by decide)).2).symm
                  omega
                | true =>
                  have p9 : letterPosition w true 7 = 9 := by
                    simpa [letterPosition, Nat.count_succ, *] using
                      Nat.nth_count (p := fun i => w i = true) h9
                  have c9 : σa false = 1 := by
                    simpa [p8, p9, h5] using ((h 6 (by decide)).1).symm
                  omega
        | true =>
          have p5 : letterPosition w true 4 = 5 := by
            simpa [letterPosition, Nat.count_succ, *] using
              Nat.nth_count (p := fun i => w i = true) h5
          have c5 : σa false = 1 := by
            simpa [p4, p5, h2] using ((h 3 (by decide)).1).symm
          omega
  | true =>
    have p2 : letterPosition w true 2 = 2 := by
      simpa [letterPosition, Nat.count_succ, *] using
        Nat.nth_count (p := fun i => w i = true) h2
    have c2 : σa false = 1 := by
      simpa [p₁, p2, h₀] using ((h 1 (by decide)).1).symm
    cases h3 : w 3 with
    | false =>
      have p3 : letterPosition w false 2 = 3 := by
        simpa [letterPosition, Nat.count_succ, *] using
          Nat.nth_count (p := fun i => w i = false) h3
      have c3 : σb false = 3 := by
        simpa [p₀, p3, h₀] using ((h 1 (by decide)).2).symm
      cases h4 : w 4 with
      | false =>
        have p4 : letterPosition w false 3 = 4 := by
          simpa [letterPosition, Nat.count_succ, *] using
            Nat.nth_count (p := fun i => w i = false) h4
        have c4 : σb true = 1 := by
          simpa [p3, p4, h₁] using ((h 2 (by decide)).2).symm
        cases h5 : w 5 with
        | false =>
          have p5 : letterPosition w false 4 = 5 := by
            simpa [letterPosition, Nat.count_succ, *] using
              Nat.nth_count (p := fun i => w i = false) h5
          have c5 : σb true = 1 := by
            simpa [p4, p5, h2] using ((h 3 (by decide)).2).symm
          cases h6 : w 6 with
          | false =>
            have p6 : letterPosition w false 5 = 6 := by
              simpa [letterPosition, Nat.count_succ, *] using
                Nat.nth_count (p := fun i => w i = false) h6
            have c6 : σb false = 1 := by
              simpa [p5, p6, h3] using ((h 4 (by decide)).2).symm
            omega
          | true =>
            have p6 : letterPosition w true 3 = 6 := by
              simpa [letterPosition, Nat.count_succ, *] using
                Nat.nth_count (p := fun i => w i = true) h6
            have c6 : σa true = 4 := by
              simpa [p2, p6, h₁] using ((h 2 (by decide)).1).symm
            cases h7 : w 7 with
            | false =>
              have p7 : letterPosition w false 5 = 7 := by
                simpa [letterPosition, Nat.count_succ, *] using
                  Nat.nth_count (p := fun i => w i = false) h7
              have c7 : σb false = 2 := by
                simpa [p5, p7, h3] using ((h 4 (by decide)).2).symm
              omega
            | true =>
              have p7 : letterPosition w true 4 = 7 := by
                simpa [letterPosition, Nat.count_succ, *] using
                  Nat.nth_count (p := fun i => w i = true) h7
              have c7 : σa true = 1 := by
                simpa [p6, p7, h2] using ((h 3 (by decide)).1).symm
              omega
        | true =>
          have p5 : letterPosition w true 3 = 5 := by
            simpa [letterPosition, Nat.count_succ, *] using
              Nat.nth_count (p := fun i => w i = true) h5
          have c5 : σa true = 3 := by
            simpa [p2, p5, h₁] using ((h 2 (by decide)).1).symm
          cases h6 : w 6 with
          | false =>
            have p6 : letterPosition w false 4 = 6 := by
              simpa [letterPosition, Nat.count_succ, *] using
                Nat.nth_count (p := fun i => w i = false) h6
            have c6 : σb true = 2 := by
              simpa [p4, p6, h2] using ((h 3 (by decide)).2).symm
            omega
          | true =>
            have p6 : letterPosition w true 4 = 6 := by
              simpa [letterPosition, Nat.count_succ, *] using
                Nat.nth_count (p := fun i => w i = true) h6
            have c6 : σa true = 1 := by
              simpa [p5, p6, h2] using ((h 3 (by decide)).1).symm
            omega
      | true =>
        have p4 : letterPosition w true 3 = 4 := by
          simpa [letterPosition, Nat.count_succ, *] using
            Nat.nth_count (p := fun i => w i = true) h4
        have c4 : σa true = 2 := by
          simpa [p2, p4, h₁] using ((h 2 (by decide)).1).symm
        cases h5 : w 5 with
        | false =>
          have p5 : letterPosition w false 3 = 5 := by
            simpa [letterPosition, Nat.count_succ, *] using
              Nat.nth_count (p := fun i => w i = false) h5
          have c5 : σb true = 2 := by
            simpa [p3, p5, h₁] using ((h 2 (by decide)).2).symm
          cases h6 : w 6 with
          | false =>
            have p6 : letterPosition w false 4 = 6 := by
              simpa [letterPosition, Nat.count_succ, *] using
                Nat.nth_count (p := fun i => w i = false) h6
            have c6 : σb true = 1 := by
              simpa [p5, p6, h2] using ((h 3 (by decide)).2).symm
            omega
          | true =>
            have p6 : letterPosition w true 4 = 6 := by
              simpa [letterPosition, Nat.count_succ, *] using
                Nat.nth_count (p := fun i => w i = true) h6
            have c6 : σa true = 2 := by
              simpa [p4, p6, h2] using ((h 3 (by decide)).1).symm
            cases h7 : w 7 with
            | false =>
              have p7 : letterPosition w false 4 = 7 := by
                simpa [letterPosition, Nat.count_succ, *] using
                  Nat.nth_count (p := fun i => w i = false) h7
              have c7 : σb true = 2 := by
                simpa [p5, p7, h2] using ((h 3 (by decide)).2).symm
              cases h8 : w 8 with
              | false =>
                have p8 : letterPosition w false 5 = 8 := by
                  simpa [letterPosition, Nat.count_succ, *] using
                    Nat.nth_count (p := fun i => w i = false) h8
                have c8 : σb false = 1 := by
                  simpa [p7, p8, h3] using ((h 4 (by decide)).2).symm
                omega
              | true =>
                have p8 : letterPosition w true 5 = 8 := by
                  simpa [letterPosition, Nat.count_succ, *] using
                    Nat.nth_count (p := fun i => w i = true) h8
                have c8 : σa false = 2 := by
                  simpa [p6, p8, h3] using ((h 4 (by decide)).1).symm
                omega
            | true =>
              have p7 : letterPosition w true 5 = 7 := by
                simpa [letterPosition, Nat.count_succ, *] using
                  Nat.nth_count (p := fun i => w i = true) h7
              have c7 : σa false = 1 := by
                simpa [p6, p7, h3] using ((h 4 (by decide)).1).symm
              cases h8 : w 8 with
              | false =>
                have p8 : letterPosition w false 4 = 8 := by
                  simpa [letterPosition, Nat.count_succ, *] using
                    Nat.nth_count (p := fun i => w i = false) h8
                have c8 : σb true = 3 := by
                  simpa [p5, p8, h2] using ((h 3 (by decide)).2).symm
                omega
              | true =>
                have p8 : letterPosition w true 6 = 8 := by
                  simpa [letterPosition, Nat.count_succ, *] using
                    Nat.nth_count (p := fun i => w i = true) h8
                have c8 : σa true = 1 := by
                  simpa [p7, p8, h4] using ((h 5 (by decide)).1).symm
                omega
        | true =>
          have p5 : letterPosition w true 4 = 5 := by
            simpa [letterPosition, Nat.count_succ, *] using
              Nat.nth_count (p := fun i => w i = true) h5
          have c5 : σa true = 1 := by
            simpa [p4, p5, h2] using ((h 3 (by decide)).1).symm
          omega
    | true =>
      have p3 : letterPosition w true 3 = 3 := by
        simpa [letterPosition, Nat.count_succ, *] using
          Nat.nth_count (p := fun i => w i = true) h3
      have c3 : σa true = 1 := by
        simpa [p2, p3, h₁] using ((h 2 (by decide)).1).symm
      exact (ha ⟨c2, c3⟩).elim

private theorem infinite_of_positive_gaps (w : ℕ → Bool) (α : Bool)
    (h : ∀ n, 1 ≤ n → 0 < letterPosition w α (n + 1) - letterPosition w α n) :
    {i | w i = α}.Infinite := by
  classical
  by_contra hi
  have hf := Set.not_infinite.mp hi
  have h₁ := Nat.nth_of_card_le hf (n := hf.toFinset.card) le_rfl
  have h₂ := Nat.nth_of_card_le hf (n := hf.toFinset.card + 1) (by omega)
  have hg := h (hf.toFinset.card + 1) (by omega)
  simp [letterPosition, h₁, h₂] at hg

private theorem reflected_gaps :
    (∀ n, 1 ≤ n → letterPosition fibInf true (n + 1) - letterPosition fibInf true n =
      if fibInf (n - 1) then 2 else 3) ∧
    (∀ n, 1 ≤ n → letterPosition fibInf false (n + 1) - letterPosition fibInf false n =
      if fibInf (n - 1) then 1 else 2) := by
  obtain ⟨ha, hb, _⟩ := fibonacciWord_letterPosition_diff
  constructor
  · intro n hn
    cases hh : fibInf (n - 1) <;> simpa [letterPosition, hh] using hb n hn
  · intro n hn
    cases hh : fibInf (n - 1) <;> simpa [letterPosition, hh] using ha n hn

private theorem reflected_infinite : BothLettersInfinite fibInf := by
  constructor
  · apply infinite_of_positive_gaps
    intro n hn
    rw [reflected_gaps.1 n hn]
    split <;> omega
  · apply infinite_of_positive_gaps
    intro n hn
    rw [reflected_gaps.2 n hn]
    split <;> omega

private theorem reflected_relative (n : ℕ) (hn : 1 ≤ n) :
    relativePosition fibInf n = -(n : ℤ) := by
  have hr := fibonacciWord_letterPosition_diff.2.2 n hn
  simp only [relativePosition, letterPosition, Bool.not_eq_true', Bool.not_eq_false'] at hr
  unfold relativePosition letterPosition
  omega

private theorem alternating_positions :
    BothLettersInfinite (fun i => decide (i % 2 = 1)) ∧
      ∀ α n, letterPosition (fun i => decide (i % 2 = 1)) α (n + 1) =
        2 * n + α.toNat := by
  let w := fun i => decide (i % 2 = 1)
  have hm (α : Bool) (i : ℕ) : w (2 * i + α.toNat) = α := by
    cases α <;> simp [w, Bool.toNat, Nat.add_mod]
  have hi (α : Bool) : {i | w i = α}.Infinite :=
    Set.infinite_of_injective_forall_mem
      (f := fun i => 2 * i + α.toNat) (by intro i j h; dsimp at h; omega) (hm α)
  refine ⟨⟨hi true, hi false⟩, ?_⟩
  intro α n
  have hs : StrictMono (fun i => 2 * i + α.toNat) := by intro i j h; dsimp; omega
  have hr (k : ℕ) (hk : w k = α) : k ∈ Set.range (fun i => 2 * i + α.toNat) := by
    refine ⟨k / 2, ?_⟩
    have hd := Nat.mod_add_div k 2
    have hl := Nat.mod_lt k (by decide : 0 < 2)
    cases α <;> simp [w, Bool.toNat] at hk ⊢ <;> omega
  have he := Nat.nth_comp_of_strictMono (p := fun i => w i = α) (n := n) hs hr
    (fun hf => (hf.not_infinite (hi α)).elim)
  rw [Nat.nth_of_forall (fun i _ => hm α i)] at he
  simpa [letterPosition, w] using he.symm

private theorem coding_relative {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = false) (σa σb : Bool → ℕ)
    (h : ∀ n, 1 ≤ n →
      letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
      letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1)))
    (d : Bool) (hs : ∀ x, σa x = σb x + if d then 1 else 0) :
    ∀ n, 1 ≤ n → relativePosition w n = if d then -(n : ℤ) else -1 := by
  have h₁ := coding_head hw h₀ σb (fun n hn => (h n hn).2)
  have pa : letterPosition w true 1 = 1 := by
    simpa [letterPosition, Nat.count_succ, h₀] using
      Nat.nth_count (p := fun i => w i = true) h₁
  have pb := letterPosition_one_of_head h₀
  have step (n : ℕ) (hn : 1 ≤ n) :
      relativePosition w (n + 1) = relativePosition w n - if d then 1 else 0 := by
    obtain ⟨ha, hb⟩ := h n hn
    have sa := Nat.nth_strictMono hw.1 (show n - 1 < n + 1 - 1 by omega)
    have sb := Nat.nth_strictMono hw.2 (show n - 1 < n + 1 - 1 by omega)
    change letterPosition w true n < letterPosition w true (n + 1) at sa
    change letterPosition w false n < letterPosition w false (n + 1) at sb
    have hc := hs (w (n - 1))
    unfold relativePosition
    cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hc ⊢ <;> omega
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero => simp [relativePosition, pa, pb]
  | succ k ih =>
    have ht := step (k + 1) (by omega)
    cases d <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Nat.succ_eq_add_one] at ht ih ⊢ <;>
      omega


private theorem alternating_gap (α : Bool) (n : ℕ) (hn : 1 ≤ n) :
    letterPosition (fun i => decide (i % 2 = 1)) α (n + 1) -
      letterPosition (fun i => decide (i % 2 = 1)) α n = 2 := by
  have hp := alternating_positions.2 α (n - 1)
  rw [show n - 1 + 1 = n by omega] at hp
  have hq := alternating_positions.2 α n
  omega

private theorem alternating_relative (n : ℕ) (hn : 1 ≤ n) :
    relativePosition (fun i => decide (i % 2 = 1)) n = -1 := by
  have h := relativePosition_of_dimers (w := fun i => decide (i % 2 = 1))
    (fun i => by simp [Nat.add_mod]) n hn
  simpa using h

/-- **Gap codings single out the reflected Fibonacci word among words starting with $b$.** Let
$w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite binary word over the letters $a$ and $b$ in which
both letters occur infinitely often and $\ell_0 = b$. For a letter $\alpha$ let $p_\alpha(n)$ be
the position (counting from $0$) of the $n$-th occurrence of $\alpha$ in $w$ and
$\Delta p_\alpha(n) = p_\alpha(n+1) - p_\alpha(n)$. Call $\Delta p_a$ and $\Delta p_b$ codings of
$w$ if there are maps $\sigma_a, \sigma_b$ from $\{a, b\}$ to the natural numbers with
$\Delta p_a(n) = \sigma_a(\ell_{n-1})$ and $\Delta p_b(n) = \sigma_b(\ell_{n-1})$ for all
$n \ge 1$, and injective codings if moreover $\sigma_a$ and $\sigma_b$ are injective. Let
$\bar f = babba\cdots$ be the infinite Fibonacci word written with $b$ for $0$ and $a$ for $1$
(the Fibonacci word $f = abaab\cdots$ with $a$ and $b$ exchanged). Then $\Delta p_a$ and
$\Delta p_b$ are codings of $w$ if and only if $w = \bar f$ or $w = (ba)^\omega$, and they are
injective codings of $w$ if and only if $w = \bar f$.

The second part drops the paper's word "aperiodic": for $(ba)^\omega$ the sequences $\Delta p_a$
and $\Delta p_b$ are constant, so they are not injective codings.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 48
(`jis-2025-25.1.5-cor-48`). -/
public theorem letterPosition_diff_codings_iff_fibonacci_reflect {w : ℕ → Bool}
    (hw : BothLettersInfinite w) (h₀ : w 0 = false) :
    ((∃ σa σb : Bool → ℕ, ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) ↔
        w = fibInf ∨ w = fun i => decide (i % 2 = 1)) ∧
      ((∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
        ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) ↔
        w = fibInf)
    := by
  have hf : ∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
      ∀ n, 1 ≤ n →
        letterPosition fibInf true (n + 1) - letterPosition fibInf true n =
          σa (fibInf (n - 1)) ∧
        letterPosition fibInf false (n + 1) - letterPosition fibInf false n =
          σb (fibInf (n - 1)) := by
    refine ⟨(fun x => if x then 2 else 3), (fun x => if x then 1 else 2), ?_, ?_, ?_⟩
    · intro x y h
      cases x <;> cases y <;> simp_all
    · intro x y h
      cases x <;> cases y <;> simp_all
    · intro n hn
      exact ⟨reflected_gaps.1 n hn, reflected_gaps.2 n hn⟩
  have classify (σa σb : Bool → ℕ)
      (hc : ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
        letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) :
      w = fibInf ∨ w = fun i => decide (i % 2 = 1) := by
    rcases coding_values hw h₀ σa σb hc with ⟨haf, hat, hbf, hbt⟩ | ⟨haf, hat, hbf, hbt⟩
    · have hr := coding_relative hw h₀ σa σb hc true
        (by intro x; cases x <;> simp [haf, hat, hbf, hbt])
      left
      apply (eq_iff_relativePosition_eq hw reflected_infinite).mpr
      intro n hn
      rw [hr n hn, reflected_relative n hn]
      rfl
    · have hr := coding_relative hw h₀ σa σb hc false
        (by intro x; cases x <;> simp [haf, hat, hbf, hbt])
      right
      apply (eq_iff_relativePosition_eq hw alternating_positions.1).mpr
      intro n hn
      rw [hr n hn, alternating_relative n hn]
      rfl
  constructor
  · constructor
    · rintro ⟨σa, σb, hc⟩
      exact classify σa σb hc
    · rintro (rfl | rfl)
      · obtain ⟨σa, σb, _, _, hc⟩ := hf
        exact ⟨σa, σb, hc⟩
      · exact ⟨(fun _ => 2), (fun _ => 2), fun n hn =>
          ⟨alternating_gap true n hn, alternating_gap false n hn⟩⟩
  · constructor
    · rintro ⟨σa, σb, ha, _, hc⟩
      rcases classify σa σb hc with hfib | halt
      · exact hfib
      · subst w
        have h₁ : σa false = 2 := by
          simpa using ((hc 1 le_rfl).1).symm.trans (alternating_gap true 1 le_rfl)
        have h₂ : σa true = 2 := by
          simpa using ((hc 2 (by decide)).1).symm.trans (alternating_gap true 2 (by decide))
        have he := ha (h₁.trans h₂.symm)
        cases he
    · rintro rfl
      exact hf

end MetaMathlibExt
