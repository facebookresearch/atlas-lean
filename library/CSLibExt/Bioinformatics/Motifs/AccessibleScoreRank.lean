/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.AccessibleScore
public import CSLibExt.Bioinformatics.Motifs.AccessibleScoreDefs
import Mathlib.Tactic.Ring

/-!
# Binary search on ranks finds the accessible scores

Under a uniform background, the highest accessible score whose tail has probability at least
`k / 2 ^ m` is the `k`-th largest score of the `2 ^ m` words. These scores are nonincreasing in
`k`, and a target is accessible exactly when it is one of them, so a binary search over the ranks
`1, …, 2 ^ m` decides accessibility in at most `m + 1` rank probes.

## References

* [H. Touzet and J.-S. Varré, *Efficient and accurate P-value computation for Position Weight
  Matrices*][touzet2007efficient]
-/

@[expose] public section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open WantedExt.Biology.AccessibleScoreWanted

namespace Cslib.Bioinformatics.Motifs.PWM

/-- Binary search over ranks finds a target exactly when some rank in the range has it, provided
the scores do not increase with the rank, the range starts at a positive rank, and the fuel
exceeds the logarithm of the size of the range.

Source: derived here. -/
theorem searchRanks_iff (q : ℕ → ℤ) (t : ℤ) : ∀ (fuel lo hi : ℕ), 1 ≤ lo → hi + 1 - lo < 2 ^ fuel →
    (∀ k k', lo ≤ k → k ≤ k' → k' ≤ hi → q k' ≤ q k) →
    (searchRanks q t fuel lo hi = true ↔ ∃ k, lo ≤ k ∧ k ≤ hi ∧ q k = t) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlo hsz _
    simp only [pow_zero] at hsz
    simp only [searchRanks, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro k hk1 hk2; omega
  | succ f ih =>
    intro lo hi hlo hsz hanti
    simp only [searchRanks]
    by_cases hlt : hi < lo
    · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro k hk1 hk2; omega
    · simp only [hlt, ↓reduceIte]
      have hmid1 : lo ≤ (lo + hi) / 2 := by omega
      have hmid2 : (lo + hi) / 2 ≤ hi := by omega
      by_cases hs : q ((lo + hi) / 2) = t
      · simp only [hs, ↓reduceIte, true_iff]
        exact ⟨_, hmid1, hmid2, hs⟩
      · simp only [hs, ↓reduceIte]
        by_cases hts : t < q ((lo + hi) / 2)
        · simp only [hts, ↓reduceIte]
          have hsz' : hi + 1 - ((lo + hi) / 2 + 1) < 2 ^ f := by
            rw [pow_succ] at hsz; omega
          rw [ih _ _ (by omega) hsz' (fun k k' h1 h2 h3 => hanti k k' (by omega) h2 h3)]
          constructor
          · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, by omega, h2, h3⟩
          · rintro ⟨k, h1, h2, h3⟩
            refine ⟨k, ?_, h2, h3⟩
            by_contra hk
            have := hanti k ((lo + hi) / 2) h1 (by omega) hmid2
            omega
        · simp only [hts, ↓reduceIte]
          have hlt' : q ((lo + hi) / 2) < t := by omega
          have hsz' : (lo + hi) / 2 - 1 + 1 - lo < 2 ^ f := by
            rw [pow_succ] at hsz; omega
          rw [ih _ _ hlo hsz' (fun k k' h1 h2 h3 => hanti k k' h1 h2 (by omega))]
          constructor
          · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, h1, by omega, h3⟩
          · rintro ⟨k, h1, h2, h3⟩
            refine ⟨k, h1, ?_, h3⟩
            by_contra hk
            have := hanti ((lo + hi) / 2) k hmid1 (by omega) h2
            omega

/-- The number of words whose score is at least `t`.

Source: derived here. -/
noncomputable def tailCount {m : ℕ} (W : Fin m → Bool → ℤ) (t : ℤ) : ℕ :=
  (Finset.univ.filter fun w : Fin m → Bool => t ≤ score W w).card

theorem pValue_uniform {m : ℕ} (W : Fin m → Bool → ℤ) (t : ℤ) :
    pValue (fun _ : Bool => (1 : ℝ) / 2) W t = (tailCount W t : ℝ) / 2 ^ m := by
  classical
  rw [pValue_eq]
  have h : ∀ w : Fin m → Bool, bgLik (fun _ : Bool => (1 : ℝ) / 2) w = 1 / 2 ^ m := by
    intro w
    simp [bgLik, Finset.prod_const]
  simp only [h, Finset.sum_const, nsmul_eq_mul, tailCount]
  ring

/-- Under the uniform background, the highest accessible score whose tail has probability at least
`k / 2 ^ m` does not increase with the rank `k`, and a score is accessible exactly when it is
one of these `2 ^ m` values.

Source: [H. Touzet and J.-S. Varré, *Efficient and accurate P-value computation for Position
Weight Matrices* (Theorem 1, the two-letter instances in the proof of Lemma 1, and the
reductions in the section "Complexity of the P-value problem")][touzet2007efficient]. -/
theorem rank_char {cs : List (ℤ × ℤ)} {q : ℕ → ℤ}
    (hq : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ cs.length →
      HighestAccessibleThreshold cs ((k : ℚ) / ((2 ^ cs.length : ℕ) : ℚ)) (q k)) :
    (∀ k k', 1 ≤ k → k ≤ k' → k' ≤ 2 ^ cs.length → q k' ≤ q k) ∧
    ∀ t : ℤ, (∃ k, 1 ≤ k ∧ k ≤ 2 ^ cs.length ∧ q k = t) ↔
      Accessible (twoLetterMatrix cs) t := by
  classical
  set W := twoLetterMatrix cs with hW
  have hpos : (0 : ℝ) < 2 ^ cs.length := by positivity
  have hS : ∀ k, 1 ≤ k → k ≤ 2 ^ cs.length →
      IsGreatest {t' : ℤ | Accessible W t' ∧ k ≤ tailCount W t'} (q k) := by
    intro k h1 h2
    have h := hq k h1 h2
    unfold HighestAccessibleThreshold at h
    have e : {t' : ℤ | Accessible W t' ∧ k ≤ tailCount W t'} =
        {t' : ℤ | Accessible (twoLetterMatrix cs) t' ∧
          (((k : ℚ) / ((2 ^ cs.length : ℕ) : ℚ) : ℚ) : ℝ) ≤
            pValue (fun _ : Bool => (1 : ℝ) / 2) (twoLetterMatrix cs) t'} := by
      ext t'
      simp only [Set.mem_ofPred_eq, hW, pValue_uniform]
      apply and_congr_right
      intro _
      push_cast
      rw [div_le_div_iff_of_pos_right hpos]
      exact_mod_cast Iff.rfl
    rw [e]
    exact h
  refine ⟨fun k k' h1 hkk h2 => ?_, fun t => ⟨?_, ?_⟩⟩
  · have := (hS k' (by omega) h2).1
    exact (hS k h1 (by omega)).2 ⟨this.1, by simpa using hkk.trans this.2⟩
  · rintro ⟨k, h1, h2, rfl⟩
    exact (hS k h1 h2).1.1
  · rintro ⟨w0, hw0⟩
    have hmem : w0 ∈ Finset.univ.filter fun w : Fin cs.length → Bool => t ≤ score W w := by
      simp [hw0]
    have hk1 : 1 ≤ tailCount W t := Finset.card_pos.mpr ⟨w0, hmem⟩
    have hk2 : tailCount W t ≤ 2 ^ cs.length := by
      calc tailCount W t ≤ Fintype.card (Fin cs.length → Bool) := Finset.card_le_univ _
        _ = 2 ^ cs.length := by simp
    refine ⟨tailCount W t, hk1, hk2, ?_⟩
    have hG := hS _ hk1 hk2
    have hle : t ≤ q (tailCount W t) := hG.2 ⟨⟨w0, hw0⟩, le_rfl⟩
    by_contra hne
    have hlt : t < q (tailCount W t) := lt_of_le_of_ne hle (Ne.symm hne)
    have hsub : (Finset.univ.filter fun w : Fin cs.length → Bool => q (tailCount W t) ≤ score W w) ⊂
        (Finset.univ.filter fun w : Fin cs.length → Bool => t ≤ score W w) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        omega
      · intro h
        have : w0 ∈ Finset.univ.filter
            fun w : Fin cs.length → Bool => q (tailCount W t) ≤ score W w := by
          rw [h]; exact hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        omega
    have := Finset.card_lt_card hsub
    have h2 := hG.1.2
    unfold tailCount at this h2
    omega

/-- For an oracle that computes exact thresholds under the uniform background, the binary search
over the ranks decides accessibility of nonnegative two-letter tables.

Source: [H. Touzet and J.-S. Varré, *Efficient and accurate P-value computation for Position
Weight Matrices* (Theorem 1, the two-letter instances in the proof of Lemma 1, and the
reductions in the section "Complexity of the P-value problem")][touzet2007efficient]. -/
theorem accessibleViaThreshold_exact {f : List Bool × (ℕ × ℕ) → Bool × ℕ}
    (hf : ExactUniformThreshold f) (x : List Bool) :
    natAccessibleDec x = accessibleViaThreshold f x := by
  cases hd : decodeNatTable x with
  | none => simp [natAccessibleDec, accessibleViaThreshold, hd]
  | some p =>
    obtain ⟨cols, t⟩ := p
    have e : cols.map (fun c => ((c.1 : ℤ), (c.2 : ℤ))) = castCols cols := rfl
    have hlen : (castCols cols).length = cols.length := by simp [castCols]
    simp only [natAccessibleDec, accessibleViaThreshold, hd, e]
    set q : ℕ → ℤ := fun k => signedOutput (f (encodeIntTable (castCols cols) 0,
      (k, 2 ^ cols.length))) with hqdef
    have hq : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (castCols cols).length →
        HighestAccessibleThreshold (castCols cols)
          ((k : ℚ) / ((2 ^ (castCols cols).length : ℕ) : ℚ)) (q k) := by
      intro k h1 h2
      rw [hlen] at h2 ⊢
      exact hf (castCols cols) k (2 ^ cols.length) (by positivity) h2
    obtain ⟨hanti, hiff⟩ := rank_char hq
    rw [hlen] at hanti
    have hiff' : ∀ t' : ℤ, (∃ k, 1 ≤ k ∧ k ≤ 2 ^ cols.length ∧ q k = t') ↔
        Accessible (twoLetterMatrix (castCols cols)) t' := by
      intro t'
      rw [← hiff t']
      simp only [hlen]
    have hs := searchRanks_iff q (t : ℤ) (cols.length + 1) 1 (2 ^ cols.length) le_rfl
      (by rw [pow_succ]; have := Nat.one_le_two_pow (n := cols.length); omega)
      (fun k k' h1 h2 h3 => hanti k k' (by omega) h2 h3)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [hs]
    constructor
    · intro h
      rw [← accessible_castCols] at h
      obtain ⟨k, h1, h2, h3⟩ := (hiff' (t : ℤ)).mpr h
      exact ⟨k, h1, h2, h3⟩
    · rintro ⟨k, h1, h2, h3⟩
      rw [← accessible_castCols]
      exact (hiff' (t : ℤ)).mp ⟨k, h1, h2, h3⟩

end Cslib.Bioinformatics.Motifs.PWM
