/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HarmonicValuation
import Mathlib.Tactic.Positivity

/-!
# Coprime weights on consecutive harmonic denominators

Terms with even denominator have odd numerator. Thus the unique position with largest binary
denominator valuation still contributes the unique smallest rational valuation, regardless
of the size of the numerators.

## References

* V. Pambuccian, *The sum of irreducible fractions with consecutive denominators is never an
  integer in a very weak arithmetic*, Theorem 1, p. 2,
  [arXiv:0801.3639v1](https://arxiv.org/abs/0801.3639v1).
-/

namespace MathlibExt.NumberTheory

open Finset MetaMathlibExt

private lemma dominant (m n : ℕ) (h : m < n) : ∃ j ∈ Ioc m n,
    (Ioc m n).sup (padicValNat 2) = padicValNat 2 j ∧
      ∀ i ∈ Ioc m n, i ≠ j → padicValNat 2 i < padicValNat 2 j := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨m + 1, by simp, by simp, by simp⟩
  | succ n h ih =>
    obtain ⟨j,hj,hmax,hu⟩ := ih
    have H := sup_Ioc_padicValNat_two_ne (m := m) (n := n) h
    rw [hmax] at H
    rw [← insert_Ioc_right_eq_Ioc_add_one (by omega : m ≤ n), sup_insert, hmax]
    rcases lt_or_gt_of_ne H with H | H
    · refine ⟨n+1, mem_insert_self .., max_eq_left H.le, ?_⟩
      intro i hi hne; have hmem := (mem_insert.mp hi).resolve_left hne
      exact (hmax ▸ le_sup (f := padicValNat 2) hmem).trans_lt H
    · refine ⟨j, mem_insert_of_mem hj, max_eq_right H.le, ?_⟩
      intro i hi hne; rcases mem_insert.mp hi with rfl | hh
      · exact H
      · exact hu i hh hne

/-- **Kürschák–Obláth obstruction for weighted reciprocals.** For a block of at least two
consecutive positive denominators, assign each denominator $i$ a positive numerator $w_i$
coprime to $i$. The sum of the fractions has even denominator in lowest terms.

Source: V. Pambuccian, *The sum of irreducible fractions with consecutive denominators is never
an integer in a very weak arithmetic*, Theorem 1 and proof, p. 2,
[arXiv:0801.3639v1](https://arxiv.org/abs/0801.3639v1); the version without $w_i<i$, and with even reduced denominator, is derived here by the same parity argument. -/
public theorem two_dvd_weighted_harmonic_block_den (m n : ℕ) (hlen : m + 2 ≤ n) (w : ℕ → ℕ)
    (hw : ∀ i ∈ Ioc m n, 0 < w i ∧ (w i).Coprime i) :
    2 ∣ (∑ i ∈ Ioc m n, (w i : ℚ) / i).den := by
  let S := Ioc m n
  let f (i : ℕ) : ℚ := if i ∈ S then (w i : ℚ) / i else 1
  have hf (i : ℕ) : 0 < f i := by
    dsimp [f]; split_ifs with h
    · have hi : 0 < i := (Nat.zero_le m).trans_lt (mem_Ioc.mp h).1
      exact div_pos (by exact_mod_cast (hw i h).1) (by exact_mod_cast hi)
    · exact zero_lt_one
  have hv (i : ℕ) (hi : i ∈ S) : padicValRat 2 (f i) =
      (multiplicity 2 (w i) : ℤ) - multiplicity 2 i := by
    have hpos := (Nat.zero_le m).trans_lt (mem_Ioc.mp hi).1
    have hwi : (w i : ℚ) ≠ 0 := by exact_mod_cast (hw i hi).1.ne'
    have hii : (i : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    simp only [f, hi, ite_true, padicValRat.div hwi hii, padicValRat.of_nat]
  obtain ⟨j,hj,hmax,huniq⟩ := dominant m n (by omega)
  have he : 1 ≤ padicValNat 2 j := by
    rw [← hmax, le_sup_Ioc_padicValNat_iff Nat.prime_two (by omega), pow_one]; omega
  simp only [Nat.padicValNat_def] at he huniq
  have hd : 2 ∣ j := by simpa using ((pow_dvd_pow 2 he).trans (pow_multiplicity_dvd 2 j))
  have hn : ¬2 ∣ w j := fun hh ↦
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hh hd (hw j hj).2
  have H : padicValRat 2 (f j) = -(multiplicity 2 j : ℤ) := by
    rw [hv _ hj, multiplicity_eq_zero_of_not_dvd hn]; simp
  have herr : padicValRat 2 (∑ i ∈ S, f i) < 0 := by
    have hmem : j ∈ S := hj
    rw [← sum_erase_add _ _ hmem, add_comm]
    by_cases hs : (S.erase j).Nonempty
    · have hlt := padicValRat.lt_sum_of_lt (p := 2) (F := f) (j := j) hs (fun i hi ↦ by
        obtain ⟨hne,hi⟩ := mem_erase.mp hi; have := huniq i hi hne
        rw [H,hv i hi]; omega) hf
      rw [padicValRat.add_eq_of_lt (add_pos (hf j) (sum_pos (fun i _ ↦ hf i) hs)).ne'
        (hf j).ne' (sum_pos (fun i _ ↦ hf i) hs).ne' hlt, H]; omega
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hs, sum_empty, add_zero, H]; omega
  have hs : (∑ i ∈ S, f i) = ∑ i ∈ Ioc m n, (w i : ℚ)/i :=
    sum_congr rfl (fun i hi ↦ by simp only [f, (show i ∈ S from hi), ite_true])
  rw [hs, padicValRat_def] at herr
  exact Nat.multiplicity_dvd_of_ne_zero (by omega)

end MathlibExt.NumberTheory
