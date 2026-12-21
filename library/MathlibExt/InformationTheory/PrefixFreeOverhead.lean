/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Coding.Kraft
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

/-!
# An overhead obstruction for prefix-free encodings

A length-$k$ input layer contains $2^k$ different words. If the code uses at most $k+b(k)$ bits
throughout that layer, its contribution to the Kraft sum is at least $2^{-b(k)}$. The contributions
over distinct layers are summable. When $b(k)=\lfloor\log_2(k+1)\rfloor+C$ for a fixed natural
number $C$, each lower bound is at least $2^{-C}/(k+1)$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 2.11(c), p. 118, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(not read; unverified).
We require injectivity for an encoding. A prefix-free range alone does not ensure it.
-/

public section

namespace InformationTheory

private theorem summable_layer_mass {E : List Bool → List Bool} (hinj : Function.Injective E)
    (hpf : IsPrefixFree (Set.range E)) :
    Summable fun k ↦ ∑ v : Fin k → Bool, 1 / (2 : ℝ) ^ (E (List.ofFn v)).length := by
  let e := (List.equivSigmaTuple (α := Bool)).symm.trans (Equiv.ofInjective E hinj)
  have hcodes : Summable fun w : Set.range E ↦ 1 / (2 : ℝ) ^ w.val.length := by
    simpa [one_div] using hpf.summable_one_div_card_pow_length
  have hall : Summable fun a : (k : ℕ) × (Fin k → Bool) ↦
      1 / (2 : ℝ) ^ (E (List.ofFn a.2)).length := e.summable_iff.2 hcodes
  have h := ((summable_sigma_of_nonneg (fun _ ↦ by positivity)).1 hall).2
  simpa only [tsum_fintype] using h

/-- **Necessary summability of a worst-case overhead budget.** Let $E$ inject all finite binary
words, including the empty word, into finite binary words. Its image must be prefix-free: no
distinct output words are related by prefix. Let $b:\mathbb N\to\mathbb N$ and $N\in\mathbb N$.
If every input of every length $k\ge N$ has output length at most $k+b(k)$, then the real series
$\sum_{k\ge0}2^{-b(k)}$ converges. The length bound is pointwise, not an average over inputs.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 2.11(c), p. 118, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(not read; unverified).
This general budget criterion is a strengthening used to prove the logarithmic obstruction. -/
theorem summable_of_prefixFree_overhead {E : List Bool → List Bool} (hinj : Function.Injective E)
    (hpf : IsPrefixFree (Set.range E)) (b : ℕ → ℕ) (N : ℕ)
    (hlen : ∀ w, N ≤ w.length → (E w).length ≤ w.length + b w.length) :
    Summable fun k ↦ 1 / (2 : ℝ) ^ b k := by
  let mass (k : ℕ) := ∑ v : Fin k → Bool, 1 / (2 : ℝ) ^ (E (List.ofFn v)).length
  have hs : Summable mass := summable_layer_mass hinj hpf
  have hlower (k : ℕ) (hk : N ≤ k) : 1 / (2 : ℝ) ^ b k ≤ mass k := by
    calc
      _ = ∑ _v : Fin k → Bool, 1 / (2 : ℝ) ^ (k + b k) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
        field_simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v _
        have hv := hlen (List.ofFn v) (by simpa using hk)
        simp only [List.length_ofFn] at hv
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hv)
  apply (summable_nat_add_iff N).mp
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ hlower (k + N) (by omega))
    ((summable_nat_add_iff N).mpr hs)

/-- **No constant slack suffices at logarithmic overhead.** Let $E$ map all finite binary words,
including the empty word, injectively to finite binary words, with no two distinct output words
related by prefix. For any natural numbers $N$ and $C$, some input of length $k\ge N$ has a codeword
longer than $k+\lfloor\log_2(k+1)\rfloor+C$. The witness is a worst-case input; no source
probabilities are assumed.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 2.11(c), p. 118, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(not read; unverified).
The coefficient-one bound with arbitrary additive slack is stronger than the exercise. -/
theorem exists_length_gt_add_log_add_const {E : List Bool → List Bool}
    (hinj : Function.Injective E) (hpf : IsPrefixFree (Set.range E)) (N C : ℕ) :
    ∃ w, N ≤ w.length ∧ w.length + Nat.log 2 (w.length + 1) + C < (E w).length := by
  by_contra! h
  have hs := summable_of_prefixFree_overhead hinj hpf (fun k ↦ Nat.log 2 (k + 1) + C) N
    (by simpa only [← Nat.add_assoc] using h)
  have hlog : Summable fun k : ℕ ↦ 1 / (2 : ℝ) ^ Nat.log 2 (k + 1) := by
    convert hs.mul_right ((2 : ℝ) ^ C) using 1
    funext k
    rw [pow_add]
    field_simp
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hlog
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)

/-- **Sublogarithmic-factor overhead fails on arbitrarily long words.** Let $E$ map all finite
binary inputs, including the empty word, injectively to binary words such that no distinct
codeword is a prefix of another. For every natural threshold $N$, there is an input of positive
length $k\ge N$ whose encoded length exceeds $k+0.9\log_2 k$. This is a worst-case statement.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 2.11(c), p. 118, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(not read; unverified).
Injectivity makes explicit the lossless meaning of encoding; prefix-freeness of the image
without injectivity would not imply this conclusion. -/
theorem exists_length_gt_add_nine_tenths_log {E : List Bool → List Bool}
    (hinj : Function.Injective E) (hpf : IsPrefixFree (Set.range E)) (N : ℕ) :
    ∃ w, N ≤ w.length ∧ 0 < w.length ∧
      (w.length : ℝ) + (9 / 10 : ℝ) * Real.logb 2 w.length < (E w).length := by
  obtain ⟨w, hw, h⟩ := exists_length_gt_add_log_add_const hinj hpf (max N 1) 1
  have hp : 1 ≤ w.length := (le_max_right N 1).trans hw
  refine ⟨w, (le_max_left N 1).trans hw, hp, ?_⟩
  have h₁ := Nat.lt_floor_add_one (Real.logb 2 w.length)
  rw [show (2 : ℝ) = ↑(2 : ℕ) by norm_num, Real.natFloor_logb_natCast] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  have h₂ : (Nat.log 2 w.length : ℝ) ≤ Nat.log 2 (w.length + 1) := by
    exact_mod_cast Nat.log_mono_right (Nat.le_succ w.length)
  have h₃ : 0 ≤ Real.logb 2 w.length := Real.logb_nonneg (by norm_num) (by exact_mod_cast hp)
  have h₄ : (w.length : ℝ) + Nat.log 2 (w.length + 1) + 1 < (E w).length := by exact_mod_cast h
  linarith

end InformationTheory
