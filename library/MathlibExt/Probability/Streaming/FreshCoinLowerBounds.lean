/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Streaming.ClockedAlgorithm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import MathlibExt.Probability.Streaming.FrequencyMomentLowerBound
import MathlibExt.Probability.Streaming.MaxFreqLowerBound

/-!
# Space lower bounds for streaming algorithms with fresh randomness

`freshCoin_space_lower_bound_maxFreq` and `freshCoin_space_lower_bound_freqMoment` are the space
lower bounds for approximating the largest multiplicity and the higher frequency moments, for the
algorithms of `FreshCoinAlgorithm`. On streams of bounded length, such an algorithm has the failure
probability of a clocked algorithm with the same memory, so the bounds for clocked algorithms apply.
-/

public section

open Finset
open scoped BigOperators

namespace MathlibExt.Probability.Streaming

namespace FreshCoinAlgorithm

variable {α C : Type*} {s : ℕ}

-- A seed `r` lists the random values in advance: the initial state uses `r 0`, the transition at a
-- position `i < N` uses `r (i + 1)`, and the output uses `r (N + 1)`.
private def toClocked (A : FreshCoinAlgorithm α C s) (N : ℕ) :
    ClockedAlgorithm α (Fin (N + 2) → C) s where
  init r := A.init (r 0)
  step r i q a := A.step i q a (r (Fin.ofNat (N + 2) (i + 1)))
  out r q := A.out q (r (Fin.last (N + 1)))

-- The average of a function on a finite product can be taken over one coordinate first.
private lemma expect_update {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [Nonempty C]
    (j : ι) (G : (ι → C) → ℝ) : 𝔼 r, G r = 𝔼 r, 𝔼 c, G (Function.update r j c) := by
  have hinv : Function.Involutive fun z : (ι → C) × C => (Function.update z.1 j z.2, z.1 j) :=
    fun z => by simp
  calc
    _ = 𝔼 z : (ι → C) × C, G z.1 := by
      rw [← univ_product_univ, expect_product]
      simp
    _ = 𝔼 z : (ι → C) × C, G (Function.update z.1 j z.2) :=
      (Fintype.expect_equiv hinv.toPerm _ _ fun _ => rfl).symm
    _ = _ := by rw [← univ_product_univ, expect_product]

open Classical in
-- Here `q r` is the memory content before position `i`; it depends only on `r 0`, …, `r i`.
private lemma expect_run [Fintype C] [Nonempty C] (A : FreshCoinAlgorithm α C s) (ok : ℝ → Prop)
    (N : ℕ) (l : List α) (i : ℕ) (hi : i + l.length ≤ N) (q : (Fin (N + 2) → C) → Fin (2 ^ s))
    (hq : ∀ (j : Fin (N + 2)) (r c), i < j → q (Function.update r j c) = q r) :
    (𝔼 r, if ok ((A.toClocked N).out r (l.foldlIdx ((A.toClocked N).step r) (q r) i))
      then (0 : ℝ) else 1) =
      𝔼 r, l.foldrIdx (fun i a next q => 𝔼 c, next (A.step i q a c))
        (fun q => 𝔼 c, if ok (A.out q c) then 0 else 1) i (q r) := by
  induction l generalizing i q with
  | nil =>
    rw [expect_update (Fin.last (N + 1))]
    refine expect_congr rfl fun r _ => expect_congr rfl fun c _ => ?_
    simp only [List.length_nil] at hi
    simp only [toClocked, List.foldlIdx_nil, Function.update_self]
    rw [hq _ _ _ (by simp only [Fin.val_last]; omega)]
  | cons a l ih =>
    simp only [List.length_cons] at hi
    have hval : (Fin.ofNat (N + 2) (i + 1)).val = i + 1 := Nat.mod_eq_of_lt (by omega)
    refine (ih (i + 1) (by omega) (fun r => (A.toClocked N).step r i (q r) a) ?_).trans ?_
    · intro j r c hj
      have hne : Fin.ofNat (N + 2) (i + 1) ≠ j := fun h => by
        have := congrArg Fin.val h
        omega
      simp only [toClocked]
      rw [hq j r c (by omega), Function.update_of_ne hne]
    · rw [expect_update (Fin.ofNat (N + 2) (i + 1))]
      refine expect_congr rfl fun r _ => expect_congr rfl fun c _ => ?_
      simp only [toClocked, Function.update_self]
      rw [hq _ _ _ (by omega)]

private lemma failProb_toClocked [Fintype C] [Nonempty C] (A : FreshCoinAlgorithm α C s) (N : ℕ)
    (ok : List α → ℝ → Prop) (l : List α) (hl : l.length ≤ N) :
    (A.toClocked N).failProb ok l = A.failProb ok l := by
  classical
  have h := expect_run A (ok l) N l 0 (by omega) (fun r => A.init (r 0)) fun j r c hj => by
    rw [Function.update_of_ne fun h => by simp [← h] at hj]
  unfold failProb ClockedAlgorithm.failProb ClockedAlgorithm.output
  rw [← sum_boole, ← Fintype.expect_eq_sum_div_card]
  simp only [ite_not]
  refine h.trans ?_
  rw [expect_update 0]
  simp

end FreshCoinAlgorithm

/-- **Linear space for approximating the largest multiplicity, with fresh randomness.** Fix
`0 < ε < 1/2`. Then some `c > 0`, which depends on `ε` alone, has the following property: if a
`FreshCoinAlgorithm` over `Fin n` outputs, on each nonempty stream of at most `2n` elements, a
number `Y` that satisfies `|Y - F*_∞| ≥ F*_∞ / 3` with probability less than `ε`, then it has
`s ≥ c n` bits of memory, whatever the finite nonempty set `C` from which it takes its random
values. The empty stream is left out as in `clocked_space_lower_bound_maxFreq`. -/
theorem freshCoin_space_lower_bound_maxFreq :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ c : ℝ, 0 < c ∧
      ∀ (n s : ℕ) (C : Type) [Fintype C] [Nonempty C] (A : FreshCoinAlgorithm (Fin n) C s),
        (∀ l : List (Fin n), l ≠ [] → l.length ≤ 2 * n →
          A.failProb (fun l y => |y - maxFreq l| < (maxFreq l : ℝ) / 3) l < ε) →
        c * n ≤ s := by
  intro ε hε hhalf
  obtain ⟨c, hc, h⟩ := clocked_space_lower_bound_maxFreq ε hε hhalf
  refine ⟨c, hc, fun n s C _ _ A hA => h n s _ (A.toClocked (2 * n)) fun l hl0 hl => ?_⟩
  rw [A.failProb_toClocked (2 * n) _ l hl]
  exact hA l hl0 hl

/-- **Polynomial space for approximating `F_k`, `k ≥ 6`, with fresh randomness.** Fix an integer
`k > 5` and `0 < γ < 1/2`. Then some `c > 0`, which depends on `k` and `γ` alone, has the following
property: if a `FreshCoinAlgorithm` over `Fin n` outputs, on each stream of at most `n` elements, a
number `Z` that satisfies `|Z - F_k| > 0.1 F_k` with probability less than `γ`, then it has
`s ≥ c n^{1 - 5/k}` bits of memory, whatever the finite nonempty set `C` from which it takes its
random values. -/
theorem freshCoin_space_lower_bound_freqMoment :
    ∀ k : ℕ, 5 < k → ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∃ c : ℝ, 0 < c ∧
      ∀ (n s : ℕ) (C : Type) [Fintype C] [Nonempty C] (A : FreshCoinAlgorithm (Fin n) C s),
        (∀ l : List (Fin n), l.length ≤ n →
          A.failProb (fun l z => |z - freqMoment k l| ≤ 0.1 * (freqMoment k l : ℝ)) l < γ) →
        c * (n : ℝ) ^ (1 - 5 / (k : ℝ)) ≤ s := by
  intro k hk γ hγ hhalf
  obtain ⟨c, hc, h⟩ := clocked_space_lower_bound_freqMoment k hk γ hγ hhalf
  refine ⟨c, hc, fun n s C _ _ A hA => h n s _ (A.toClocked n) fun l hl => ?_⟩
  rw [A.failProb_toClocked n _ l hl]
  exact hA l hl

end MathlibExt.Probability.Streaming
