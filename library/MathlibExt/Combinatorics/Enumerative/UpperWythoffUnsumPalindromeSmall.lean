/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsum
import Mathlib.Data.List.GetD
import MathlibExt.Combinatorics.Words.FibonacciFactorization
import MathlibExt.Data.Nat.Count

/-!
# The second and third upper Wythoff unsum palindromes

A finite Fibonacci word suffices to compute the unsums up to $55$ and hence the gap words $W_2$
and $W_3$, without using the recursive construction of the sequence of palindromes.

## References

* Wieb Bosma, René Bruin, Robbert Fokkink, Jonathan Grube, Anniek Reuijl, and Thian Tromp,
  *Using Walnut to Solve Problems from the OEIS*, Journal of Integer Sequences 28 (2025),
  Article 25.3.8, Section 2, p. 3.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Fokkink/fokkink9.html
-/

namespace MetaMathlibExt

private def earlyUnsums : List ℕ :=
  [1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 16, 19, 21, 24, 26, 29, 32, 34, 37, 40, 42, 45, 50, 53, 55]

private def earlyUnsumCheck (n : ℕ) : Prop :=
  0 < n ∧ ¬ ∃ p < n, 0 < p ∧ p < n - p ∧ (fibWord 8).getD (p - 1) false = true ∧
    (fibWord 8).getD (n - p - 1) false = true

private instance (n : ℕ) : Decidable (earlyUnsumCheck n) := by
  unfold earlyUnsumCheck
  infer_instance

private theorem mem_earlyUnsums {n : ℕ} (hn : n < 56) :
    IsUpperWythoffUnsum n ↔ n ∈ earlyUnsums := by
  have digits {k : ℕ} (hk : k < n) : fibInf (k - 1) = (fibWord 8).getD (k - 1) false := by
    have hlen : (fibWord 8).length = 55 := by decide
    exact (fibInf_agrees 8 _ (by omega)).symm
  have table : ∀ k : Fin 56, earlyUnsumCheck k ↔ (k : ℕ) ∈ earlyUnsums := by decide +kernel
  refine Iff.trans ?_ (table ⟨n, hn⟩)
  change IsUpperWythoffUnsum n ↔ earlyUnsumCheck n
  constructor
  · rintro ⟨hn0, h⟩
    refine ⟨hn0, ?_⟩
    rintro ⟨p, hp, hp0, hpq, hb, hc⟩
    have hq : n - p < n := by omega
    exact h ⟨p, hp, n - p, hq, hp0, hpq, by omega, (digits hp).trans hb, (digits hq).trans hc⟩
  · rintro ⟨hn0, h⟩
    refine ⟨hn0, ?_⟩
    rintro ⟨p, hp, q, hq, hp0, hpq, hn', hb, hc⟩
    obtain rfl : q = n - p := by omega
    exact h ⟨p, hp, hp0, hpq, (digits hp).symm.trans hb, (digits hq).symm.trans hc⟩

/-- Let `p` and `q` be decidable predicates on `ℕ` that agree at every `k < b`. If `x < b`
satisfies `q` and exactly `i` numbers below `x` satisfy `q`, then `x` is the `i`-th number
satisfying `p`, counting from zero in increasing order. -/
private theorem nth_eq_of_agree_count {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    {b i x : ℕ} (h : ∀ k < b, p k ↔ q k) (hx : x < b) (hqx : q x) (hc : Nat.count q x = i) :
    Nat.nth p i = x := by
  rw [← hc, ← Nat.count_congr (p := p) (q := q) (n := x) (fun k hk => h k (hk.trans hx))]
  exact Nat.nth_count ((h x hx).mpr hqx)

private theorem nth_earlyUnsum (i : Fin earlyUnsums.length) :
    Nat.nth IsUpperWythoffUnsum i = earlyUnsums[i] := by
  have data : ∀ j : Fin earlyUnsums.length,
      earlyUnsums[j] < 56 ∧ Nat.count (· ∈ earlyUnsums) earlyUnsums[j] = j := by decide +kernel
  obtain ⟨hbound, hi⟩ := data i
  exact nth_eq_of_agree_count (fun k hk => mem_earlyUnsums hk) hbound (List.getElem_mem _) hi

private def earlyGap (i : ℕ) : ℕ := earlyUnsums.getD (i + 1) 0 - earlyUnsums.getD i 0

private theorem gap_eq_early {i : ℕ} (hi : i < 25) : upperWythoffUnsumGap i = earlyGap i := by
  have hi' : i + 1 < earlyUnsums.length := by change i + 1 < 26; omega
  have hi'' : i < earlyUnsums.length := by change i < 26; omega
  rw [upperWythoffUnsumGap, nth_earlyUnsum ⟨i + 1, hi'⟩, nth_earlyUnsum ⟨i, hi''⟩]
  simp only [earlyGap, List.getD_eq_getElem earlyUnsums 0 hi',
    List.getD_eq_getElem earlyUnsums 0 hi'', Fin.getElem_fin]

private def earlyMarkers : List ℕ := [10, 12, 14, 17, 20, 24]

private def earlyMarkerCheck (k : ℕ) : Prop := 10 ≤ k ∧ earlyGap k = 2

private instance (k : ℕ) : Decidable (earlyMarkerCheck k) := by
  unfold earlyMarkerCheck
  infer_instance

private theorem marker_eq_early (j : Fin 6) :
    upperWythoffUnsumMarker j = earlyMarkers[j] := by
  have data : ∀ i : Fin 6, earlyMarkers[i] < 25 ∧ earlyMarkerCheck earlyMarkers[i] ∧
      Nat.count earlyMarkerCheck earlyMarkers[i] = i := by decide +kernel
  classical
  obtain ⟨hb, hm, hi⟩ := data j
  have agree {k : ℕ} (hk : k < 25) : IsUpperWythoffUnsumMarker k ↔ earlyMarkerCheck k := by
    simp only [IsUpperWythoffUnsumMarker, earlyMarkerCheck, gap_eq_early hk]
  exact nth_eq_of_agree_count (fun k hk => agree hk) hb hm hi

/-- **The second and third upper Wythoff unsum palindromes.** The gap words $W_2$ and $W_3$
are respectively $33$ and $353$. -/
public theorem upperWythoffUnsumPalindrome_two_three :
    upperWythoffUnsumPalindrome 2 = [3, 3] ∧ upperWythoffUnsumPalindrome 3 = [3, 5, 3] := by
  have h₂ : upperWythoffUnsumMarker 2 = 14 := marker_eq_early 2
  have h₃ : upperWythoffUnsumMarker 3 = 17 := marker_eq_early 3
  have h₄ : upperWythoffUnsumMarker 4 = 20 := marker_eq_early 4
  have h₅ : upperWythoffUnsumMarker 5 = 24 := marker_eq_early 5
  change upperWythoffUnsumWord 2 = [3, 3] ∧ upperWythoffUnsumWord 4 = [3, 5, 3]
  unfold upperWythoffUnsumWord
  rw [h₂, h₃, h₄, h₅]
  change [upperWythoffUnsumGap 15, upperWythoffUnsumGap 16] = [3, 3] ∧
    [upperWythoffUnsumGap 21, upperWythoffUnsumGap 22, upperWythoffUnsumGap 23] = [3, 5, 3]
  simp only [gap_eq_early (show 15 < 25 by decide), gap_eq_early (show 16 < 25 by decide),
    gap_eq_early (show 21 < 25 by decide), gap_eq_early (show 22 < 25 by decide),
    gap_eq_early (show 23 < 25 by decide)]
  decide

end MetaMathlibExt
