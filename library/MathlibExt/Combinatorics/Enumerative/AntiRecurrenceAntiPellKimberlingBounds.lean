/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AntiRecurrenceGaps

/-!
# Kimberling's bounds for the anti-Pell numbers

`antiPell_kimberling_bounds` bounds the anti-Pell numbers and both subsequences of their
complement. The proof uses the mex construction, interval locations, and strong induction.

Source: Robbert Fokkink and Gandhar Joshi, *Anti-Recurrence Sequences*, INTEGERS 26 (2026),
Article A24, Theorem 1 (`integers-2026-A24-thm-1`).
-/

namespace MetaMathlibExt

@[expose] public section

private theorem mex_prefix (s : Finset ℕ) {x : ℕ} (hx : 0 < x)
    (hlt : x < antiTribonacciMex s) : x ∈ s := by
  by_contra h
  have := antiTribonacciMex_le_of_notMem s hx h
  omega

private theorem pell_state (n : ℕ) : ∃ v : ℕ,
    (∀ x, x ∈ (antiRecurrenceState [1, 2] n).2 ↔
      (0 < x ∧ x ≤ v) ∨ ∃ i, 0 < i ∧ i ≤ n ∧ antiRecurrence [1, 2] i = x) ∧
    (n = 0 ∨ ∃ u, (antiRecurrenceState [1, 2] n).1 = [u, v] ∧
      0 < u ∧ u < v ∧ antiRecurrence [1, 2] n = u + 2 * v) := by
  induction n with
  | zero =>
    refine ⟨0, ?_, Or.inl rfl⟩
    simp [antiRecurrenceState]
    omega
  | succ n ih =>
    obtain ⟨w, hw, _⟩ := ih
    let s := (antiRecurrenceState [1, 2] n).2
    let u := antiTribonacciMex s
    let v := antiTribonacciMex (insert u s)
    have hu : 0 < u := antiTribonacciMex_pos s
    have hv : 0 < v := antiTribonacciMex_pos (insert u s)
    have huw : w < u := by
      by_contra h
      exact antiTribonacciMex_notMem s ((hw u).mpr (Or.inl ⟨hu, by omega⟩))
    have huv : u < v := by
      by_contra h
      have hvu : v ≤ u := by omega
      by_cases he : v = u
      · exact antiTribonacciMex_notMem (insert u s) (Finset.mem_insert.mpr (Or.inl he))
      · exact antiTribonacciMex_notMem (insert u s)
          (Finset.mem_insert_of_mem (mex_prefix s hv (by omega)))
    have hb : (antiRecurrenceState [1, 2] (n + 1)).1 = [u, v] := by
      rfl
    have hA : antiRecurrence [1, 2] (n + 1) = u + 2 * v := by
      simp [antiRecurrence, hb, List.zipWith]
    have hs : (antiRecurrenceState [1, 2] (n + 1)).2 =
        insert (u + 2 * v) (insert v (insert u s)) := by
      change insert (1 * u + (2 * v + 0)) (s ∪ ([u, v] : List ℕ).toFinset) = _
      simp only [List.toFinset_cons, List.toFinset_nil, Nat.one_mul, Nat.add_zero,
        Finset.union_insert, Finset.union_empty]
      rw [Finset.insert_comm u v]
    refine ⟨v, ?_, Or.inr ⟨u, hb, hu, huv, hA⟩⟩
    intro x
    rw [hs]
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | rfl | rfl | hx)
      · exact Or.inr ⟨n + 1, by omega, by omega, hA⟩
      · exact Or.inl ⟨hv, le_rfl⟩
      · exact Or.inl ⟨hu, huv.le⟩
      · rcases (hw x).mp hx with h | ⟨i, hi, hin, he⟩
        · exact Or.inl ⟨h.1, by omega⟩
        · exact Or.inr ⟨i, hi, by omega, he⟩
    · rintro (⟨hx, hle⟩ | ⟨i, hi, hin, he⟩)
      · by_cases he : x = v
        · exact Or.inr (Or.inl he)
        · have hm := mex_prefix (insert u s) hx (by omega)
          exact Or.inr (Or.inr ((Finset.mem_insert.mp hm)))
      · by_cases heq : i = n + 1
        · subst i
          exact Or.inl (by omega)
        · exact Or.inr (Or.inr (Or.inr ((hw x).mpr
            (Or.inr ⟨i, hi, by omega, he⟩))))

private theorem pell_block {n : ℕ} (hn : 1 ≤ n) : ∃ u v : ℕ,
    antiRecurrenceComplement [1, 2] (2 * n - 1) = u ∧
    antiRecurrenceComplement [1, 2] (2 * n) = v ∧
    0 < u ∧ u < v ∧ antiRecurrence [1, 2] n = u + 2 * v ∧
    (∀ x, x ∈ (antiRecurrenceState [1, 2] n).2 ↔
      (0 < x ∧ x ≤ v) ∨ ∃ i, 0 < i ∧ i ≤ n ∧ antiRecurrence [1, 2] i = x) := by
  obtain ⟨v, hv, h⟩ := pell_state n
  rcases h with h | ⟨u, hb, hu, huv, hA⟩
  · omega
  · refine ⟨u, v, ?_, ?_, hu, huv, hA, hv⟩
    · have hd : (2 * n - 1 - 1) / 2 + 1 = n := by omega
      have hm : (2 * n - 1 - 1) % 2 = 0 := by omega
      simp [antiRecurrenceComplement, hd, hm, hb]
    · have hd : (2 * n - 1) / 2 + 1 = n := by omega
      have hm : (2 * n - 1) % 2 = 1 := by omega
      simp [antiRecurrenceComplement, hd, hm, hb]

private theorem pell_first_mex (n : ℕ) :
    antiRecurrenceComplement [1, 2] (2 * (n + 1) - 1) =
      antiTribonacciMex (antiRecurrenceState [1, 2] n).2 := by
  have hd : (2 * (n + 1) - 1 - 1) / 2 + 1 = n + 1 := by omega
  have hm : (2 * (n + 1) - 1 - 1) % 2 = 0 := by omega
  simp only [antiRecurrenceComplement, List.length_cons, List.length_nil, Nat.reduceAdd,
    hd, hm]
  rfl

private theorem pell_pair_step {n : ℕ} (hn : 1 ≤ n) :
    antiRecurrenceComplement [1, 2] (2 * n) <
      antiRecurrenceComplement [1, 2] (2 * (n + 1) - 1) := by
  obtain ⟨u, v, _, hv, _, _, _, hs⟩ := pell_block hn
  rw [hv, pell_first_mex]
  by_contra h
  exact antiTribonacciMex_notMem _ ((hs _).mpr (Or.inl
    ⟨antiTribonacciMex_pos _, by omega⟩))

private theorem pell_interval {n : ℕ} (hn : 1 ≤ n) :
    7 * (n - 1) + 1 ≤ antiRecurrence [1, 2] n ∧
      antiRecurrence [1, 2] n ≤ 7 * n := by
  have hb : antiRecurrence [1, 2] 1 = 5 := by decide +kernel
  have h := (antiRecurrence_mem_Icc_of_bounded [1, 2] (by simp)
    (by decide) (by simp [hb]) hn).1
  simpa [Finset.mem_Icc] using h

private theorem pell_gap {n : ℕ} (hn : 1 ≤ n) :
    antiRecurrence [1, 2] n + 6 ≤ antiRecurrence [1, 2] (n + 1) := by
  simpa using (antiRecurrence_add_length_mul_sum_le [1, 2] (by simp) (by decide) hn).1

private theorem pell_anchor (q : ℕ) :
    antiRecurrence [1, 2] (3 * q + 1) = 21 * q + 5 ∧
    antiRecurrenceComplement [1, 2] (2 * (3 * q + 1) - 1) = 7 * q + 1 ∧
    antiRecurrenceComplement [1, 2] (2 * (3 * q + 1)) = 7 * q + 2 := by
  have hb : antiRecurrence [1, 2] 1 = 5 := by decide +kernel
  have h := (antiRecurrence_mem_Icc_of_bounded [1, 2] (by simp)
    (by decide) (by simp [hb]) (n := q + 1) (by omega)).2
  have h₁ := h 0 (by decide)
  have h₂ := h 1 (by decide)
  simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, Nat.add_one_sub_one] at h₁ h₂
  have he₁ : q * 2 * 3 + 0 + 1 = 2 * (3 * q + 1) - 1 := by omega
  have he₂ : q * 2 * 3 + 1 + 1 = 2 * (3 * q + 1) := by omega
  rw [he₁] at h₁
  rw [he₂] at h₂
  obtain ⟨u, v, hu, hv, _, _, hA, _⟩ := pell_block (n := 3 * q + 1) (by omega)
  have hfirst : u = 7 * q + 1 := by omega
  have hsecond : v = 7 * q + 2 := by omega
  exact ⟨by omega, by omega, by omega⟩

private theorem pell_hole_index {n q x : ℕ} (hn : 1 ≤ n) (hx : 7 * q < x)
    (hx' : x ≤ 7 * (q + 1))
    (hlo : antiRecurrenceComplement [1, 2] (2 * n) < x)
    (hhi : x < antiRecurrenceComplement [1, 2] (2 * (n + 1) - 1)) :
    antiRecurrence [1, 2] (q + 1) = x := by
  obtain ⟨u, v, _, hv, _, _, _, hs⟩ := pell_block hn
  rw [pell_first_mex] at hhi
  have hm := mex_prefix (antiRecurrenceState [1, 2] n).2 (by omega : 0 < x) hhi
  rcases (hs x).mp hm with h | ⟨i, hi, _, he⟩
  · omega
  · have hI := pell_interval (n := i) (by omega)
    have heq : i = q + 1 := by omega
    simpa only [heq] using he

private theorem pell_bounds_nat (n : ℕ) (hn : 1 ≤ n) :
    (7 * n ≤ antiRecurrence [1, 2] n + 3 ∧
      antiRecurrence [1, 2] n + 3 ≤ 7 * n + 2) ∧
    (7 * n ≤ 3 * antiRecurrenceComplement [1, 2] (2 * n - 1) + 6 ∧
      3 * antiRecurrenceComplement [1, 2] (2 * n - 1) + 6 ≤ 7 * n + 3) ∧
    (7 * n ≤ 3 * antiRecurrenceComplement [1, 2] (2 * n) + 2 ∧
      3 * antiRecurrenceComplement [1, 2] (2 * n) + 2 ≤ 7 * n + 3) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    generalize hq : (n - 1) / 3 = q
    have hdiv := Nat.div_add_mod (n - 1) 3
    have hmod := Nat.mod_lt (n - 1) (by decide : 0 < 3)
    have hcases : n = 3 * q + 1 ∨ n = 3 * q + 2 ∨ n = 3 * q + 3 := by omega
    clear hq hdiv hmod
    obtain ⟨u, v, hu, hv, hpos, huv, hA, _⟩ := pell_block hn
    have hanchor := pell_anchor q
    have hnext := pell_anchor (q + 1)
    have he : 3 * (q + 1) + 1 = 3 * q + 4 := by omega
    rw [he] at hnext
    rcases hcases with h | h | h
    · subst n
      omega
    · subst n
      have hg₁ := pell_gap (n := 3 * q + 2) (by omega)
      have hg₂ := pell_gap (n := 3 * q + 3) (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at hg₁ hg₂
      have hs := pell_pair_step (n := 3 * q + 1) (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at hs
      have hl : 7 * q + 2 < u := by omega
      have hsmall := ih (q + 1) (by omega) (by omega)
      have hupper : u ≤ 7 * q + 3 := by
        by_contra h
        have he : u = 7 * q + 4 := by omega
        have hhi : 7 * q + 3 <
            antiRecurrenceComplement [1, 2] (2 * (3 * q + 2) - 1) := by omega
        have hh := pell_hole_index (n := 3 * q + 1) (q := q) (x := 7 * q + 3)
          (by omega) (by omega) (by omega) (by omega)
          (by simpa only [Nat.add_assoc, Nat.reduceAdd] using hhi)
        omega
      omega
    · subst n
      have hg := pell_gap (n := 3 * q + 3) (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at hg
      have hprev := ih (3 * q + 2) (by omega) (by omega)
      have hs := pell_pair_step (n := 3 * q + 2) (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at hs
      have hl : 7 * q + 4 < u := by omega
      have hsmall := ih (q + 1) (by omega) (by omega)
      have hlv : 7 * q + 6 < v := by
        by_contra h
        have he : v = 7 * q + 6 := by omega
        have hhi : 7 * q + 7 <
            antiRecurrenceComplement [1, 2] (2 * (3 * q + 4) - 1) := by omega
        have hh := pell_hole_index (n := 3 * q + 3) (q := q) (x := 7 * q + 7)
          (by omega) (by omega) (by omega) (by omega)
          (by simpa only [Nat.add_assoc, Nat.reduceAdd] using hhi)
        omega
      omega

/-- **Kimberling's bounds for the anti-Pell numbers.** Let $A_n$ be the anti-recurrence numbers
of the linear form $a = (1, 2)$ (the anti-Pell numbers), let $B_m$ be its non-anti-recurrence
numbers, and put $B^1_n = B_{2n-1}$ and $B^2_n = B_{2n}$. Then for every $n \ge 1$ we have
$0 \le A_n - 7n + 3 \le 2$, $0 \le 3B^1_n - 7n + 6 \le 3$ and $0 \le 3B^2_n - 7n + 2 \le 3$.

Source: Robbert Fokkink and Gandhar Joshi, *Anti-Recurrence Sequences*, INTEGERS 26 (2026),
Article A24, Theorem 1 (`integers-2026-A24-thm-1`). -/
public theorem antiPell_kimberling_bounds {n : ℕ} (hn : 1 ≤ n) :
    (0 ≤ (antiRecurrence [1, 2] n : ℤ) - 7 * n + 3 ∧
        (antiRecurrence [1, 2] n : ℤ) - 7 * n + 3 ≤ 2) ∧
      (0 ≤ 3 * (antiRecurrenceComplement [1, 2] (2 * n - 1) : ℤ) - 7 * n + 6 ∧
        3 * (antiRecurrenceComplement [1, 2] (2 * n - 1) : ℤ) - 7 * n + 6 ≤ 3) ∧
      (0 ≤ 3 * (antiRecurrenceComplement [1, 2] (2 * n) : ℤ) - 7 * n + 2 ∧
        3 * (antiRecurrenceComplement [1, 2] (2 * n) : ℤ) - 7 * n + 2 ≤ 3)
    := by
  have h := pell_bounds_nat n hn
  omega

end

end MetaMathlibExt
