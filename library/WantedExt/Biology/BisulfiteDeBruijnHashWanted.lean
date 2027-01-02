/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace WantedExt.Biology.BisulfiteDeBruijnHashWanted

open scoped BigOperators

/-- Nucleotides have order `A,C,G,T` in `Fin 4`; addition in `ZMod 2` is bitwise XOR. -/
def bisulfiteEncoding (a : Fin 4) : ZMod 2 :=
  if a = 0 ∨ a = 2 then 1 else 0

/-- Agreement between a word's suffix and the next word's prefix. -/
def Overlaps {α : Type*} {n : ℕ} (P Q : Fin n → α) : Prop :=
  ∀ j : Fin (n - 1),
    P ⟨j.val + 1, by have := j.isLt; omega⟩ = Q ⟨j.val, by have := j.isLt; omega⟩

/-- A hash preserves consecutive-window overlap. -/
def IsDeBruijnHash {α : Type*} {m w : ℕ}
    (h : (Fin m → α) → Fin w → ZMod 2) : Prop :=
  ∀ P Q, Overlaps P Q → Overlaps (h P) (h Q)

/-- The length-`l` window at a valid offset, including the final offset `n-l`. -/
def wordWindow {α : Type*} {n l : ℕ} (hl : l ≤ n) (T : Fin n → α)
    (i : Fin (n - l + 1)) : Fin l → α := fun j =>
  T ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

/-- Fix each coordinate using the last text window starting at or before that coordinate. -/
def textHash {α : Type*} {m w n : ℕ} (hw : 0 < w) (hmn : m ≤ n)
    (h : (Fin m → α) → Fin w → ZMod 2) (T : Fin n → α) :
    Fin (n - m + w) → ZMod 2 := fun j =>
  h (wordWindow hmn T ⟨min j.val (n - m), by omega⟩)
    ⟨j.val - min j.val (n - m), by have := j.isLt; omega⟩

private theorem textHash_coordinate {α : Type*} {m w n : ℕ}
    (hw : 0 < w) (hmn : m ≤ n)
    (h : (Fin m → α) → Fin w → ZMod 2) (hh : IsDeBruijnHash h) (T : Fin n → α)
    (j : ℕ) (hj : j < w) (i : Fin (n - m + 1)) :
    textHash hw hmn h T ⟨i.val + j, by have := i.isLt; omega⟩ =
      h (wordWindow hmn T i) ⟨j, hj⟩ := by
  induction j generalizing i with
  | zero =>
      have hi : i.val ≤ n - m := by have := i.isLt; omega
      simp [textHash, Nat.min_eq_left hi]
  | succ j ih =>
      by_cases hi : i.val = n - m
      · have hmin : min (i.val + (j + 1)) (n - m) = i.val := by omega
        simp [textHash, hmin]
      · have hi' : i.val + 1 < n - m + 1 := by have := i.isLt; omega
        let i' : Fin (n - m + 1) := ⟨i.val + 1, hi'⟩
        have hov : Overlaps (wordWindow hmn T i) (wordWindow hmn T i') := by
          intro k
          apply congrArg T
          apply Fin.ext
          simp only [i']
          omega
        have heq := hh _ _ hov ⟨j, by omega⟩
        calc
          textHash hw hmn h T ⟨i.val + (j + 1), by have := i.isLt; omega⟩ =
              h (wordWindow hmn T i') ⟨j, by omega⟩ := by
                simpa [i', Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                  ih (by omega) i'
          _ = h (wordWindow hmn T i) ⟨j + 1, hj⟩ := heq.symm

/-- Overlap preservation makes every valid fingerprint window consistent. -/
theorem textHash_window {α : Type*} {m w n : ℕ}
    (hw : 0 < w) (hmn : m ≤ n)
    (h : (Fin m → α) → Fin w → ZMod 2) (hh : IsDeBruijnHash h) (T : Fin n → α)
    (i : Fin (n - m + 1)) :
    (fun j : Fin w => textHash hw hmn h T
      ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩) =
        h (wordWindow hmn T i) := by
  funext j
  exact textHash_coordinate hw hmn h hh T j.val j.isLt i

/-- For `0 < w` and `m ≤ n`, the width-`w` window equations determine every coordinate of a text
hash of length `n - m + w` uniquely. Here `n` is the length of the text, `h` sends words of
length `m` to words of length `w`, and the equations ask that the window at each offset
`i ≤ n - m` be the value of `h` on the text's length-`m` window at `i`. -/
theorem textHash_unique {α : Type*} {m w n : ℕ}
    (hw : 0 < w) (hmn : m ≤ n)
    (h : (Fin m → α) → Fin w → ZMod 2) (T : Fin n → α)
    (H : Fin (n - m + w) → ZMod 2)
    (hH : ∀ i : Fin (n - m + 1),
      (fun j : Fin w => H ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩) =
        h (wordWindow hmn T i)) : H = textHash hw hmn h T := by
  funext j
  let i : Fin (n - m + 1) := ⟨min j.val (n - m), by omega⟩
  let k : Fin w := ⟨j.val - min j.val (n - m), by have := j.isLt; omega⟩
  have heq := congrFun (hH i) k
  have hik : i.val + k.val = j.val := by dsimp [i, k]; omega
  simpa only [hik, textHash, i, k] using heq

/-- A pattern occurrence produces a fingerprint occurrence at the same offset. -/
theorem pattern_matching_through_hashes {α : Type*} {m w n : ℕ}
    (hw : 0 < w) (hmn : m ≤ n)
    (h : (Fin m → α) → Fin w → ZMod 2) (hh : IsDeBruijnHash h)
    (T : Fin n → α) (P : Fin m → α) (i : Fin (n - m + 1))
    (hP : wordWindow hmn T i = P) :
    (fun j : Fin w => textHash hw hmn h T
      ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩) = h P := by
  rw [textHash_window hw hmn h hh T i, hP]

/-- Each position is unchanged, converted from C to T, or converted from G to A. -/
def IsBisulfiteSubstitution {m : ℕ} (P Q : Fin m → Fin 4) : Prop :=
  ∀ j, P j = Q j ∨ (P j = 1 ∧ Q j = 3) ∨ (P j = 2 ∧ Q j = 0)

/-- XOR the first `ceil(m/w)-1` blocks and the final block aligned to the pattern's end.
For positive `m,w`, the number of initial blocks is `(m-1)/w`. -/
def bisulfiteHash (m w : ℕ) (_hw : 0 < w) (hwm : w ≤ m)
    (P : Fin m → Fin 4) : Fin w → ZMod 2 := fun j =>
  (∑ b : Fin ((m - 1) / w),
    bisulfiteEncoding (P ⟨b.val * w + j.val, by
      have hb := Nat.mul_le_mul_right w (Nat.succ_le_of_lt b.isLt)
      have hd := Nat.div_mul_le_self (m - 1) w
      have hj := j.isLt
      simp only [Nat.succ_mul] at hb
      omega⟩)) +
    bisulfiteEncoding (P ⟨m - w + j.val, by have := j.isLt; omega⟩)

/-- A sequential XOR loop with its number of constant-cost loop steps, including termination. -/
def xorWithSteps : List (ZMod 2 × ZMod 2) → List (ZMod 2) × ℕ
  | [] => ([], 1)
  | (x, z) :: pairs =>
    let result := xorWithSteps pairs
    ((x + z) :: result.1, result.2 + 1)

/-- The fingerprint search criterion is the weight of its difference from the query. -/
theorem mem_fingerprint_ball_iff {w : ℕ} (x y : Fin w → ZMod 2) (k : ℕ) :
    y ∈ Hamming.ball x (2 * k) ↔ hammingNorm (y - x) ≤ 2 * k := by
  rw [Hamming.mem_ball, hammingDist_comm,
    Cslib.CodingTheory.hammingDist_eq_hammingNorm_sub]

/-- **Bisulfite-aware de Bruijn hash with Hamming control.** For every positive fingerprint
width `w ≤ m`, the XOR hash preserves de Bruijn overlap and is invariant under arbitrary
C-to-T and G-to-A substitutions. Its text hash is the unique word of length `n-m+w` whose
width-`w` windows are the hashes of the text's length-`m` windows, for `m ≤ n`. Every pattern
occurrence yields a fingerprint occurrence at the same offset, including offset `n-m`.
It is Hamming-aware with combination operation
`φ(x,z) = x + z`: correction sets depend on `m,w,k`, not the pattern, and have cardinality
at most `C * c^k * w^k` for positive constants uniform over all `m,w,k`.
The sequential combination loop takes `w+1 ≤ 2w` constant-cost steps on width-`w` lists.
At most `k` pattern mismatches produce at most `2k` fingerprint mismatches, so searching the
closed radius-`2k` ball retains every candidate; candidates require verification in the
original text because hash collisions can give false positives.

The source's nonempty block convention is explicit as `0 < w`; no divisibility is assumed.

Source: N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight
analysis of BS-treated reads with ERNE 2", BMC Bioinformatics (2016), Definitions 1–4,
Lemma 1 and Equation (1), https://doi.org/10.1186/s12859-016-0910-3. -/
public theorem_wanted bisulfiteHash_properties :
    ∃ c C : ℕ, 0 < c ∧ 0 < C ∧
      ∀ (m w : ℕ) (hw : 0 < w) (hwm : w ≤ m),
        let h := bisulfiteHash m w hw hwm
        IsDeBruijnHash h ∧
        (∀ (n : ℕ) (hmn : m ≤ n) (T : Fin n → Fin 4),
          let H := textHash hw hmn h T
          (∀ i : Fin (n - m + 1),
            (fun j : Fin w => H
              ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩) =
                h (wordWindow hmn T i)) ∧
          (∀ H' : Fin (n - m + w) → ZMod 2,
            (∀ i : Fin (n - m + 1),
              (fun j : Fin w => H'
                ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩) =
                  h (wordWindow hmn T i)) → H' = H) ∧
          (∀ (P : Fin m → Fin 4) (i : Fin (n - m + 1)), wordWindow hmn T i = P →
            (fun j : Fin w => H
              ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩) = h P)) ∧
        (∀ P Q, IsBisulfiteSubstitution P Q → h P = h Q) ∧
        (∃ Z : ℕ → Finset (Fin w → ZMod 2),
          (∀ k, (Z k).card ≤ C * c ^ k * w ^ k) ∧
          ∀ (k : ℕ) (P Q : Fin m → Fin 4), hammingDist P Q ≤ k →
            ∃ z ∈ Z k, h Q = h P + z) ∧
        (∀ x z : Fin w → ZMod 2,
          xorWithSteps ((List.ofFn x).zip (List.ofFn z)) =
            (List.ofFn (x + z), w + 1) ∧ w + 1 ≤ 2 * w) ∧
        (∀ (P Q : Fin m → Fin 4) (k : ℕ), hammingDist P Q ≤ k →
          hammingDist (h P) (h Q) ≤ 2 * k) ∧
        (∀ (P : Fin m → Fin 4) (k : ℕ),
          (Hamming.ball P k).image h ⊆ Hamming.ball (h P) (2 * k))

end WantedExt.Biology.BisulfiteDeBruijnHashWanted
