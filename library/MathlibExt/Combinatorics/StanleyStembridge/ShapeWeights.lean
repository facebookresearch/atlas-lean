/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.Tableau
public import MathlibExt.Combinatorics.StanleyStembridge.Hessenberg
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Nonnegative shape coefficients and parabolic stages

Iterating the growth maps from the empty tableau gives a finite vector in each degree. The
coefficient of a partition sums the entries at the tableaux with that row shape. During a stage
with threshold equal to its starting size the successive insertions are deterministic.

## References

* [T. Hikita, *A proof of the Stanley–Stembridge conjecture*
  (§3, Proposition 3.5)][hikita2026stanleyStembridge].
-/

namespace StanleyStembridge.GrowthTableau

open Classical in
/-- Indicator that the column multiplicities of a word are the column heights of `p`: column
`c + 1` occurs once for each row whose length exceeds `c`. -/
@[expose] public noncomputable def rowShapeIndicator {n : ℕ} (p : Nat.Partition n)
    (w : List ℕ) : ℚ :=
  if ∀ c, w.count (c + 1) = (p.parts.filter (c < ·)).card then 1 else 0

/-- Iterate growth from the empty tableau, applying threshold `d i` when the current size is `i`. -/
@[expose] public noncomputable def run (d : ℕ → ℕ) : (n : ℕ) → GrowthTableau n →₀ ℚ
  | 0 => Finsupp.single empty 1
  | n + 1 => omegaAt (d n) (run d n)

/-- Every tableau coefficient reached from the empty tableau is nonnegative. -/
public theorem run_nonneg (d : ℕ → ℕ) (n : ℕ) (T : GrowthTableau n) : 0 ≤ run d n T := by
  induction n with
  | zero => simp only [run, Finsupp.single_apply]; split <;> decide
  | succ n ih => exact omegaAt_nonneg _ _ ih T

/-- Rational weight of a row shape after the growth steps of a conjugate Hessenberg function. -/
@[expose] public noncomputable def shapeWeight {n : ℕ} (e : Hessenberg n)
    (p : Nat.Partition n) : ℚ :=
  let x := run (fun i => if h : i < n then e.cut ⟨i, h⟩ else 0) n
  x.sum (fun T z => z * rowShapeIndicator p T.word)

/-- The shape weights associated to a conjugate Hessenberg function are nonnegative. -/
public theorem shapeWeight_nonneg {n : ℕ} (e : Hessenberg n) (p : Nat.Partition n) :
    0 ≤ shapeWeight e p := by
  unfold shapeWeight Finsupp.sum
  apply Finset.sum_nonneg
  intro T _
  apply mul_nonneg (run_nonneg _ _ T)
  unfold rowShapeIndicator
  split <;> decide

private theorem active_of_stage {n m : ℕ} (T : GrowthTableau n) (U : GrowthTableau m) (k : ℕ)
    (hw : U.word = T.word ++ (List.range k).map Nat.succ) : U.active n = Finset.range (k + 1) := by
  unfold active
  have hdrop := List.drop_left (l₁ := T.word) (l₂ := (List.range k).map Nat.succ)
  rw [T.length_eq] at hdrop
  rw [hw, hdrop]
  ext i
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_range]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩) <;> omega
  · intro hi
    rcases i with _ | j
    · exact .inl rfl
    · exact .inr ⟨j, by omega, rfl⟩

private theorem grow_range {n r k : ℕ} (T : GrowthTableau n)
    (h : T.active r = Finset.range (k + 1)) : ∃ U : GrowthTableau (n + 1),
    U.word = T.word ++ [k + 1] ∧ omegaAt r (Finsupp.single T 1) = Finsupp.single U 1 := by
  have hw : Maya.white (T.active r) = {k + 1} := h ▸ Maya.white_range k
  let c : Maya.white (T.active r) := ⟨k + 1, hw ▸ Finset.mem_singleton_self _⟩
  refine ⟨T.grow r c c.property, rfl, ?_⟩
  rw [omegaAt_basis, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · have hc : Maya.weight (T.active r) (k + 1) = 1 := by simp [h, Maya.weight_range]
    exact congrArg (Finsupp.single (T.grow r c c.property)) hc
  · intro d _ hd
    exact (hd (Subtype.ext (Finset.mem_singleton.mp (hw ▸ d.property)))).elim

/-- Apply the same growth threshold `r` for `k` steps, starting with a distribution on size `n`. -/
@[expose] public noncomputable def constantStage {n : ℕ} (r : ℕ) (x : GrowthTableau n →₀ ℚ) :
    (k : ℕ) → GrowthTableau (n + k) →₀ ℚ
  | 0 => x
  | k + 1 => omegaAt r (constantStage r x k)

/-- A parabolic stage starting at size `n` and keeping threshold `n` for `k` steps is
deterministic: it adds the new entries in columns `1, …, k`, each with weight one. -/
public theorem parabolic_stage {n : ℕ} (T : GrowthTableau n) (k : ℕ) :
    ∃ U : GrowthTableau (n + k), U.word = T.word ++ (List.range k).map Nat.succ ∧
      constantStage n (Finsupp.single T 1) k = Finsupp.single U 1 := by
  induction k with
  | zero => exact ⟨T, by simp, rfl⟩
  | succ k ih =>
    obtain ⟨U, hw, hu⟩ := ih
    obtain ⟨Z, hz, ho⟩ := grow_range U (active_of_stage T U k hw)
    refine ⟨Z, ?_, ?_⟩
    · simp [hz, hw, List.range_succ]
    · rw [constantStage, hu, ho]

end StanleyStembridge.GrowthTableau
