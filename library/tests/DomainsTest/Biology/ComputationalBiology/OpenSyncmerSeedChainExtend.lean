/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.OpenSyncmerSeedChainExtend
public import Mathlib.Tactic.NormNum

/-!
# Tests for open syncmer sketching in the random-string model of seed-chain-extend
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.OpenSyncmerSeedChainExtend

open Domains.Biology.ComputationalBiology.SeedChainExtend
open Domains.Biology.ComputationalBiology.OpenSyncmerSeedChainExtend
open Cslib.Bioinformatics.Assembly.DeBruijn
open Cslib.Bioinformatics.LocalKmerSelectionDensity (HasDensity pointwise syncmer)
open scoped BigOperators

/-- Rank a `1`-mer by its letter. -/
def letterRank (u : List ℕ) : ℕ := u.getD 0 0

/-! ### The open syncmer rule -/

/-- With `s = 1` the `3`-mer `517` has `w = 3` letters, and its unique smallest letter `1` is in the
middle, so it is selected; the `3`-mer `157` has its smallest letter first. -/
example : IsOpenSyncmer 1 letterRank [5, 1, 7] ∧ ¬ IsOpenSyncmer 1 letterRank [1, 5, 7] := by
  decide

/-- Ties go to the rightmost smallest `s`-mer: in `113` the rightmost `1` is in the middle, so the
`3`-mer is selected, while in `311` it is last, so the `3`-mer is not. A leftmost rule would decide
both the other way. -/
example : IsOpenSyncmer 1 letterRank [1, 1, 3] ∧ ¬ IsOpenSyncmer 1 letterRank [3, 1, 1] := by
  decide

/-- Rank a `1`-mer word by its letter. -/
def letterRank₁ (u : Fin 1 → ℕ) : ℕ := u 0

/-- The leftmost-tie `syncmer` of `LocalKmerSelectionDensity`, at the middle offset `1` of
`w = 3`, decides `113` and `311` the other way from `IsOpenSyncmer`. -/
example : 0 ∉ (syncmer (s := 1) (d := 2) (by norm_num) (by norm_num) letterRank₁ {1}).positions
      (![1, 1, 3] : Fin (1 + 2) → ℕ) ∧
    0 ∈ (syncmer (s := 1) (d := 2) (by norm_num) (by norm_num) letterRank₁ {1}).positions
      (![3, 1, 1] : Fin (1 + 2) → ℕ) := by
  decide

/-- A constant `k`-mer has its rightmost smallest `s`-mer last, so it is not selected when
`w > 1`. -/
example : ¬ IsOpenSyncmer 1 letterRank [4, 4, 4] ∧ ¬ IsOpenSyncmer 2 List.sum [0, 0, 0, 0] := by
  decide

/-- With `s = 2`, the `2`-mers `30`, `00`, `03` of `3003` have sums `3, 0, 3`: the middle one is the
unique smallest. -/
example : IsOpenSyncmer 2 List.sum [3, 0, 0, 3] := by decide

/-- For even `w = 4` the target is the `⌈4/2⌉ = 2`-nd position, the index `1`. -/
example : IsOpenSyncmer 1 letterRank [5, 1, 7, 9] ∧ ¬ IsOpenSyncmer 1 letterRank [5, 7, 1, 9] := by
  decide

/-- A string shorter than `s` has no `s`-mer and is not selected; one of length `s` always is. -/
example : ¬ IsOpenSyncmer 3 List.sum [1, 2] ∧ IsOpenSyncmer 2 List.sum [7, 1] := by decide

/-- `isOpenSyncmer_of_length_eq` for any rank function. -/
example (rank : List ℕ → ℕ) : IsOpenSyncmer 3 rank [2, 0, 2] :=
  isOpenSyncmer_of_length_eq rank rfl

/-! ### Selected k-mers and sketched anchors -/

/-- In `9517` with `k = 3`, the `3`-mer `517` at position `1` is selected, `951` at position `0` is
not, and there is no `3`-mer at position `2`. -/
example : IsSelected 3 1 letterRank [9, 5, 1, 7] 1 ∧ ¬ IsSelected 3 1 letterRank [9, 5, 1, 7] 0 ∧
    ¬ IsSelected 3 1 letterRank [9, 5, 1, 7] 2 := by
  decide

/-- An anchor on a selected `3`-mer is a sketched anchor; an anchor on an unselected one is not. -/
example : IsSketchedAnchor 3 1 letterRank [9, 5, 1, 7] [5, 1, 7] 1 0 ∧
    IsAnchor 3 [1, 5, 7, 9] [1, 5, 7] 0 0 ∧
    ¬ IsSketchedAnchor 3 1 letterRank [1, 5, 7, 9] [1, 5, 7] 0 0 := by
  decide

/-- Sketching keeps `1` of the `4` anchors of `157517` with itself: only `517` is selected. -/
example : numAnchors 3 [1, 5, 7, 5, 1, 7] [1, 5, 7, 5, 1, 7] = 4 ∧
    numSketchedAnchors 3 1 letterRank [1, 5, 7, 5, 1, 7] [1, 5, 7, 5, 1, 7] = 1 := by
  decide

/-- Repeated smallest `s`-mers under the rightmost rule: the anchor on `113` is sketched, the
anchor on `311` is not. -/
example : IsSketchedAnchor 3 1 letterRank [9, 1, 1, 3] [1, 1, 3] 1 0 ∧
    IsAnchor 3 [9, 3, 1, 1] [3, 1, 1] 1 0 ∧
    ¬ IsSketchedAnchor 3 1 letterRank [9, 3, 1, 1] [3, 1, 1] 1 0 := by
  decide

/-- In `113113` with itself, `113` is selected at positions `0` and `3`, while `131` and `311`
are not, so sketching keeps `4` of the `6` anchors. -/
example : numAnchors 3 [1, 1, 3, 1, 1, 3] [1, 1, 3, 1, 1, 3] = 6 ∧
    numSketchedAnchors 3 1 letterRank [1, 1, 3, 1, 1, 3] [1, 1, 3, 1, 1, 3] = 4 := by
  decide

/-- A chain of sketched anchors uses selected `k`-mers only; the chain `[(0, 0)]` of anchors is not
one. -/
example : IsSketchedChain 3 1 letterRank [1, 5, 7, 5, 1, 7] [1, 5, 7, 5, 1, 7] [(3, 3)] ∧
    IsChain 3 [1, 5, 7, 5, 1, 7] [1, 5, 7, 5, 1, 7] [(0, 0)] ∧
    ¬ IsSketchedChain 3 1 letterRank [1, 5, 7, 5, 1, 7] [1, 5, 7, 5, 1, 7] [(0, 0)] := by
  decide

/-- The sketched anchors on `113` at positions `0` and `3` of `113113` form a chain. -/
example : IsSketchedChain 3 1 letterRank [1, 1, 3, 1, 1, 3] [1, 1, 3, 1, 1, 3] [(0, 0), (3, 3)] ∧
    ¬ IsSketchedChain 3 1 letterRank [1, 1, 3, 1, 1, 3] [1, 1, 3, 1, 1, 3] [(0, 0), (1, 1)] := by
  decide

/-- `isSketchedChain_iff` with the entries' sketched anchors. -/
example (c : List (ℕ × ℕ)) (h : IsSketchedChain 3 1 letterRank [9, 5, 1, 7] [5, 1, 7] c) :
    ∀ a ∈ c, IsSketchedAnchor 3 1 letterRank [9, 5, 1, 7] [5, 1, 7] a.1 a.2 :=
  (isSketchedChain_iff.1 h).1

/-- The second selection of a sketched anchor is redundant (`isSketchedAnchor_iff`). -/
example {x y : List ℕ} {i j : ℕ} (h : IsAnchor 3 x y i j) (hx : IsSelected 3 1 letterRank x i) :
    IsSketchedAnchor 3 1 letterRank x y i j :=
  isSketchedAnchor_iff.2 ⟨h, hx⟩

/-- An optimal sketched chain exists for every gap parameter. -/
example (ζ : ℝ) : ∃ c, IsOptimalSketchedChain 3 1 letterRank [9, 5, 1, 7] [5, 1, 7] ζ c :=
  exists_isOptimalSketchedChain 3 1 letterRank _ _ ζ

/-- A chain of sketched anchors is a chain of anchors. -/
example (c : List (ℕ × ℕ)) (h : IsSketchedChain 3 1 letterRank [9, 5, 1, 7] [5, 1, 7] c) :
    IsChain 3 [9, 5, 1, 7] [5, 1, 7] c :=
  h.isChain

/-! ### Ranks, density and gap parameter -/

/-- Distinct DNA `2`-mers have distinct ranks under every order. -/
example (π : Equiv.Perm (Fin (Fintype.card (Fin 2 → Fin 4)))) :
    smerRank 4 2 π [0, 1] ≠ smerRank 4 2 π [1, 0] := fun h => by
  have := smerRank_injective π (u := [0, 1]) (v := [1, 0]) rfl rfl h
  simp at this

/-- The density is a probability, and it is `1` when `k = s`. -/
example : 0 ≤ openSyncmerDensity 4 5 9 ∧ openSyncmerDensity 4 5 9 ≤ 1 ∧
    openSyncmerDensity 4 3 3 = 1 :=
  ⟨openSyncmerDensity_nonneg 4 5 9, openSyncmerDensity_le_one 4 5 9, openSyncmerDensity_self 4 3⟩

private theorem kmers_one_three (a b c : Fin 2) : kmers 1 [a, b, c] = [[a], [b], [c]] := rfl

/-- Over two letters with `s = 1` and `k = 3` (`w = 3`), a `3`-mer is selected exactly when its
middle letter is the smaller one and its last letter is not, for `2` of the `8` words under either
order: `ρ = 1/4`, not `1/w = 1/3`. Repeated `s`-mers make up the difference. -/
example : openSyncmerDensity 2 1 3 = 1 / 4 := by
  unfold openSyncmerDensity
  have key : ∀ π : Equiv.Perm (Fin (Fintype.card (Fin 1 → Fin 2))),
      (𝔼 x : Fin 3 → Fin 2,
        if IsOpenSyncmer 1 (smerRank 2 1 π) (List.ofFn x) then (1 : ℝ) else 0) = 1 / 4 := by
    intro π
    set r : Fin 2 → Fin (Fintype.card (Fin 1 → Fin 2)) := fun a => smerRank 2 1 π [a] with hr
    have hne : r 0 ≠ r 1 := fun h => by
      have := smerRank_injective π (u := [0]) (v := [1]) rfl rfl h
      simp at this
    have hsel : ∀ x : Fin 3 → Fin 2, IsOpenSyncmer 1 (smerRank 2 1 π) (List.ofFn x) ↔
        r (x 1) ≤ r (x 0) ∧ r (x 1) < r (x 2) := by
      intro x
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp only [IsOpenSyncmer, kmers_one_three, List.length_cons, List.length_nil]
      constructor
      · rintro ⟨_, h⟩
        exact ⟨(h 0 (by omega)).1, (h 2 (by omega)).2 (by omega)⟩
      · rintro ⟨h0, h2⟩
        refine ⟨by omega, fun j hj => ?_⟩
        interval_cases j
        · exact ⟨h0, fun h => absurd h (by omega)⟩
        · exact ⟨le_rfl, fun h => absurd h (by omega)⟩
        · exact ⟨h2.le, fun _ => h2⟩
    simp_rw [hsel]
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole]
    rcases lt_or_gt_of_ne hne with h | h
    · have e : ∀ x : Fin 3 → Fin 2, (r (x 1) ≤ r (x 0) ∧ r (x 1) < r (x 2)) ↔
          (x 1 = 0 ∧ x 2 = 1) := by
        intro x
        have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
        rcases h01 (x 0) with h0 | h0 <;> rcases h01 (x 1) with h1 | h1 <;>
          rcases h01 (x 2) with h2 | h2 <;> simp [h0, h1, h2, h, h.le, not_le.2 h, not_lt.2 h.le]
      simp_rw [e]
      rw [show (Finset.univ.filter fun x : Fin 3 → Fin 2 => x 1 = 0 ∧ x 2 = 1).card = 2 by decide]
      simp
      norm_num
    · have e : ∀ x : Fin 3 → Fin 2, (r (x 1) ≤ r (x 0) ∧ r (x 1) < r (x 2)) ↔
          (x 1 = 1 ∧ x 2 = 0) := by
        intro x
        have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
        rcases h01 (x 0) with h0 | h0 <;> rcases h01 (x 1) with h1 | h1 <;>
          rcases h01 (x 2) with h2 | h2 <;> simp [h0, h1, h2, h, h.le, not_le.2 h, not_lt.2 h.le]
      simp_rw [e]
      rw [show (Finset.univ.filter fun x : Fin 3 → Fin 2 => x 1 = 1 ∧ x 2 = 0).card = 2 by decide]
      simp
      norm_num
  simp_rw [key]
  rw [Finset.expect_const Finset.univ_nonempty]

/-- `ρ` is the density of open syncmer selection in the sense of `HasDensity`. -/
example : HasDensity (fun π : Equiv.Perm (Fin (Fintype.card (Fin 2 → Fin 4))) =>
      pointwise (by norm_num : 0 < 5) fun W : Fin 5 → Fin 4 =>
        IsOpenSyncmer 2 (smerRank 4 2 π) (List.ofFn W))
      (openSyncmerDensity 4 2 5) :=
  hasDensity_openSyncmerDensity 4 2 (by norm_num)

/-- The sketched gap parameter is `1 / (6 g′(n))`. -/
example (C θ : ℝ) (n : ℕ) : sketchedGapParameter C θ n * (6 * sketchedGapBound C θ n) =
    if sketchedGapBound C θ n = 0 then 0 else 1 := by
  unfold sketchedGapParameter
  split_ifs with h
  · simp [h]
  · field_simp

end DomainsTest.Biology.ComputationalBiology.OpenSyncmerSeedChainExtend
