/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.EpsilonMatchCores
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for error-free cores of ε-matches and q-hits

Most examples use the parameters of the examples of the source, `ε = 1/10` and `n₀ = 20`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.EpsilonMatchCores

open Domains.Biology.ComputationalBiology.EpsilonMatchCores

/-! ### Columns and error counts -/

example : Column.isError .substitution = true := rfl
example : Column.isError .insertion = true := rfl
example : Column.isError .deletion = true := rfl
example : Column.isError .«match» = false := rfl

example : errorCount [.«match», .substitution, .«match», .insertion, .deletion] = 3 := by decide
example : errorCount [.«match», .substitution, .«match», .insertion, .deletion] ≠ 2 := by decide
example : errorCount [.«match», .«match»] = 0 := by decide

/-- An alignment of length `22` with `2` error columns. -/
def a22 : List Column :=
  List.replicate 10 .«match» ++ [.substitution] ++ List.replicate 10 .«match» ++ [.insertion]

/-- An alignment of length `28` with `3` error columns. -/
def a28 : List Column := a22 ++ List.replicate 5 .«match» ++ [.deletion]

/-- An alignment of length `30` with `3` error columns. -/
def a30 : List Column := a28 ++ List.replicate 2 .«match»

/-- An error-free alignment of length `19`. -/
def a19 : List Column := List.replicate 19 .«match»

/-! ### ε-matches -/

example : IsEpsMatch (1 / 10) 20 a22 := by
  have h1 : errorCount a22 = 2 := by decide
  have h2 : a22.length = 22 := by decide
  refine ⟨by omega, ?_⟩
  rw [h1, h2]
  norm_num

/-- Error rate `3/28 > 1/10`. -/
example : ¬ IsEpsMatch (1 / 10) 20 a28 := by
  have h1 : errorCount a28 = 3 := by decide
  have h2 : a28.length = 28 := by decide
  rintro ⟨-, h⟩
  rw [h1, h2] at h
  norm_num at h

/-- The boundary case `n = n₀ = 30` with `3 = ε n` error columns. -/
example : IsEpsMatch (1 / 10) 30 a30 := by
  have h1 : errorCount a30 = 3 := by decide
  have h2 : a30.length = 30 := by decide
  refine ⟨by omega, ?_⟩
  rw [h1, h2]
  norm_num

/-- The error bound scales with the length `30`, not with `n₀ = 20`. -/
example : IsEpsMatch (1 / 10) 20 a30 := by
  have h1 : errorCount a30 = 3 := by decide
  have h2 : a30.length = 30 := by decide
  refine ⟨by omega, ?_⟩
  rw [h1, h2]
  norm_num

/-- Too short: `19 < 20`. -/
example : ¬ IsEpsMatch (1 / 10) 20 a19 := by
  rintro ⟨h, -⟩
  have : a19.length = 19 := by decide
  omega

/-! ### Scores and ε-X-drops -/

example : errorScore (1 / 10) = -9 := by norm_num [errorScore]
example : errorScore (1 / 10) ≠ -10 := by norm_num [errorScore]
example : errorScore (1 / 2) = -1 := by norm_num [errorScore]

example : score (1 / 10) [.«match», .«match», .substitution] = -7 := by
  norm_num [score, errorCount, errorScore, Column.isError]

example : score (1 / 10) [.«match», .«match», .substitution] ≠ -8 := by
  norm_num [score, errorCount, errorScore, Column.isError]

example : score (1 / 10) [.insertion, .«match», .deletion] = -17 := by
  norm_num [score, errorCount, errorScore, Column.isError, List.countP_cons]

/-- Four error columns separated by matches reach a drop worth three errors. -/
example : HasEpsXDrop (1 / 10) 3
    [.substitution, .«match», .substitution, .«match», .substitution, .substitution] := by
  refine ⟨_, List.infix_refl _, by simp, ?_⟩
  norm_num [score, errorCount, errorScore, Column.isError, List.countP_cons]

/-- Two error columns are not a drop worth three errors. -/
example : ¬ HasEpsXDrop (1 / 10) 3 [.substitution, .substitution] := by
  rintro ⟨u, hu, -, hs⟩
  have hu' : u = List.replicate u.length .substitution :=
    List.eq_replicate_of_mem fun b hb => by simpa using hu.subset hb
  have hlen : u.length ≤ 2 := by simpa using hu.length_le
  rw [hu'] at hs
  norm_num [score, errorCount, errorScore, List.countP_replicate, Column.isError] at hs
  have : (u.length : ℝ) ≤ 2 := by exact_mod_cast hlen
  linarith

/-- An ε-X-drop is a run of consecutive columns: `S M S` has no drop worth two errors, although
its two error columns, which are not consecutive, would score `-18`. -/
example : ¬ HasEpsXDrop (1 / 10) 2 [.substitution, .«match», .substitution] := by
  rintro ⟨u, hu, hne, hs⟩
  have key : ∀ v ∈ [Column.substitution, .«match», .substitution].sublists,
      v <:+: [Column.substitution, .«match», .substitution] → v ≠ [] →
        9 * errorCount v < v.countP (fun c => !c.isError) + 18 := by decide
  have h := key u (List.mem_sublists.mpr hu.sublist) hu hne
  have h' : (9 : ℝ) * errorCount u < u.countP (fun c => !c.isError) + 18 := by exact_mod_cast h
  have hp : (1 : ℝ) - 1 / (1 / 10) = -9 := by norm_num
  rw [score, errorScore, hp] at hs
  linarith

/-- An ε-X-drop is nonempty: the empty alignment has none, even for `X = 0`. -/
example : ¬ HasEpsXDrop (1 / 10) 0 [] := by
  rintro ⟨u, hu, hne, -⟩
  exact hne (List.infix_nil.mp hu)

/-! ### Seed lengths -/

theorem seedLength_20 : seedLength 20 (1 / 10) = 6 := by
  have hf : ⌊(1 / 10 : ℝ) * (20 : ℕ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [seedLength, hf, Nat.ceil_eq_iff (by norm_num)]
  norm_num

theorem seedLength_29 : seedLength 29 (1 / 10) = 9 := by
  have hf : ⌊(1 / 10 : ℝ) * (29 : ℕ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [seedLength, hf, Nat.ceil_eq_iff (by norm_num)]
  norm_num

theorem seedLength_30 : seedLength 30 (1 / 10) = 7 := by
  have hf : ⌊(1 / 10 : ℝ) * (30 : ℕ)⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [seedLength, hf, Nat.ceil_eq_iff (by norm_num)]
  norm_num

example : seedLength 20 (1 / 10) ≠ 5 := by rw [seedLength_20]; omega

/-- When `⌊ε n⌋ > n` the seed length is `0`. -/
example : seedLength 3 2 = 0 := by
  have hf : ⌊(2 : ℝ) * (3 : ℕ)⌋₊ = 6 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [seedLength, hf, Nat.ceil_eq_zero]
  norm_num

theorem nextLength_20 : nextLength 20 (1 / 10) = 30 := by
  have hf : ⌊(1 / 10 : ℝ) * (20 : ℕ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [nextLength, hf, Nat.ceil_eq_iff (by norm_num)]
  norm_num

theorem nextLength_29 : nextLength 29 (1 / 10) = 30 := by
  have hf : ⌊(1 / 10 : ℝ) * (29 : ℕ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [nextLength, hf, Nat.ceil_eq_iff (by norm_num)]
  norm_num

example : nextLength 20 (1 / 10) ≠ 21 := by rw [nextLength_20]; omega

/-- The source's example: `n₀ = 20`, `ε = 1/10` give `s_min = min(6, 7) = 6`. -/
theorem sMin_20 : sMin (1 / 10) 20 = 6 := by
  rw [sMin, nextLength_20, seedLength_20, seedLength_30]
  rfl

/-- Here the minimum is taken at `n₁ = 30`: `s_min = min(9, 7) = 7`. -/
example : sMin (1 / 10) 29 = 7 := by
  rw [sMin, nextLength_29, seedLength_29, seedLength_30]
  rfl

example : sMin (1 / 10) 29 ≠ 9 := by
  rw [sMin, nextLength_29, seedLength_29, seedLength_30]
  decide

/-! ### ε-cores -/

example : IsEpsCore (1 / 10) 20 a22 (List.replicate 10 .«match») := by
  refine ⟨by decide, ?_⟩
  rw [sMin_20]
  norm_num [score, errorCount, List.countP_replicate, Column.isError]

/-- An ε-core with one error column, as in Fig. 6 of the source: `7` matches, one error and
`11` matches score `18 - 9 = 9 ≥ 6`. -/
example : IsEpsCore (1 / 10) 20
    (List.replicate 7 .«match» ++ [.substitution] ++ List.replicate 11 .«match»)
    (List.replicate 7 .«match» ++ [.substitution] ++ List.replicate 11 .«match») := by
  refine ⟨List.infix_refl _, ?_⟩
  rw [sMin_20]
  norm_num [score, errorCount, errorScore, List.countP_replicate, Column.isError,
    List.countP_cons, List.countP_append]

/-- Five matches score `5 < 6`. -/
example : ¬ IsEpsCore (1 / 10) 20 a22 (List.replicate 5 .«match») := by
  rintro ⟨-, h⟩
  rw [sMin_20] at h
  norm_num [score, errorCount, List.countP_replicate, Column.isError] at h

/-- An ε-core is a run of consecutive columns: six matches split by an error column are not
an ε-core, although their score is `6`. -/
example : ¬ IsEpsCore (1 / 10) 20
    (List.replicate 3 .«match» ++ [.substitution] ++ List.replicate 3 .«match»)
    (List.replicate 6 .«match») := by
  rintro ⟨h, -⟩
  revert h
  decide

/-- A segment that is not part of the alignment is not an ε-core of it. -/
example : ¬ IsEpsCore (1 / 10) 20 a19 (List.replicate 6 .«match» ++ [.substitution]) := by
  rintro ⟨h, -⟩
  revert h
  decide

/-! ### `q`-hits -/

/-- The alignment `M M S M M M`. -/
def b6 : List Column := [.«match», .«match», .substitution, .«match», .«match», .«match»]

example : (qHits 2 b6).card = 3 := by decide
example : (qHits 2 b6).card ≠ 4 := by decide
example : (qHits 3 b6).card = 1 := by decide
example : (qHits 7 b6).card = 0 := by decide
example : (⟨3, by decide⟩ : Fin (b6.length + 1 - 2)) ∈ qHits 2 b6 := by decide
example : (⟨1, by decide⟩ : Fin (b6.length + 1 - 2)) ∉ qHits 2 b6 := by decide

/-- `a22` has `5 + 5` hits of length `6`, and `22 + 1 ≤ 10 + 6 (2 + 1)`. -/
example : (qHits 6 a22).card = 10 := by decide

end DomainsTest.Biology.ComputationalBiology.EpsilonMatchCores
