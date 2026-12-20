/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.DeBruijnExtension
import Mathlib.Data.Fintype.Vector

/-!
# Tests for extending a de Bruijn sequence to a larger alphabet

Concrete checks, by evaluation, of cyclic windows, de Bruijn sequences and the conclusion of
`IsDeBruijn.exists_option_extension`:

* cyclic windows longer than the word, past its end, and of the empty list, and a word that is
  not de Bruijn;
* the example of Becher and Cortés: the binary sequence `[11000101]` of order `3` and the ternary
  sequence `[122212111002202000120102101]`, in which every `6` consecutive symbols contain a `2`;
* explicit extensions for the binary sequences `[0011]` of order `2` and `[00010111]` of order
  `3`, and, for each, a ternary de Bruijn sequence of the same order that contains it as a
  subsequence but has `n + 2k - 1` consecutive symbols without the new symbol;
* the theorem applied to `[0011]`, its distinct heads, one in each block, and the extension with
  the petals spliced at chosen heads;
* the boundary cases `n = 0` and the empty alphabet, where the conclusion fails.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Words.DeBruijnExtension

open MetaMathlibExt.DeBruijnExtension

/-! ### Cyclic windows -/

/-- A window longer than the word wraps around it: the `5` symbols of `[1, 2, 3]` from position
`2` are `3, 1, 2, 3, 1`. -/
theorem cyclicWindow_long : cyclicWindow ([1, 2, 3] : List ℕ) 2 5 = [3, 1, 2, 3, 1] := by decide

/-- Positions are taken modulo the length: the `4` symbols of `[1, 2, 3]` from position `7` are
`2, 3, 1, 2`. -/
theorem cyclicWindow_wrap : cyclicWindow ([1, 2, 3] : List ℕ) 7 4 = [2, 3, 1, 2] := by decide

/-- Every window of the empty list is empty. -/
theorem cyclicWindow_nil (i m : ℕ) : cyclicWindow ([] : List ℕ) i m = [] := by
  simp [cyclicWindow]

/-- `[0101]` is no de Bruijn sequence of order `2`: its windows `01` and `10` occur twice each,
and `00`, `11` never. -/
theorem not_isDeBruijn_0101 : ¬ IsDeBruijn 2 ([0, 1, 0, 1] : List (Fin 2)) := by
  intro h
  have hnd := ((isDeBruijn_iff_nodup (by simp)).1 h).2.1
  revert hnd
  decide

/-! ### The example of Becher and Cortés -/

/-- The binary de Bruijn sequence `[11000101]` of order `3`. -/
def vEx : List (Fin 2) := [1, 1, 0, 0, 0, 1, 0, 1]

/-- The ternary de Bruijn sequence `[122212111002202000120102101]` of order `3`. -/
def wEx : List (Fin 3) :=
  [1, 2, 2, 2, 1, 2, 1, 1, 1, 0, 0, 2, 2, 0, 2, 0, 0, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1]

theorem vEx_isDeBruijn : IsDeBruijn 3 vEx := by
  rw [isDeBruijn_iff_nodup (by simp [vEx])]
  refine ⟨by simp [vEx], by decide, fun u hu => ?_⟩
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hu
  revert a b c
  decide

theorem wEx_isDeBruijn : IsDeBruijn 3 wEx := by
  rw [isDeBruijn_iff_nodup (by simp [wEx])]
  refine ⟨by simp [wEx], by decide, fun u hu => ?_⟩
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hu
  revert a b c
  decide

/-- `vEx` is a subsequence of `wEx`, the symbols `0` and `1` read in `Fin 3`. -/
theorem vEx_sublist_wEx : (vEx.map Fin.castSucc).Sublist wEx := by decide

/-- Every `6 = 3 + 2 * 2 - 1` cyclically consecutive symbols of `wEx` contain a `2`. -/
theorem two_mem_cyclicWindow_wEx : ∀ i < wEx.length, (2 : Fin 3) ∈ cyclicWindow wEx i 6 := by
  decide

/-- The `5` symbols of `wEx` from position `6` are `1, 1, 1, 0, 0`, with no `2`. -/
theorem cyclicWindow_wEx_six_five : cyclicWindow wEx 6 5 = [1, 1, 1, 0, 0] := by decide

/-- `wEx` with the new symbol `2` written `none` and `0`, `1` written `some 0`, `some 1`. -/
def wExOpt : List (Option (Fin 2)) :=
  wEx.map fun x => if h : (x : ℕ) < 2 then some ⟨x, h⟩ else none

/-- The example satisfies the conclusion of `IsDeBruijn.exists_option_extension` for `vEx`. -/
theorem wExOpt_extends_vEx : IsDeBruijn 3 wExOpt ∧ (vEx.map some).Sublist wExOpt ∧
    ∀ i < wExOpt.length, none ∈ cyclicWindow wExOpt i (3 + 2 * Fintype.card (Fin 2) - 1) := by
  refine ⟨?_, by decide, ?_⟩
  · rw [isDeBruijn_iff_nodup (by simp [wExOpt, wEx])]
    refine ⟨by simp [wExOpt, wEx], by decide, fun u hu => ?_⟩
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hu
    revert a b c
    decide
  · simp only [Fintype.card_fin]
    decide

/-! ### Small cases: `k = 2` and `n = 2` or `n = 3` -/

/-- The binary de Bruijn sequence `[0011]` of order `2`. -/
def v2 : List (Fin 2) := [0, 0, 1, 1]

theorem v2_isDeBruijn : IsDeBruijn 2 v2 := by
  rw [isDeBruijn_iff_nodup (by simp [v2])]
  refine ⟨by simp [v2], by decide, fun u hu => ?_⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hu
  revert a b
  decide

/-- An extension of `v2`: the ternary sequence `[001021122]`, the new symbol `2` written
`none`. -/
def w2 : List (Option (Fin 2)) := [some 0, some 0, some 1, some 0, none, some 1, some 1, none, none]

theorem w2_extends_v2 : IsDeBruijn 2 w2 ∧ (v2.map some).Sublist w2 ∧
    ∀ i < w2.length, none ∈ cyclicWindow w2 i (2 + 2 * Fintype.card (Fin 2) - 1) := by
  refine ⟨?_, by decide, ?_⟩
  · rw [isDeBruijn_iff_nodup (by simp [w2])]
    refine ⟨by simp [w2], by decide, fun u hu => ?_⟩
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hu
    revert a b
    decide
  · simp only [Fintype.card_fin]
    decide

/-- A ternary de Bruijn sequence of order `2`, `[001102122]` with `2` written `none`, that
contains `v2` as a subsequence. -/
def w2bad : List (Option (Fin 2)) :=
  [some 0, some 0, some 1, some 1, some 0, none, some 1, none, none]

/-- `w2bad` is de Bruijn and contains `v2`, but its `5 = 2 + 2 * 2 - 1` symbols from position `0`
contain no `none`: the spacing clause is not met by every extension. -/
theorem w2bad_not_spread : IsDeBruijn 2 w2bad ∧ (v2.map some).Sublist w2bad ∧
    none ∉ cyclicWindow w2bad 0 (2 + 2 * Fintype.card (Fin 2) - 1) := by
  refine ⟨?_, by decide, ?_⟩
  · rw [isDeBruijn_iff_nodup (by simp [w2bad])]
    refine ⟨by simp [w2bad], by decide, fun u hu => ?_⟩
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hu
    revert a b
    decide
  · simp only [Fintype.card_fin]
    decide

/-- The binary de Bruijn sequence `[00010111]` of order `3`. -/
def v3 : List (Fin 2) := [0, 0, 0, 1, 0, 1, 1, 1]

theorem v3_isDeBruijn : IsDeBruijn 3 v3 := by
  rw [isDeBruijn_iff_nodup (by simp [v3])]
  refine ⟨by simp [v3], by decide, fun u hu => ?_⟩
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hu
  revert a b c
  decide

/-- An extension of `v3`: the ternary sequence `[000102011002101202211121222]`, the new symbol `2`
written `none`. -/
def w3 : List (Option (Fin 2)) :=
  [some 0, some 0, some 0, some 1, some 0, none, some 0, some 1, some 1, some 0, some 0, none,
    some 1, some 0, some 1, none, some 0, none, none, some 1, some 1, some 1, none, some 1, none,
    none, none]

theorem w3_extends_v3 : IsDeBruijn 3 w3 ∧ (v3.map some).Sublist w3 ∧
    ∀ i < w3.length, none ∈ cyclicWindow w3 i (3 + 2 * Fintype.card (Fin 2) - 1) := by
  refine ⟨?_, by decide, ?_⟩
  · rw [isDeBruijn_iff_nodup (by simp [w3])]
    refine ⟨by simp [w3], by decide, fun u hu => ?_⟩
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hu
    revert a b c
    decide
  · simp only [Fintype.card_fin]
    decide

/-- A ternary de Bruijn sequence of order `3`, `[000100201101202102211121222]` with `2` written
`none`, that contains `v3` as a subsequence. -/
def w3bad : List (Option (Fin 2)) :=
  [some 0, some 0, some 0, some 1, some 0, some 0, none, some 0, some 1, some 1, some 0, some 1,
    none, some 0, none, some 1, some 0, none, none, some 1, some 1, some 1, none, some 1, none,
    none, none]

/-- `w3bad` is de Bruijn and contains `v3`, but its `6 = 3 + 2 * 2 - 1` symbols from position `0`
contain no `none`. -/
theorem w3bad_not_spread : IsDeBruijn 3 w3bad ∧ (v3.map some).Sublist w3bad ∧
    none ∉ cyclicWindow w3bad 0 (3 + 2 * Fintype.card (Fin 2) - 1) := by
  refine ⟨?_, by decide, ?_⟩
  · rw [isDeBruijn_iff_nodup (by simp [w3bad])]
    refine ⟨by simp [w3bad], by decide, fun u hu => ?_⟩
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hu
    revert a b c
    decide
  · simp only [Fintype.card_fin]
    decide

/-- The theorem applied to `v2`. -/
example : ∃ w : List (Option (Fin 2)), IsDeBruijn 2 w ∧ (v2.map some).Sublist w ∧
    ∀ i < w.length, none ∈ cyclicWindow w i (2 + 2 * Fintype.card (Fin 2) - 1) :=
  IsDeBruijn.exists_option_extension (by omega) v2_isDeBruijn

/-- `v2` has one distinct head word in each of its blocks of two edges. -/
example : ∃ (g : Fin (Fintype.card (Fin 2) ^ 1) → List.Vector (Fin 2) 1)
    (p : Fin (Fintype.card (Fin 2) ^ 1) → ℕ), Function.Bijective g ∧
      ∀ j : Fin (Fintype.card (Fin 2) ^ 1), (j : ℕ) * Fintype.card (Fin 2) ≤ p j ∧
        p j < (j : ℕ) * Fintype.card (Fin 2) + Fintype.card (Fin 2) ∧
        cyclicWindow v2 (p j + 1) 1 = (g j).toList :=
  IsDeBruijn.exists_bijective_heads v2_isDeBruijn

/-- The heads `0` and `1` of the edges of `v2` at the positions `0` and `2`, one in each block. -/
def g2 : Fin (Fintype.card (Fin 2) ^ 1) → List.Vector (Fin 2) 1 := fun j =>
  ⟨[if (j : ℕ) = 0 then 0 else 1], rfl⟩

/-- The positions `0` and `2` of the chosen edges of `v2`. -/
def p2 : Fin (Fintype.card (Fin 2) ^ 1) → ℕ := fun j => 2 * j

/-- The chosen heads are distinct, each in its block, and are the heads of the chosen edges. -/
theorem g2_p2_heads : Function.Bijective g2 ∧
    (∀ j : Fin (Fintype.card (Fin 2) ^ 1), (j : ℕ) * Fintype.card (Fin 2) ≤ p2 j ∧
      p2 j < (j : ℕ) * Fintype.card (Fin 2) + Fintype.card (Fin 2)) ∧
    ∀ j, cyclicWindow v2 (p2 j + 1) 1 = (g2 j).toList := by
  decide

/-- Splicing the petals at those heads extends `v2`. -/
example : ∃ w : List (Option (Fin 2)), IsDeBruijn 2 w ∧ (v2.map some).Sublist w ∧
    ∀ i, none ∈ cyclicWindow w i (1 + 2 * Fintype.card (Fin 2)) := by
  obtain ⟨w, -, h1, h2, h3, -⟩ := IsDeBruijn.exists_option_extension_of_heads v2_isDeBruijn g2
    g2_p2_heads.1 p2 g2_p2_heads.2.1 g2_p2_heads.2.2
  exact ⟨w, h1, h2, h3⟩

/-! ### Boundary cases -/

/-- For `n = 0` the one-symbol word `[0]` over `Fin 1` is de Bruijn. -/
theorem singleton_isDeBruijn_zero : IsDeBruijn 0 ([0] : List (Fin 1)) := by
  refine ⟨by simp, fun u hu => ⟨0, ⟨by simp, ?_⟩, fun i hi => by simpa using hi.1⟩⟩
  rw [List.length_eq_zero_iff.1 hu]
  rfl

/-- For `n = 0` no extension of `[0]` over `Fin 1` has the spacing property: the conclusion of
`IsDeBruijn.exists_option_extension` fails without `0 < n`. -/
theorem not_exists_extension_zero : ¬ ∃ w : List (Option (Fin 1)), IsDeBruijn 0 w ∧
    (([0] : List (Fin 1)).map some).Sublist w ∧
    ∀ i < w.length, none ∈ cyclicWindow w i (0 + 2 * Fintype.card (Fin 1) - 1) := by
  rintro ⟨w, hw, hsub, hsp⟩
  have hlen : w.length = 1 := by simpa using hw.1
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hlen
  have hx := hsp 0 (by simp)
  have hsub' := List.Sublist.length_le hsub
  simp only [List.map_cons, List.map_nil, List.singleton_sublist, List.mem_singleton] at hsub
  subst hsub
  revert hx
  decide

/-- Over the empty alphabet `Fin 0` the empty word is de Bruijn of order `1`. -/
theorem nil_isDeBruijn_one : IsDeBruijn 1 ([] : List (Fin 0)) := by
  refine ⟨by simp, fun u hu => ?_⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hu
  exact a.elim0

/-- Over the empty alphabet the conclusion of `IsDeBruijn.exists_option_extension` fails for
`n = 1`: the windows have length `1 + 2 * 0 - 1 = 0`. -/
theorem not_exists_extension_empty : ¬ ∃ w : List (Option (Fin 0)), IsDeBruijn 1 w ∧
    (([] : List (Fin 0)).map some).Sublist w ∧
    ∀ i < w.length, none ∈ cyclicWindow w i (1 + 2 * Fintype.card (Fin 0) - 1) := by
  rintro ⟨w, hw, -, hsp⟩
  have hlen : w.length = 1 := by simpa using hw.1
  have hx := hsp 0 (by omega)
  simp [cyclicWindow] at hx

end MathlibExtTest.Combinatorics.Words.DeBruijnExtension
