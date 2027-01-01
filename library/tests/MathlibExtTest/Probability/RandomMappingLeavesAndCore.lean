/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomMappingLeavesAndCore
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

/-! # Joint census of leaves and cyclic vertices in all five-label mappings -/

open Finset Function MathlibExt.Probability.RandomMappingLeavesAndCore
namespace MathlibExtTest.RandomMappingLeavesAndCore

private abbrev V := Fin 5

-- Every cycle has length at most five. Test positive return times, including loops.
private def cyclic (f : V → V) := univ.filter (fun x ↦
  ((List.range 5).any (fun i ↦ decide (f^[i + 1] x = x))))

private def missingLabels (f : V → V) := univ.filter (fun x ↦ ∀ y, f y ≠ x)

private theorem census_core (f : V → V) : cyclic f = core f := by
  classical
  ext x
  simp only [cyclic, mem_filter, mem_univ, true_and, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, mem_core]
  constructor
  · rintro ⟨i, _, h⟩
    exact mk_mem_periodicPts (Nat.succ_pos i) h
  · intro h
    have pos := minimalPeriod_pos_of_mem_periodicPts h
    have size : minimalPeriod f x ≤ 5 := by simpa [V] using minimalPeriod_le_card (f := f) (x := x)
    refine ⟨minimalPeriod f x - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel pos]; exact isPeriodicPt_minimalPeriod f x

private theorem census_leaves (f : V → V) : missingLabels f = leaves f := by
  ext x; simp [missingLabels, leaves]

-- Each digit counts one joint event. The base exceeds the total number of maps,
-- so no carries can move observations between cells. The final five digits record
-- which core sizes occur when the prescribed labels 0 and 1 are both leaves.
private def tally (f : V → V) :=
  let c := (cyclic f).card - 1
  let s := missingLabels f
  4096 ^ (5 * c + s.card) + (if 0 ∈ s ∧ 1 ∈ s then 4096 ^ (25 + c) else 0)

private def pack (xs : List ℕ) := xs.foldr (fun x y ↦ x + 4096 * y) 0

example : (∑ f : V → V, tally f) = pack [0, 120, 360, 140, 5,
    0, 240, 600, 160, 0, 0, 360, 540, 0, 0, 0, 480, 0, 0, 0, 120, 0, 0, 0, 0,
    81, 108, 54, 0, 0] := by decide +kernel

-- Check the public laws separately from the enumeration: two prescribed labels
-- miss both draws for a core of size two; that core has 1,000 of the 3,125 maps.
example : leafLaw ({3, 4} : Finset V) (fun S ↦ {0, 1} ⊆ S) = 9 / 25 := by
  rw [inclusion_law _ _ (by decide) (by decide), ite_eq_left (by decide)]
  norm_num [Finset.card_insert_of_notMem]

example : probability (fun f : V → V ↦ (core f).card = 2) = 8 / 25 := by
  rw [core_size (by decide) (by decide)]; norm_num [Nat.descFactorial]

-- With one noncore label the representation has zero draws: this label is certainly
-- a leaf. Requiring even one cyclic label to be a leaf has probability zero.
example : leafLaw ({0, 1, 2, 3} : Finset V) (fun S ↦ {4} ⊆ S) = 1 ∧
    leafLaw ({0, 1, 2, 3} : Finset V) (fun S ↦ {0, 4} ⊆ S) = 0 := by
  constructor
  · rw [inclusion_law _ _ (by decide) (by decide), ite_eq_left (by decide)]
    norm_num [Finset.card_insert_of_notMem]
  · rw [inclusion_law _ _ (by decide) (by decide), ite_eq_right (by decide)]

-- A label outside the root set, mapped onto a root, first meets the root set at that root.
example {α : Type*} (R : Finset α) {x a : α} (hx : x ∉ R) (ha : a ∈ R) :
    FirstHit R (fun _ ↦ a) x a :=
  .step hx (.stop ha)

-- Relabeling by a bijection transports first entries.
example {α β : Type*} (R : Finset α) (f : α → α) (e : α ≃ β) {x z : α} (h : FirstHit R f x z) :
    FirstHit (R.map e.toEmbedding) (e ∘ f ∘ e.symm) (e x) (e z) :=
  h.map e (by simp) (by simp)

-- On two labels with root set {0}, the only rooted forest sends 1 to 0.
example : Nat.card (RootedForest ({0} : Finset (Fin 2))) = 1 := by
  simpa using card_rootedForest_mul_card ({0} : Finset (Fin 2)) (by simp)

-- On a grid of mesh 1/2, the point 3/4 lies in the cell of index 1.
example : gridIndex 2 (3 / 4) = 1 := by
  rw [gridIndex, Nat.floor_eq_iff (by norm_num : (0 : ℝ) ≤ 2 * (3 / 4))]
  norm_num

-- A unit step on the first cell of a grid of mesh 1/2 has integral 1/2.
example : (∫ y in Set.Ici (0 : ℝ), if gridIndex 2 y = 0 then (1 : ℝ) else 0) = 1 / 2 := by
  simpa using integral_gridIndex 2 two_pos 1 (fun j ↦ if j = 0 then (1 : ℝ) else 0)
    (fun j hj ↦ by simp; omega)

-- Under the constant map to `0`, the orbit of `3` first meets `{0}` at `0`, so some iterate of
-- `3` lies in `{0}`.
example : ∃ k : ℕ, (fun _ : V ↦ (0 : V))^[k] 3 ∈ ({0} : Finset V) :=
  FirstHit.exists_iterate_mem (z := 0) (.step (by decide) (.stop (by decide)))

end MathlibExtTest.RandomMappingLeavesAndCore
