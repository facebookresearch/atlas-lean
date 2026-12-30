/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Parallel.PRAMKeySorter
import Mathlib.Order.Interval.Finset.Fin

/-!
# A sorter witness at every positive width

Load each record, scan the array by cyclic translations counting smaller records,
then store at the computed rank. The input slot breaks ties on duplicate keys.
-/

open Cslib.Parallel.PRAM Sorting

namespace RankTest

variable {p : ℕ}

private def loadKey (p : ℕ) : Round p 0 where
  read i _ := some (.inl i)
  update _ _ v := { item := v }
  store _ _ := none

private def compareKey (d : Fin p) : Round p 0 where
  read i _ := some (.inl (i + d))
  update _ r v := match v, r.item with
    | some a, some b => { r with count := r.count + if a < b then 1 else 0 }
    | _, _ => r
  store _ _ := none

private def emit (p : ℕ) : Round p 0 where
  read _ _ := none
  update _ r _ := r
  store _ r := if h : r.count < p then r.item.map fun a => (.inl ⟨r.count, h⟩, a) else none

variable (key : Fin p → ℕ ×ₗ Fin p)

private def entry (i : Fin p) : Entry p := toLex (key i, i)

private def count (ds : List (Fin p)) (i : Fin p) :=
  ds.countP fun d => decide (entry key (i + d) < entry key i)

private def reg (c : Fin p → ℕ) (i : Fin p) : Reg p := ⟨some (entry key i), c i⟩

private theorem rank_eq [NeZero p] (i : Fin p) :
    count key (List.finRange p) i = ((Tuple.sort key).symm i).val := by
  let σ := Tuple.sort key
  have hs : StrictMono (entry key ∘ σ) := (Tuple.eq_sort_iff'.mp (rfl : σ = Tuple.sort key))
  unfold count
  rw [← (List.nodup_finRange p).card_eq_countP, List.toFinset_finRange, ← Fin.card_Iio]
  apply Finset.card_equiv ((Equiv.addLeft i).trans σ.symm)
  intro d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  rw [← hs.lt_iff_lt]
  simp [σ]

private theorem scan (ds : List (Fin p)) (c : Fin p → ℕ) (work : Fin 0 → Option (Entry p))
    (rest : List (Round p 0)) (final out)
    (h : Trace rest (reg key (fun i => c i + count key ds i))
      (array key (Equiv.refl _) work) final out) :
    Trace (ds.map compareKey ++ rest) (reg key c) (array key (Equiv.refl _) work) final out := by
  induction ds generalizing c with
  | nil => simpa [count] using h
  | cons d ds ih =>
    let next i := c i + if entry key (i + d) < entry key i then 1 else 0
    refine Trace.cons (next := reg key next) (mid := array key (Equiv.refl _) work) ?_ (ih next ?_)
    · simp [Step, compareKey, reg, array, next, entry]
      intro i
      rfl
    · have he : (fun i => next i + count key ds i) =
          fun i => c i + count key (d :: ds) i := by
        funext i
        simp [count, next, Nat.add_assoc, List.countP_cons, Nat.add_comm]
      rwa [he]

private def rankSorter (p : ℕ) [NeZero p] : KeySorter p (p + 2) where
  workspace := 0
  program := loadKey p :: (List.finRange p).map compareKey ++ [emit p]
  time := by simp
  order := Tuple.sort
  sorted := Tuple.monotone_sort
  trace key work := by
    let σ := Tuple.sort key
    let c := fun i => 0 + count key (List.finRange p) i
    refine ⟨reg key c, work, Trace.cons (next := reg key (fun _ => 0))
      (mid := array key (Equiv.refl _) work) ?_ (scan key _ _ _ _ _ _ ?_)⟩
    · simp [Step, loadKey, reg, entry, array]
    refine Trace.cons (next := reg key c) (mid := array key σ work) ?_ Trace.nil
    have hw (i : Fin p) : (emit p).store i (reg key c i) =
        some (.inl (σ.symm i), entry key i) := by
      simp [emit, reg, c, rank_eq, σ]
    change Step _ (reg key c) _ _ _
    refine ⟨by simp [emit], ?_, by simp [emit], fun _ => rfl, ?_, ?_⟩
    · intro i j a u v hi hj
      simp only [hw, Option.some.injEq, Prod.mk.injEq] at hi hj
      exact σ.symm.injective (Sum.inl.inj (hi.1.trans hj.1.symm))
    · intro i a v hi
      simp only [hw] at hi
      cases hi
      simp [array, entry]
    · intro a ha
      cases a with
      | inl i => exact False.elim (ha (σ i) (entry key (σ i)) (by simp only [hw, σ.symm_apply_apply]))
      | inr i => exact Fin.elim0 i

example (p : ℕ) [NeZero p] : Nonempty (KeySorter p (p + 2)) := ⟨rankSorter p⟩

end RankTest
