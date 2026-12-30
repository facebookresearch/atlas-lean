/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Interval.Finset.Nat

/-!
# Avoiding intervals chosen by a strategy on the natural numbers

Fix a nonprincipal ultrafilter on the natural numbers. For any first-player rule assigning a
right endpoint to each finite history of second-player moves, there are strictly increasing
second-player moves, each beyond the preceding right endpoint, such that the union of the
first player's half-open intervals is not in the ultrafilter.

## References

* [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order* (Lemma 2.6,
  p. 394)][hollandMeklerShelah1985].
-/

open Filter Set

namespace MathlibExt.GroupTheory.UltrafilterIntervalGame

private def cuts (strategy : Finset ℕ → ℕ) : ℕ → ℕ
  | 0 => strategy ∅ + 1
  | n + 1 =>
    let b := cuts strategy n
    max b ((Finset.range (b + 1)).powerset.sup strategy) + 1

private theorem cuts_mono (f : Finset ℕ → ℕ) : StrictMono (cuts f) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_of_le (le_max_left _ _)

private theorem below_next (f : Finset ℕ → ℕ) {s : Finset ℕ} {n : ℕ}
    (hs : ∀ k ∈ s, k ≤ cuts f n) : f s < cuts f (n + 1) := by
  have hmem : s ∈ (Finset.range (cuts f n + 1)).powerset := Finset.mem_powerset.mpr
    (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hs k hk)))
  exact Nat.lt_succ_of_le ((Finset.le_sup (f := f) hmem).trans (le_max_right _ _))

private def stripes (t : ℕ → ℕ) (e : ℕ) : Set ℕ := ⋃ n, Ico (t (2 * n + e)) (t (2 * n + e + 1))

private theorem stripes_disjoint {t : ℕ → ℕ} (ht : StrictMono t) :
    Disjoint (stripes t 0) (stripes t 1) := by
  apply Set.disjoint_left.mpr
  intro k he ho
  obtain ⟨i, hi, hi'⟩ := mem_iUnion.mp he
  obtain ⟨j, hj, hj'⟩ := mem_iUnion.mp ho
  by_cases hij : i ≤ j
  · exact (hi'.not_ge ((ht.monotone (show 2*i+0+1 ≤ 2*j+1 by omega)).trans hj))
  · exact (hj'.not_ge ((ht.monotone (show 2*j+1+1 ≤ 2*i+0 by omega)).trans hi))

/-- **The first player cannot force an ultrafilter-large union of intervals.** Let $U$ be a
nonprincipal ultrafilter on the natural numbers. Starting with left endpoint zero, let any rule
assign a right endpoint to the finite set of preceding second-player moves. The second player
can choose strictly increasing left endpoints, each beyond the preceding right endpoint, so
that the union of the resulting half-open intervals does not belong to $U$. The rule need not
produce increasing right endpoints.

Source: [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
(Lemma 2.6, p. 394)][hollandMeklerShelah1985]. -/
public theorem exists_play_not_mem {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    (f : Finset ℕ → ℕ) : ∃ m : ℕ → ℕ, StrictMono m ∧ f ∅ < m 0 ∧
      (∀ n, f ((Finset.range (n + 1)).image m) < m (n + 1)) ∧
      Ico 0 (f ∅) ∪ (⋃ n, Ico (m n) (f ((Finset.range (n + 1)).image m))) ∉ U := by
  let t := cuts f
  have ht : StrictMono t := cuts_mono f
  have avoid : ∃ e : ℕ, stripes t e ∉ U := by
    by_cases he : stripes t 0 ∈ U
    · refine ⟨1, fun ho ↦ ?_⟩
      obtain ⟨k, hk, hk'⟩ := Filter.nonempty_of_mem (inter_mem he ho :
        stripes t 0 ∩ stripes t 1 ∈ (U : Filter ℕ))
      exact Set.disjoint_left.mp (stripes_disjoint ht) hk hk'
    · exact ⟨0, he⟩
  obtain ⟨e, he⟩ := avoid
  let m (n : ℕ) := t (2 * n + e)
  have hm : StrictMono m := fun _ _ hij ↦ ht (by omega)
  have hbound (n : ℕ) : f ((Finset.range (n + 1)).image m) < t (2*n+e+1) := by
    apply below_next
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact hm.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  refine ⟨m, hm, (Nat.lt_succ_self _).trans_le (ht.monotone (Nat.zero_le _)),
    fun n ↦ (hbound n).trans_le (ht.monotone (by omega)), ?_⟩
  intro h
  have hinit : (Ico 0 (f ∅))ᶜ ∈ U := hU (Set.Finite.compl_mem_cofinite (Set.finite_Ico _ _))
  apply he
  filter_upwards [h, hinit] with k hk hn
  obtain ⟨n, hkn, hnk⟩ := mem_iUnion.mp (hk.resolve_left hn)
  exact mem_iUnion.mpr ⟨n, hkn, hnk.trans (hbound n)⟩

end MathlibExt.GroupTheory.UltrafilterIntervalGame
