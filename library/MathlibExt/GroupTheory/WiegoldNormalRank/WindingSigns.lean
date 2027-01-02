/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.CutSigns

/-!
# Counting opposite extrema once per signed winding

Each winding encounters the same extremal junctures in the same order. The intervening signs
can depend on the winding: the alternating subsequence alone forces two changes per winding.
Auxiliary marks and reversal of the rim cannot erase these changes.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

private def dist (a b : Bool) : ℕ := if a = b then 0 else 1

private theorem triangle (a b c : Bool) : dist a c ≤ dist a b + dist b c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem before (a b : Bool) (l : List Bool) : changes a l ≤ dist a b + changes b l := by
  cases l with
  | nil => simp [changes]
  | cons c l =>
    change dist a c + changes c l ≤ dist a b + (dist b c + changes c l)
    have h := triangle a b c; omega

private theorem afterLast (a b c : Bool) (l : List Bool) :
    changes a (l ++ [c]) ≤ changes a (l ++ [b]) + dist b c := by
  induction l generalizing a with
  | nil => simpa [changes, dist] using triangle a b c
  | cons t l ih =>
    change dist a t + changes t (l ++ [c]) ≤ dist a t + changes t (l ++ [b]) + dist b c
    have h := ih t; omega

private theorem linear_sub {u v : List Bool} (h : u.Sublist v) (a : Bool) :
    changes a u ≤ changes a v := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | cons b _ ih => exact (ih a).trans (before a b _)
  | cons_cons b _ ih => exact Nat.add_le_add_left (ih b) _

private theorem anchor (a : Bool) (l : List Bool) : cyclicChanges l ≤ changes a (l ++ [a]) := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons b l =>
    change changes b (l ++ [b]) ≤ dist a b + changes b (l ++ [a])
    have h := afterLast b a b l; omega

/-- A cyclic subsequence cannot have more sign changes than the full cyclic word. -/
public theorem cyclicChanges_sublist {u v : List Bool} (h : u.Sublist v) :
    cyclicChanges u ≤ cyclicChanges v := by
  cases h with
  | slnil => exact le_rfl
  | cons b h => exact (anchor b _).trans (linear_sub (h.append_right [b]) b)
  | cons_cons b h => exact linear_sub (h.append_right [b]) b

/-- Repeated pairs of prescribed opposite signs force two changes per copy, even when the
unspecified signs between them vary arbitrarily. -/
public theorem changes_of_pairs (b : Bool) (d : ℕ) (l : List Bool)
    (h : (List.replicate d [b, !b]).flatten.Sublist l) : 2 * d ≤ cyclicChanges l := by
  have k := boundary_changes_ge_twice_degree b (List.replicate d [!b]) (fun r hr ↦ by
    obtain rfl := List.eq_of_mem_replicate hr; simp)
  have eq (t : ℕ) : (List.replicate t [!b]).flatMap (b :: ·) =
      (List.replicate t [b, !b]).flatten := by
    induction t with
    | zero => rfl
    | succ t ih => simp only [List.replicate_succ, List.flatMap_cons, List.flatten_cons, ih]
  have base : 2 * d ≤ cyclicChanges (List.replicate d [b, !b]).flatten := by
    simpa only [List.length_replicate, eq] using k
  exact base.trans (cyclicChanges_sublist h)

private theorem ordered_pair {N a b : ℕ} (hab : a < b) (hb : b < N) (F : ℕ → Bool) :
    [F a, F b].Sublist ((List.range N).map F) := by
  let k := a + 1
  have first : [F a].Sublist ((List.range k).map F) :=
    List.singleton_sublist.mpr (List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_self a)))
  have tail : [F b].Sublist (((List.range (N - k)).map (k + ·)).map F) := by
    apply List.singleton_sublist.mpr
    apply List.mem_map_of_mem
    exact List.mem_map.mpr ⟨b - k, List.mem_range.mpr (by dsimp [k]; omega), by dsimp [k]; omega⟩
  have len : k + (N - k) = N := by dsimp [k]; omega
  simpa only [← List.map_append, ← List.range_add, len, List.singleton_append] using
    first.append tail

private theorem winding_subsequence (F : ℕ → Bool) (N d a b : ℕ) (sg : Bool) (hab : a < b)
    (hb : b < N) (ha' : ∀ t < d, F (t * N + a + 1) = sg)
    (hb' : ∀ t < d, F (t * N + b + 1) = !sg) :
    (List.replicate d [sg, !sg]).flatten.Sublist
      ((List.range (d * N)).map (fun j ↦ F (j + 1))) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have pre := ih (fun t ht ↦ ha' t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hb' t (Nat.lt_succ_of_lt ht))
    have last := ordered_pair hab hb (fun j ↦ F (d * N + j + 1))
    rw [ha' d (Nat.lt_succ_self _), hb' d (Nat.lt_succ_self _)] at last
    rw [Nat.succ_mul, List.range_add, List.map_append, List.map_map]
    have rep : List.replicate (d + 1) [sg, !sg] = List.replicate d [sg, !sg] ++ [[sg, !sg]] := by
      simpa using (List.replicate_add d 1 [sg, !sg])
    rw [rep, List.flatten_append]
    simpa only [List.flatten_singleton, Function.comp_def] using pre.append last

/-- A rim with one extra mark and `d` full windings contributes at least `2d` changes in its
exterior (backwards) direction. Two distinct fixed offsets with opposite signs suffice. -/
public theorem backwards_winding_changes (F : ℕ → Bool) (N d a b : ℕ) (sg : Bool) (ha : a < N)
    (hb : b < N) (hne : a ≠ b) (ha' : ∀ t < d, F (t * N + a + 1) = sg)
    (hb' : ∀ t < d, F (t * N + b + 1) = !sg) :
    2 * d ≤ cyclicChanges (((List.range (d * N + 1)).map F).reverse) := by
  have ordered (u v : ℕ) (z : Bool) (huv : u < v) (hv : v < N)
      (hu' : ∀ t < d, F (t * N + u + 1) = z) (hv' : ∀ t < d, F (t * N + v + 1) = !z) :
      2 * d ≤ cyclicChanges (((List.range (d * N + 1)).map F).reverse) := by
    have h := winding_subsequence F N d u v z huv hv hu' hv'
    have ext : (List.replicate d [z, !z]).flatten.Sublist ((List.range (d * N + 1)).map F) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      exact h.cons _
    apply changes_of_pairs (!z) d
    simpa [List.reverse_flatten] using ext.reverse
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact ordered a b sg lt hb ha' hb'
  · exact ordered b a (!sg) gt ha hb' (by simpa using ha')

end MathlibExt.GroupTheory.WiegoldNormalRank
