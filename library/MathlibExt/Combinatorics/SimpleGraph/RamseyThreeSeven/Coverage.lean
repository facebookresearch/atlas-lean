/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Checker

/-!
A neighborhood extension certificate partitions the first-row choices and records a checked
relabeling for every surviving leaf.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate

/-- Precomputed row profiles and initial capacity masks, checked against the core. -/
public structure Prepared (r : Array Nat) (k lo d : Nat) where
  rows : List OptionRow
  seed : Array Nat
  rows_eq : options (tests r k) lo = rows
  seed_eq : ∀ j : Fin (d + 1), slackMask (tests r k) k [] j = seed[j.val]?.getD 0

/-- Check only the first rows in `keys`; the subtrees use their own leaf table. -/
@[expose] public def part {r : Array Nat} {k lo d : Nat} (p : Prepared r k lo d)
    (room : Nat) (cs : List (Array Nat)) (keys : List Nat) (es : List Entry) :=
  let cap := fun j => p.seed[j]?.getD 0
  let keep := live p.rows lo d 0 room cap
  keep.all fun a => !keys.contains a.code ||
    visit (covered r cs es) lo d keep a.code (room - a.size) [a.code] (extendSlack cap a.miss)

/-- The first rows covered by a certificate and the relabelings of its completed graphs. -/
public structure Part {r : Array Nat} {k lo d : Nat} (p : Prepared r k lo d)
    (room : Nat) (cs : List (Array Nat)) where
  keys : List Nat
  entries : List Entry
  valid : part p room cs keys entries = true

private lemma visit_cap_congr (post : List Nat → Bool) (lo d : Nat) (opts : List OptionRow)
    (lb room : Nat) (taken : List Nat) (a b : Nat → Nat) (h : ∀ j < d, a j = b j) :
    visit post lo d opts lb room taken a = visit post lo d opts lb room taken b := by
  induction d generalizing opts lb room taken a b with
  | zero => rfl
  | succ d ih =>
    have hl : live opts lo d lb room a = live opts lo d lb room b := by
      simp only [live, h 0 (Nat.zero_lt_succ d)]
    simp only [visit, hl]
    congr 1
    funext z
    apply ih
    intro j hj
    simp only [extendSlack, h j (by omega), h (j + 1) (by omega)]

private lemma visit_mono {f g : List Nat → Bool} (hf : ∀ xs, f xs = true → g xs = true)
    (lo d : Nat) (opts : List OptionRow) (lb room : Nat) (taken : List Nat) (cap : Nat → Nat)
    (hh : visit f lo d opts lb room taken cap = true) :
    visit g lo d opts lb room taken cap = true := by
  induction d generalizing opts lb room taken cap with
  | zero => exact hf _ hh
  | succ d ih => exact List.all_eq_true.mpr fun a ha => ih _ _ _ _ _ (List.all_eq_true.mp hh a ha)

/-- A list of relabelings together with coverage of every admissible choice of rows. -/
public structure Table (r : Array Nat) (k d lo room : Nat) (cs : List (Array Nat)) where
  entries : List Entry
  valid : check r k d lo room (covered r cs entries) = true

/-- Assemble checked tables from their first-row partitions. -/
public def Table.ofParts {r : Array Nat} {k lo d : Nat} (p : Prepared r k lo d)
    {room : Nat} {cs : List (Array Nat)} (ps : List (Part p room cs))
    (allKeys : p.rows.all (fun a => ps.any (fun t => t.keys.contains a.code)) = true) :
    Table r k (d + 1) lo room cs := by
  refine ⟨ps.flatMap (·.entries), ?_⟩
  change visit _ lo (d + 1) (options (tests r k) lo) 0 room [] (slackMask (tests r k) k []) = true
  rw [p.rows_eq, visit_cap_congr _ _ _ _ _ _ _ _ (fun j => p.seed[j]?.getD 0)
    (fun j hj => p.seed_eq ⟨j,hj⟩)]
  apply List.all_eq_true.mpr
  intro a ha
  have ha' := (List.mem_filter.mp ha).1
  obtain ⟨t, ht, hk⟩ := List.any_eq_true.mp (List.all_eq_true.mp allKeys a ha')
  have hs := List.all_eq_true.mp t.valid a ha
  simp only [hk, Bool.not_true, Bool.false_or] at hs
  apply visit_mono (f := covered r cs t.entries) _ _ _ _ _ _ _ _ hs
  intro xs hxs
  obtain ⟨e, he, h⟩ := List.any_eq_true.mp hxs
  exact List.any_eq_true.mpr ⟨e, List.mem_flatMap.mpr ⟨t, ht, he⟩, h⟩

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
