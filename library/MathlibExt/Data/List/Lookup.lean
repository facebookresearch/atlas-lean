/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

/-!
# Lookups in lists with distinct keys

`List.lookup` returns the value of the first entry with the given key. When the keys of a list
are distinct, every entry is the first one with its key, so looking up the key of an entry
returns that entry's value.
-/

@[expose] public section

universe u v

namespace List

/-- In a list of pairs with distinct keys, looking up the key of an entry returns the value of
that entry. -/
theorem lookup_eq_some_of_mem_of_nodup {α : Type u} {β : Type v} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {a : α} {b : β} (hl : (l.map Prod.fst).Nodup) (h : (a, b) ∈ l) :
    l.lookup a = some b := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨k, v⟩ := e
    simp only [map_cons, nodup_cons] at hl
    rcases mem_cons.1 h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · have hk : a ≠ k := fun hk => hl.1 (hk ▸ mem_map.2 ⟨(a, b), h, rfl⟩)
      simp only [lookup_cons, beq_eq_false_iff_ne.2 hk, ih hl.2 h]

end List
