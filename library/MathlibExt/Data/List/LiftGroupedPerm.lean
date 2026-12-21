/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Perm.Basic

/-!
# Lifting a regrouping of values to their original occurrences

If a list of groups flattens to a permutation of the values of a labeled list, assign
the *labels* themselves to the same groups. Equal values cause no ambiguity in the
existence statement: a matched occurrence is removed before processing the rest. Empty
groups are retained and there is no injectivity assumption on the label-to-value map.
-/

public section
namespace List
variable {α β : Type*}

private theorem lift_flat (f : α → β) (vs : List β) (ids : List α) (p : vs.Perm (ids.map f)) :
    ∃ out : List α, out.Perm ids ∧ out.map f = vs := by
  induction vs generalizing ids with
  | nil =>
    have eq := p.length_eq; simp only [length_nil,length_map] at eq
    obtain rfl := length_eq_zero_iff.mp eq.symm; exact ⟨[],.nil,rfl⟩
  | cons v l ih =>
    obtain ⟨i,m,rfl⟩ := mem_map.mp (p.mem_iff.mp (mem_cons_self ..))
    obtain ⟨a,b,rfl⟩ := append_of_mem m
    have split : (a ++ i::b).Perm (i::(a++b)) := perm_middle
    have rest : l.Perm ((a++b).map f) := (p.trans (split.map f)).cons_inv
    obtain ⟨q,perm,eq⟩ := ih _ rest
    exact ⟨i::q,(perm.cons i).trans split.symm,by simp [eq]⟩

private theorem segment (f : α → β) (groups : List (List β)) (l : List α)
    (h : l.map f = groups.flatten) :
    ∃ out : List (List α), out.flatten = l ∧ out.map (List.map f) = groups := by
  induction groups generalizing l with
  | nil => obtain rfl := map_eq_nil_iff.mp h; exact ⟨[],rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨front,back,rfl,eq,rest⟩ := map_eq_append_iff.mp h
    obtain ⟨out,flat,groups⟩ := ih back rest; exact ⟨front::out,by simp [flat],by simp [eq,groups]⟩

/-- **Regrouped values can be relabeled by the original occurrences.** If `groups.flatten` is a
permutation of `ids.map f`, then some `out : List (List α)` satisfies
`out.map (List.map f) = groups`, and `out.flatten` is a permutation of `ids`.

Source: lifting permutations and splitting a list at prescribed group lengths, proved here. -/
theorem lift_grouped_perm (f : α → β) (ids : List α) (groups : List (List β))
    (h : groups.flatten.Perm (ids.map f)) :
    ∃ out : List (List α), out.flatten.Perm ids ∧ out.map (List.map f) = groups := by
  obtain ⟨l,perm,eq⟩ := lift_flat f _ _ h
  obtain ⟨out,flat,same⟩ := segment f groups l eq; exact ⟨out,flat ▸ perm,same⟩

end List
