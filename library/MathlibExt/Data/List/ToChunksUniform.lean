/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.List.ToChunks
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Uniform chunks of a list

When a positive block size divides a list's length, all of its chunks are full.
Chunking recovers any partition of the list into blocks of that size.

Adapted from the Lean formalization of septet packing in 3GPP TS 23.038 §6.1.2.1.1.
-/

public section

universe u v

namespace List

/-- If a positive size divides the list length, all chunks have that size. -/
theorem length_eq_of_mem_toChunks_of_dvd {α : Type u} {k : Nat} (hk : 0 < k) (l : List α)
    (hd : k ∣ l.length) : ∀ c ∈ l.toChunks k, c.length = k := by
  intro c hc
  have hle := length_le_of_mem_toChunks k l hk
  refine (hle c hc).antisymm (Nat.not_lt.mp fun hlt => ?_)
  have h := sum_lt_sum length (fun _ => k) hle ⟨c, hc, hlt⟩
  obtain ⟨m, hm⟩ := hd
  rw [← length_flatten, flatten_toChunks, map_const', sum_replicate_nat, length_toChunks k l hk, hm,
    Nat.add_sub_assoc hk, Nat.mul_add_div hk, Nat.div_eq_of_lt (Nat.sub_one_lt_of_lt hk),
    Nat.mul_comm k] at h
  exact Nat.lt_irrefl _ h

/-- Lists of blocks of the same positive size are equal if their flattenings agree. -/
theorem eq_of_flatten_eq_of_length_eq {α : Type u} {k : Nat} (hk : 0 < k) :
    ∀ (A B : List (List α)), (∀ c ∈ A, c.length = k) → (∀ c ∈ B, c.length = k) →
      A.flatten = B.flatten → A = B
  | [], [], _, _, _ => rfl
  | [], b :: B, _, hB, h => by
    have hlen := congrArg List.length h
    simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append,
      hB b List.mem_cons_self] at hlen
    omega
  | a :: A, [], hA, _, h => by
    have hlen := congrArg List.length h
    simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append,
      hA a List.mem_cons_self] at hlen
    omega
  | a :: A, b :: B, hA, hB, h => by
    simp only [List.flatten_cons] at h
    obtain ⟨rfl, ht⟩ := List.append_inj h (by rw [hA a List.mem_cons_self, hB b List.mem_cons_self])
    rw [eq_of_flatten_eq_of_length_eq hk A B (fun c hc => hA c (List.mem_cons_of_mem _ hc))
      (fun c hc => hB c (List.mem_cons_of_mem _ hc)) ht]

/-- A flat map of constant-length blocks has length equal to block size times input length. -/
theorem length_flatMap_of_const_length {α : Type u} {β : Type v} {k : Nat} (g : β → List α) :
    ∀ (L : List β), (∀ x ∈ L, (g x).length = k) → (L.flatMap g).length = k * L.length
  | [], _ => by simp
  | x :: L, hg => by
    simp only [List.flatMap_cons, List.length_append, hg x List.mem_cons_self,
      length_flatMap_of_const_length g L (fun y hy => hg y (List.mem_cons_of_mem _ hy)),
      List.length_cons, Nat.mul_succ]
    omega

/-- Chunking a flat map of blocks of positive size recovers those blocks. -/
theorem toChunks_flatMap_of_const_length {α : Type u} {β : Type v} {k : Nat} (hk : 0 < k)
    (g : β → List α) (L : List β) (hg : ∀ x ∈ L, (g x).length = k) :
    (L.flatMap g).toChunks k = L.map g := by
  apply eq_of_flatten_eq_of_length_eq hk
  · apply length_eq_of_mem_toChunks_of_dvd hk
    rw [length_flatMap_of_const_length g L hg]
    exact ⟨_, rfl⟩
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    exact hg x hx
  · rw [List.flatten_toChunks, List.flatMap_def]

end List
