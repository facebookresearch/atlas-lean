/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.List.ToChunks

/-!
# Uniform chunks of a list

When a positive block size divides a list's length, all of its chunks are full.
Chunking recovers any partition of the list into blocks of that size.

Adapted from the Lean formalization of septet packing in 3GPP TS 23.038 §6.1.2.1.1.
-/

public section

universe u v

namespace List

private theorem sum_le_length_mul {k : Nat} :
    ∀ (L : List Nat), (∀ x ∈ L, x ≤ k) → L.sum ≤ L.length * k
  | [], _ => by simp
  | y :: L, h => by
    have hy := h y List.mem_cons_self
    have hL := sum_le_length_mul L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- If a positive size divides the list length, all chunks have that size. -/
theorem length_eq_of_mem_toChunks_of_dvd {α : Type u} {k : Nat} (hk : 0 < k) (l : List α)
    (hd : k ∣ l.length) : ∀ c ∈ l.toChunks k, c.length = k := by
  intro c hc
  have hle : ∀ d ∈ l.toChunks k, d.length ≤ k := List.length_le_of_mem_toChunks k l hk
  have hsum : ((l.toChunks k).map List.length).sum = l.length := by
    rw [← List.length_flatten, List.flatten_toChunks]
  have hcount : (l.toChunks k).length * k = l.length := by
    rw [List.length_toChunks k l hk]
    obtain ⟨m, hm⟩ := hd
    have hdiv : (l.length + k - 1) / k = m := by
      apply Nat.div_eq_of_lt_le
      · rw [hm, Nat.mul_comm]
        omega
      · rw [hm, Nat.succ_mul, Nat.mul_comm]
        omega
    rw [hdiv, hm, Nat.mul_comm]
  have key : ∀ (L : List Nat), (∀ x ∈ L, x ≤ k) → L.sum = L.length * k →
      ∀ x ∈ L, x = k := by
    intro L
    induction L with
    | nil =>
      intro _ _ x hx
      cases hx
    | cons y L ih =>
      intro hL hs x hx
      have hy : y ≤ k := hL y List.mem_cons_self
      have hLk : ∀ z ∈ L, z ≤ k := fun z hz => hL z (List.mem_cons_of_mem _ hz)
      have hsL : L.sum ≤ L.length * k := sum_le_length_mul L hLk
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul] at hs
      have hyk : y = k := by omega
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hyk
      · exact ih hLk (by omega) x hx
  exact key ((l.toChunks k).map List.length)
    (by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      exact hle d hd)
    (by rw [hsum, List.length_map, hcount]) c.length (List.mem_map_of_mem hc)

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
