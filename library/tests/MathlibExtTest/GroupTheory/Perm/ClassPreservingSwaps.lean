/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.Perm.ClassPreservingSwaps

open Equiv Equiv.Perm MetaMathlibExt ClassPreservingSwaps

-- Jiří Lebl, Basic Analysis II, v6.3, §8.2, Exercise 8.2.7(a,b), p. 32, https://www.jirka.org/ra/.
-- A swap word sorts σ by multiplying it on the left. Reversing the operation builds σ.
example {n : ℕ} (σ : Perm (Fin n)) : ∃ l : List (Perm (Fin n)), l.prod * σ = 1 ∧
    ∀ τ ∈ l, τ.IsSwap := by
  obtain ⟨l, hp, _, ha⟩ := (lengths_iff (⊤ : Setoid (Fin n)) σ⁻¹
    (Fintype.card (Fin n) - cycleQuotientCount σ⁻¹)).mpr
      ⟨fun _ => trivial, 0, by simp, Or.inl rfl⟩
  refine ⟨l, by rw [hp, inv_mul_cancel], fun τ ht => ?_⟩
  obtain ⟨a, b, hab, _, rfl⟩ := ha τ ht; exact ⟨a, b, hab, rfl⟩

-- In (8.4) every pair i < j contributes +1 exactly when σ i < σ j and −1 otherwise.
-- This same product gives the parity of every transposition factorization, not just a shortest one.
example {n : ℕ} (l : List (Perm (Fin n))) (hl : ∀ τ ∈ l, τ.IsSwap) :
    let σ := l.prod
    let s := ∏ i, ∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℤˣ) else -1)
    (s = 1 ↔ Even l.length) ∧ (s = -1 ↔ Odd l.length) := by
  dsimp only; rw [← sign_eq_prod_prod_Ioi, sign_prod_list_swap hl]
  exact ⟨neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1),
    neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ℤˣ) ≠ 1)⟩

-- Undoing a swap costs two factors and splits exactly once: the result is the identity.
example (x y : Fin 3) (hne : x ≠ y) : splitCount [swap x y, swap x y] = 1 := by
  have h := length_balance [swap x y, swap x y] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨x, y, hne, rfl⟩, ⟨x, y, hne, rfl⟩⟩)
  simp [cycleQuotientCount_one] at h; omega

-- Nothing in a shortest word can use a fixed point as temporary storage.
example (l : List (Perm (Fin 4))) (hl : ∀ τ ∈ l, τ.IsSwap)
    (hmin : l.length = Fintype.card (Fin 4) - cycleQuotientCount l.prod) (hf : l.prod 3 = 3) :
    ∀ τ ∈ l, τ 3 = 3 := fun τ ht => ((shortest_stays l hl hmin τ ht 3).eq_of_left hf).symm

-- The two classes {0,1} and {2,3} allow padding the identity by two pairs of swaps, but no
-- number of allowed swaps can move 1 to 2. The number of cycles and parity alone do not suffice.
example : let r := Setoid.ker (fun i : Fin 4 => i.val / 2)
    let possible (σ : Perm (Fin 4)) (m : ℕ) := ∃ l : List (Perm (Fin 4)), l.prod = σ ∧
      l.length = m ∧ ∀ τ ∈ l, ∃ a b, a ≠ b ∧ r a b ∧ τ = swap a b
    possible 1 4 ∧ ∀ m, ¬ possible (swap 1 2) m := by
  intro r possible
  constructor
  · apply (lengths_iff r 1 4).mpr
    exact ⟨fun x => r.refl' x, 2, by simp [cycleQuotientCount_one], Or.inr ⟨0, 1, by decide, rfl⟩⟩
  · intro m h
    have hf := ((lengths_iff r (swap 1 2) m).mp h).1 1
    rw [swap_apply_left] at hf
    exact (by decide : ¬ (1 : ℕ) / 2 = 2 / 2) hf

-- Even padding fails when every class is a singleton, although there are two points.
example : ¬ ∃ l : List (Perm (Fin 2)), l.prod = 1 ∧ l.length = 2 ∧
    ∀ τ ∈ l, ∃ a b, a ≠ b ∧ (⊥ : Setoid (Fin 2)) a b ∧ τ = swap a b := by
  intro h; obtain ⟨_, k, hk, hz | ⟨a, b, hab, he⟩⟩ := (lengths_iff ⊥ 1 2).mp h
  · simp [hz, cycleQuotientCount_one] at hk
  · exact hab he
