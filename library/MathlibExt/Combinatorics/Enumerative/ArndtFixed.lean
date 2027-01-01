/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Fixed lists for the Arndt maps
-/

namespace MetaMathlibExt.ArndtFixed

public theorem run_eq_pair {r t a b : ℕ} {ys xs : List ℕ}
    (hb : 0 < b) (ht : 1 < t) (hs : r + t = a + b) :
    List.replicate r 1 ++ t :: ys = a :: b :: xs ↔
      a = 1 ∧ r = 1 ∧ t = b ∧ ys = xs := by
  rcases r with _ | _ | r
  · simp only [List.replicate_zero, List.nil_append, List.cons.injEq]
    omega
  · simp [eq_comm]
  · simp only [List.replicate_succ, List.cons_append, List.cons.injEq]
    omega

@[expose] public def Pattern (parity : ℕ → Prop) (m : ℕ) (xs : List ℕ) : Prop :=
  ∀ (i : ℕ) (h : i < xs.length),
    if i % 2 = 0 then xs[i] = 1 else parity xs[i] ∧ m ≤ xs[i]

public theorem pattern_pair {parity : ℕ → Prop} {m : ℕ} (a b : ℕ) (xs : List ℕ) :
    Pattern parity m (a :: b :: xs) ↔ a = 1 ∧ parity b ∧ m ≤ b ∧ Pattern parity m xs := by
  have shift (i : ℕ) : i.succ.succ % 2 = i % 2 := by omega
  constructor
  · intro h
    have hb : parity b ∧ m ≤ b := h 1 (by simp)
    refine ⟨h 0 (by simp), hb.1, hb.2, fun i hi => ?_⟩
    have he : (a :: b :: xs)[i.succ.succ]'(by simpa using hi) = xs[i] := rfl
    simpa only [he, shift] using h i.succ.succ (by simpa using hi)
  · rintro ⟨ha, hp, hb, ht⟩ (_ | _ | i) hi
    · simpa using ha
    · simpa using And.intro hp hb
    · simpa only [List.getElem_cons_succ, shift] using ht i (by simpa using hi)

public abbrev fixedLists (f : List ℕ → List ℕ) (n : ℕ) : Finset (List ℕ) :=
  (Finset.univ.filter fun c : Composition n => f c.blocks = c.blocks).map
    ⟨Composition.blocks, fun _ _ => Composition.ext⟩

public theorem mem_fixedLists {f : List ℕ → List ℕ} {parity : ℕ → Prop} {m : ℕ} (hm : 0 < m)
    (hf : ∀ xs, (∀ a ∈ xs, 0 < a) → (f xs = xs ↔ Pattern parity m xs))
    {xs : List ℕ} {n : ℕ} : xs ∈ fixedLists f n ↔ xs.sum = n ∧ Pattern parity m xs := by
  simp only [fixedLists, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c.blocks_sum, (hf _ fun _ => c.blocks_pos).mp hc⟩
  · rintro ⟨hs, hp⟩
    have hpos : ∀ a ∈ xs, 0 < a := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have h := hp i hi
      split at h <;> omega
    exact ⟨⟨xs, fun h => hpos _ h, hs⟩, (hf xs hpos).mpr hp, rfl⟩

@[expose] public def increaseSecond : List ℕ ↪ List ℕ where
  toFun xs := xs.modify 1 (· + 2)
  inj' := by
    apply Function.LeftInverse.injective (g := fun xs : List ℕ => xs.modify 1 (· - 2))
    intro xs
    simp only [List.modify_modify_eq, Function.comp_def, Nat.add_sub_cancel]
    exact List.modify_id 1 xs

end MetaMathlibExt.ArndtFixed
