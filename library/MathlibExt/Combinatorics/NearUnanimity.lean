/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin

/-!
# Sets closed under a near-unanimity operation (Baker–Pixley)

A `k`-ary operation `f` (`k ≥ 3`) is a *near-unanimity operation* if `f x = a` whenever all
arguments but at most one equal `a`. If `C ⊆ α^ι` is closed under `f` coordinatewise and
`k - 1 ≤ Fintype.card ι`, then membership
in `C` is determined by projections onto `(k - 1)`-element sets of coordinates: `v ∈ C` if and only
if every restriction of `v` to `k - 1` coordinates agrees with some element of `C`.

## Main declarations

* `mem_iff_forall_card_eq_exists_of_nearUnanimity`
-/

@[expose] public section

/-- **Baker–Pixley**: if `C ⊆ α^ι` is closed under a `k`-ary
near-unanimity operation (`k ≥ 3`) and `k - 1 ≤ Fintype.card ι`,
then `v ∈ C` if and only if on every set of `k - 1` coordinates
`v` agrees with some element of `C`. -/
theorem mem_iff_forall_card_eq_exists_of_nearUnanimity
    {ι α : Type*} [Fintype ι]
    {k : ℕ} (hk : 3 ≤ k)
    (f : (Fin k → α) → α)
    (hnu :
      ∀ (x : Fin k → α) (a : α),
        (∀ p q : Fin k, x p ≠ a → x q ≠ a → p = q) →
          f x = a)
    (C : Set (ι → α))
    (hclosed :
      ∀ xs : Fin k → (ι → α),
        (∀ j, xs j ∈ C) →
          (fun i => f (fun j => xs j i)) ∈ C)
    (v : ι → α)
    (hsize : k - 1 ≤ Fintype.card ι) :
    v ∈ C ↔
      ∀ I : Finset ι, I.card = k - 1 →
        ∃ w ∈ C, ∀ i ∈ I, w i = v i := by
  classical
  constructor
  · intro hv I hI
    exact ⟨v, hv, fun i hi => rfl⟩
  · intro hlocal
    have build : ∀ I : Finset ι, k - 1 ≤ I.card → ∃ w ∈ C, ∀ i ∈ I, w i = v i := by
      refine Finset.eraseInduction ?_
      intro I ih hI
      rcases hI.eq_or_lt with heq | hlt
      · exact hlocal I heq.symm
      have hkI : k ≤ I.card := by
        rw [← Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 3) hk)]
        exact hlt
      -- For each of k distinct coordinates, get a witness agreeing with v on the rest of I.
      let e : Fin k ↪ I := (Fin.castLEEmb hkI).trans I.equivFin.symm.toEmbedding
      have hrec (j : Fin k) : ∃ w ∈ C, ∀ i ∈ I.erase (e j).1, w i = v i := by
        apply ih _ (e j).2
        rw [Finset.card_erase_of_mem (e j).2]
        exact Nat.sub_le_sub_right hkI 1
      choose xs hxsC hxs using hrec
      refine ⟨_, hclosed xs hxsC, ?_⟩
      intro i hi
      refine hnu (fun j => xs j i) (v i) ?_
      have exceptional (j : Fin k) (hj : xs j i ≠ v i) : i = (e j).1 := by
        by_contra hne
        exact hj (hxs j i (Finset.mem_erase.mpr ⟨hne, hi⟩))
      intro p q hp hq
      exact e.injective (Subtype.ext ((exceptional p hp).symm.trans (exceptional q hq)))
    obtain ⟨w, hwC, hw⟩ := build Finset.univ hsize
    have hwv : w = v := by
      funext i
      exact hw i (by simp)
    rw [← hwv]
    exact hwC
