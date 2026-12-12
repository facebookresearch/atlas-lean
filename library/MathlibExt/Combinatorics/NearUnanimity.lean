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
    have build :
        ∀ n : ℕ, ∀ I : Finset ι, I.card = n → k - 1 ≤ n →
          ∃ w ∈ C, ∀ i ∈ I, w i = v i := by
      intro n
      refine Nat.strong_induction_on n ?_
      intro n ih I hIn hlow
      by_cases hbase : n = k - 1
      · exact hlocal I (hIn.trans hbase)
      · have hkn : k ≤ n := by
          omega
        have hcard_sub :
            k ≤ Fintype.card {x // x ∈ I} := by
          simpa [hIn] using hkn
        let finIncl : Fin k ↪ Fin (Fintype.card {x // x ∈ I}) :=
          ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hcard_sub⟩,
            by
              intro a b hab
              apply Fin.ext
              exact
                congrArg
                  (fun z : Fin (Fintype.card {x // x ∈ I}) => z.val) hab⟩
        let e : Fin k ↪ {x // x ∈ I} :=
          ⟨fun j =>
              (Fintype.equivFin {x // x ∈ I}).symm (finIncl j),
            by
              intro a b hab
              apply finIncl.injective
              exact
                (Fintype.equivFin {x // x ∈ I}).symm.injective hab⟩
        have hrec :
            ∀ j : Fin k,
              ∃ w ∈ C, ∀ i ∈ I.erase (e j).1, w i = v i := by
          intro j
          have hcarderase : (I.erase (e j).1).card = n - 1 := by
            rw [Finset.card_erase_of_mem (e j).2, hIn]
          have hlt : n - 1 < n := by
            omega
          have hlowerase : k - 1 ≤ n - 1 := by
            omega
          exact ih (n - 1) hlt (I.erase (e j).1) hcarderase hlowerase
        let xs : Fin k → (ι → α) :=
          fun j => Classical.choose (hrec j)
        have hxsC : ∀ j : Fin k, xs j ∈ C := by
          intro j
          dsimp [xs]
          exact (Classical.choose_spec (hrec j)).1
        have hxs (j : Fin k) :
            ∀ i ∈ I.erase (e j).1, xs j i = v i := by
          dsimp [xs]
          exact (Classical.choose_spec (hrec j)).2
        refine
          ⟨(fun i => f (fun j => xs j i)), hclosed xs hxsC, ?_⟩
        intro i hiI
        refine hnu (fun j => xs j i) (v i) ?_
        intro p q hp hq
        have hep : (e p).1 = i := by
          by_contra hne
          exact hp (hxs p i (Finset.mem_erase.mpr ⟨Ne.symm hne, hiI⟩))
        have heq : (e q).1 = i := by
          by_contra hne
          exact hq (hxs q i (Finset.mem_erase.mpr ⟨Ne.symm hne, hiI⟩))
        apply e.injective
        apply Subtype.ext
        exact hep.trans heq.symm
    obtain ⟨w, hwC, hw⟩ :=
      build (Fintype.card ι) Finset.univ (by simp) hsize
    have hwv : w = v := by
      funext i
      exact hw i (by simp)
    rw [← hwv]
    exact hwC
