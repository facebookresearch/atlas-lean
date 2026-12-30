/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Defs
import MathlibExt.Algebra.SemigroupIdentities.Internal.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Set.Finite.Lattice

/-!
# From identities in few letters to a finite basis

The identities of a nonempty finite semigroup in any fixed finite alphabet follow from finitely many
of its identities between nonempty words.
-/

public section

namespace MathlibExt.Algebra.SemigroupIdentities

variable {S : Type} [Semigroup S]

namespace Internal

-- The value of a word in the letters `0, …, N - 1` as a function of the values of these letters;
-- letters from `N` on are read as `1`.
private def val (S : Type) [Semigroup S] (N : ℕ) (w : List ℕ) : (Fin N → S) → WithOne S := fun y =>
  (w.map fun i => if h : i < N then (y ⟨i, h⟩ : WithOne S) else 1).prod

private theorem val_append (N : ℕ) (u v : List ℕ) (y : Fin N → S) :
    val S N (u ++ v) y = val S N u y * val S N v y := by
  simp [val]

private theorem ev_eq_val {N : ℕ} (x : ℕ → S) {w : List ℕ} (hw : ∀ i ∈ w, i < N) :
    ev x w = val S N w fun i => x i := by
  unfold ev val
  congr 1
  exact List.map_congr_left fun i hi => by simp [hw i hi]

private theorem sat_of_val_eq {N : ℕ} {u v : List ℕ} (hu : ∀ i ∈ u, i < N) (hv : ∀ i ∈ v, i < N)
    (h : val S N u = val S N v) : Sat S u v := fun x => by
  rw [ev_eq_val x hu, ev_eq_val x hv, h]

private theorem val_eq_of_sat {N : ℕ} {u v : List ℕ} (hu : ∀ i ∈ u, i < N) (hv : ∀ i ∈ v, i < N)
    (h : Sat S u v) : val S N u = val S N v := by
  funext y
  by_cases hN : 0 < N
  · have := h fun i => y ⟨min i (N - 1), by omega⟩
    rw [ev_eq_val _ hu, ev_eq_val _ hv] at this
    have hy : (fun i : Fin N => y ⟨min i (N - 1), by omega⟩) = y := by
      funext i
      congr 1
      ext
      simp only
      omega
    rwa [hy] at this
  · have h1 : u = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => hN (by have := hu i hi; omega)
    have h2 : v = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => hN (by have := hv i hi; omega)
    rw [h1, h2]

end Internal

open Internal

/-- The identities of a nonempty finite semigroup in the letters `0, …, N - 1` follow from finitely
many identities of it between nonempty words. -/
theorem exists_finite_basis_of_letters [Finite S] [Nonempty S] (N : ℕ) :
    ∃ B : Set (List ℕ × List ℕ), B.Finite ∧
      (∀ e ∈ B, e.1 ≠ [] ∧ e.2 ≠ [] ∧ Sat S e.1 e.2) ∧
      ∀ (T : Type) [Semigroup T], (∀ e ∈ B, Sat T e.1 e.2) → Follows N S T := by
  classical
  have : Finite (WithOne S) := inferInstanceAs (Finite (Option S))
  -- the values of nonempty words in the first `N` letters, with chosen words
  let W : Set (List ℕ) := {w | w ≠ [] ∧ ∀ i ∈ w, i < N}
  have hrep : ∀ f : (Fin N → S) → WithOne S, ∃ r : List ℕ,
      (∃ w ∈ W, val S N w = f) → r ∈ W ∧ val S N r = f := by
    intro f
    by_cases h : ∃ w ∈ W, val S N w = f
    · obtain ⟨w, hw, hf⟩ := h
      exact ⟨w, fun _ => ⟨hw, hf⟩⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose rep rep_spec using hrep
  have hrepW : ∀ w ∈ W, rep (val S N w) ∈ W := fun w hw => (rep_spec _ ⟨w, hw, rfl⟩).1
  have hrepV : ∀ w ∈ W, val S N (rep (val S N w)) = val S N w :=
    fun w hw => (rep_spec _ ⟨w, hw, rfl⟩).2
  have hWa : ∀ u ∈ W, ∀ i < N, u ++ [i] ∈ W := by
    rintro u ⟨h1, h2⟩ i hi
    refine ⟨by simp, fun j hj => ?_⟩
    rcases List.mem_append.1 hj with hj | hj
    · exact h2 j hj
    · rw [List.mem_singleton.1 hj]; exact hi
  have hWs : ∀ i < N, [i] ∈ W := fun i hi => ⟨by simp, fun j hj => by
    rw [List.mem_singleton.1 hj]; exact hi⟩
  let B₁ : Set (List ℕ × List ℕ) := (fun i => ([i], rep (val S N [i]))) '' {i | i < N}
  let B₂ : Set (List ℕ × List ℕ) := (fun p : ((Fin N → S) → WithOne S) × ℕ =>
    (rep p.1 ++ [p.2], rep (val S N (rep p.1 ++ [p.2])))) ''
      ((val S N '' W) ×ˢ {i | i < N})
  refine ⟨B₁ ∪ B₂, ?_, ?_, ?_⟩
  · have hfin : {i | i < N}.Finite := Set.finite_lt_nat N
    exact (hfin.image _).union (((Set.toFinite (val S N '' W)).prod hfin).image _)
  · rintro e (⟨i, hi, rfl⟩ | ⟨⟨f, i⟩, ⟨⟨w, hw, rfl⟩, hi⟩, rfl⟩)
    · have h1 := hrepW _ (hWs i hi)
      exact ⟨by simp, h1.1, sat_of_val_eq (hWs i hi).2 h1.2 (hrepV _ (hWs i hi)).symm⟩
    · have h1 := hWa _ (hrepW w hw) i hi
      have h2 := hrepW _ h1
      exact ⟨h1.1, h2.1, sat_of_val_eq h1.2 h2.2 (hrepV _ h1).symm⟩
  · intro T _ hT
    have key : ∀ w ∈ W, Sat T w (rep (val S N w)) := by
      intro w
      induction w using List.reverseRecOn with
      | nil => exact fun h => absurd rfl h.1
      | append_singleton w i ih =>
        intro hw
        have hi : i < N := hw.2 i (by simp)
        by_cases hw0 : w = []
        · subst hw0
          exact hT _ (Or.inl ⟨i, hi, rfl⟩)
        · have hw' : w ∈ W := ⟨hw0, fun j hj => hw.2 j (by simp [hj])⟩
          have h1 : Sat T (w ++ [i]) (rep (val S N w) ++ [i]) := fun x => by
            rw [ev_append, ev_append, ih hw' x]
          have h2 := hT _ (Or.inr ⟨(val S N w, i), ⟨⟨w, hw', rfl⟩, hi⟩, rfl⟩)
          have h3 : val S N (rep (val S N w) ++ [i]) = val S N (w ++ [i]) := by
            funext y
            rw [val_append, val_append, hrepV w hw']
          simp only [h3] at h2
          exact Sat.trans h1 h2
    intro u v hu hv huv
    by_cases hu0 : u = []
    · rw [(Sat.nil_iff huv).1 hu0, hu0]
      exact fun _ => rfl
    · have h1 := key u ⟨hu0, hu⟩
      have h2 := key v ⟨fun hv0 => hu0 ((Sat.nil_iff huv).2 hv0), hv⟩
      rw [val_eq_of_sat hu hv huv] at h1
      exact Sat.trans h1 (Sat.symm h2)

end MathlibExt.Algebra.SemigroupIdentities
