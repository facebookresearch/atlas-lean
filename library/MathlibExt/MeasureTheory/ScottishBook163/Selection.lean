/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Roberts's ordered block selection lemma

If each of `s` rows contains at least `s * t` distinct marks in a linear order, one can select
`t` marks per row and permute the rows so every selected mark precedes those in later rows.

## References

* [M. Talagrand, *Maharam's problem* (§2, Lemma 2.3)][talagrand2006maharam]
-/

@[expose] public section

namespace MathlibExt.MeasureTheory.BooleanSubmeasure

/-- Select increasing blocks directly from ordered rows, retaining a parametrization of each
block by `Fin t`. -/
theorem select_from_rows {α : Type*} [LinearOrder α] (t : ℕ) (ht : 0 < t) (s : ℕ)
    (row : Fin s → Fin (s * t) ↪o α) :
    ∃ (σ : Equiv.Perm (Fin s)) (J : Fin s → Fin t ↪o α),
      (∀ i k, J i k ∈ Set.range (row (σ i))) ∧
        ∀ i j, i < j → ∀ k l, J i k < J j l := by
  classical
  induction s with
  | zero => exact ⟨Equiv.refl _, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ s ih =>
    let front := Fin.castLEOrderEmb (show t ≤ (s + 1) * t by rw [Nat.succ_mul]; omega)
    let tail : Fin (s * t) ↪o Fin ((s + 1) * t) := OrderEmbedding.ofStrictMono
      (fun i : Fin (s * t) ↦ (⟨t + i.val, by rw [Nat.succ_mul]; omega⟩ : Fin ((s + 1) * t)))
      (fun _ _ h ↦ Nat.add_lt_add_left h t)
    let last : Fin t := ⟨t - 1, by omega⟩
    obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ (fun i ↦ row i (front last))
      Finset.univ_nonempty
    let rest (i : Fin s) := tail.trans (row (Equiv.swap 0 p i.succ))
    obtain ⟨τ, blocks, hmem, hord⟩ := ih rest
    let first := front.trans (row p)
    refine ⟨Equiv.Perm.decomposeFin.symm (p, τ), Fin.cons first blocks, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j k ↦ ?_) i
      · intro k
        exact ⟨front k, by simp [first]⟩
      · obtain ⟨u, hu⟩ := hmem j k
        exact ⟨tail u, by simpa [rest] using hu⟩
    · intro i j
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
      · simp
      · intro _ k l
        obtain ⟨u, hu⟩ := hmem j l
        change first k < blocks j l
        rw [← hu]
        have hk' : k ≤ last := Nat.le_pred_of_lt k.isLt
        refine ((row p).monotone (front.monotone hk')).trans_lt ?_
        refine (hp _ (Finset.mem_univ _)).trans_lt ((row _).strictMono ?_)
        change t - 1 < t + u.val
        omega
      · simp
      · intro h k l
        exact hord i j (Fin.succ_lt_succ_iff.mp h) k l

/-- From `s` finite sets of at least `s * t` marks each, select `t` marks from each set so
that after a permutation the blocks are strictly separated. -/
theorem select_separated_blocks {α : Type*} [LinearOrder α] {s t : ℕ} (I : Fin s → Finset α)
    (hcard : ∀ i, s * t ≤ (I i).card) :
    ∃ (σ : Equiv.Perm (Fin s)) (J : Fin s → Finset α),
      (∀ i, J i ⊆ I (σ i) ∧ (J i).card = t) ∧
      ∀ i j, i < j → ∀ x ∈ J i, ∀ y ∈ J j, x < y := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨Equiv.refl _, fun _ ↦ ∅, by simp⟩
  let row (i : Fin s) := (I i).orderEmbOfCardLe (hcard i)
  obtain ⟨σ, b, hb, hsep⟩ := select_from_rows t ht s row
  refine ⟨σ, fun i ↦ Finset.univ.map (b i).toEmbedding, fun i ↦ ⟨?_, by simp⟩, ?_⟩
  · intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨l, he⟩ := hb i k
    exact he ▸ (I (σ i)).orderEmbOfCardLe_mem (hcard (σ i)) l
  · intro i j hij x hx y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hy
    exact hsep i j hij k l

end MathlibExt.MeasureTheory.BooleanSubmeasure
