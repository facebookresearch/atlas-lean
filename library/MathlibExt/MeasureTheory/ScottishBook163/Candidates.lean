/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Selection
public import MathlibExt.MeasureTheory.ScottishBook163.SparseWindows

/-!
# Candidate gaps that avoid protected coordinates

Let `K` be a finite set of protected coordinates. If each of `s` rows contains at least
`s * (L + K.card + 1)` distinct marks, each row admits `L` nonempty half-open windows with
both endpoints in that row. All windows are pairwise disjoint and avoid `K`. The rows can be
ordered so every window ends no later than any window in a later row begins.

## References

* [M. Talagrand, *Maharam's problem* (§5, (5.4)–(5.8))][talagrand2006maharam]
-/

@[expose] public section

open Finset

namespace MathlibExt.MeasureTheory.Talagrand

private theorem clean_choices {L : ℕ} (K : Finset ℕ) (W : Fin (L + K.card) → Finset ℕ)
    (hd : Pairwise fun i j ↦ Disjoint (W i) (W j)) :
    ∃ e : Fin L ↪ Fin (L + K.card), ∀ l, Disjoint (W (e l)) K := by
  classical
  let S := univ.filter fun i ↦ Disjoint (W i) K
  let B := univ.filter fun i ↦ ¬ Disjoint (W i) K
  choose v hv hK using fun i : B ↦ Finset.not_disjoint_iff.mp (mem_filter.mp i.property).2
  let g (i : B) : K := ⟨v i, hK i⟩
  have hg : Function.Injective g := by
    intro i j h
    by_contra hne
    have h' : i.val ≠ j.val := fun e ↦ hne (Subtype.ext e)
    have he : v i = v j := congrArg Subtype.val h
    exact Finset.disjoint_left.mp (hd h') (hv i) (he.symm ▸ hv j)
  have hcard : B.card ≤ K.card := by simpa using Fintype.card_le_of_injective g hg
  have htotal := univ.card_filter_add_card_filter_not (fun i ↦ Disjoint (W i) K)
  change S.card + B.card = univ.card at htotal
  rw [card_univ, Fintype.card_fin] at htotal
  have hs : L ≤ S.card := by omega
  exact ⟨(S.orderEmbOfCardLe hs).toEmbedding, fun l ↦
    (mem_filter.mp (S.orderEmbOfCardLe_mem hs l)).2⟩

/-- Choose `L` candidate windows per row, with endpoints in that row's index set. The
permuted rows are ordered, all candidate windows are disjoint, and none meets `K`. -/
theorem candidate_windows {s L : ℕ} (K : Finset ℕ) (I : Fin s → Finset ℕ)
    (hs : ∀ i, s * (L + K.card + 1) ≤ (I i).card) :
    ∃ (σ : Equiv.Perm (Fin s)) (lo hi : Fin s × Fin L → ℕ),
      (∀ b, lo b ∈ I (σ b.1) ∧ hi b ∈ I (σ b.1) ∧ lo b < hi b) ∧
      (∀ b c, b.1 < c.1 → hi b ≤ lo c) ∧
      (Pairwise fun b c ↦ Disjoint (Ioc (lo b) (hi b)) (Ioc (lo c) (hi c))) ∧
      ∀ b, Disjoint (Ioc (lo b) (hi b)) K := by
  classical
  let t := L + K.card
  let row (i : Fin s) := (I i).orderEmbOfCardLe (hs i)
  obtain ⟨σ, J, hJ, hsep⟩ := BooleanSubmeasure.select_from_rows (t + 1) (by omega) s row
  have hmem (i : Fin s) (k : Fin (t + 1)) : J i k ∈ I (σ i) := by
    obtain ⟨k', hk'⟩ := hJ i k
    exact hk' ▸ (I _).orderEmbOfCardLe_mem _ k'
  let gap (i : Fin s) (j : Fin t) := Ioc (J i j.castSucc) (J i j.succ)
  have hgap (i : Fin s) : Pairwise fun j k ↦ Disjoint (gap i j) (gap i k) := by
    have ord (j k : Fin t) (h : j < k) : Disjoint (gap i j) (gap i k) :=
      Finset.Ioc_disjoint_Ioc_of_le ((J i).monotone (show j.succ ≤ k.castSucc from h))
    exact fun j k h ↦ h.lt_or_gt.elim (ord j k) (fun h' ↦ (ord k j h').symm)
  choose e he using fun i ↦ clean_choices (L := L) K (gap i) (hgap i)
  let lo (b : Fin s × Fin L) := J b.1 (e b.1 b.2).castSucc
  let hi (b : Fin s × Fin L) := J b.1 (e b.1 b.2).succ
  have hord (b c : Fin s × Fin L) (h : b.1 < c.1) : hi b ≤ lo c := (hsep _ _ h _ _).le
  refine ⟨σ, lo, hi, fun _ ↦ ⟨hmem _ _, hmem _ _, (J _).strictMono Fin.castSucc_lt_succ⟩,
    hord, ?_, fun b ↦ he _ _⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  rcases lt_trichotomy i i' with hij | rfl | hji
  · exact Finset.Ioc_disjoint_Ioc_of_le (hord _ _ hij)
  · exact hgap i ((e i).injective.ne (fun hj ↦ h (Prod.ext rfl hj)))
  · exact (Finset.Ioc_disjoint_Ioc_of_le (hord _ _ hji)).symm

end MathlibExt.MeasureTheory.Talagrand
