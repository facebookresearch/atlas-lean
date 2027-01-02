/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShufflePosition

@[expose] public section

noncomputable section

namespace AlgebraicTopology.EilenbergZilber

namespace Shuffle

variable {p q : ℕ}

private def inversionPairs (s : Shuffle p q) :
    Finset (Σ _j : Fin (p + q), Fin (p + q)) :=
  Finset.univ.sigma fun i =>
    Finset.univ.filter fun j => j < i ∧ s.perm i < s.perm j

private def inversionNumber (s : Shuffle p q) : ℕ :=
  ∑ i : Fin (p + q),
    (Finset.univ.filter fun j => j < i ∧ s.perm i < s.perm j).card

private theorem card_inversionPairs (s : Shuffle p q) :
    (inversionPairs s).card = inversionNumber s := by
  unfold inversionPairs inversionNumber
  simp only [Finset.card_sigma]

private theorem inversion_sources (s : Shuffle p q) {a b : Fin (p + q)}
    (hlt : b < a) (hrev : s.perm a < s.perm b) :
    ∃ i : Fin p, ∃ j : Fin q, b = Fin.castAdd q i ∧ a = Fin.natAdd p j := by
  obtain ⟨hL, hR⟩ := s.isShuffle
  obtain ⟨x, rfl⟩ :=
    (_root_.finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)).surjective a
  obtain ⟨y, rfl⟩ :=
    (_root_.finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)).surjective b
  rcases x with i | j
  · rcases y with i' | j'
    · exfalso
      change Fin.castAdd q i' < Fin.castAdd q i at hlt
      have hval : (Fin.castAdd q i').val < (Fin.castAdd q i).val := hlt
      simp only [Fin.val_castAdd] at hval
      have hlt' : i' < i := hval
      change s.perm (Fin.castAdd q i) < s.perm (Fin.castAdd q i') at hrev
      have hperm := hL hlt'
      exact lt_irrefl _ (lt_trans hperm hrev)
    · exfalso
      change Fin.natAdd p j' < Fin.castAdd q i at hlt
      have hval : (Fin.natAdd p j').val < (Fin.castAdd q i).val := hlt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
  · rcases y with i' | j'
    · exact ⟨i', j, rfl, rfl⟩
    · exfalso
      change Fin.natAdd p j' < Fin.natAdd p j at hlt
      have hval : (Fin.natAdd p j').val < (Fin.natAdd p j).val := hlt
      simp only [Fin.val_natAdd] at hval
      have hlt' : j' < j := by omega
      change s.perm (Fin.natAdd p j) < s.perm (Fin.natAdd p j') at hrev
      have hperm := hR hlt'
      exact lt_irrefl _ (lt_trans hperm hrev)

def crossingNumber (s : Shuffle p q) : ℕ :=
  (((↑s.leftPositions : Finset (Fin (p + q))) ×ˢ
      (↑s.rightPositions : Finset (Fin (p + q)))).filter
    fun ij => ij.2 < ij.1).card

private theorem inversionNumber_eq_crossingNumber (s : Shuffle p q) :
    inversionNumber s = crossingNumber s := by
  rw [← card_inversionPairs]
  unfold crossingNumber
  apply Finset.card_bij (fun x _ => (s.perm x.2, s.perm x.1))
  · intro x hx
    obtain ⟨i, j⟩ := x
    simp only [inversionPairs, Finset.mem_sigma, Finset.mem_univ,
      Finset.mem_filter, true_and] at hx
    obtain ⟨hlt, hrev⟩ := hx
    obtain ⟨i₀, j₀, hb, ha⟩ := inversion_sources s hlt hrev
    simp only [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · apply Set.powersetCard.mem_coe_iff.mpr
      rw [mem_leftPositions_iff]
      exact ⟨i₀, by rw [← hb]⟩
    · apply Set.powersetCard.mem_coe_iff.mpr
      rw [mem_rightPositions_iff]
      exact ⟨j₀, by rw [← ha]⟩
    · show s.perm i < s.perm j
      exact hrev
  · intro a₁ _ha₁ a₂ _ha₂ h
    obtain ⟨i₁, j₁⟩ := a₁
    obtain ⟨i₂, j₂⟩ := a₂
    have h1 : s.perm j₁ = s.perm j₂ := congrArg Prod.fst h
    have h2 : s.perm i₁ = s.perm i₂ := congrArg Prod.snd h
    have hj : j₁ = j₂ := s.perm.injective h1
    have hi : i₁ = i₂ := s.perm.injective h2
    subst hj
    subst hi
    rfl
  · intro b hb
    simp only [Finset.mem_filter] at hb
    obtain ⟨hmem, hlt⟩ := hb
    obtain ⟨ha_mem, hb_mem⟩ := Finset.mem_product.mp hmem
    have ha' : b.1 ∈ s.leftPositions :=
      Set.powersetCard.mem_coe_iff.mp ha_mem
    have hb' : b.2 ∈ s.rightPositions :=
      Set.powersetCard.mem_coe_iff.mp hb_mem
    rw [mem_leftPositions_iff] at ha'
    rw [mem_rightPositions_iff] at hb'
    obtain ⟨i, hi⟩ := ha'
    obtain ⟨j, hj⟩ := hb'
    refine ⟨⟨Fin.natAdd p j, Fin.castAdd q i⟩, ?_, ?_⟩
    · simp only [inversionPairs, Finset.mem_sigma, Finset.mem_univ,
        Finset.mem_filter, true_and]
      refine ⟨?_, ?_⟩
      · show Fin.castAdd q i < Fin.natAdd p j
        have hval : (Fin.castAdd q i).val < (Fin.natAdd p j).val := by
          simp only [Fin.val_castAdd, Fin.val_natAdd]
          omega
        exact hval
      · show s.perm (Fin.natAdd p j) < s.perm (Fin.castAdd q i)
        rw [hj, hi]
        exact hlt
    · change (s.perm (Fin.castAdd q i), s.perm (Fin.natAdd p j)) = b
      rw [hi, hj]

theorem shuffleSign_eq_neg_one_pow_crossingNumber (s : Shuffle p q) :
    shuffleSign s = (-1 : ℤˣ) ^ crossingNumber s := by
  have hne (i j : Fin (p + q)) : ¬(j < i ∧ i = j) := fun ⟨hlt, heq⟩ => hlt.ne' heq
  simp [← inversionNumber_eq_crossingNumber, inversionNumber, shuffleSign,
    Equiv.Perm.sign_eq_prod_prod_Iio, Finset.prod_ite, Finset.prod_pow_eq_pow_sum,
    ← Finset.filter_gt_eq_Iio, Finset.filter_filter, le_iff_lt_or_eq, and_or_left, hne]

theorem shuffleSignZ_eq_neg_one_pow_crossingNumber (s : Shuffle p q) :
    shuffleSignZ s = (-1 : ℤ) ^ crossingNumber s := by
  unfold shuffleSignZ
  rw [shuffleSign_eq_neg_one_pow_crossingNumber]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-! ### Counting crossings -/

/-- Inserting a position with `Fin.succAbove` preserves the number of crossings: the pairs
`(i, j) ∈ l ×ˢ rset` with `j < i` correspond to those of the images. -/
theorem card_crossings_map_succAbove {n : ℕ} (r : Fin (n + 1))
    (l rset : Finset (Fin n)) :
    (((Finset.map r.succAboveEmb l) ×ˢ
        (Finset.map r.succAboveEmb rset)).filter fun ij => ij.2 < ij.1).card =
      ((l ×ˢ rset).filter fun ij => ij.2 < ij.1).card := by
  have hprod :
      (Finset.map r.succAboveEmb l) ×ˢ (Finset.map r.succAboveEmb rset) =
        Finset.map (r.succAboveEmb.prodMap r.succAboveEmb) (l ×ˢ rset) := by
    exact (Finset.prodMap_map_product r.succAboveEmb r.succAboveEmb l rset).symm
  rw [hprod]
  rw [Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro ij hij
  change r.succAbove ij.2 < r.succAbove ij.1 ↔ ij.2 < ij.1
  exact r.succAboveOrderEmb.lt_iff_lt

/-- Recasting positions along `m = n` with `finCongr` preserves the number of crossings. -/
theorem card_crossings_map_finCongr {m n : ℕ} (h : m = n)
    (l rset : Finset (Fin m)) :
    (((Finset.map (finCongr h).toEmbedding l) ×ˢ
        (Finset.map (finCongr h).toEmbedding rset)).filter fun ij =>
          ij.2 < ij.1).card =
      ((l ×ˢ rset).filter fun ij => ij.2 < ij.1).card := by
  have hprod :
      (Finset.map (finCongr h).toEmbedding l) ×ˢ
          (Finset.map (finCongr h).toEmbedding rset) =
        Finset.map ((finCongr h).toEmbedding.prodMap
          (finCongr h).toEmbedding) (l ×ˢ rset) := by
    exact (Finset.prodMap_map_product _ _ _ _).symm
  rw [hprod, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro ij hij
  change (finCongr h ij.2).val < (finCongr h ij.1).val ↔ ij.2 < ij.1
  change ij.2.val < ij.1.val ↔ ij.2.val < ij.1.val
  rfl

/-- For a `(p, q)`-shuffle and `0 ≤ k ≤ p + q`, exactly `k` positions in total, left and right
combined, have index strictly less than `k`. -/
theorem card_left_filter_add_card_right_filter (t : Shuffle p q)
    (k : Fin (p + q + 1)) :
    (t.leftPositions.val.filter fun i => i.val < k.val).card +
        (t.rightPositions.val.filter fun i => i.val < k.val).card = k.val := by
  have hdisj : Disjoint t.leftPositions.val t.rightPositions.val := by
    rw [Finset.disjoint_left]
    intro i hiLeft hiRight
    exact (mem_rightPositions_iff_not_mem_leftPositions t i).mp hiRight hiLeft
  have hunion : t.leftPositions.val ∪ t.rightPositions.val = Finset.univ := by
    ext i
    by_cases hi : i ∈ t.leftPositions
    · constructor
      · intro h
        exact Finset.mem_univ i
      · intro h
        exact Finset.mem_union.mpr (Or.inl hi)
    · have hiRight := (mem_rightPositions_iff_not_mem_leftPositions t i).mpr hi
      constructor
      · intro h
        exact Finset.mem_univ i
      · intro h
        exact Finset.mem_union.mpr (Or.inr hiRight)
  have hdisjFilter :
      Disjoint
        (t.leftPositions.val.filter fun i => i.val < k.val)
        (t.rightPositions.val.filter fun i => i.val < k.val) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.card_union_of_disjoint hdisjFilter]
  rw [← Finset.filter_union, hunion]
  rw [Fin.card_filter_val_lt]
  omega

end Shuffle

end AlgebraicTopology.EilenbergZilber
