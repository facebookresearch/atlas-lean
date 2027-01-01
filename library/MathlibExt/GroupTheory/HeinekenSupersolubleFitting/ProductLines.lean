/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CenterSpan

/-!
# Independence in the center of the selected product lines
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Select Orbit
open Subgroup hiding commutator
variable {G : Type*} [Group G]

private theorem strip {H K F : Subgroup G} (hk : K ≤ H) (hd : Disjoint H F)
    (hc : Commuting K F) {x : G} (hx : x ∈ H) (hm : x ∈ K ⊔ F) : x ∈ K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := decompose_join hc hm
  have h₁ : b = 1 := mem_bot.mp (hd.le_bot ⟨(H.mul_mem_cancel_left (hk ha)).mp hx, hb⟩)
  rwa [h₁, mul_one]

private theorem side_off [Finite G] (A : Subgroup G) [A.Normal] (ha : Member A) (Q : Subgroup G)
    (a : Family (der A) Q) (i : Fin a.n) : ∃ K : Subgroup G, K ≤ powers (der A) ∧
    Disjoint (powers (a.W i)) K ∧ ∀ j, j ≠ i → powers (a.W j) ≤ K := by
  let s := Finset.univ.erase i
  let L (j : Fin a.n) := powers (a.W j)
  obtain ⟨p, hi, _, hs, _⟩ := side_packing A ha a
  exact ⟨s.sup L, Finset.sup_le (fun j _ => powers_mono (copy_le a j)),
    sep_lines L p hi hs i s (Finset.notMem_erase _ _), fun j hj => Finset.le_sup (f :=
      L) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)⟩

/-- The copied subgroup at a combined index of the two-factor product. -/
abbrev productW {A B Q : Subgroup G} (a : Family (der A) Q) (b : Family (der B) Q) :
    Ind a b (Q ⊓ A) → Subgroup G :=
  Sum.elim a.W (fun j => b.W j.val)

/-- For a five-core-free normal product of key groups, every chosen power line is disjoint from
the global center joined with any finite selection of the other lines. -/
theorem product_line_independent [Finite G] (A B : Subgroup G) [A.Normal] [B.Normal] (ha :
    Member A) (hb : Member B)
    (ht : A ⊔ B = ⊤) (free : ∀ K : Subgroup G, K.Normal → IsPGroup 5 K → K = ⊥) (T : Sylow 5 G)
    (a : Family (der A) T.toSubgroup) (b : Family (der B) T.toSubgroup) (i :
      Ind a b (T.toSubgroup ⊓ A))
    (s : Finset (Ind a b (T.toSubgroup ⊓ A))) (hs : i ∉ s) :
    Disjoint (powers (productW a b i)) (center G ⊔ s.sup (fun j => powers (productW a b j))) := by
  let QA := T.toSubgroup ⊓ A
  let C := Cjoin A B
  let PA := powers (der A); let PB := powers (der B)
  let F := centralizer (QA : Set G) ⊓ C
  have AC : PA ≤ C := (side_power_le A ha a).trans le_sup_left
  have BC : PB ≤ C := (side_power_le B hb b).trans le_sup_right
  have ZC : center G ≤ C := le_sup_left.trans (product_power_split A B ha hb ht free T).le
  have ZF : center G ≤ F := le_inf (center_le_centralizer _) ZC
  have dA : Disjoint PA F := (side_fixed A ha T a).mono_right inf_le_left
  have dB : Disjoint PB (center G) := (side_fixed B hb T b).mono_right (center_le_centralizer _)
  have el := central_elementary A B ha hb ht T
  have comm {L M : Subgroup G} (l : L ≤ C) (m : M ≤ C) : Commuting L M :=
    fun x hx y hy => el.1 x (l hx) y (m hy)
  have bfix (j : {j // ⁅b.W j, QA⁆=⊥}) : powers (b.W j.val) ≤ F := le_inf
    ((pow_le_self _).trans (commutator_eq_bot_iff_le_centralizer.mp j.property))
      ((powers_mono (copy_le b _)).trans BC)
  rw [disjoint_iff_inf_le]
  cases i with
  | inl i =>
    obtain ⟨K, hK, hd, hj⟩ := side_off A ha _ a i
    have hu : center G ⊔ s.sup (fun j => powers (productW a b j)) ≤ K ⊔ F :=
      sup_le (ZF.trans le_sup_right) (Finset.sup_le (by
      rintro (j|j) hm
      · exact (hj j (fun h => hs (h ▸ hm))).trans le_sup_left
      · exact (bfix j).trans le_sup_right))
    rintro x ⟨hx, hy⟩
    exact hd.le_bot ⟨hx, strip hK dA (comm (hK.trans AC) inf_le_right)
      (powers_mono (copy_le a i) hx) (hu hy)⟩
  | inr i =>
    obtain ⟨K, hK, hd, hj⟩ := side_off B hb _ b i.val
    let H := F ⊓ (K ⊔ center G)
    have zH : center G ≤ H := le_inf ZF le_sup_right
    have hu : center G ⊔ s.sup (fun j => powers (productW a b j)) ≤ H ⊔ PA :=
      sup_le (zH.trans le_sup_left) (Finset.sup_le (by
      rintro (j|j) hm
      · exact (powers_mono (copy_le a j)).trans le_sup_right
      · have hn : j.val ≠ i.val := fun h => hs ((Subtype.ext h : j = i) ▸ hm)
        exact (le_inf (bfix j) ((hj j.val hn).trans le_sup_left) :
          powers (b.W j.val) ≤ H).trans le_sup_left))
    rintro x ⟨hx, hy⟩
    have hh : x ∈ H := strip inf_le_left dA.symm (comm (inf_le_left.trans
      (show F ≤ C from inf_le_right)) AC) (bfix i hx) (hu hy)
    exact hd.le_bot ⟨hx, strip hK dB (comm (hK.trans BC) ZC) (powers_mono (copy_le b _) hx) hh.2⟩

end HeinekenWitness.Copies
