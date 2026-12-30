/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing a cut from the current neighborhoods

Under the hypotheses of `exists_active`, call a neighborhood large if it
meets `S` in more than `b` points. If the large neighborhoods cover at least
`h + H ^ 2 * t` points of `S`, select a subfamily reaching that threshold.
Choose one block of `h` points in the selected union within `S`, avoiding all
unselected large neighborhoods, and the other outside the selected union.
Otherwise choose one block outside all large neighborhoods and the other
from the remaining points of `S`. The cut stays active as neighborhoods shrink.
-/

@[expose] public noncomputable section

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

variable {V : Type*} [DecidableEq V] {A B : V → Finset V} {X Y S : Finset V}
  {b h H g t : ℕ}

/-- A cut is active when every neighborhood meeting both blocks has at most
`b` points in each of them. -/
def Active (A : V → Finset V) (b : ℕ) (X Y : Finset V) : Prop :=
  ∀ z, ((X ∩ A z).Nonempty → (Y ∩ A z).card ≤ b) ∧
    ((Y ∩ A z).Nonempty → (X ∩ A z).card ≤ b)

/-- An active cut stays active under pointwise shrinking of the neighborhoods. -/
theorem Active.mono (h : Active B b X Y) (hab : ∀ z, A z ⊆ B z) : Active A b X Y := by
  intro z
  have hx := Finset.inter_subset_inter (Finset.Subset.refl X) (hab z)
  have hy := Finset.inter_subset_inter (Finset.Subset.refl Y) (hab z)
  exact ⟨fun e ↦ (Finset.card_le_card hy).trans ((h z).1 (e.mono hx)),
    fun e ↦ (Finset.card_le_card hx).trans ((h z).2 (e.mono hy))⟩

private theorem inter_union_bound {U : Finset V} (hs : ∀ z ∈ U, (S ∩ A z).card ≤ t) :
    (S ∩ U.biUnion A).card ≤ U.card * t := by
  rw [Finset.inter_biUnion]
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ hs).trans_eq
    (nsmul_eq_mul _ _))

-- At each insertion the overlap with previous sets costs at most U.card * t.
private theorem union_lower (U : Finset V) (hs : ∀ z ∈ U, b ≤ (A z).card)
    (hc : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ t) :
    U.card * b ≤ (U.biUnion A).card + U.card ^ 2 * t := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert z U hz ih =>
    have hu := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    have ho : (A z ∩ U.biUnion A).card ≤ U.card * t :=
      inter_union_bound fun i hi ↦ hc z i (by rintro rfl; contradiction)
    have hn := hs z (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hz, Finset.biUnion_insert]
    nlinarith [Finset.card_union_add_card_inter (A z) (U.biUnion A)]

private theorem partial_union (U : Finset V) (hg : ∀ i, (A i).card ≤ g)
    (hh : h ≤ (U.biUnion A).card) :
    ∃ J ⊆ U, h ≤ (J.biUnion A).card ∧ (J.biUnion A).card ≤ h + g := by
  let F := U.powerset.filter fun J ↦ h ≤ (J.biUnion A).card
  have hu : U ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by exact le_rfl), hh⟩
  obtain ⟨J, hj, hm⟩ := Finset.exists_min_image F Finset.card ⟨U, hu⟩
  obtain ⟨hju, hl⟩ := Finset.mem_filter.mp hj
  have hsub := Finset.mem_powerset.mp hju
  refine ⟨J, hsub, hl, ?_⟩
  by_cases he : J.Nonempty
  · obtain ⟨z, hz⟩ := he
    have ht : (J.erase z |>.biUnion A).card < h := by
      by_contra! hn
      exact (Finset.card_erase_lt_of_mem hz).not_ge (hm _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub), hn⟩))
    have e := Finset.card_union_le (A z) ((J.erase z).biUnion A)
    rw [← Finset.biUnion_insert, Finset.insert_erase hz] at e
    specialize hg z
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

private theorem separate (U : Finset V) (hu : U.card ≤ H)
    (hs : ∀ i, A i ⊆ S) (hg : ∀ i, (A i).card ≤ g)
    (hc : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ t)
    (hk : 2 * h + H ^ 2 * t + g ≤ S.card) :
    ∃ X ⊆ S, ∃ Y ⊆ S, X.card = h ∧ Y.card = h ∧ Disjoint X Y ∧
      ∀ z ∈ U, Disjoint X (A z) ∨ Disjoint Y (A z) := by
  by_cases he : h + H ^ 2 * t ≤ (U.biUnion A).card
  · obtain ⟨J, hj, hlo, hhi⟩ := partial_union U hg he
    let R := U \ J
    have hj' := (Finset.card_le_card hj).trans hu
    have hr : R.card ≤ H := (Finset.card_le_card Finset.sdiff_subset).trans hu
    have ho : (J.biUnion A ∩ R.biUnion A).card ≤ H ^ 2 * t := by
      rw [Finset.biUnion_inter]
      have hi (z) (hz : z ∈ J) : (A z ∩ R.biUnion A).card ≤ R.card * t :=
        inter_union_bound fun i h ↦ hc z i (by rintro rfl; exact (Finset.mem_sdiff.mp h).2 hz)
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ hi).trans ?_)
      rw [nsmul_eq_mul, ← mul_assoc, sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hj' hr)
    have hdiff := Finset.card_sdiff_add_card_inter (J.biUnion A) (R.biUnion A)
    obtain ⟨X, hx, hX⟩ := Finset.exists_subset_card_eq
      (show h ≤ (J.biUnion A \ R.biUnion A).card by omega)
    obtain ⟨Y, hy, hY⟩ := Finset.exists_subset_card_eq
      (show h ≤ (S \ J.biUnion A).card by
        have := Finset.le_card_sdiff (J.biUnion A) S
        omega)
    have hsJ : J.biUnion A ⊆ S := Finset.biUnion_subset.mpr fun i _ ↦ hs i
    refine ⟨X, (hx.trans Finset.sdiff_subset).trans hsJ, Y, hy.trans Finset.sdiff_subset,
      hX, hY, Finset.disjoint_left.mpr ?_, ?_⟩
    · exact fun _ ha hb ↦ (Finset.mem_sdiff.mp (hy hb)).2 (Finset.mem_sdiff.mp (hx ha)).1
    intro z hz
    by_cases hjz : z ∈ J
    · exact Or.inr (Finset.disjoint_left.mpr fun _ ha hb ↦
        (Finset.mem_sdiff.mp (hy ha)).2 (Finset.mem_biUnion.mpr ⟨z, hjz, hb⟩))
    · exact Or.inl (Finset.disjoint_left.mpr fun _ ha hb ↦ (Finset.mem_sdiff.mp (hx ha)).2
        (Finset.mem_biUnion.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hz, hjz⟩, hb⟩))
  · obtain ⟨X, hx, hX⟩ := Finset.exists_subset_card_eq
      (show h ≤ (S \ U.biUnion A).card by
        have := Finset.le_card_sdiff (U.biUnion A) S
        omega)
    obtain ⟨Y, hy, hY⟩ := Finset.exists_subset_card_eq
      (show h ≤ (S \ X).card by
        have := Finset.le_card_sdiff X S
        omega)
    refine ⟨X, hx.trans Finset.sdiff_subset, Y, hy.trans Finset.sdiff_subset, hX, hY,
      Finset.disjoint_left.mpr fun _ ha hb ↦ (Finset.mem_sdiff.mp (hy hb)).2 ha, ?_⟩
    exact fun z hz ↦ Or.inl (Finset.disjoint_left.mpr fun _ ha hb ↦
      (Finset.mem_sdiff.mp (hx ha)).2 (Finset.mem_biUnion.mpr ⟨z, hz, hb⟩))

/-- On a finite vertex set, suppose each neighborhood has at most `g` points
and any two distinct centers
have at most `t` common neighbors. If `H * b` exceeds the size of `S` by more
than `H ^ 2 * t`, and two blocks of size `h` fit in `S` with a margin of
`H ^ 2 * t + g`, there are two disjoint such blocks forming an active cut. -/
theorem exists_active [Finite V] (hg : ∀ i, (A i).card ≤ g)
    (hc : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ t)
    (hm : S.card + H ^ 2 * t < H * b) (hk : 2 * h + H ^ 2 * t + g ≤ S.card) :
    ∃ X ⊆ S, ∃ Y ⊆ S, X.card = h ∧ Y.card = h ∧ Disjoint X Y ∧ Active A b X Y := by
  let := Fintype.ofFinite V
  let E := fun z ↦ S ∩ A z
  have hs (z) : E z ⊆ S := Finset.inter_subset_left
  have ha (z) : E z ⊆ A z := Finset.inter_subset_right
  have hd (z) := (Finset.card_le_card (ha z)).trans (hg z)
  have ht (i j) (hij : i ≠ j) : (E i ∩ E j).card ≤ t :=
    (Finset.card_le_card (Finset.inter_subset_inter (ha i) (ha j))).trans (hc i j hij)
  let U := Finset.univ.filter fun z ↦ b < (E z).card
  have hu : U.card ≤ H := by
    by_contra! hn
    obtain ⟨J, hj, hJ⟩ := Finset.exists_subset_card_eq hn.le
    have he := union_lower (A := E) (b := b) J
      (fun z hz ↦ (Finset.mem_filter.mp (hj hz)).2.le) ht
    have hw : J.biUnion E ⊆ S := Finset.biUnion_subset.mpr fun z _ ↦ hs z
    rw [hJ] at he
    exact hm.not_ge (he.trans (Nat.add_le_add_right (Finset.card_le_card hw) _))
  obtain ⟨X, hx, Y, hy, hX, hY, hdj, sep⟩ := separate U hu hs hd ht hk
  refine ⟨X, hx, Y, hy, hX, hY, hdj, ?_⟩
  intro z
  have small (T : Finset V) (hst : T ⊆ S) (hT : Disjoint T (E z)) :
      (T ∩ A z).card ≤ b := by
    have e := Finset.disjoint_iff_inter_eq_empty.mp hT
    have eq : T ∩ E z = T ∩ A z := by
      rw [show E z = S ∩ A z from rfl, ← Finset.inter_assoc, Finset.inter_eq_left.mpr hst]
    simp [← eq, e]
  by_cases hz : z ∈ U
  · rcases sep z hz with hz' | hz'
    · refine ⟨?_, fun _ ↦ small X hx hz'⟩
      rintro ⟨x, hxx⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hxx
      exact (Finset.disjoint_left.mp hz' h1 (Finset.mem_inter.mpr ⟨hx h1, h2⟩)).elim
    · refine ⟨fun _ ↦ small Y hy hz', ?_⟩
      rintro ⟨y, hyy⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hyy
      exact (Finset.disjoint_left.mp hz' h1 (Finset.mem_inter.mpr ⟨hy h1, h2⟩)).elim
  · have hz' : (E z).card ≤ b := le_of_not_gt fun h ↦
      hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩)
    exact ⟨fun _ ↦ (Finset.card_le_card (Finset.inter_subset_inter hy (le_refl _))).trans hz',
      fun _ ↦ (Finset.card_le_card (Finset.inter_subset_inter hx (le_refl _))).trans hz'⟩

/-- Unordered pairs with one endpoint in each of two finite sets. -/
def crossing (X Y : Finset V) : Finset (Sym2 V) := (X ×ˢ Y).image Sym2.mk.uncurry

theorem mem_crossing {u v : V} : s(u,v) ∈ crossing X Y ↔
    (u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y) := by
  simp only [crossing, Finset.mem_image, Prod.exists, Finset.mem_product, Function.uncurry,
    Sym2.eq_iff]
  grind

/-- Disjoint blocks give one distinct unordered pair per ordered choice. -/
theorem card_crossing (hd : Disjoint X Y) :
    (crossing X Y).card = X.card * Y.card := by
  rw [crossing, ← Finset.card_product, Finset.card_image_iff]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (Finset.disjoint_left.mp hd (Finset.mem_product.mp hab).1
      (Finset.mem_product.mp hcd).2).elim

private theorem star_bound {c d : V} (h : Active B b X Y) (hd : Disjoint X Y)
    (hab : A d ⊆ B d) (he : c ∈ B d) :
    (crossing X Y ∩ (A d).image (Sym2.mk c)).card ≤ b := by
  let T := if c ∈ X then Y else X
  have sub : crossing X Y ∩ (A d).image (Sym2.mk c) ⊆
      (T ∩ B d).image (Sym2.mk c) := by
    intro e hu
    obtain ⟨ht, hs⟩ := Finset.mem_inter.mp hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨?_, hab hx⟩, rfl⟩
    rcases mem_crossing.mp ht with h1 | h1
    · simpa [T, h1.1] using h1.2
    · simpa [T, Finset.disjoint_right.mp hd h1.2] using h1.1
  by_cases hc : c ∈ X ∨ c ∈ Y
  · refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
    rcases hc with hx | hy
    · simpa [T, hx] using (h d).1 ⟨c, Finset.mem_inter.mpr ⟨hx, he⟩⟩
    · simpa [T, Finset.disjoint_right.mp hd hy] using
        (h d).2 ⟨c, Finset.mem_inter.mpr ⟨hy, he⟩⟩
  · have hz : Disjoint (crossing X Y) ((A d).image (Sym2.mk c)) := by
      apply Finset.disjoint_right.mpr
      intro e he hxy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      exact hc ((mem_crossing.mp hxy).imp And.left And.right)
    simp [Finset.disjoint_iff_inter_eq_empty.mp hz]

/-- Suppose the disjoint cut is active for neighborhoods `B`, which contain the
old neighborhoods `A` and include the new pair `cd` in both directions. Among
the pair itself and the two stars from its endpoints to the opposite old
neighborhoods, at most `2 * b + 1` pairs cross the cut. This applies to any
earlier acceptance retained in `B`. -/
theorem Active.crossing_loss {c d : V} (h : Active B b X Y) (hd : Disjoint X Y)
    (hab : ∀ z, A z ⊆ B z) (hc : c ∈ B d) (he : d ∈ B c) :
    (crossing X Y ∩ insert s(c,d) ((A d).image (Sym2.mk c) ∪
      (A c).image (Sym2.mk d))).card ≤ 2 * b + 1 := by
  have h1 := star_bound h hd (hab d) hc
  have h2 := star_bound h hd (hab c) he
  have hu := (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  rw [← Finset.inter_union_distrib_left] at hu
  refine (Finset.card_le_card ?_).trans ((Finset.card_insert_le s(c,d) _).trans
    ((Nat.add_le_add_right hu 1).trans_eq (by ring)))
  intro e
  simp only [Finset.mem_inter, Finset.mem_insert]
  tauto

end MathlibExt.Combinatorics.TriangleRamseyMinimal
