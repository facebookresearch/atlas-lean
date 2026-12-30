/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.EvenNext
import Mathlib.Tactic

/-!
# Positions of crossed class axes in the quotient distance, exponent `2 ^ k`

Coordinates measure distances to the axes of `elemOf h` rather than of centralisers.

The stage estimates use `EStageFull` and `ESConst` unless otherwise indicated.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

/-- The classes, as an index type. -/
abbrev EAxisId (d : Γ → Γ → ℝ) (n : ℕ) (L : ℝ) := {E : Subgroup Γ // IsEClass d n L E}

/-- The coordinate of a class seen from `x`: the infimum of the quotient distances from `x` to
points of its axis. -/
noncomputable def ecoord (ρ : ℝ) (x : Γ) (E : EAxisId d n L) : ℝ :=
  ⨅ u : cax n d E.1, edq d n L ρ x u

/-- A class is crossed by the segment from `x` to `y` if, up to a relator, its axis has projection
at least `30 ρ` along it. -/
def ECrossed {δ : ℝ} (H : LHyp d δ) (ρ : ℝ) (x y : Γ) (E : EAxisId d n L) : Prop :=
  ∃ k ∈ rel d n L, ∃ a ∈ cax n d (ecj H k E).1, ∃ b ∈ cax n d (ecj H k E).1,
    30 * ρ ≤ tw d x y a b

/-- The class `E` comes before the class `F` seen from `x`. -/
private def EEarlier (ρ : ℝ) (x : Γ) (E F : EAxisId d n L) : Prop :=
  ∃ u ∈ cax n d E.1, ∃ v ∈ cax n d F.1,
    ecoord ρ x E + 2 * ρ + edq d n L ρ u v ≤ ecoord ρ x F + 3

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

omit hS in
/-- The scale `ρ` is at least `10000`. -/
theorem _root_.MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.ESConst.rho_ge :
    10000 ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]

/-- The coordinate of a class is at most the quotient distance to any of its axis points. -/
theorem coord_le {E : EAxisId d n L} (x : Γ) {u : Γ} (hu : u ∈ cax n d E.1) :
    ecoord ρ x E ≤ edq d n L ρ x u :=
  ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact edq_nonneg hS.lhyp (by linarith [hC.rho_ge]) _ _⟩
    (⟨u, hu⟩ : cax n d E.1)

omit hC in
/-- A lower bound for the quotient distances to all axis points bounds the coordinate. -/
private theorem le_coord {E : EAxisId d n L} {ρ c : ℝ} {x : Γ} (hc : EConst n L Δ τ)
    (h : ∀ u ∈ cax n d E.1, c ≤ edq d n L ρ x u) : c ≤ ecoord ρ x E := by
  have : Nonempty (cax n d E.1) := (hS.cax_nonempty hc E.2).to_subtype
  exact le_ciInf fun u => h u u.2

/-- Coordinates are invariant under the group. -/
private theorem coord_mul (g x : Γ) (E : EAxisId d n L) :
    ecoord ρ (g * x) (ecj hS.lhyp g E) = ecoord ρ x E := by
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  apply le_antisymm
  · apply hS.le_coord hC.toEConst
    intro u hu
    rw [← edq_mul H hρ g]
    exact hS.coord_le hC _ ((cax_conjS_iff H).2 hu)
  · apply hS.le_coord hC.toEConst
    intro u hu
    rw [← edq_mul H hρ g⁻¹, inv_mul_cancel_left]
    exact hS.coord_le hC _ ((mem_cax_ecj H).1 hu)

/-- The triangle inequality for coordinates. -/
private theorem coord_tri (x y : Γ) (E : EAxisId d n L) :
    ecoord ρ x E ≤ edq d n L ρ x y + ecoord ρ y E := by
  rw [← sub_le_iff_le_add']
  apply hS.le_coord hC.toEConst
  intro u hu
  linarith [hS.coord_le hC (E := E) x hu,
    edq_tri (n := n) (L := L) hS.lhyp (by linarith [hC.rho_ge] : 0 ≤ ρ) x y u]

/-- Conjugating a class by a relator does not change its coordinate. -/
private theorem coord_rel {k : Γ} (hk : k ∈ rel d n L) (x : Γ) (E : EAxisId d n L) :
    ecoord ρ x (ecj hS.lhyp k E) = ecoord ρ x E := by
  have h := hS.edq_hyp hC
  have he := edq_rel_left hS.lhyp (by linarith [hC.rho_ge] : 0 ≤ ρ) hk x x
  rw [h.self] at he
  apply le_antisymm
  · have ht := hS.coord_tri hC x (k * x) (ecj hS.lhyp k E)
    rw [h.symm, he, hS.coord_mul hC] at ht
    linarith
  · have ht := hS.coord_tri hC (k * x) x (ecj hS.lhyp k E)
    rw [he, hS.coord_mul hC] at ht
    linarith

/-- An upper bound for the coordinate of a class through an axis point of another class. -/
private theorem coord_upper (x : Γ) {E F : EAxisId d n L} {u v : Γ} (hu : u ∈ cax n d E.1)
    (hv : v ∈ cax n d F.1) : ecoord ρ x F ≤ ecoord ρ x E + 2 * ρ + edq d n L ρ u v := by
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  have h := hS.edq_hyp hC
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
  apply hS.le_coord hC.toEConst
  intro w hw
  have he : edq d n L ρ w u ≤ 2 * ρ :=
    (edq_le_edc H hρ _ _).trans (df_le_cone H hρ ⟨E.1, E.2, rfl⟩ (hS.ax_of_cax hC.pos hw)
      (hS.ax_of_cax hC.pos hu))
  linarith [hS.coord_le hC (E := F) x hv, h.tri x w u, h.tri x u v]

/-- The quotient distance from `x` to `y` is at most the sum of the two coordinates of a class plus
`2 ρ`. -/
theorem coord_pair (x y : Γ) (E : EAxisId d n L) :
    edq d n L ρ x y ≤ ecoord ρ x E + 2 * ρ + ecoord ρ y E := by
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  have h := hS.edq_hyp hC
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
  apply hS.le_coord hC.toEConst
  intro u hu
  rw [sub_le_iff_le_add, sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply hS.le_coord hC.toEConst
  intro v hv
  have he : edq d n L ρ u v ≤ 2 * ρ :=
    (edq_le_edc H hρ _ _).trans (df_le_cone H hρ ⟨E.1, E.2, rfl⟩ (hS.ax_of_cax hC.pos hu)
      (hS.ax_of_cax hC.pos hv))
  linarith [h.tri x u v, h.tri x v y, h.symm v y]

/-- A strongly crossed axis can be inserted into a nearly optimal chain at little cost. -/
private theorem cut_cost {x y : Γ} {E : EAxisId d n L} {a b : Γ} (ha : a ∈ cax n d E.1)
    (hb : b ∈ cax n d E.1) (ht : 11 * ρ ≤ tw d x y a b) :
    ∃ u ∈ cax n d E.1, ∃ v ∈ cax n d E.1,
      edc d n L ρ x u + 2 * ρ + edc d n L ρ v y ≤ edc d n L ρ x y + 1 := by
  obtain ⟨c, hc, h⟩ := exists_lt_of_csInf_lt (s := {c | Chain d ρ (econes d n L) x y c})
    ⟨_, .single x y⟩ (show sInf _ < edc d n L ρ x y + 1 by unfold edc df; linarith)
  obtain ⟨u, hu, v, hv, he⟩ := hS.cut hC.toEConst
    (by linarith [hC.ρ_ge, hC.L_ge, hC.Δ_ge]) E.2 (hS.ax_of_cax hC.pos ha) (hS.ax_of_cax hC.pos hb)
    ht hc
  exact ⟨u, hS.cax_of_ax hC.pos hu, v, hS.cax_of_ax hC.pos hv, he.trans h.le⟩

/-- The order of classes is invariant under conjugation by relators. -/
private theorem earlier_rel {x : Γ} {E F : EAxisId d n L} {k l : Γ} (hk : k ∈ rel d n L)
    (hl : l ∈ rel d n L) (h : EEarlier ρ x (ecj hS.lhyp k E) (ecj hS.lhyp l F)) :
    EEarlier ρ x E F := by
  obtain ⟨u, hu, v, hv, ht⟩ := h
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  refine ⟨k⁻¹ * u, (mem_cax_ecj H).1 hu, l⁻¹ * v, (mem_cax_ecj H).1 hv, ?_⟩
  rw [edq_rel_left H hρ (inv_mem hk), edq_rel_right H hρ (inv_mem hl)]
  rwa [hS.coord_rel hC hk, hS.coord_rel hC hl] at ht

/-- A class before another has a smaller coordinate by at least `ρ`. -/
private theorem earlier_gap {x : Γ} {E F : EAxisId d n L} (h : EEarlier ρ x E F) :
    ecoord ρ x E + ρ ≤ ecoord ρ x F := by
  obtain ⟨u, -, v, -, h⟩ := h
  linarith [hC.rho_ge, (hS.edq_hyp hC).nonneg u v]

/-- On a lift with `edc ≤ edq + 1`, two crossed classes are equal up to a relator, or one comes
before the other. -/
private theorem earlier_or {x y : Γ} (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1)
    {E F : EAxisId d n L} (hE : ECrossed hS.lhyp ρ x y E) (hF : ECrossed hS.lhyp ρ x y F) :
    (∃ k ∈ rel d n L, ecj hS.lhyp k E = F) ∨ EEarlier ρ x E F ∨ EEarlier ρ x F E := by
  obtain ⟨k, hk, a, ha, b, hb, h1⟩ := hE
  obtain ⟨l, hl, c, hc, e, he, h2⟩ := hF
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  let A := ecj H k E
  let B := ecj H l F
  by_cases h : B.1 = A.1
  · left
    refine ⟨l⁻¹ * k, mul_mem (inv_mem hl) hk, ?_⟩
    rw [← ecj_ecj, ← show ecj H l F = ecj H k E from Subtype.ext h, ecj_ecj, inv_mul_cancel,
      ecj_one]
  right
  obtain ⟨u, hu, v, hv, h3⟩ := hS.cut_cost hC (E := A) ha hb (x := x) (y := y) (by linarith)
  have h4 := hS.ctw_le_of_ne hC.toEConst B.2 A.2 h hc he hu hv
  rw [tw_add x u, tw_add u v] at h2
  have Q := hS.edq_hyp hC
  have bd := edq_le_edc (n := n) (L := L) H hρ
  by_cases h5 : 11 * ρ ≤ tw d x u c e
  · right
    obtain ⟨s, hs, t, ht, h6⟩ := hS.cut_cost hC (E := B) hc he h5
    apply hS.earlier_rel hC hl hk
    refine ⟨t, ht, u, hu, ?_⟩
    have hy := (hS.coord_le hC (E := A) y hv).trans (bd y v)
    rw [edc_symm H hρ y v] at hy
    linarith only [h3, h6, hy, (hS.coord_le hC (E := B) x hs).trans (bd x s),
      bd t u, hS.coord_pair hC x y A, hmin]
  · left
    have h5' : 11 * ρ ≤ tw d v y c e := by linarith [hC.ρ_ge, hC.Δ_ge, hC.L_ge]
    obtain ⟨s, hs, t, ht, h6⟩ := hS.cut_cost hC (E := B) hc he h5'
    apply hS.earlier_rel hC hk hl
    refine ⟨v, hv, s, hs, ?_⟩
    have hy := (hS.coord_le hC (E := B) y ht).trans (bd y t)
    rw [edc_symm H hρ y t] at hy
    linarith only [h3, h6, hy, (hS.coord_le hC (E := A) x hu).trans (bd x u),
      bd v s, hS.coord_pair hC x y B, hmin]

/-- On a lift with `edc ≤ edq + 1`, two crossed classes whose coordinates differ by less than `ρ`
are equal up to a relator. -/
theorem same_coord {x y : Γ} (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1)
    {E F : EAxisId d n L} (hE : ECrossed hS.lhyp ρ x y E) (hF : ECrossed hS.lhyp ρ x y F)
    (h : |ecoord ρ x E - ecoord ρ x F| < ρ) : ∃ k ∈ rel d n L, ecj hS.lhyp k E = F := by
  rw [abs_lt] at h
  rcases hS.earlier_or hC hmin hE hF with e | a | a
  · exact e
  · linarith [hS.earlier_gap hC a]
  · linarith [hS.earlier_gap hC a]

/-- On a lift with `edc ≤ edq + 1`, crossed classes with distinct coordinates are ordered by their
coordinates. -/
private theorem ordered {x y : Γ} (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1)
    {E F : EAxisId d n L} (hE : ECrossed hS.lhyp ρ x y E) (hF : ECrossed hS.lhyp ρ x y F)
    (h : ecoord ρ x E < ecoord ρ x F) : EEarlier ρ x E F := by
  rcases hS.earlier_or hC hmin hE hF with ⟨k, hk, rfl⟩ | a | a
  · rw [hS.coord_rel hC hk] at h; exact absurd h (lt_irrefl _)
  · exact a
  · linarith [hS.earlier_gap hC a, hC.rho_ge]

/-- An element changes coordinates by at most its displacement at `x`. -/
theorem coord_move (x g : Γ) (E : EAxisId d n L) :
    |ecoord ρ x (ecj hS.lhyp g E) - ecoord ρ x E| ≤ edq d n L ρ x (g * x) := by
  have h1 := hS.coord_tri hC x (g * x) (ecj hS.lhyp g E)
  have h2 := hS.coord_tri hC (g * x) x (ecj hS.lhyp g E)
  rw [hS.coord_mul hC] at h1 h2
  rw [(hS.edq_hyp hC).symm] at h2
  rw [abs_le]; constructor <;> linarith

/-- If `g` preserves the order of two classes, their coordinate shifts differ by at most `3`. -/
private theorem ordered_shift {x g : Γ} {E F : EAxisId d n L} (h : EEarlier ρ x E F)
    (h' : EEarlier ρ x (ecj hS.lhyp g E) (ecj hS.lhyp g F)) :
    |(ecoord ρ x (ecj hS.lhyp g E) - ecoord ρ x E) -
      (ecoord ρ x (ecj hS.lhyp g F) - ecoord ρ x F)| ≤ 3 := by
  obtain ⟨u, hu, v, hv, h1⟩ := h
  obtain ⟨s, hs, t, ht, h2⟩ := h'
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  have h3 := hS.coord_upper hC (E := ecj H g E) (F := ecj H g F) x
    ((cax_conjS_iff H).2 hu) ((cax_conjS_iff H).2 hv)
  have h4 := hS.coord_upper hC (E := E) (F := F) x ((mem_cax_ecj H).1 hs) ((mem_cax_ecj H).1 ht)
  rw [edq_mul H hρ] at h3 h4
  rw [abs_le]; constructor <;> linarith

/-- Suppose `edc ≤ edq + 1` on `x,y` and `E,F` and both their conjugates by `g` are crossed there.
If the coordinate gap exceeds twice the quotient displacement of `x` by `g`, their coordinate
shifts differ by at most `3`. -/
theorem parallel_shift {x y g : Γ} (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1)
    {E F : EAxisId d n L} (hE : ECrossed hS.lhyp ρ x y E) (hF : ECrossed hS.lhyp ρ x y F)
    (hgE : ECrossed hS.lhyp ρ x y (ecj hS.lhyp g E))
    (hgF : ECrossed hS.lhyp ρ x y (ecj hS.lhyp g F))
    (h : 2 * edq d n L ρ x (g * x) < |ecoord ρ x E - ecoord ρ x F|) :
    |(ecoord ρ x (ecj hS.lhyp g E) - ecoord ρ x E) -
      (ecoord ρ x (ecj hS.lhyp g F) - ecoord ρ x F)| ≤ 3 := by
  have a := hS.coord_move hC x g E
  have b := hS.coord_move hC x g F
  have c := (hS.edq_hyp hC).nonneg x (g * x)
  rw [abs_le] at a b
  rcases lt_or_ge (ecoord ρ x E) (ecoord ρ x F) with he | he
  · rw [abs_of_neg (by linarith)] at h
    exact hS.ordered_shift hC (hS.ordered hC hmin hE hF he)
      (hS.ordered hC hmin hgE hgF (by linarith))
  · rw [abs_of_nonneg (by linarith)] at h
    rw [abs_sub_comm]
    exact hS.ordered_shift hC (hS.ordered hC hmin hF hE (by linarith))
      (hS.ordered hC hmin hgF hgE (by linarith))

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
