/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Pieces

/-!
# The primary component types of saturated extended stacks

The classes of the six primary component types of Guo, Jin, Sun and Weng, written with the
combinators of `Count`, and the classification of saturated extended stacks by the degrees of
the two terminal vertices and the presence of the arc joining them.

## Main results

* `famA4_of`, `famA4_esatC`: the type with one arc at each terminal.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-- **A block: an arc with a nonempty saturated interior.**

Source: derived here. -/
def Blk : Cls := Wrap IsS

/-- **Two arcs at the left terminal, the inner one a block, then a saturated stack.**

Source: derived here. -/
def LeftTwo : Cls := WrapL (Concat Blk IsS)

/-- **Two arcs at the right terminal.**

Source: derived here. -/
def RightTwo : Cls := WrapR (Concat IsS Blk)

/-- **Type $A_1$: two arcs at the left terminal and none at the right.**

Source: derived here, after the primary component type $A_1$ of Q. Guo, Y. Jin, L. H. Sun and M.
Weng, *A semi-bijective algorithm for saturated extended 2-regular simple stacks*, arXiv:2112.13087
(2021), §4, Table 2. -/
def FamA1 : Cls := Concat LeftTwo (Concat IsN (Or Pt1 Pt2))

/-- **Type $A_2$: two arcs at the left terminal, one at the right, joined to each other.**

Source: derived here, after the primary component type $A_2$ of Q. Guo, Y. Jin, L. H. Sun and M.
Weng, *A semi-bijective algorithm for saturated extended 2-regular simple stacks*, arXiv:2112.13087
(2021), §4, Table 2. -/
def FamA2 : Cls := WrapL (Concat Blk IsNlast)

/-- **Type $A_3$: two arcs at the left terminal, one at the right, not joined.**

Source: derived here, after the primary component type $A_3$ of Q. Guo, Y. Jin, L. H. Sun and M.
Weng, *A semi-bijective algorithm for saturated extended 2-regular simple stacks*, arXiv:2112.13087
(2021), §4, Table 2. -/
def FamA3 : Cls := Concat LeftTwo (Concat IsN (Wrap IsNlast))

/-- **Type $A_4$: one arc at each terminal, joining them.**

Source: derived here, after the primary component type $A_4$ of Q. Guo, Y. Jin, L. H. Sun and M.
Weng, *A semi-bijective algorithm for saturated extended 2-regular simple stacks*, arXiv:2112.13087
(2021), §4, Table 2. -/
def FamA4 : Cls := Wrap IsN

/-- **Type $A_5$: two arcs at each terminal, one of them joining the terminals.**

Source: derived here, after the primary component type $A_5$ of Q. Guo, Y. Jin, L. H. Sun and M.
Weng, *A semi-bijective algorithm for saturated extended 2-regular simple stacks*, arXiv:2112.13087
(2021), §4, Table 2. -/
def FamA5 : Cls := WrapLR (Concat Blk (Concat IsS Blk))

/-- **Type $A_6$: two arcs at each terminal, none joining them.**

Source: derived here, after the primary component type $A_6$ of Q. Guo, Y. Jin, L. H. Sun and M.
Weng, *A semi-bijective algorithm for saturated extended 2-regular simple stacks*, arXiv:2112.13087
(2021), §4, Table 2. -/
def FamA6 : Cls := Concat LeftTwo (Concat IsS RightTwo)

/-! ### Type `A₄` -/

/-- **The structures of type $A_4$ are saturated extended stacks.**

Source: derived here. -/
theorem famA4_esatC {a b : ℕ} (hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)} (h : FamA4 a b D) :
    ESatC a b D := by
  obtain ⟨D', -, hD', rfl, hN⟩ := h
  have hspan : (a, b - 1) ∈ insert (a, b - 1) D' := Finset.mem_insert_self _ _
  have hnotmem : (a, b - 1) ∉ D' := by
    intro hm
    have := mem_box.mp (hD' hm)
    simp only at this
    omega
  have hsub : insert (a, b - 1) D' ⊆ box a b := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact mem_box.mpr ⟨le_rfl, by simp only; omega, by simp only; omega⟩
    · have := mem_box.mp (hD' hp)
      exact mem_box.mpr ⟨by omega, by omega, by omega⟩
  have hD'b : D' ⊆ box a b := hD'.trans (box_mono (by omega) (by omega))
  have hbase := (base_insert_iff (a := a) (b := b) (by omega) hD').mpr
    ⟨hN.1, fun u v hu hv huv => absurd hu (hN.2 u)⟩
  rw [esatC_iff_local (by omega)]
  have hdeg0 : ∀ v, v < a + 1 ∨ b - 1 ≤ v → degree D' v = 0 := by
    intro v hv
    rw [degree_eq_zero_iff]
    intro p hp
    have := mem_box.mp (hD' hp)
    constructor <;> omega
  have hnovis : ∀ v, a + 1 ≤ v → v < b - 1 → Free D' v → ¬ Cov D' v → False := by
    intro v h1 h2 h3 h4
    exact hN.2 v ⟨h1, h2, h3, h4⟩
  refine ⟨hsub, hbase.2.1, fun v => ?_, hbase.2.2.2, fun u v hu hv huv => ?_,
    fun hda v hv => ?_, fun hdb v hv => ?_, fun _ _ => hspan⟩
  · by_cases hv : v = a ∨ v + 1 = b
    · rw [capE, ite_eq_left hv]
      rcases hv with rfl | hv
      · rw [degree_insert_self hnotmem (_root_.Or.inl rfl), hdeg0 v (_root_.Or.inl (by omega))]
        omega
      · rw [show v = b - 1 by omega,
          degree_insert_self hnotmem (_root_.Or.inr rfl),
          hdeg0 (b - 1) (_root_.Or.inr le_rfl)]
        omega
    · rw [capE, ite_eq_right hv, degree_insert_other (by simp only; omega)]
      exact simple_iff_degree_le_one.mp hN.1.2.2.1 v
  · exact not_vis_of_span hspan (by omega) u hu
  · -- no vertex is visible from the left
    by_contra hcon
    have hvne : v ≠ b - 1 := by
      intro he
      exact (hv.2.2.1 _ hspan).2 he.symm
    refine hnovis v (by omega) (by have := hv.2.1; omega) (fun p hp =>
      hv.2.2.1 p (Finset.mem_insert_of_mem hp)) ?_
    rintro ⟨p, hp, h1, h2⟩
    have := mem_box.mp (hD' hp)
    exact hv.2.2.2 ⟨p, Finset.mem_insert_of_mem hp, by omega, h1, h2⟩
  · -- no vertex is visible from the right
    by_contra hcon
    have hvne : v ≠ a := by
      intro he
      exact (hv.2.2.1 _ hspan).1 he.symm
    refine hnovis v (by have := hv.1; omega) (by have := hv.2.1; omega) (fun p hp =>
      hv.2.2.1 p (Finset.mem_insert_of_mem hp)) ?_
    rintro ⟨p, hp, h1, h2⟩
    have := mem_box.mp (hD' hp)
    exact hv.2.2.2 ⟨p, Finset.mem_insert_of_mem hp, h1, h2, by omega⟩

/-- **A saturated extended stack on an interval of length at least `6` with one arc at each terminal
has type $A_4$.**

Source: derived here. -/
theorem famA4_of {a b : ℕ} (hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)} (h : ESatC a b D)
    (hda : degree D a ≤ 1) (hdb : degree D (b - 1) ≤ 1) : FamA4 a b D := by
  classical
  rw [esatC_iff_local (by omega)] at h
  obtain ⟨hsub, hnc, hdeg, hint, hsat, hL, hR, hB⟩ := h
  have hspan : (a, b - 1) ∈ D := hB hda hdb
  have hda1 : degree D a = 1 := by
    have h := degree_pos_of_mem (D := D) (p := (a, b - 1)) (v := a) hspan (_root_.Or.inl rfl)
    omega
  have hdb1 : degree D (b - 1) = 1 := by
    have h := degree_pos_of_mem (D := D) (p := (a, b - 1)) (v := b - 1) hspan
      (_root_.Or.inr rfl)
    omega
  obtain ⟨m, hm, hm2, hmb, hmu⟩ := arcs_left_one hsub hda1
  obtain ⟨r, hr, hra, hrb, hru⟩ := arcs_right_one hsub (by omega) hdb1
  have hmeq : b - 1 = m := hmu _ hspan
  have hreq : a = r := hru _ hspan
  subst hmeq
  subst hreq
  set D' := D.erase (a, b - 1) with hD'def
  have hD'sub : D' ⊆ box (a + 1) (b - 1) := by
    intro q hq
    rw [hD'def, Finset.mem_erase] at hq
    have hb := mem_box.mp (hsub hq.2)
    have h1 : q.1 ≠ a := by
      intro he
      refine hq.1 (Prod.ext he ?_)
      exact hmu q.2 (by rw [← he]; exact hq.2)
    have h2 : q.2 ≠ b - 1 := by
      intro he
      refine hq.1 (Prod.ext ?_ he)
      exact hru q.1 (by rw [← he]; exact hq.2)
    exact mem_box.mpr ⟨by omega, by omega, by omega⟩
  have hinsert : D = insert (a, b - 1) D' := (Finset.insert_erase hspan).symm
  have hsimple : Simple D := by
    refine simple_iff_degree_le_one.mpr fun v => ?_
    by_cases hv : v = a ∨ v + 1 = b
    · rcases hv with rfl | hv
      · omega
      · rw [show v = b - 1 by omega]
        omega
    · have := hdeg v
      rw [capE, ite_eq_right hv] at this
      exact this
  have hbase : Base a b D := ⟨hsub, hnc, hsimple, hint⟩
  rw [hinsert] at hbase
  have hiff := (base_insert_iff (a := a) (b := b) (by omega) hD'sub).mp hbase
  refine ⟨D', by omega, hD'sub, hinsert, hiff.1, fun v hv => ?_⟩
  -- a visible vertex of the interior would be visible from both terminals
  have hfree : Free D v := by
    intro p hp
    rw [hinsert] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · have := hv.1
      have := hv.2.1
      constructor <;> (simp only; omega)
    · exact hv.2.2.1 p hp
  have hvl : VisL a b D v := by
    refine ⟨by have := hv.1; omega, by have := hv.2.1; omega, hfree, ?_⟩
    rintro ⟨p, hp, h1, h2, h3⟩
    refine hv.2.2.2 ⟨p, ?_, h2, h3⟩
    rw [hD'def, Finset.mem_erase]
    exact ⟨by intro he; rw [he] at h1; simp only at h1; omega, hp⟩
  have hvr : VisR a b D v := by
    refine ⟨by have := hv.1; omega, by have := hv.2.1; omega, hfree, ?_⟩
    rintro ⟨p, hp, h1, h2, h3⟩
    refine hv.2.2.2 ⟨p, ?_, h1, h2⟩
    rw [hD'def, Finset.mem_erase]
    exact ⟨by intro he; rw [he] at h3; simp only at h3; omega, hp⟩
  have h1 := hL (by omega) v hvl
  have h2 := hR (by omega) v hvr
  omega

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
