/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SelectLineAction

/-!
# Selecting the active full preimages by induction on the key decomposition
-/

@[expose] public section

namespace HeinekenWitness.Select

open Key
open Subgroup hiding commutator
variable {G : Type*} [Group G]

/-- The selected factors record independence modulo the old center and the nontrivial action on
exactly the central lines that were retained. -/
inductive Sequence (V Q : Subgroup G) : Subgroup G → Subgroup G → Prop where
  /-- Begin with the ambient derived center and no selected lines. -/
  | start : Sequence V Q (J G) ⊥
  /-- Adjoin an active block with independent quotient and central line and no nonidentity fixed
  point on that line. -/
  | push {Y C D U : Subgroup G} : Sequence V Q Y C → D.Normal → J G ≤ D → D ≤ Key.R G →
      D ≤ V ⊔ J G → Nonempty (D ≃* P × U) → Elementary U → innerCenter D = J G →
      CenterBlock (J G) D → D ⊓ Y = J G → ⁅D, Y⁆ ≤ J G →
      Disjoint (lineOf D) C → lineOf D ⊓ centralizer Q = ⊥ →
      Sequence V Q (D ⊔ Y) (lineOf D ⊔ C)

/-- The accumulated block and line subgroups are normal, and the block group contains the derived
center. -/
theorem seq_basic {V Q Y C : Subgroup G} (h : Sequence V Q Y C) :
    Y.Normal ∧ J G ≤ Y ∧ C.Normal := by
  induction h with
  | start => exact ⟨inferInstance, le_rfl, inferInstance⟩
  | push _ hn _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨hy, hj, hc⟩ := ih
    exact ⟨inferInstance, hj.trans le_sup_right, inferInstance⟩

/-- Each partial sequence satisfies the center and lifting conditions over the original derived
center. -/
theorem seq_block {V Q Y C : Subgroup G} (h : Sequence V Q Y C) : CenterBlock (J G) Y := by
  induction h with
  | start =>
    have hj : J G ≤ centralizer (J G : Set G) := (show J G ≤ centralizer (Key.R G :
      Set G) from inf_le_right).trans
      (Set.centralizer_subset (show J G ≤ Key.R G from inf_le_left))
    exact ⟨inf_eq_left.mpr hj, fun x hx _ => (show J G ≤ ⁅J G, J G⁆ ⊔ J G from le_sup_right) hx⟩
  | push _ _ _ _ _ _ _ _ hcb _ hcom _ _ ih => exact block_join hcb ih hcom

private theorem block_of_atom {D W U : Subgroup G} (d : D ≤ Key.R G) (j : J G ≤ D)
    (hw : Nonempty (W ≃* P)) (hu : U ≤ J G) (hD : D = W ⊔ U) (zD : innerCenter D = J G) :
    CenterBlock (J G) D := by
  have wD : W ≤ D := hD ▸ le_sup_left
  have hWC : Commuting W (J G) := fun w hh _ hz => mem_centralizer_iff.mp hz.2 w (d (wD hh))
  have hJ : D = W ⊔ J G := le_antisymm ((hD.trans_le (sup_le_sup_left hu _))) (sup_le wD j)
  have wz : innerCenter W ≤ J G := by
    rintro x ⟨hx, hxc⟩; rw [← zD]; refine ⟨wD hx, mem_centralizer_iff.mpr ?_⟩
    intro y hy; obtain ⟨w, hw, u, hu', rfl⟩ := decompose_join (fun w h u h' => hWC w h u (hu h') :
      Commuting W U) (hD ▸ hy)
    have he : Commute w x := mem_centralizer_iff.mp hxc w hw
    exact (he.mul_left (hWC x hx u (hu hu')).symm).eq
  exact hJ.symm ▸ copy_block hw hWC (fun x hx _ hz => mem_centralizer_iff.mp hz.2 x hx.1) wz

private theorem select_aux (h : Member G) (V Q : Subgroup G) [V.Normal] (vR : V ≤ Key.R G)
    (hQ : IsPGroup 5 Q) (hV : ⁅Key.R G, Q⁆ ≤ V) {Y C : Subgroup G} (f : Factors G Y C) :
    Y ≤ Key.R G ∧ (innerCenter Y ⊓ ⁅Y, Y⁆ ≤ J G → C ≤ J G →
      ∃ L M F : Subgroup G, Sequence V Q L M ∧ L ≤ Y ∧ L ≤ V ⊔ J G ∧ ⁅Y, Q⁆ ≤ L ∧ M ≤ V ∧
        C = M ⊔ F ∧ F ≤ centralizer Q) := by
  have vC : Commuting V (J G) := fun x hx _ hz => mem_centralizer_iff.mp hz.2 x (vR hx)
  induction f with
  | start =>
    exact ⟨inf_le_left, fun _ _ => ⟨J G, ⊥, center G, .start, le_rfl, le_sup_right,
      commutator_le_left _ _, bot_le,
      (bot_sup_eq _).symm, center_le_centralizer _⟩⟩
  | @append Y C D W U _ dN jD dR hw uJ hD hwu hdy hm hdis ih =>
    obtain ⟨yR, ih'⟩ := ih
    refine ⟨sup_le dR yR, fun ha hC => ?_⟩
    obtain ⟨L, M, F, seq, hLY, hlV, hYQ, hMV, hCeq, hF⟩ := ih'
      (subanchor (sup_comm D Y ▸ ha) yR ((commutator_comm Y D).trans_le hm))
        ((show C ≤ lineOf D ⊔ C from le_sup_right).trans hC)
    obtain ⟨nL, jL, nM⟩ := seq_basic seq
    have zD : innerCenter D = J G := (local_center hD dR uJ hw (subanchor ha dR hm)).antisymm
      (le_inf jD (inf_le_right.trans (Set.centralizer_subset dR)))
    have wD : W ≤ D := hD ▸ le_sup_left
    have hWC : Commuting W U := fun w h _ h' => mem_centralizer_iff.mp (uJ h').2 w (dR (wD h))
    let e := identify hw.some hWC hwu hD
    have eU := elementary_le (derived_center_elementary h) uJ
    obtain ⟨hcard, p, hp, he⟩ := line_power e eU zD
    rcases active_or_trivial e eU zD hQ with hin | hact
    · refine ⟨L, M, lineOf D ⊔ F, seq, hLY.trans le_sup_right, hlV, ?_, hMV, ?_,
        sup_le (inactive_fixed dR p hp he h hin) hF⟩
      · rw [commutator_comm]; exact join_mod_normal ((commutator_comm Q D).trans_le (hin.trans jL))
          ((commutator_comm Q Y).trans_le hYQ)
      · rw [hCeq]; ac_rfl
    · have dV : D ≤ V ⊔ J G :=
        hact.trans (sup_le_sup_right ((commutator_mono dR le_rfl).trans hV) _)
      have hDI : D ⊓ L = J G := (inf_le_inf_left D hLY).trans hdy.le |>.antisymm (le_inf jD jL)
      have hmL : ⁅D, L⁆ ≤ J G := (commutator_mono le_rfl hLY).trans hm
      have dC : Commuting D (J G) := fun x hx _ hz => mem_centralizer_iff.mp hz.2 x (dR hx)
      have hline : lineOf D ≤ V := inf_le_left.trans ((slice_commutator jD dV dC vC).ge.trans
        ((commutator_le_self (V ⊓ D)).trans inf_le_left))
      have hM : M ≤ C := hCeq ▸ le_sup_left
      have hs := Sequence.push seq dN jD dR dV ⟨e⟩ eU zD (block_of_atom dR jD hw uJ hD zD) hDI hmL
        (hdis.mono_right hM) (active_fixed_bot jD h p hp he hcard hact)
      have normJoin : (D ⊔ L).Normal := inferInstance
      refine ⟨D ⊔ L, lineOf D ⊔ M, F, hs, sup_le_sup_left hLY _, sup_le dV hlV,
        ?_, sup_le hline hMV, ?_, hF⟩
      · rw [commutator_comm]; exact join_mod_normal ((commutator_le_right Q D).trans le_sup_left)
          ((commutator_comm Q Y).trans_le (hYQ.trans le_sup_right))
      · rw [hCeq, sup_assoc]

/-- The active product is exactly `N' Z(T')`, and the selected central lines lie in `N'` while
the remaining part of the old center is fixed by the Sylow subgroup of `N`. -/
theorem select_factors (h : Member G) (N : Subgroup G) [N.Normal] (hp :
    PerfectAt 11 N) (Q : Sylow 5 N) :
    ∃ M F : Subgroup G, Sequence (der N) (Q.toSubgroup.map N.subtype) (der N ⊔ J G) M ∧
      M ≤ der N ∧ J G = M ⊔ F ∧ F ≤ centralizer (Q.toSubgroup.map N.subtype : Set G) := by
  let X := Q.toSubgroup.map N.subtype
  have hd := der_inter h N hp
  have vr : der N ≤ Key.R G := hd.le.trans inf_le_left
  have hn : ⁅Key.R G, X⁆ ≤ der N := (le_inf (commutator_le_left _ _)
    ((commutator_mono le_rfl (map_subtype_le _)).trans (commutator_le_right _ _))).trans hd.ge
  obtain ⟨L, M, F, seq, _, hL, hc, hM, hJ, hF⟩ := (select_aux h (der N) X vr (Q.isPGroup.map _)
    hn h.factors).2 inf_le_left le_rfl
  have hV := (normal_sylow_action h N hp Q).1.ge.trans ((commutator_mono vr le_rfl).trans hc)
  have hEq := hL.antisymm (sup_le hV (seq_basic seq).2.1)
  exact ⟨M, F, hEq ▸ seq, hM, hJ, hF⟩

end HeinekenWitness.Select
