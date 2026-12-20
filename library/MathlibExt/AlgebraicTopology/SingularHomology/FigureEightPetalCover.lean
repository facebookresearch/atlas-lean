/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.CyclicWedge
public import MathlibExt.Topology.Category.TopCat.OrderedTwoSetCover
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic

/-! # The two petal neighborhoods in the figure eight -/

public noncomputable section
open Set Topology Function
open scoped unitInterval ContinuousMap
namespace PetalProduct
local notation "T" => UnitAddCircle
local notation "W" => CyclicWedgeCover.base (0 : UnitAddCircle)

@[expose]
def petal (b : Bool) : C(T, W) := if b then
  ⟨CyclicWedgeCover.baseAttachment 0, (continuous_const.prodMk continuous_id).subtype_mk _⟩
  else ⟨CyclicWedgeCover.baseCircle 0, (continuous_id.prodMk continuous_const).subtype_mk _⟩

lemma petal_false (u : T) : petal false u = CyclicWedgeCover.baseCircle 0 u := by rfl
lemma petal_true (u : T) : petal true u = CyclicWedgeCover.baseAttachment 0 u := by rfl

@[expose]
def readPetal (b : Bool) : C(W, T) := if b then
  ⟨fun w ↦ w.val.2, continuous_snd.comp continuous_subtype_val⟩
  else ⟨fun w ↦ w.val.1, continuous_fst.comp continuous_subtype_val⟩

lemma read_on_petal (b c : Bool) (u : T) : readPetal b (petal c u) = if b = c then u else 0 := by
  cases b <;> cases c <;> rfl

private def tip : T := ((-(1 / 2) : ℝ) : T)
private lemma tip_ne : (0 : T) ≠ tip := by
  change ((0 : ℝ) : T) ≠ ((-(1 / 2) : ℝ) : T)
  intro h; have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (p := (1 : ℝ)) (a := -(1 / 2)) (x := (0 : ℝ)) (y := -(1 / 2)) (by constructor <;> norm_num)
    (by constructor <;> norm_num)).mp h
  norm_num at eq
private abbrev Arc := {u : T // u ≠ tip}
private def chart := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-(1 / 2))
private def liftArc (u : Arc) : ℝ := chart.symm u.val
private lemma lift_mem (u : Arc) : liftArc u ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 2) + 1) :=
  chart.map_target u.prop
private lemma lift_cont : Continuous liftArc :=
  chart.continuousOn_invFun.comp_continuous continuous_subtype_val (fun u ↦ u.prop)
private def zeroArc : Arc := ⟨0, tip_ne⟩
private lemma lift_zero : liftArc zeroArc = 0 := by
  exact chart.left_inv (x := (0 : ℝ)) (by change _ ∈ Ioo _ _; constructor <;> norm_num)

private def shrink (t : I) (u : Arc) : Arc := by
  let x := (1 - t.val) * liftArc u
  have hu := lift_mem u
  have hx : x ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
    dsimp [x]; rcases hu with ⟨hu, hv⟩
    constructor
    · by_cases ht : t.val = 1
      · rw [ht]; norm_num
      · nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne t.prop.2 ht))
          (show 0 < liftArc u + 1 / 2 by linarith), t.prop.1]
    · by_cases ht : t.val = 1
      · rw [ht]; norm_num
      · nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne t.prop.2 ht)) (sub_pos.mpr hv), t.prop.1]
  exact ⟨chart x, chart.map_source hx⟩

private lemma shrink_cont : Continuous (fun q : I × Arc ↦ shrink q.1 q.2) := by
  apply Continuous.subtype_mk
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (lift_cont.comp continuous_snd))
private lemma shrink_start (u : Arc) : shrink 0 u = u := by
  apply Subtype.ext; change chart ((1 - (0 : ℝ)) * liftArc u) = u.val
  rw [sub_zero, one_mul]; exact chart.right_inv u.prop
private lemma shrink_end (u : Arc) : shrink 1 u = zeroArc := by
  apply Subtype.ext; change (((1 - (1 : ℝ)) * liftArc u : ℝ) : T) = 0; simp
private lemma shrink_origin (t : I) (u : Arc) (h : u.val = 0) : (shrink t u).val = 0 := by
  have eq : u = zeroArc := Subtype.ext h
  change (((1 - t.val) * liftArc u : ℝ) : T) = 0; rw [eq, lift_zero]; simp

def leftSide : Set W := {w | w.val.2 ≠ tip}
def rightSide : Set W := {w | w.val.1 ≠ tip}

@[expose]
def cover : AlgebraicTopology.OrderedTwoSetCover where
  X := TopCat.of W
  left := leftSide
  right := rightSide
  interior_cover := by
    have l : IsOpen leftSide :=
      isOpen_compl_singleton.preimage (continuous_snd.comp continuous_subtype_val)
    have r : IsOpen rightSide :=
      isOpen_compl_singleton.preimage (continuous_fst.comp continuous_subtype_val)
    rw [l.interior_eq, r.interior_eq]; rintro ⟨⟨u, v⟩, h⟩ _
    rcases h with h | h
    · right; change u ≠ tip; change u = 0 at h; rw [h]; exact tip_ne
    · left; change v ≠ tip; change v = 0 at h; rw [h]; exact tip_ne

lemma mem_cover_left (w : W) : w ∈ cover.left ↔ w.val.2 ≠ ((-(1 / 2) : ℝ) : T) := Iff.rfl
lemma mem_cover_right (w : W) : w ∈ cover.right ↔ w.val.1 ≠ ((-(1 / 2) : ℝ) : T) := Iff.rfl

private def flip : W ≃ₜ W := (Homeomorph.prodComm T T).subtype fun _ ↦ or_comm
private def flipSides : leftSide ≃ₜ rightSide := flip.subtype fun _ ↦ Iff.rfl

private def leftIn : C(T, leftSide) :=
  ⟨fun u ↦ ⟨petal false u, tip_ne⟩, (petal false).continuous.subtype_mk _⟩
private def leftOut : C(leftSide, T) := (readPetal false).comp ⟨Subtype.val, continuous_subtype_val⟩
private def retractStep (t : I) (w : leftSide) : leftSide := by
  let v : Arc := ⟨w.val.val.2, w.prop⟩
  refine ⟨⟨(w.val.val.1, (shrink t v).val), ?_⟩, (shrink t v).prop⟩
  exact w.val.prop.imp id (fun h ↦ shrink_origin t v h)

private lemma retract_cont : Continuous (fun u : I × leftSide ↦ retractStep u.1 u.2) := by
  apply Continuous.subtype_mk; apply Continuous.subtype_mk
  have cw : Continuous (fun u : I × leftSide ↦ u.2.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  refine (continuous_fst.comp cw).prodMk ?_
  have cv : Continuous (fun u : I × leftSide ↦ (⟨u.2.val.val.2, u.2.prop⟩ : Arc)) :=
    (continuous_snd.comp cw).subtype_mk _
  exact continuous_subtype_val.comp (shrink_cont.comp (continuous_fst.prodMk cv))

private def leftEquiv : T ≃ₕ leftSide where
  toFun := leftIn
  invFun := leftOut
  left_inv := by exact ContinuousMap.Homotopic.refl _
  right_inv := by
    apply Nonempty.intro; apply ContinuousMap.Homotopy.symm
    exact { toFun := fun q ↦ retractStep q.1 q.2
            continuous_toFun := retract_cont
            map_zero_left := fun u ↦ by
              apply Subtype.ext; apply Subtype.ext; refine Prod.ext rfl ?_
              exact congrArg Subtype.val (shrink_start ⟨u.val.val.2, u.prop⟩)
            map_one_left := fun u ↦ by
              apply Subtype.ext; apply Subtype.ext; refine Prod.ext rfl ?_
              exact congrArg Subtype.val (shrink_end ⟨u.val.val.2, u.prop⟩) }

def petalLeft : T ≃ₕ cover.left := leftEquiv
def petalRight : T ≃ₕ cover.right := leftEquiv.trans flipSides.toHomotopyEquiv
lemma petalLeft_val (u : T) : (petalLeft u).val = petal false u := by rfl
lemma petalRight_val (u : T) : (petalRight u).val = petal true u := by rfl

private abbrev Crossing := (cover.left ∩ cover.right : Set W)
private def crossingOrigin : Crossing := ⟨petal false 0, tip_ne, tip_ne⟩

private def shrinkCross (t : I) (w : Crossing) : Crossing := by
  let x : Arc := ⟨w.val.val.1, w.prop.2⟩
  let y : Arc := ⟨w.val.val.2, w.prop.1⟩
  exact ⟨⟨((shrink t x).val, (shrink t y).val), w.val.prop.imp (shrink_origin t x)
    (shrink_origin t y)⟩, (shrink t y).prop, (shrink t x).prop⟩

instance overlap_contractible : ContractibleSpace (cover.left ∩ cover.right : Set W) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨crossingOrigin, ⟨?_⟩⟩
  refine { toFun := fun q ↦ shrinkCross q.1 q.2
           continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }
  · apply Continuous.subtype_mk; apply Continuous.subtype_mk
    have cw : Continuous (fun u : I × Crossing ↦ u.2.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have cx : Continuous (fun u : I × Crossing ↦ (⟨u.2.val.val.1, u.2.prop.2⟩ : Arc)) :=
      (continuous_fst.comp cw).subtype_mk _
    have cy : Continuous (fun u : I × Crossing ↦ (⟨u.2.val.val.2, u.2.prop.1⟩ : Arc)) :=
      (continuous_snd.comp cw).subtype_mk _
    exact (continuous_subtype_val.comp (shrink_cont.comp (continuous_fst.prodMk cx))).prodMk
      (continuous_subtype_val.comp (shrink_cont.comp (continuous_fst.prodMk cy)))
  · intro u; apply Subtype.ext; apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (shrink_start ⟨u.val.val.1, u.prop.2⟩))
      (congrArg Subtype.val (shrink_start ⟨u.val.val.2, u.prop.1⟩))
  · intro u; apply Subtype.ext; apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (shrink_end ⟨u.val.val.1, u.prop.2⟩))
      (congrArg Subtype.val (shrink_end ⟨u.val.val.2, u.prop.1⟩))

lemma petals_cover (w : W) : (∃ u, petal false u = w) ∨ ∃ u, petal true u = w := by
  rcases w with ⟨⟨u, v⟩, h⟩; rcases h with h | h
  · right; refine ⟨v, Subtype.ext (Prod.ext h.symm rfl)⟩
  · left; refine ⟨u, Subtype.ext (Prod.ext rfl h.symm)⟩

lemma wedge_pathConnected : PathConnectedSpace W := by
  have onto : Surjective ((↑) : ℝ → T) := QuotientAddGroup.mk'_surjective _
  let _ : PathConnectedSpace T := onto.pathConnectedSpace (AddCircle.continuous_mk' (1 : ℝ))
  let o := petal false 0
  have meet (b : Bool) : petal b 0 = o := by cases b <;> rfl
  have j (w : W) : Joined o w := by
    rcases petals_cover w with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [← meet false]; exact (PathConnectedSpace.joined 0 u).map (petal false).continuous
    · rw [← meet true]; exact (PathConnectedSpace.joined 0 u).map (petal true).continuous
  exact ⟨⟨o⟩, fun x y ↦ (j x).symm.trans (j y)⟩

end PetalProduct
