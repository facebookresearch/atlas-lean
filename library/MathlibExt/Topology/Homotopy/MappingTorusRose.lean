/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.MappingTorusPresentation
public import MathlibExt.Topology.Covering.SquareGridCommutator
import all MathlibExt.Topology.Covering.SquareGridCommutator
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.FundamentalGroupIso
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.GroupTheory.FreeGroup.Basic
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenKernel
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenSurjectivity
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Marked fundamental group of the two coordinate circles

Thicken each circle in the coordinate wedge by a slit arc of the other circle.
The intersection contracts by shrinking both arcs, so the only overlap relators in
the two-set van Kampen map are trivial. The coordinate-basis proof is adapted from
`MathlibExt/Topology/Homotopy/CommonLongitudeTori/Rose.lean` in ATLAS #47526.
-/

public noncomputable section
open Set Function Topology ContinuousMap FundamentalGroup unitInterval
open MathlibExt.Topology.Homotopy.VanKampenWanted
namespace MappingTorusPresentation.RoseFiber
local notation "Rose" => CyclicWedgeCover.base (0 : UnitAddCircle)

local notation "lobe" => GridComb.axis
local notation "vertex" => GridComb.hub
lemma lobe_zero (k : Bool) : lobe k 0 = vertex := by cases k <;> rfl

private def cut : UnitAddCircle := ((-(1 / 2) : ℝ) : UnitAddCircle)
private def chart := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-(1 / 2))
private def arc : Set UnitAddCircle := {cut}ᶜ
private lemma in_arc : (0 : UnitAddCircle) ∈ arc := by
  have h := chart.map_source' (x := (0 : ℝ))
    (show -(1 / 2 : ℝ) < 0 ∧ 0 < -(1 / 2 : ℝ) + 1 by norm_num)
  exact h
private def arcEquiv : Ioo (-(1 / 2 : ℝ)) (-(1 / 2) + 1) ≃ₜ arc := chart.toHomeomorphSourceTarget
private def slide (z : I × arc) : arc := arcEquiv ⟨(1 - z.1.val) * (arcEquiv.symm z.2).val, by
  obtain ⟨ha, hb⟩ := (arcEquiv.symm z.2).property
  have t0 := z.1.2.1; have t1 := z.1.2.2
  change -(1 / 2 : ℝ) < _ ∧ _ < -(1 / 2 : ℝ) + 1
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr ha.le),
    mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr hb.le)]⟩
private lemma cont_slide : Continuous slide := arcEquiv.continuous.comp (Continuous.subtype_mk
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp (arcEquiv.symm.continuous.comp continuous_snd))) _)
private lemma slide_start (z : arc) : slide (0, z) = z := by
  unfold slide; rw [← arcEquiv.apply_symm_apply z]; congr 1; apply Subtype.ext; simp
private lemma slide_end (z : arc) : (slide (1, z)).val = 0 := by
  change (((1 - (1 : I).val) * _ : ℝ) : UnitAddCircle) = 0; simp
private lemma slide_zero (t : I) : (slide (t, ⟨0, in_arc⟩)).val = 0 := by
  have e : (arcEquiv.symm ⟨0, in_arc⟩).val = 0 := by
    have h : (⟨0, in_arc⟩ : arc) = arcEquiv ⟨0, by norm_num⟩ := rfl
    rw [h, arcEquiv.symm_apply_apply]
  change (((1 - t.val) * _ : ℝ) : UnitAddCircle) = 0; rw [e]; simp

private def flip (k : Bool) : Rose ≃ₜ Rose := by
  cases k with
  | false => exact Homeomorph.refl _
  | true => exact { toFun := fun z => ⟨z.val.swap, z.2.symm⟩
                    invFun := fun z => ⟨z.val.swap, z.2.symm⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl
                    continuous_toFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _
                    continuous_invFun :=
                      (continuous_swap.comp continuous_subtype_val).subtype_mk _ }
private lemma flip_vertex (k : Bool) : flip k vertex = vertex := by cases k <;> rfl
private lemma flip_lobe (k : Bool) (x : UnitAddCircle) :
    flip k (lobe k x) = CyclicWedgeCover.baseCircle 0 x := by cases k <;> rfl
private def half (k : Bool) : Set Rose := {z | (flip k z).val.2 ∈ arc}
private lemma half_open (k : Bool) : IsOpen (half k) := isClosed_singleton.isOpen_compl.preimage
  (continuous_snd.comp (continuous_subtype_val.comp (flip k).continuous))
private lemma vhalf (k : Bool) : vertex ∈ half k := by
  change (flip k vertex).val.2 ∈ arc; rw [flip_vertex]; exact in_arc
private lemma cover : half false ∪ half true = univ := by
  apply Set.eq_univ_of_forall; intro z
  rcases z.2 with e | e
  · right; change z.val.1 ∈ arc; rw [e]; exact in_arc
  · left; change z.val.2 ∈ arc; rw [e]; exact in_arc
private def sect (k : Bool) : C(UnitAddCircle, half k) :=
  ⟨fun x => ⟨lobe k x, by change (flip k (lobe k x)).val.2 ∈ arc; rw [flip_lobe]; exact in_arc⟩,
    (lobe k).continuous.subtype_mk _⟩
private def retract (k : Bool) : C(half k, UnitAddCircle) :=
  ⟨fun z => (flip k z.val).val.1, continuous_fst.comp
    (continuous_subtype_val.comp ((flip k).continuous.comp continuous_subtype_val))⟩
private lemma retract_sect (k : Bool) (x : UnitAddCircle) : retract k (sect k x) = x := by
  cases k <;> rfl
private def motion (k : Bool) (z : I × half k) : half k := by
  let w := flip k z.2.val
  let a := slide (z.1, ⟨w.val.2, z.2.property⟩)
  let r : Rose := ⟨(w.val.1, a.val), by
    rcases w.2 with h|h
    · exact Or.inl h
    · exact Or.inr ((congrArg Subtype.val (congrArg (fun s : arc => slide (z.1, s))
        (show (⟨w.val.2, z.2.2⟩ : arc) = ⟨0, in_arc⟩ from Subtype.ext h))).trans (slide_zero _))⟩
  exact ⟨(flip k).symm r, by change (flip k ((flip k).symm r)).val.2 ∈ arc
                             rw [(flip k).apply_symm_apply]; exact a.2⟩
private lemma cont_motion (k : Bool) : Continuous (motion k) := by
  let w (z : I × half k) := flip k z.2.val
  have hw : Continuous w := (flip k).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have ha := (cont_slide.comp (continuous_fst.prodMk
    ((continuous_snd.comp (continuous_subtype_val.comp hw)).subtype_mk (fun z => z.2.property))))
  apply Continuous.subtype_mk
  exact (flip k).symm.continuous.comp (((continuous_fst.comp
    (continuous_subtype_val.comp hw)).prodMk (continuous_subtype_val.comp ha)).subtype_mk _)
private def halfEquiv (k : Bool) : (half k) ≃ₕ UnitAddCircle where
  toFun := retract k
  invFun := sect k
  left_inv := by
    apply Homotopic.symm
    refine ⟨{ toFun := motion k
              continuous_toFun := cont_motion k
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro z; apply Subtype.ext; apply (flip k).injective
      change flip k ((flip k).symm _) = flip k z.val
      rw [(flip k).apply_symm_apply]; apply Subtype.ext
      exact Prod.ext rfl (congrArg Subtype.val (slide_start _))
    · intro z; apply Subtype.ext; apply (flip k).injective
      change flip k ((flip k).symm _) = flip k (lobe k _)
      rw [(flip k).apply_symm_apply, flip_lobe]; apply Subtype.ext
      exact Prod.ext rfl (slide_end _)
  right_inv := by
    rw [show (retract k).comp (sect k) = .id _ from ContinuousMap.ext (retract_sect k)]

private def crossMotion (z : I × (half false ∩ half true : Set Rose)) :
    (half false ∩ half true : Set Rose) := by
  let x := slide (z.1, ⟨z.2.val.val.1, z.2.2.2⟩)
  let y := slide (z.1, ⟨z.2.val.val.2, z.2.2.1⟩)
  have keep (a : arc) (ha : a.val = 0) : (slide (z.1, a)).val = 0 := by
    rw [show a = ⟨0, in_arc⟩ from Subtype.ext ha]; exact slide_zero _
  exact ⟨⟨(x.val, y.val), z.2.val.2.imp (keep _ ) (keep _)⟩, y.2, x.2⟩

private lemma contractible_cross : ContractibleSpace (half false ∩ half true : Set Rose) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨⟨vertex, vhalf false, vhalf true⟩, ⟨?_⟩⟩
  refine { toFun := crossMotion
           continuous_toFun := ?_
           map_zero_left := ?_
           map_one_left := ?_ }
  · apply Continuous.subtype_mk; apply Continuous.subtype_mk
    apply Continuous.prodMk <;> apply continuous_subtype_val.comp <;> apply cont_slide.comp
    · exact continuous_fst.prodMk ((continuous_fst.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
    · exact continuous_fst.prodMk ((continuous_snd.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  · intro z; exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val (slide_start _))
      (congrArg Subtype.val (slide_start _))))
  · intro z; exact Subtype.ext (Subtype.ext (Prod.ext (slide_end _) (slide_end _)))

private lemma pcHalf (k : Bool) : IsPathConnected (half k) := by
  apply isPathConnected_iff_pathConnectedSpace.mpr
  have he := halfEquiv k
  refine ⟨⟨⟨vertex, vhalf k⟩⟩, fun x y => ?_⟩
  exact (show Joined x (he.invFun (he x)) from ⟨(he.left_inv.some.evalAt x).symm⟩).trans
    (((PathConnectedSpace.joined (he x) (he y)).map he.invFun.continuous).trans
      ⟨he.left_inv.some.evalAt y⟩)

private def inclusion (k : Bool) : FundamentalGroup (half k) ⟨vertex, vhalf k⟩ →*
    FundamentalGroup Rose vertex :=
  FundamentalGroup.map (inclusionSub (half k)) (⟨vertex, vhalf k⟩ : half k)
private def combine := Monoid.Coprod.lift (inclusion false) (inclusion true)
private lemma combine_bijective : Bijective combine := by
  let b : (half false ∩ half true : Set Rose) := ⟨vertex, vhalf false, vhalf true⟩
  let := contractible_cross
  have cross : IsPathConnected (half false ∩ half true) :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  constructor
  · apply combine.ker_eq_bot_iff.mp
    have h := ker_vanKampen_two _ _ (half_open false) (half_open true) cover cross b
    change (Monoid.Coprod.lift (inclusion false) (inclusion true)).ker = ⊥
    rw [show (Monoid.Coprod.lift (inclusion false) (inclusion true)).ker = _ from h]
    apply le_antisymm _ bot_le
    apply Subgroup.normalClosure_le_normal (N := (⊥ : Subgroup (Monoid.Coprod
      (FundamentalGroup (half false) ⟨vertex, vhalf false⟩)
      (FundamentalGroup (half true) ⟨vertex, vhalf true⟩))))
    rintro _ ⟨w, rfl⟩; rw [Subsingleton.elim w 1]; simp only [map_one, inv_one, mul_one]
    exact Subgroup.one_mem _
  · let U (i : Bool) : TopologicalSpace.Opens Rose := ⟨half i, half_open i⟩
    have hu : TopologicalSpace.IsOpenCover U := TopologicalSpace.IsOpenCover.of_sets half_open
      (by
        apply Set.eq_univ_of_forall; intro z
        have hz : z ∈ half false ∪ half true := cover ▸ mem_univ z
        exact hz.elim (fun h => mem_iUnion.mpr ⟨false, h⟩) (fun h => mem_iUnion.mpr ⟨true, h⟩))
    have hi (i j : Bool) : IsPathConnected ((U i : Set Rose) ∩ U j) := by
      change IsPathConnected (half i ∩ half j); cases i <;> cases j
      · simpa only [inter_self] using pcHalf false
      · exact cross
      · exact inter_comm (half false) (half true) ▸ cross
      · simpa only [inter_self] using pcHalf true
    have onto : Surjective (Monoid.CoprodI.lift inclusion) :=
      vanKampen_surjective U vhalf hu fun i j _ ↦ hi i j
    apply MonoidHom.range_eq_top.mp
    have e := MonoidHom.range_eq_top.mpr onto
    rw [Monoid.CoprodI.range_eq_iSup, iSup_bool_eq, sup_comm] at e
    simpa only [combine, Monoid.Coprod.range_lift] using e

private def intoHalf (k : Bool) : FundamentalGroup UnitAddCircle 0 ≃*
    FundamentalGroup (half k) (⟨vertex, vhalf k⟩ : half k) :=
  mulEquivOfHomotopyEquivAt (halfEquiv k).symm _ _ (Subtype.ext (lobe_zero k))
private lemma inclusion_half (k : Bool) (g : FundamentalGroup UnitAddCircle 0) :
    inclusion k (intoHalf k g) = mapOfEq (lobe k) (lobe_zero k) g := by
  have e : sect k 0 = ⟨vertex, vhalf k⟩ := Subtype.ext (lobe_zero k)
  have z := mapOfEq_comp (sect k) (inclusionSub (half k)) e rfl (lobe_zero k)
  rw [mapOfEq_rfl] at z; exact (DFunLike.congr_fun z g).symm

private def integersToFree :
    Monoid.Coprod (Multiplicative ℤ) (Multiplicative ℤ) ≃* FreeGroup Bool := by
  let f := Monoid.Coprod.lift (zpowersHom _ (FreeGroup.of false)) (zpowersHom _ (FreeGroup.of true))
  let g : FreeGroup Bool →* Monoid.Coprod (Multiplicative ℤ) (Multiplicative ℤ) :=
    FreeGroup.lift (fun k : Bool => if k then Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))
      else Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ℤ)))
  refine MonoidHom.toMulEquiv f g ?_ ?_
  · apply Monoid.Coprod.hom_ext <;> apply (zpowersHom _).symm.injective <;> simp [f, g]
  · apply FreeGroup.ext_hom; intro k; cases k <;> simp [f, g]

private def windHalf (k : Bool) := (intoHalf k).symm.trans (AddCircle.windingNumberIso (p := 1) 0)

-- The coordinate-lobe basis and its proof are adapted privately from ATLAS #47526,
-- `CommonLongitudeTori/Rose.lean` (same repository and copyright).
private def roseCoordinates : FundamentalGroup Rose vertex ≃* FreeGroup Bool :=
  ((MulEquiv.ofBijective combine combine_bijective).symm.trans
    (MulEquiv.coprodCongr (windHalf false) (windHalf true))).trans integersToFree

private lemma roseCoordinates_lobe (k : Bool) (g : FundamentalGroup UnitAddCircle 0) :
    roseCoordinates (mapOfEq (lobe k) (lobe_zero k) g) =
      FreeGroup.of k ^ AddCircle.windingNumber g := by
  rw [← inclusion_half k g]
  have cancel (x) : (MulEquiv.ofBijective combine combine_bijective).symm (combine x) = x :=
    (MulEquiv.ofBijective combine combine_bijective).symm_apply_apply x
  cases k with
  | false =>
    rw [show inclusion false (intoHalf false g) =
      combine (Monoid.Coprod.inl (intoHalf false g)) from rfl]
    simp [roseCoordinates, cancel, MulEquiv.coprodCongr, integersToFree, windHalf,
      AddCircle.windingNumber]
  | true =>
    rw [show inclusion true (intoHalf true g) =
      combine (Monoid.Coprod.inr (intoHalf true g)) from rfl]
    simp [roseCoordinates, cancel, MulEquiv.coprodCongr, integersToFree, windHalf,
      AddCircle.windingNumber]

private def circleTransport {a b : UnitAddCircle} (h : a = b) (p : Path a a) :
    FundamentalGroup UnitAddCircle b := h ▸ FundamentalGroup.fromPath (.mk p)
public def turn : FundamentalGroup UnitAddCircle 0 :=
  circleTransport (by simp : ((0 : ℝ) : UnitAddCircle) = 0) (AddCircle.zsmulLoop 1 0 1)
public theorem turn_path : turn = fromPath (.mk ((AddCircle.zsmulLoop (1 : ℝ) 0 1).cast
    (by simp : (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle)) (by simp))) := by
  have cast {a b : UnitAddCircle} (e : a = b) (p : Path a a) : circleTransport e p =
      fromPath (.mk (p.cast e.symm e.symm)) := by subst b; rfl
  exact cast _ _
public theorem turn_winding : AddCircle.windingNumber turn = 1 := by
  have h {a b : UnitAddCircle} (e : a = b) (p : Path a a) : AddCircle.windingNumber
    (circleTransport e p) = AddCircle.windingNumber (FundamentalGroup.fromPath (.mk p)) := by
    subst b; rfl
  exact (h (by simp : ((0 : ℝ) : UnitAddCircle) = 0) (AddCircle.zsmulLoop 1 0 1)).trans
    (AddCircle.windingNumber_zsmulLoop (p := 1) 0 1)
public theorem roseTurn_eq (k : Bool) :
    GridComb.positive k = mapOfEq (lobe k) (lobe_zero k) turn := by
  rw [turn_path, FundamentalGroup.mapOfEq_apply]
  have h : GridComb.petal k = (((AddCircle.zsmulLoop (1 : ℝ) 0 1).cast
      (by simp : (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle)) (by simp)).map
      (lobe k).continuous).cast (lobe_zero k).symm (lobe_zero k).symm := by
    ext : 1
    funext t
    rw [GridComb.petal_at]
    change lobe k (t.val : UnitAddCircle) =
      lobe k (((1 : ℤ) • (t.val * 1 : ℝ) + 0 : ℝ) : UnitAddCircle)
    simp
  exact congrArg (fun p : Path vertex vertex => fromPath (.mk p)) h
private lemma marked (k : Bool) : roseCoordinates (GridComb.positive k) = FreeGroup.of k := by
  rw [roseTurn_eq, roseCoordinates_lobe, turn_winding, zpow_one]
private lemma empty_ok : ∀ r ∈ (∅ : Set (FreeGroup Bool)), FreeGroup.lift
    (FreeGroup.of : Bool → FreeGroup Bool) r = 1 := fun _ h ↦ h.elim
private def noRelators : PresentedGroup (∅ : Set (FreeGroup Bool)) ≃* FreeGroup Bool := by
  let F := PresentedGroup.toGroup (f := (FreeGroup.of : Bool → FreeGroup Bool)) (rels := ∅) empty_ok
  let B := PresentedGroup.mk (∅ : Set (FreeGroup Bool))
  refine MonoidHom.toMulEquiv F B ?_ ?_
  · apply PresentedGroup.ext; intro i; exact congrArg B (PresentedGroup.toGroup.of empty_ok)
  · apply FreeGroup.ext_hom; intro i; exact PresentedGroup.toGroup.of empty_ok
private lemma empty_mk (w : FreeGroup Bool) : noRelators (PresentedGroup.mk ∅ w) = w := by
  have eq : noRelators.toMonoidHom.comp (PresentedGroup.mk ∅) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro _; exact PresentedGroup.toGroup.of empty_ok
  exact DFunLike.congr_fun eq w

/-- **The mapping torus of a based self-map of the figure eight has two conjugation relations.**
In the ordered positive-lobe basis, read the image of each lobe under the induced map as
a word in $a,b$. The fundamental group has generators $a,b,t$ and the two relations
$tat^{-1}=f_*(a)$ and $tbt^{-1}=f_*(b)$. The first two letters are the time-one lobe
loops; the third follows the common vertex from time one to time zero.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 11, p. 53. The explicit loop markings are derived here. -/
public theorem rose (f : C(Rose, Rose)) (hf : f vertex = vertex) :
    ∃ κ : FundamentalGroup Rose vertex ≃* FreeGroup Bool,
    (∀ i, κ (GridComb.positive i) = FreeGroup.of i) ∧
    ∃ E : PresentedGroup (relators ∅ (fun i ↦ κ (mapOfEq f hf (GridComb.positive i)))) ≃*
      FundamentalGroup _ (fiber f vertex),
      E (.of none) = stable f vertex hf ∧ ∀ i, E (.of (some i)) = map (fiber f) vertex
        (GridComb.positive i) := by
  have hv : (half false ∩ half true).Nonempty := ⟨vertex, vhalf false, vhalf true⟩
  have pc := (pcHalf false).union (pcHalf true) hv
  rw [cover] at pc
  let : PathConnectedSpace Rose := pathConnectedSpace_iff_univ.mpr pc
  let e := noRelators.trans roseCoordinates.symm
  have ev (w) : e (PresentedGroup.mk ∅ w) = roseCoordinates.symm w :=
    congrArg roseCoordinates.symm (empty_mk w)
  have mark (i) : e (PresentedGroup.of i) = GridComb.positive i :=
    (ev _).trans ((congrArg roseCoordinates.symm (marked i)).symm.trans
    (roseCoordinates.symm_apply_apply _))
  obtain ⟨E, t, g⟩ :=
    presentation f vertex hf ∅ e (fun i ↦ roseCoordinates (mapOfEq f hf (GridComb.positive i)))
      (fun i ↦
    (ev _).trans ((roseCoordinates.symm_apply_apply _).trans (congrArg (mapOfEq f hf)
      (mark i).symm)))
  exact ⟨roseCoordinates, marked, E, t, fun i ↦ (g i).trans (congrArg (map (fiber f) vertex)
    (mark i))⟩

end MappingTorusPresentation.RoseFiber
