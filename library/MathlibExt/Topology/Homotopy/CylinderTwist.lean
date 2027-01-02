/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Twists of a cylinder relative to its two boundary circles

The integer displacement at the top of a vertical arc classifies arbitrary continuous
self-maps fixed on the boundary, up to homotopy relative to that boundary. This is not
an isotopy classification. We use the period-one circle and the compact-open topology.

## References

A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 7, printed p. 38, and Theorem 1.7, p. 29.
-/

public noncomputable section
open Set Function Topology ContinuousMap
local notation "T" => UnitAddCircle
local notation "I" => unitInterval
namespace CylinderTwist
abbrev Cylinder := T × I
abbrev rim : Set Cylinder := {z | z.2 = 0 ∨ z.2 = 1}

/-- **Boundary-fixed cylinder maps.** Consider the self-maps of the cylinder
$(\mathbb R/\mathbb Z)\times[0,1]$ that fix both boundary circles pointwise, with the
subspace topology from the compact-open mapping space. Maps need not be invertible or
preserve the height coordinate.

Source: This mapping-space formulation is derived here for the relative homotopy problem
posed in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 7, p. 38. -/
abbrev Fixed := {f : C(Cylinder, Cylinder) // EqOn f id rim}

private abbrev q : ℝ → T := (↑)
private lemma cq : Continuous q := AddCircle.continuous_mk' _
private lemma cov : IsCoveringMap q := AddCircle.isCoveringMap_coe (1 : ℝ)
private lemma int_zero (n : ℤ) : q n = 0 := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
  ⟨n, by simp⟩
private lemma on_edge (f : Fixed) (x : T) (s : I) (h : s = 0 ∨ s = 1) :
    f.val (x, s) = (x, s) := f.property h
private lemma ev : Continuous (fun p : Fixed × Cylinder ↦ p.1.val p.2) :=
  continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- **The integer shear of a cylinder.** At height $s$ the shear of index $n$ adds
$ns$ turns to the circle coordinate, leaving height unchanged. For integral $n$ this
fixes both end circles pointwise. Positive indices turn in the direction of increasing
real coordinate on the period-one circle.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 7, p. 38, for the single positive turn.
The integral family is defined here. -/
def shear (n : ℤ) : Fixed := ⟨⟨fun z ↦ (z.1 + q (n * z.2.val), z.2), by
    exact (continuous_fst.add (cq.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_snd)))).prodMk continuous_snd⟩, by
  rintro ⟨x, s⟩ (h | h)
  · change s = 0 at h; subst s; simp [q]
  · change s = 1 at h; subst s; change (x + q ((n : ℝ) * 1), (1 : I)) = (x, 1)
    rw [mul_one, int_zero, add_zero]⟩

theorem shear_apply (n : ℤ) (z : Cylinder) : (shear n).val z =
    (z.1 + ((n * z.2.val : ℝ) : T), z.2) := by rfl

private def delta : C(I × (Fixed × T), T) :=
  ⟨fun z ↦ (z.2.1.val (z.2.2, z.1)).1 - z.2.2, by
    apply Continuous.sub _ (by fun_prop)
    exact (ev.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst))).fst⟩
private lemma zero_delta (a : Fixed × T) : delta (0, a) = q (0 : ℝ) := by
  change (a.1.val (a.2, 0)).1 - a.2 = 0; rw [on_edge _ _ _ (.inl rfl), sub_self]
private def lifted := cov.liftHomotopy delta (.const _ 0) zero_delta

/-- **The normalized real angular displacement.** A boundary-fixed cylinder map $f$
has a real displacement $D(f,x,s)$ whose reduction modulo one is the angular component
of $f(x,s)$ minus $x$. It is zero on the lower boundary and depends jointly continuously
on $f$, the angle and the height.

Source: This normalized displacement is derived here for the problem posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 7, p. 38. -/
def displacement : C(Fixed × Cylinder, ℝ) := lifted.comp
  ⟨fun z ↦ (z.2.2, z.1, z.2.1), by fun_prop⟩

theorem displacement_mod (f : Fixed) (z : Cylinder) :
    (displacement (f, z) : T) = (f.val z).1 - z.1 :=
  congrFun (cov.liftHomotopy_lifts delta (.const _ 0) zero_delta) (z.2, f, z.1)

theorem displacement_bottom (f : Fixed) (x : T) : displacement (f, (x, 0)) = 0 :=
  cov.liftHomotopy_zero delta (.const _ 0) zero_delta (f, x)

private lemma top_mod (f : Fixed) (x : T) : q (displacement (f, (x, 1))) = 0 := by
  rw [show q (displacement _) = _ from displacement_mod f (x, 1),
    on_edge _ _ _ (.inr rfl), sub_self]
private lemma top_same (f : Fixed) (x : T) : displacement (f, (x, 1)) = displacement (f, (0, 1)) :=
  cov.const_of_comp (g := fun x : T ↦ displacement (f, (x, 1))) (by fun_prop)
    (fun a b ↦ (top_mod f a).trans (top_mod f b).symm) x 0
private lemma integral (f : Fixed) : ∃ n : ℤ, (n : ℝ) = displacement (f, (0, 1)) := by
  obtain ⟨n, h⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp (top_mod f 0)
  exact ⟨n, by simpa using h⟩

/-- **Integer twist index.** The top displacement of a boundary-fixed cylinder map is
one integer, independent of the angle. As a function on the compact-open space of such
maps this integer is continuous for the discrete topology on the integers.

Source: This index and its continuity are derived here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 7, p. 38. -/
def index : C(Fixed, ℤ) := ⟨fun f ↦ (integral f).choose, by
  apply Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr
  have hc : Continuous (fun f : Fixed ↦ displacement (f, (0, 1))) := by fun_prop
  exact hc.congr (fun f ↦ (integral f).choose_spec.symm)⟩

theorem displacement_top (f : Fixed) (x : T) : displacement (f, (x, 1)) = (index f : ℝ) :=
  (top_same f x).trans (integral f).choose_spec.symm

private lemma unique_disp (f : Fixed) {D : Cylinder → ℝ} (hD : Continuous D)
    (hl : ∀ z, q (D z) = (f.val z).1 - z.1) (h₀ : D (0, 0) = 0) :
    ∀ z, displacement (f, z) = D z :=
  congrFun (cov.eq_of_comp_eq (by fun_prop) hD
    (funext (fun z ↦ (displacement_mod f z).trans (hl z).symm)) (0, 0)
    ((displacement_bottom f 0).trans h₀.symm))

theorem displacement_shear (n : ℤ) (z : Cylinder) : displacement (shear n, z) = n * z.2.val := by
  apply unique_disp (shear n) (by fun_prop) _ (by simp) z
  intro w; rw [shear_apply]; change q _ = w.1 + q _ - w.1; abel

theorem index_shear (n : ℤ) : index (shear n) = n := by
  have h := (displacement_top (shear n) 0).symm.trans (displacement_shear n (0, 1))
  change (index (shear n) : ℝ) = n * 1 at h
  rw [mul_one] at h; exact_mod_cast h

-- Add a circle displacement by interpolating its real lift, not by interpolating
-- circle representatives, which would be discontinuous at a cut.
private def stage (t : I) (f : Fixed) (z : Cylinder) : Cylinder :=
  (z.1 + q (AffineMap.lineMap (displacement (f, z)) ((index f : ℝ) * z.2.val) t.val),
    Icc.convexComb (f.val z).2 z.2 t)
private lemma c_stage : Continuous (fun p : (I × Fixed) × Cylinder ↦ stage p.1.1 p.1.2 p.2) := by
  apply Continuous.prodMk
  · apply Continuous.add (by fun_prop); apply cq.comp
    simp only [AffineMap.lineMap_apply_ring]; fun_prop
  · have h : Continuous (fun p : (I × Fixed) × Cylinder ↦
        ((p.1.2.val p.2).2, p.2.2, p.1.1)) :=
      ((ev.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).snd).prodMk
        ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))
    exact Icc.continuous_convexComb_prod.comp h
private lemma edge_stage (t : I) (f : Fixed) : EqOn (stage t f) id rim := by
  rintro ⟨x, s⟩ (hs | hs) <;> change s = _ at hs <;> subst s
  · simp [stage, displacement_bottom, on_edge f x 0 (.inl rfl), q]
  · rw [id_eq]; unfold stage
    rw [displacement_top, on_edge f x 1 (.inr rfl)]
    change (x + q (AffineMap.lineMap _ ((index f : ℝ) * 1) _), Icc.convexComb (1 : I) 1 t) = _
    rw [mul_one, AffineMap.lineMap_same_apply, int_zero, add_zero, Icc.convexComb_eq]
private lemma stage0 (f : Fixed) (z : Cylinder) : stage 0 f z = f.val z := by
  unfold stage
  rw [show ((0 : I) : ℝ) = 0 from rfl, AffineMap.lineMap_apply_zero, Icc.convexComb_zero]
  rw [show q (displacement (f, z)) = _ from displacement_mod f z]
  apply Prod.ext <;> dsimp; abel
private lemma stage1 (f : Fixed) (z : Cylinder) : stage 1 f z = (shear (index f)).val z := by
  unfold stage
  rw [show ((1 : I) : ℝ) = 1 from rfl, AffineMap.lineMap_apply_one, Icc.convexComb_one,
    shear_apply]
private lemma stage_shear (t : I) (n : ℤ) (z : Cylinder) :
    stage t (shear n) z = (shear n).val z := by
  unfold stage; rw [displacement_shear, index_shear, AffineMap.lineMap_same_apply, shear_apply]
  exact Prod.ext rfl (Icc.convexComb_eq ..)

-- The canonical representative of a component, as a continuous operation.
def normal : C(Fixed, Fixed) := (⟨shear, continuous_of_discreteTopology⟩ : C(ℤ, Fixed)).comp index

theorem normal_apply (f : Fixed) : normal f = shear (index f) := by unfold normal; rfl

private def familyMap : C((I × Fixed) × Cylinder, Cylinder) := ⟨_, c_stage⟩
private def family : C(I × Fixed, Fixed) :=
  ⟨fun p ↦ ⟨familyMap.curry p, edge_stage p.1 p.2⟩, familyMap.curry.continuous.subtype_mk _⟩

/-- **The boundary-fixed mapping space retracts onto the integer shears.** There is
a homotopy from the identity of the compact-open space of boundary-fixed cylinder
self-maps to the operation taking each map to the shear with its twist index. Every
shear is fixed throughout. Evaluation at any intermediate time is still the identity
on both end circles of the cylinder.

Source: This mapping-space deformation is derived here from the relative homotopy
problem posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 7, p. 38. -/
def deform : (ContinuousMap.id Fixed).HomotopyRel normal (range shear) where
  toContinuousMap := family
  map_zero_left f := Subtype.ext (ContinuousMap.ext (stage0 f))
  map_one_left f := Subtype.ext (ContinuousMap.ext (stage1 f))
  prop' t _ h := by obtain ⟨n, rfl⟩ := h; exact Subtype.ext (ContinuousMap.ext (stage_shear t n))

theorem deform_apply (t : I) (f : Fixed) (z : Cylinder) : (deform (t, f)).val z =
    (z.1 + ((AffineMap.lineMap (displacement (f, z)) ((index f : ℝ) * z.2.val) t.val : ℝ) : T),
      Icc.convexComb (f.val z).2 z.2 t) := by unfold deform; rfl

private def to_normal (f : Fixed) : f.val.HomotopyRel (shear (index f)).val rim where
  toFun p := (deform (p.1, f)).val p.2
  continuous_toFun := ev.comp
    ((deform.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)
  map_zero_left z := congrArg (fun k : Fixed ↦ k.val z) (deform.apply_zero f)
  map_one_left z := congrArg (fun k : Fixed ↦ k.val z) (deform.apply_one f)
  prop' t _ hz := ((deform (t, f)).property hz).trans (f.property hz).symm

/-- **Classification up to homotopy fixing both circles.** Two continuous cylinder
self-maps that restrict to the identity on both boundary circles are homotopic through
maps fixing those circles pointwise if and only if their integer twist indices agree.

Source: The obstruction for a single twist is posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 7, p. 38. The classification for arbitrary maps is derived here. -/
theorem relative_iff (f g : Fixed) : f.val.HomotopicRel g.val rim ↔ index f = index g := by
  constructor
  · rintro ⟨H⟩
    let K : C(I, Fixed) := ⟨fun t ↦ ⟨H.toHomotopy.toContinuousMap.curry t, fun z hz ↦
      (H.eq_fst t hz).trans (f.property hz)⟩,
      H.toHomotopy.toContinuousMap.curry.continuous.subtype_mk _⟩
    have h₀ : K 0 = f := Subtype.ext (ContinuousMap.ext H.apply_zero)
    have h₁ : K 1 = g := Subtype.ext (ContinuousMap.ext H.apply_one)
    have h := TotallyDisconnectedSpace.eq_of_continuous (index.comp K) (index.comp K).continuous
      (0 : I) 1
    change index (K 0) = index (K 1) at h; simpa only [h₀, h₁] using h
  · intro h
    have hmap : (shear (index f)).val = (shear (index g)).val := congrArg (fun n ↦ (shear n).val) h
    exact ⟨(to_normal f).trans (((to_normal g).symm).cast hmap.symm rfl)⟩

private lemma index_path {f g : Fixed} (h : Path f g) : index f = index g := by
  simpa only [h.source, h.target] using TotallyDisconnectedSpace.eq_of_continuous
    (fun t ↦ index (h t)) (index.continuous.comp h.continuous) (0 : I) 1

/-- **The space of relative homotopy classes is discrete.** Give the path components
of the compact-open space of boundary-fixed cylinder self-maps the quotient topology.
Taking the integer index gives a homeomorphism from this component space to the discrete
integers. Its inverse sends an integer to the component of the corresponding shear.

Source: This topological form of the classification is derived here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 7, p. 38, which poses the single-twist obstruction. -/
def components : ZerothHomotopy Fixed ≃ₜ ℤ where
  toFun := ZerothHomotopy.lift index (fun {_ _} h ↦ index_path h)
  invFun n := .mk (shear n)
  left_inv c := by
    obtain ⟨f, rfl⟩ := ZerothHomotopy.mk_surjective c
    exact (ZerothHomotopy.sound (deform.toHomotopy.evalAt f)).symm
  right_inv n := index_shear n
  continuous_toFun := ZerothHomotopy.isQuotientMap_mk.continuous_iff.mpr index.continuous
  continuous_invFun := continuous_of_discreteTopology

theorem components_mk (f : Fixed) : components (.mk f) = index f := by unfold components; rfl

theorem components_symm (n : ℤ) : components.symm n = .mk (shear n) := by unfold components; rfl

/-- **Each index stratum of the cylinder mapping space is contractible.** For every
integer $n$, the subspace consisting of the boundary-fixed cylinder maps of twist
index $n$ is contractible, with the shear of index $n$ as a center of contraction.

Source: This mapping-space result is derived here for the relative problem posed in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 7, p. 38. -/
theorem stratum_contractible (n : ℤ) : ContractibleSpace {f : Fixed // index f = n} := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  let a : {f : Fixed // index f = n} := ⟨shear n, index_shear _⟩
  refine ⟨a, ⟨{ toFun := fun p ↦ ⟨deform (p.1, p.2.val), ?_⟩
                continuous_toFun := ?_
                map_zero_left := fun f ↦ Subtype.ext (deform.apply_zero f.val)
                map_one_left := ?_ }⟩⟩
  · have step := TotallyDisconnectedSpace.eq_of_continuous
      (fun t : I ↦ index (deform (t, p.2.val))) (by fun_prop) p.1 0
    rw [deform.apply_zero] at step; exact step.trans p.2.property
  · exact (deform.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · intro f; apply Subtype.ext; change deform (1, f.val) = shear n
    rw [deform.apply_one, normal_apply, f.property]

-- Composition in the boundary-fixed mapping space.
def compose (f g : Fixed) : Fixed := ⟨f.val.comp g.val, fun z hz ↦ by
  change f.val (g.val z) = z; rw [g.property hz]; exact f.property hz⟩

/-- **Addition of cylinder twist indices under composition.** The twist index of the
composite of two boundary-fixed self-maps of the cylinder is the sum of their twist
indices, even when the inner map changes height. More precisely, the normalized
angular displacement of the composite is the displacement of the inner map plus
that of the outer map evaluated at the image under the inner map.

Source: This composition law is derived here in the setting of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 7, p. 38. -/
theorem composition (f g : Fixed) :
    (∀ z, displacement (compose f g, z) = displacement (f, g.val z) + displacement (g, z)) ∧
    index (compose f g) = index f + index g := by
  have D : ∀ z, displacement (compose f g, z) =
      displacement (f, g.val z) + displacement (g, z) := by
    apply unique_disp _ (by fun_prop)
    · intro z; change ((displacement (f, g.val z) + displacement (g, z) : ℝ) : T) = _
      rw [AddCircle.coe_add, displacement_mod, displacement_mod]
      change _ = (f.val (g.val z)).1 - z.1; abel
    · rw [on_edge g 0 0 (.inl rfl), displacement_bottom, displacement_bottom, add_zero]
  refine ⟨D, ?_⟩; have h := D (0, 1)
  rw [on_edge g 0 1 (.inr rfl), displacement_top, displacement_top, displacement_top] at h
  exact_mod_cast h

private lemma shear0 : (shear 0).val = ContinuousMap.id Cylinder := by
  ext z : 1; rw [shear_apply]; simp

private def unwind (n : ℤ) (a : I) (ha : q ((n : ℝ) * a.val) = 0) :
    (shear n).val.HomotopyRel (ContinuousMap.id Cylinder) {z | z.2 = a} where
  toFun p := (p.2.1 + q ((1 - p.1.val) * n * (p.2.2.val - a.val)), p.2.2)
  continuous_toFun := by
    apply Continuous.prodMk _ (by fun_prop); apply Continuous.add (by fun_prop)
    exact cq.comp (by fun_prop)
  map_zero_left z := by
    rw [shear_apply]; refine Prod.ext ?_ (by rfl)
    change z.1 + q ((1 - 0) * n * (z.2.val - a.val)) = _
    rw [sub_zero, one_mul, mul_sub,
      show q ((n : ℝ) * z.2.val - n * a.val) = _ from AddCircle.coe_sub ..]
    change ((n * a.val : ℝ) : T) = 0 at ha
    rw [ha, sub_zero]
  map_one_left z := by change (z.1 + q ((1 - 1) * n * _), z.2) = z; simp
  prop' t z hz := by
    change z.2 = a at hz
    rw [shear_apply]; refine Prod.ext ?_ (by rfl); change z.1 + q (_ * n * (z.2.val - a.val)) = _
    rw [hz, sub_self, mul_zero]; change z.1 + (0 : T) = z.1 + q (n * a.val)
    rw [ha]

/-- **A nonzero twist unwinds with one boundary circle fixed but not with both.** Each integral
cylinder shear is homotopic to the identity fixing the lower circle, and also by another homotopy
fixing the upper circle. A homotopy fixing both circles exists exactly for the zero shear. Thus even
the single positive turn cannot be removed while fixing both ends.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 7, p. 38, poses the index-one case.
The arbitrary integer statement is derived here. -/
theorem unwind_iff (n : ℤ) :
    (shear n).val.HomotopicRel (ContinuousMap.id Cylinder) {z | z.2 = 0} ∧
    (shear n).val.HomotopicRel (ContinuousMap.id Cylinder) {z | z.2 = 1} ∧
    ((shear n).val.HomotopicRel (ContinuousMap.id Cylinder) rim ↔ n = 0) := by
  refine ⟨⟨unwind n 0 (by change q ((n : ℝ) * 0) = 0; simp)⟩,
    ⟨unwind n 1 (by change q ((n : ℝ) * 1) = 0; rw [mul_one, int_zero])⟩, ?_⟩
  rw [← shear0, relative_iff, index_shear, index_shear]

-- The projection of the image of a vertical arc, based at its original angle.
def meridian (f : Fixed) (x : T) : Path x x where
  toFun t := (f.val (x, t)).1
  continuous_toFun := (f.val.continuous.comp (continuous_const.prodMk continuous_id)).fst
  source' := congrArg Prod.fst (on_edge f x 0 (.inl rfl))
  target' := congrArg Prod.fst (on_edge f x 1 (.inr rfl))

theorem meridian_apply (f : Fixed) (x : T) (t : I) : meridian f x t = (f.val (x, t)).1 := by
  unfold meridian; rfl

/-- **Winding of a projected vertical arc.** Follow the image of a vertical arc of the
cylinder from bottom to top under a map fixed on both end circles, and project to the
circle coordinate. The result is a loop based at the original angle. Its oriented
winding number equals the twist index for every choice of angle.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 7, p. 38 (vertical-arc hint) and Theorem 1.7,
p. 29 (circle winding). The identity for arbitrary maps and angles is derived here. -/
theorem winding_meridian (f : Fixed) (x : T) :
    AddCircle.windingNumber (.fromPath (.mk (meridian f x))) = index f := by
  let r : ℝ := (AddCircle.equivIco 1 0 x).val
  have hr : q r = x := AddCircle.coe_equivIco
  let lift : C(I, ℝ) := ⟨fun t ↦ r + displacement (f, (x, t)), by fun_prop⟩
  have hl : q ∘ lift = meridian f x := by
    funext t; rw [meridian_apply]; change ((r + displacement (f, (x, t)) : ℝ) : T) = _
    rw [AddCircle.coe_add, displacement_mod, show (r : T) = x from hr]; abel
  have h := AddCircle.windingNumber_eq_div (meridian f x) lift hl
  change (_ : ℝ) = (r + displacement (f, (x, 1)) - (r + displacement (f, (x, 0)))) / 1 at h
  rw [displacement_top, displacement_bottom, add_zero, div_one] at h
  have eq : (AddCircle.windingNumber (.fromPath (.mk (meridian f x))) : ℝ) = index f := by linarith
  exact_mod_cast eq

-- Read the normalized lift directly when a formula is supplied by a client.
theorem displacement_of_lift (f : Fixed) (D : C(Cylinder, ℝ))
    (h : ∀ z, (D z : T) = (f.val z).1 - z.1) (h₀ : D (0, 0) = 0) (z : Cylinder) :
    displacement (f, z) = D z :=
  unique_disp f D.continuous h h₀ z

theorem compose_apply (f g : Fixed) (z : Cylinder) : (compose f g).val z = f.val (g.val z) := by
  unfold compose; rfl

end CylinderTwist
