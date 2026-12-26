/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.SolidBoundaryExtension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.CompactOpen
import Mathlib.Tactic

/-! # Spaces of extensions with prescribed boundary values -/
noncomputable section
open Set Metric Topology Function ContinuousMap
open scoped unitInterval

namespace SolidBoundary

local notation "T" => UnitAddCircle

local notation "D" => closedBall (0 : ℂ) 1

local notation "V" => T × D

local notation "B" => T × T

private abbrev π : C(ℝ, T) := ⟨(↑), continuous_quotient_mk'⟩

private abbrev cov := AddCircle.isCoveringMap_coe (1 : ℝ)

private def line (t : I) (a b : D) : D :=
  ⟨AffineMap.lineMap a.val b.val (t : ℝ), (convex_closedBall (0 : ℂ) 1).lineMap_mem a.2 b.2 t.2⟩

private lemma cline : Continuous fun z : I × (D × D) ↦ line z.1 z.2.1 z.2.2 := by
  apply Continuous.subtype_mk; simp only [AffineMap.lineMap_apply_module]; fun_prop

private lemma line0 (a b : D) : line 0 a b = a := Subtype.ext (AffineMap.lineMap_apply_zero ..)

private lemma line1 (a b : D) : line 1 a b = b := Subtype.ext (AffineMap.lineMap_apply_one ..)

private lemma line_self (t : I) (a : D) : line t a a = a :=
  Subtype.ext (AffineMap.lineMap_same_apply ..)

private def edgeStart : D := (rim (0, 0)).2

private def slider : C(I × (D × D), D) := ⟨fun z ↦ line z.1 z.2.1 z.2.2, cline⟩

private def sweepDisk : C(I × V, V) :=
  let k : C(I × V, I × (D × D)) := ⟨fun z ↦ (z.1, edgeStart, z.2.2), by fun_prop⟩
  let fst : C(I × V, T) := ⟨fun z ↦ z.2.1, by fun_prop⟩
  fst.prodMk (slider.comp k)

private lemma same_edge (u : T) : rim (u, 0) = (u, edgeStart) := by
  apply Prod.ext (rim_apply u 0).1; apply Subtype.ext
  exact (rim_apply u 0).2.trans (rim_apply 0 0).2.symm

private lemma germ {Y : Type*} [TopologicalSpace Y] {b : C(B, Y)} (F : Extensions b) (z : B) :
    F.val (rim z) = b z := DFunLike.congr_fun F.2 z

private lemma evalC {Y : Type*} [TopologicalSpace Y] {b : C(B, Y)} :
    Continuous fun p : Extensions b × V ↦ p.1.val p.2 :=
  continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

variable {b : C(B, T)} (G : Extensions b)

private def delta : C(I × (Extensions b × V), T) :=
  ⟨fun z ↦ z.2.1.val (sweepDisk (z.1, z.2.2)) - G.val (sweepDisk (z.1, z.2.2)), by
    let k : C(I × (Extensions b × V), I × V) := ⟨fun z ↦ (z.1, z.2.2), by fun_prop⟩
    let pre : C(I × (Extensions b × V), Extensions b × V) :=
      (ContinuousMap.fst.comp ContinuousMap.snd).prodMk (sweepDisk.comp k)
    exact (evalC.comp pre.continuous).sub (G.val.comp (sweepDisk.comp k)).continuous⟩

private lemma d0 (y : Extensions b × V) : delta G (0, y) = π (0 : ℝ) := by
  change y.1.val (y.2.1, line 0 edgeStart y.2.2) - G.val (y.2.1, line 0 edgeStart y.2.2) = 0
  rw [line0,← same_edge, germ, germ, sub_self]

private abbrev lift := cov.liftHomotopy (delta G) (.const _ 0) (d0 G)

private def normalized := (lift G).curry 1

private lemma read (F : Extensions b) (z : V) : π (normalized G (F, z)) = F.val z - G.val z := by
  have h := congrFun (cov.liftHomotopy_lifts (delta G) (.const _ 0) (d0 G)) (1, F, z)
  change π (normalized G (F, z)) = F.val (z.1, line 1 edgeStart z.2) - G.val
    (z.1, line 1 edgeStart z.2) at h
  simpa only [line1, Prod.mk.eta] using h

private lemma at_anchor (F : Extensions b) : normalized G (F, rim (0, 0)) = 0 := by
  let z := rim (0, 0)
  have h (t : I) : π (lift G (t, F, z)) = 0 := by
    refine (congrFun (cov.liftHomotopy_lifts (delta G) (.const _ 0) (d0 G)) (t, F, z)).trans ?_
    change F.val (z.1, line t edgeStart edgeStart) - G.val (z.1, line t edgeStart edgeStart) = 0
    rw [line_self]; change F.val (rim (0, 0)) - G.val (rim (0, 0)) = 0; rw [germ, germ, sub_self]
  exact (cov.const_of_comp (g := fun t : I ↦ lift G (t, F, z)) (by fun_prop)
    (fun s t ↦ (h s).trans (h t).symm) 1 0).trans (cov.liftHomotopy_zero ..)

private lemma rim_zero (F : Extensions b) (z : B) : normalized G (F, rim z) = 0 := by
  have h (y : B) : π (normalized G (F, rim y)) = 0 := by rw [read, germ, germ, sub_self]
  exact (cov.const_of_comp (g := fun y : B ↦ normalized G (F, rim y)) (by fun_prop)
    (fun s t ↦ (h s).trans (h t).symm) z (0, 0)).trans (at_anchor G F)

private abbrev ZeroPhase := {l : C(V, ℝ) // ∀ z : B, l (rim z) = 0}

private def decode (l : ZeroPhase) : Extensions b := by
  refine ⟨G.val + π.comp l.val, ContinuousMap.ext fun z ↦ ?_⟩
  change G.val (rim z) + π (l.val (rim z)) = b z; rw [l.2, germ]; exact add_zero _

private lemma cdecode : Continuous (decode G) :=
  (continuous_const.add ((continuous_postcomp π).comp continuous_subtype_val)).subtype_mk _

private def encode (F : Extensions b) : ZeroPhase := ⟨(normalized G).curry F, rim_zero G F⟩

private def chart : ZeroPhase ≃ₜ Extensions b where
  toFun := decode G
  invFun := encode G
  continuous_toFun := cdecode G
  continuous_invFun := (normalized G).curry.continuous.subtype_mk _
  left_inv l := by
    apply Subtype.ext; apply DFunLike.ext'; have : PathConnectedSpace D :=
      isPathConnected_iff_pathConnectedSpace.mp ((convex_closedBall (0 : ℂ) 1).isPathConnected
        ⟨0, mem_closedBall_self zero_le_one⟩)
    apply cov.eq_of_comp_eq (encode G (decode G l)).val.continuous l.val.continuous _ (rim (0, 0))
    · exact (rim_zero G _ _).trans (l.2 _).symm
    · funext z; change π (normalized G (decode G l, z)) = π (l.val z)
      rw [read]; change G.val z + π (l.val z) - G.val z = _; abel
  right_inv F := by
    apply Subtype.ext; apply ContinuousMap.ext; intro z
    change G.val z + π (normalized G (F, z)) = F.val z; rw [read]; abel

/-- **Real phases give global coordinates on each nonempty space of circle extensions.**
Fix a circle-valued extension of the prescribed boundary data. Adding a real phase
modulo one to this extension gives a homeomorphism from the compact-open space of real
functions vanishing on the entire boundary to the space of all extensions of those data.

Source: Derived for the nonretraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§1.1, Exercise 16(b), p. 39. -/
public theorem phase_coordinates : ∃ e : {l : C(V, ℝ) // ∀ z : B, l (rim z) = 0} ≃ₜ Extensions b,
    ∀ l z, (e l).val z = G.val z + ((l.val z : ℝ) : T) := ⟨chart G, fun _ _ ↦ rfl⟩

private abbrev Pins {X : Type*} [TopologicalSpace X] (x : X) :=
  (ContinuousMap.id X).HomotopicRel (ContinuousMap.const X x) {x}

private lemma pin {X : Type*} [TopologicalSpace X] (x : X) (h : C(I × X, X))
    (z : ∀ w, h (0, w) = w) (o : ∀ w, h (1, w) = x) (s : ∀ t, h (t, x) = x) : Pins x := by
  refine ⟨{toContinuousMap := h, map_zero_left := z, map_one_left := o, prop' := ?_}⟩
  intro t w hw; obtain rfl : w = x := hw; exact s t

private lemma pin_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : ∀ x : X, Pins x) (y : Y) : Pins y := by
  obtain ⟨H⟩ := h (e.symm y)
  let F : C(I × Y, Y) := e.toContinuousMap.comp (H.toHomotopy.toContinuousMap.comp
    ((ContinuousMap.id I).prodMap e.symm.toContinuousMap))
  refine pin y F (fun u ↦ (congrArg e (H.apply_zero _)).trans (e.apply_symm_apply u))
    (fun _ ↦ (congrArg e (H.apply_one _)).trans (e.apply_symm_apply y)) (fun t ↦ ?_)
  exact (congrArg e (H.eq_fst t (show e.symm y ∈ ({e.symm y} : Set X) from rfl))).trans
    (e.apply_symm_apply y)

private lemma pin_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hx : ∀ x : X, Pins x) (hy : ∀ y : Y, Pins y) (z : X × Y) : Pins z := by
  obtain ⟨F⟩ := hx z.1; obtain ⟨G⟩ := hy z.2
  let H := F.toHomotopy.prodMap G.toHomotopy
  exact pin z H.toContinuousMap H.apply_zero H.apply_one fun t ↦
    Prod.ext (F.eq_fst t (show z.1 ∈ ({z.1} : Set X) from rfl)) (G.eq_fst t (show z.2 ∈
      ({z.2} : Set Y) from rfl))

private lemma pinReal (g : ZeroPhase) : Pins g := by
  let h (p : I × ZeroPhase) : C(V, ℝ) := (1 - (p.1 : ℝ)) • p.2.val + (p.1 : ℝ) • g.val
  have hc : Continuous h := by unfold h; fun_prop
  have hz (p : I × ZeroPhase) (w : B) : h p (rim w) = 0 := by
    change (1 - (p.1 : ℝ)) • p.2.val (rim w) + (p.1 : ℝ) • g.val (rim w) = 0
    rw [p.2.2, g.2, smul_zero, smul_zero, add_zero]
  let F : C(I × ZeroPhase, ZeroPhase) := ⟨fun p ↦ ⟨h p, hz p⟩, hc.subtype_mk _⟩
  refine pin g F (fun v ↦ Subtype.ext ?_) (fun v ↦ Subtype.ext ?_) (fun t ↦ Subtype.ext ?_)
  · change (1 - (0 : ℝ)) • v.val + (0 : ℝ) • g.val = _; simp
  · change (1 - (1 : ℝ)) • v.val + (1 : ℝ) • g.val = _; simp
  · change (1 - (t:ℝ)) • g.val + (t:ℝ) • g.val = _; rw [← add_smul]; simp

/-- **The compact-open space of circle extensions contracts to any one of its points.**
Fix the entire boundary data and any extension of them. There is a contraction of the
space of all extensions to that extension, stationary there throughout.

Source: Derived for the nonretraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§1.1, Exercise 16(b), p. 39. -/
public theorem circle_contracts {b : C(B, T)} (g : Extensions b) :
    (ContinuousMap.id (Extensions b)).HomotopicRel (.const _ g) {g} := pin_homeo (chart g) pinReal g

private lemma pinDisk {b : C(B, D)} (g : Extensions b) : Pins g := by
  let src : C((I × Extensions b) × V, I × (D × D)) := by
    let eval : C(Extensions b × V, D) := ⟨_, evalC⟩
    let a : C((I × Extensions b) × V, Extensions b × V) :=
      (ContinuousMap.snd.comp ContinuousMap.fst).prodMk ContinuousMap.snd
    exact (ContinuousMap.fst.comp ContinuousMap.fst).prodMk
      ((eval.comp a).prodMk (g.val.comp ContinuousMap.snd))
  let h := (slider.comp src).curry
  have rimEq (p : I × Extensions b) : (h p).comp rim = b := by
    apply ContinuousMap.ext; intro z; change line p.1 (p.2.val (rim z)) (g.val (rim z)) = b z
    rw [germ, germ, line_self]
  let H : C(I × Extensions b, Extensions b) := ⟨fun p ↦ ⟨h p, rimEq p⟩, h.continuous.subtype_mk _⟩
  exact pin g H (fun _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ line0 ..))
    (fun _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ line1 ..))
    (fun _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ line_self ..))

private def productChart {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (b : C(B, Y × Z)) :
    Extensions b ≃ₜ Extensions (ContinuousMap.fst.comp b) × Extensions
      (ContinuousMap.snd.comp b) := by
  let e := ContinuousMap.prodHomeomorph' V Y Z
  let forward (F : Extensions b) : Extensions (ContinuousMap.fst.comp b) × Extensions
    (ContinuousMap.snd.comp b) :=
    (⟨(e F.val).1, ContinuousMap.ext fun z ↦ congrArg Prod.fst (germ F z)⟩,
     ⟨(e F.val).2, ContinuousMap.ext fun z ↦ congrArg Prod.snd (germ F z)⟩)
  let back (x : Extensions (ContinuousMap.fst.comp b) × Extensions
    (ContinuousMap.snd.comp b)) : Extensions b :=
    ⟨e.symm (x.1.val, x.2.val), ContinuousMap.ext fun z ↦ Prod.ext (germ x.1 z) (germ x.2 z)⟩
  exact {
    toFun := forward
    invFun := back
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := (((e.continuous.comp continuous_subtype_val).fst).subtype_mk _).prodMk
      (((e.continuous.comp continuous_subtype_val).snd).subtype_mk _)
    continuous_invFun :=
      (e.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _}

/-- **Torus-valued boundary extensions contract while keeping a chosen extension fixed.**
For fixed data on the boundary and any torus-valued extension, the compact-open space
of extensions contracts to it by a homotopy stationary at that extension.

Source: Derived for the nonretraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§1.1, Exercise 16(b), p. 39. -/
public theorem torus_contracts {b : C(B, B)} (g : Extensions b) :
    (ContinuousMap.id (Extensions b)).HomotopicRel (.const _ g) {g} :=
  pin_homeo (productChart b).symm (pin_prod circle_contracts circle_contracts) g

/-- **Solid-torus-valued boundary extensions contract to any prescribed filling.**
For fixed boundary data with values in the solid torus and any one filling, the entire
compact-open space of fillings contracts to that filling while keeping it fixed.

Source: Derived for the nonretraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§1.1, Exercise 16(b), p. 39. -/
public theorem solid_contracts {b : C(B, V)} (g : Extensions b) :
    (ContinuousMap.id (Extensions b)).HomotopicRel (.const _ g) {g} :=
  pin_homeo (productChart b).symm (pin_prod circle_contracts pinDisk) g

end SolidBoundary
end
