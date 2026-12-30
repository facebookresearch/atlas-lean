/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.FiniteSphereTracks
public import MathlibExt.Topology.Sphere.StandardCover
import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic

/-! # Evaluation at finite sphere markings and fixed points up to homotopy -/

noncomputable section
open Set Metric Topology Function ContinuousMap
open scoped unitInterval
universe u

namespace SphereTracks
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "S" => sphere (0 : E) 1
variable {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]

/-- **Finite evaluation on a sphere lifts homotopies without changing the maps off a neighborhood.**
On a locally compact unit sphere, start with a continuous family of maps in the compact-open
mapping space and a homotopy of its finite tuple of evaluations. It lifts to a homotopy of
the family whose members are stationary outside any prescribed open neighborhood of the marks.
The parameter and target spaces are arbitrary.

Source: Derived here for the fixed-point homotopy posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press,
2002; author's online edition, PDF dated 26 October 2022, §2.2, Exercise 6, p. 155. -/
public theorem evaluation [LocallyCompactSpace S] (A : Set S) (ha : A.Finite) {U : Set S}
    (hu : IsOpen U) (inc : A ⊆ U) (f : C(W, C(S, Y))) (h : C(I × W, A → Y))
    (start : ∀ w a, h (0, w) a = f w a.val) :
    ∃ F : C(I × W, C(S, Y)), (∀ w, F (0, w) = f w) ∧ (∀ t w a, F (t, w) a.val = h (t, w) a) ∧
      ∀ t w x, x ∉ U → F (t, w) x = f w x := by
  let k (a : A) : C(I × W, Y) := ⟨fun p ↦ h p a, (continuous_apply a).comp h.continuous⟩
  obtain ⟨F, h0, hm, hoff⟩ := tracks A ha hu inc f.uncurry k (fun a w ↦ start w a)
  exact ⟨F.curry, fun w ↦ ContinuousMap.ext (h0 w), hm, hoff⟩

/-- **Which marked values can be prescribed by a supported sphere homotopy?**
At each of finitely many points on a real normed unit sphere, prescribe a terminal value in
an arbitrary target space. A homotopy of a given map, stationary off a chosen open
neighborhood of the points, realizes these values if and only if each value is in the
path component of the original value there.

Source: Derived here for the fixed-point homotopy posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press,
2002; author's online edition, PDF dated 26 October 2022, §2.2, Exercise 6, p. 155. -/
public theorem prescribe (A : Set S) (ha : A.Finite) {U : Set S} (hu : IsOpen U) (inc : A ⊆ U)
    (f : C(S, Y)) (v : A → Y) :
    (∃ g : C(S, Y), f.HomotopicRel g Uᶜ ∧ ∀ a : A, g a.val = v a) ↔
      ∀ a : A, Joined (f a.val) (v a) := by
  constructor
  · rintro ⟨g, ⟨H⟩, h⟩ a; exact ⟨(H.toHomotopy.evalAt a.val).cast rfl (h a).symm⟩
  · intro hj
    let k (a : A) : C(I × Unit, Y) := (hj a).somePath.toContinuousMap.comp .fst
    obtain ⟨F, F0, Fa, Foff⟩ := tracks A ha hu inc (f.comp (ContinuousMap.snd : C(Unit × S, S))) k
      (fun a _ ↦ (hj a).somePath.source)
    let H : C(I × S, Y) := F.comp ⟨fun p ↦ ((p.1, ()), p.2), by fun_prop⟩
    let g := H.curry (1 : I)
    let hom : f.HomotopyRel g Uᶜ := {
      toContinuousMap := H
      map_zero_left := F0 ()
      map_one_left := fun _ ↦ rfl
      prop' := fun t x hx ↦ Foff t () x hx }
    exact ⟨g, ⟨hom⟩, fun a ↦ (Fa 1 () a).trans (hj a).somePath.target⟩

/-- **Fixing a finite set by a homotopy supported in an open neighborhood.**
Every self-map of a positive-dimensional round sphere can be homotoped to fix every point
of a prescribed finite set, remaining unchanged off any given open neighborhood of that set.

Source: Derived here from the controlled extension of point tracks, for the single fixed point posed
as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press,
2002; author's online edition, PDF dated 26 October 2022, §2.2, Exercise 6, p. 155. -/
public theorem fix_finite (n : ℕ) (hn : n ≠ 0) (f : C(TopCat.sphere.{u} n, TopCat.sphere.{u} n))
    (A : Set (TopCat.sphere.{u} n)) (ha : A.Finite) {U : Set (TopCat.sphere.{u} n)}
    (hu : IsOpen U) (inc : A ⊆ U) :
      ∃ g : C(TopCat.sphere.{u} n, TopCat.sphere.{u} n), f.HomotopicRel g Uᶜ ∧
      ∀ a ∈ A, g a = a := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ TopCat.sphere.{u} n :=
    Homeomorph.ulift.symm
  have pc := AlgebraicTopology.pathConnectedSpace_sphere.{u} n hn
  let B := e ⁻¹' A
  have fin : B.Finite := ha.preimage e.injective.injOn
  obtain ⟨G, ⟨H⟩, hg⟩ := (prescribe B fin (hu.preimage e.continuous) (preimage_mono inc)
    (f.comp (e : C(_, _))) (fun b ↦ e b.val)).mpr (fun b ↦ ⟨PathConnectedSpace.somePath _ _⟩)
  let g : C(TopCat.sphere.{u} n, TopCat.sphere.{u} n) := G.comp ⟨e.symm, e.symm.continuous⟩
  have outside {x : TopCat.sphere.{u} n} (hx : x ∉ U) : e.symm x ∉ e ⁻¹' U := by
    change e (e.symm x) ∉ U; rwa [e.apply_symm_apply]
  let co : C(I × TopCat.sphere.{u} n, I × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨fun p ↦ (p.1, e.symm p.2), by fun_prop⟩
  let hom : f.HomotopyRel g Uᶜ := {
    toContinuousMap := H.toHomotopy.toContinuousMap.comp co
    map_zero_left := fun x ↦ (H.apply_zero _).trans (congrArg f (e.apply_symm_apply x))
    map_one_left := fun _ ↦ H.apply_one _
    prop' := fun t x hx ↦ (H.eq_fst t (x := e.symm x) (outside hx)).trans
      (congrArg f (e.apply_symm_apply x)) }
  refine ⟨g, ⟨hom⟩, ?_⟩
  intro x hx; exact (hg ⟨e.symm x, by change e (e.symm x) ∈ A; simpa using hx⟩).trans
    (e.apply_symm_apply x)

/-- **Every self-map of a positive-dimensional sphere can be homotoped to have a fixed point.**

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press,
2002; author's online edition, PDF dated 26 October 2022, §2.2, Exercise 6, p. 155. -/
public theorem fixed_point (n : ℕ) (hn : n ≠ 0) (f : C(TopCat.sphere.{u} n, TopCat.sphere.{u} n)) :
    ∃ g : C(TopCat.sphere.{u} n, TopCat.sphere.{u} n), f.Homotopic g ∧ ∃ x, g x = x := by
  let x : TopCat.sphere.{u} n := ULift.up (AlgebraicTopology.northPt n)
  obtain ⟨g, H, hg⟩ := fix_finite n hn f {x} (finite_singleton _) isOpen_univ (subset_univ _)
  exact ⟨g, H.homotopic, x, hg x (mem_singleton _)⟩

end SphereTracks
end
