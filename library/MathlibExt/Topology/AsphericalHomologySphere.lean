/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Topology/AsphericalHomologySphere.lean` (leanprover/lean-eval), problem
`aspherical_integer_homology_four_sphere`, at commit 38361be884302c7edce1908c4aef8296eb2cb27e
(manifest `manifests/problems/aspherical_integer_homology_four_sphere.toml`, rev 1, submitter Kim
Morrison, status active): the definitions `Closed4Manifold`, `intHomology`,
`Closed4Manifold.IsAspherical` and `Closed4Manifold.IsIntegerHomologySphere` and the statement of
`aspherical_integer_homology_four_sphere`.
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison (problem submitter)
Licensed under the Apache License, Version 2.0 (the "License");
you may not use these portions except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License. lean-eval ships no `NOTICE` file.

Modification notice (Apache License 2.0, Section 4). Changes made: converted each `@[eval_problem]`
theorem into a Batteries `theorem_wanted` (data/instance holes into `def_wanted`), replaced
`EvalTools.Markers` with `Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules, and
placed the declarations in the `MathlibExt.Topology.AsphericalHomologySphereWanted` namespace.
Mathematical statements are unchanged. Later changes (ATLAS, 2026): the `theorem_wanted` was proved
and the declarations moved to this module with unchanged names and statements, and the imports of
`Batteries.Util.ProofWanted` and of all of Mathlib were replaced by narrower imports.

The rest of this file is new ATLAS work, not adapted from lean-eval: the proof of
`aspherical_integer_homology_four_sphere`, the private definitions and lemmas it uses, and the
module documentation.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Tietze
import MathlibExt.AlgebraicTopology.SingularHomology.RingCoefficientExcision
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Product
import MathlibExt.Topology.Covering.BasedIsomorphism
import MathlibExt.Topology.Covering.IntermediateFactor
import MathlibExt.Topology.Covering.MappingTorus
import MathlibExt.Topology.Covering.UniversalCover
import MathlibExt.Topology.Homotopy.HomotopyGroupCovering
import MathlibExt.Topology.Homotopy.VanKampen

/-!
# An aspherical integer homology 4-sphere

`[Kir97, Problem 4.17]` asks whether there is a closed aspherical 4-manifold that is an integer
homology 4-sphere. This file constructs one.

## Definitions

All four are in the namespace `MathlibExt.Topology.AsphericalHomologySphereWanted.Topology`.

* `Closed4Manifold`: a nonempty compact connected Hausdorff second countable space with charts in
  `ℝ⁴`.
* `intHomology`: singular homology with integer coefficients, as a `ℤ`-module.
* `Closed4Manifold.IsAspherical`: `πₖ` is trivial at every base point for every `k ≥ 2`.
* `Closed4Manifold.IsIntegerHomologySphere`: in every degree the integral homology is isomorphic to
  that of the unit sphere in `ℝ⁵`.

## Main results

In the same namespace:

* `aspherical_integer_homology_four_sphere`: there is a closed 4-manifold that is aspherical and an
  integer homology 4-sphere.

## The manifold

The examples of Ratcliffe and Tschantz are not used. The manifold below is glued from elementary
pieces, and no hyperbolic geometry is needed. Write `S¹ = ℝ/ℤ` and `T = S¹ × S¹`.

* `F` is `T` minus the origin, and `P` is the plane minus the points `1` and `-1`.
* `Sg` is the closed surface of genus two: two copies of `F` whose ends are joined by a cylinder
  `S¹ × ℝ`. The map `pin : Sg → T` is the inclusion on the first copy of `F` and collapses the
  second one.
* `E` is the mapping torus of the restriction to `F` of the order six automorphism
  `(x, y) ↦ (-y, x + y)` of `T`. Its end is a copy of `S¹ × (ℂ ∖ 0)`.
* `H` is the union of `F × ℝ` and `E`, where the end of `F` times `ℝ` is glued into the end of `E`
  by `(φ, X, h) ↦ (φ, (X + ih)²)`. There is also a twisted version, in which `φ` is rotated by an
  amount depending on the argument of `X + ih`. The end of `H` is a copy of `Sg × (0, ∞)`.
* `M` is the union of `Sg × P` and three copies of `H × S¹`, one for each end of `P`, glued along
  `Sg × (0, ∞) × S¹`. The copies at `1` and at infinity use the untwisted `H` and the gluings
  `(x, θ) ↦ (x, θ + (pin x).1)` and `(x, θ) ↦ (x, θ + (pin x).2)`; the copy at `-1` uses the
  twisted `H` and the gluing `(x, θ) ↦ (x, θ)`.

## Outline of the proof

* *Asphericity.* A space is called `Asph` when each of its simply connected covering spaces is an
  absolute extensor for closed subsets of compact Hausdorff spaces; for a path-connected,
  locally path-connected, semilocally simply connected space this makes `πₖ` trivial for `k ≥ 2`.
  In a normal, locally path-connected space, `asph_union` says that a union of two open sets is
  `Asph` when both sets and their intersection are and all three are injective on `π₁` in the
  union. In a simply
  connected covering space the components of the preimages form a tree, so finite connected unions
  are extensors by induction. The theorem `pi1Inj_union` supplies the injectivity: if the
  intersection is injective on fundamental groups in both open sets, then both are injective in the
  union. No connectedness is assumed. It follows from the groupoid form of the Seifert–van Kampen
  theorem by letting the two fundamental groupoids act on one large set. The first theorem is
  applied to `F`, `P`, `Sg`, `F × ℝ ∪ S¹ × (ℂ ∖ 0)`, `H` and `M`, the second one to the last four.
* *Homology.* The Mayer–Vietoris sequence of `M` for the pieces `Sg × P` and `H × S¹` is written in
  coordinates given by maps to the circle, using a slant product `Hₘ(X × S¹) → Hₘ₋₁(X)`. The map
  from the intersection is an isomorphism in degrees one and two, by solving two systems of linear
  equations over the integers, and in degree three it is onto with infinite cyclic kernel. So
  `H₁`, `H₂` and `H₃` of `M` vanish and `H₄` is infinite cyclic.
* *Manifold.* Each piece is glued along open embeddings, so `M` has charts; continuous height
  functions on the pieces separate points and give compactness.

## References

* J. G. Ratcliffe and S. T. Tschantz, *Some examples of aspherical 4-manifolds that are homology
  4-spheres*, arXiv:math/0312436 (2003), solving [Kir97, Problem 4.17]. Earlier, F. Luo constructed
  an aspherical rational homology 4-sphere (1988).
-/

/-! Gluing two spaces along open embeddings. -/

noncomputable section
open Set Topology Function

namespace MathlibExt.Topology.AsphericalHomologySphere

section
variable {A B W : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W]

/-- gluing datum -/
private structure GlueData (A B W : Type) [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace W] where
  i : W → A
  j : W → B
  hi : IsOpenEmbedding i
  hj : IsOpenEmbedding j

namespace GlueData
variable (g : GlueData A B W)

private def rel : A ⊕ B → A ⊕ B → Prop
  | .inl a, .inl a' => a = a'
  | .inr b, .inr b' => b = b'
  | .inl a, .inr b => ∃ w, g.i w = a ∧ g.j w = b
  | .inr b, .inl a => ∃ w, g.i w = a ∧ g.j w = b

private def setoid : Setoid (A ⊕ B) where
  r := g.rel
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (a | b) <;> simp [rel]
    · rintro (a | b) (a' | b') h
      · exact Eq.symm h
      · exact h
      · exact h
      · exact Eq.symm h
    · rintro (a | b) (a' | b') (a'' | b'') h h'
      · exact Eq.trans h h'
      · obtain rfl : a = a' := h; exact h'
      · obtain ⟨w, rfl, rfl⟩ := h; obtain ⟨w', h1, h2⟩ := h'
        obtain rfl := g.hj.injective h2; exact h1
      · obtain rfl : b' = b'' := h'; exact h
      · obtain rfl : a' = a'' := h'; exact h
      · obtain ⟨w, rfl, rfl⟩ := h; obtain ⟨w', h1, h2⟩ := h'
        obtain rfl := g.hi.injective h1; exact h2
      · obtain rfl : b = b' := h; exact h'
      · exact Eq.trans h h'

/-- The glued space. -/
private def Space (g : GlueData A B W) : Type := Quotient g.setoid

private instance : TopologicalSpace g.Space := inferInstanceAs
    (TopologicalSpace (Quotient g.setoid))

private def inl (a : A) : g.Space := Quotient.mk g.setoid (.inl a)
private def inr (b : B) : g.Space := Quotient.mk g.setoid (.inr b)

private theorem inl_i (w : W) : g.inl (g.i w) = g.inr (g.j w) := Quotient.sound ⟨w, rfl, rfl⟩

private theorem inl_injective : Injective g.inl := fun _ _ h ↦ Quotient.exact h
private theorem inr_injective : Injective g.inr := fun _ _ h ↦ Quotient.exact h

private theorem inl_eq_inr {a : A} {b : B} : g.inl a = g.inr b ↔ ∃ w, g.i w = a ∧ g.j w = b :=
  ⟨fun h ↦ Quotient.exact h, by rintro ⟨w, rfl, rfl⟩; exact g.inl_i w⟩

private theorem continuous_inl : Continuous g.inl :=
    continuous_quotient_mk'.comp _root_.continuous_inl
private theorem continuous_inr : Continuous g.inr :=
    continuous_quotient_mk'.comp _root_.continuous_inr

private theorem cases (x : g.Space) : (∃ a, g.inl a = x) ∨ ∃ b, g.inr b = x := by
  induction x using Quotient.inductionOn with
  | h y => rcases y with a | b
           · exact Or.inl ⟨a, rfl⟩
           · exact Or.inr ⟨b, rfl⟩

private theorem range_union : range g.inl ∪ range g.inr = univ :=
  eq_univ_of_forall fun x ↦ g.cases x

private theorem isOpen_iff {s : Set g.Space} :
    IsOpen s ↔ IsOpen (g.inl ⁻¹' s) ∧ IsOpen (g.inr ⁻¹' s) := by
  refine ⟨fun h ↦ ⟨h.preimage g.continuous_inl, h.preimage g.continuous_inr⟩, fun h ↦ ?_⟩
  exact isQuotientMap_quotient_mk'.isOpen_preimage.mp (isOpen_sum_iff.mpr h)

private theorem isOpenEmbedding_inl : IsOpenEmbedding g.inl := by
  refine .of_continuous_injective_isOpenMap g.continuous_inl g.inl_injective fun s hs ↦ ?_
  refine g.isOpen_iff.mpr ⟨by rwa [preimage_image_eq _ g.inl_injective], ?_⟩
  have : g.inr ⁻¹' (g.inl '' s) = g.j '' (g.i ⁻¹' s) := by
    ext b; constructor
    · rintro ⟨a, ha, h⟩; obtain ⟨w, rfl, rfl⟩ := g.inl_eq_inr.mp h; exact ⟨w, ha, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, hw, g.inl_i w⟩
  rw [this]; exact g.hj.isOpenMap _ (hs.preimage g.hi.continuous)

private theorem isOpenEmbedding_inr : IsOpenEmbedding g.inr := by
  refine .of_continuous_injective_isOpenMap g.continuous_inr g.inr_injective fun s hs ↦ ?_
  refine g.isOpen_iff.mpr ⟨?_, by rwa [preimage_image_eq _ g.inr_injective]⟩
  have : g.inl ⁻¹' (g.inr '' s) = g.i '' (g.j ⁻¹' s) := by
    ext a; constructor
    · rintro ⟨b, hb, h⟩; obtain ⟨w, rfl, rfl⟩ := g.inl_eq_inr.mp h.symm; exact ⟨w, hb, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, hw, (g.inl_i w).symm⟩
  rw [this]; exact g.hi.isOpenMap _ (hs.preimage g.hj.continuous)

private theorem range_inter : range g.inl ∩ range g.inr = range (g.inl ∘ g.i) := by
  ext x; constructor
  · rintro ⟨⟨a, rfl⟩, b, h⟩
    obtain ⟨w, rfl, rfl⟩ := g.inl_eq_inr.mp h.symm; exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩; exact ⟨⟨_, rfl⟩, g.j w, (g.inl_i w).symm⟩

section desc
variable {Y : Type*} [TopologicalSpace Y] (f : A → Y) (k : B → Y) (h : ∀ w, f (g.i w) = k (g.j w))

/-- Maps out of the glued space. -/
private def desc : g.Space → Y := Quotient.lift (Sum.elim f k) (by
  rintro (a | b) (a' | b') r
  · exact congrArg f r
  · obtain ⟨w, rfl, rfl⟩ := r; exact h w
  · obtain ⟨w, rfl, rfl⟩ := r; exact (h w).symm
  · exact congrArg k r)

omit [TopologicalSpace Y] in
@[simp] private theorem desc_inl (a : A) : g.desc f k h (g.inl a) = f a := rfl
omit [TopologicalSpace Y] in
@[simp] private theorem desc_inr (b : B) : g.desc f k h (g.inr b) = k b := rfl

private theorem continuous_desc (hf : Continuous f) (hk : Continuous k) : Continuous
    (g.desc f k h) :=
  Continuous.quotient_lift (hf.sumElim hk) _

end desc

/-- Continuity on a product with a glued space can be checked on the two pieces. -/
private theorem continuous_prod {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    (F : g.Space × Z → Y) (h1 : Continuous fun p : A × Z ↦ F (g.inl p.1, p.2))
    (h2 : Continuous fun p : B × Z ↦ F (g.inr p.1, p.2)) : Continuous F := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨x, z⟩
  rcases g.cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · have e : IsOpenEmbedding (Prod.map g.inl (id : Z → Z)) :=
      g.isOpenEmbedding_inl.prodMap .id
    exact (e.continuousAt_iff (x := (a, z))).mp h1.continuousAt
  · have e : IsOpenEmbedding (Prod.map g.inr (id : Z → Z)) :=
      g.isOpenEmbedding_inr.prodMap .id
    exact (e.continuousAt_iff (x := (b, z))).mp h2.continuousAt

/-- Hausdorff criterion. -/
private theorem t2 [T2Space A] [T2Space B]
    (h : ∀ a b, a ∉ range g.i → b ∉ range g.j → ∃ U V, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧
      ∀ w, g.i w ∈ U → g.j w ∉ V) : T2Space g.Space := by
  have mixed (a : A) (b : B) (hne : g.inl a ≠ g.inr b) : ∃ U V : Set g.Space,
      IsOpen U ∧ IsOpen V ∧ g.inl a ∈ U ∧ g.inr b ∈ V ∧ Disjoint U V := by
    by_cases ha : a ∈ range g.i
    · obtain ⟨w, rfl⟩ := ha
      obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := t2_separation (x := g.j w) (y := b)
        (fun e ↦ hne (by rw [g.inl_i, e]))
      exact ⟨g.inr '' U, g.inr '' V, g.isOpenEmbedding_inr.isOpenMap _ hU,
        g.isOpenEmbedding_inr.isOpenMap _ hV, by rw [g.inl_i]; exact mem_image_of_mem _ h1,
        mem_image_of_mem _ h2, (disjoint_image_iff g.inr_injective).mpr h3⟩
    by_cases hb : b ∈ range g.j
    · obtain ⟨w, rfl⟩ := hb
      obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := t2_separation (x := a) (y := g.i w)
        (fun e ↦ hne (by rw [← g.inl_i, e]))
      exact ⟨g.inl '' U, g.inl '' V, g.isOpenEmbedding_inl.isOpenMap _ hU,
        g.isOpenEmbedding_inl.isOpenMap _ hV, mem_image_of_mem _ h1,
        by rw [← g.inl_i]; exact mem_image_of_mem _ h2,
        (disjoint_image_iff g.inl_injective).mpr h3⟩
    obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := h a b ha hb
    refine ⟨g.inl '' U, g.inr '' V, g.isOpenEmbedding_inl.isOpenMap _ hU,
      g.isOpenEmbedding_inr.isOpenMap _ hV, mem_image_of_mem _ h1, mem_image_of_mem _ h2, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a', ha', rfl⟩ ⟨b', hb', e⟩
    obtain ⟨w, rfl, rfl⟩ := g.inl_eq_inr.mp e.symm
    exact h3 w ha' hb'
  refine ⟨fun x y hxy ↦ ?_⟩
  rcases g.cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases g.cases y with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := t2_separation (x := a) (y := a') (fun e ↦ hxy (by rw [e]))
    exact ⟨g.inl '' U, g.inl '' V, g.isOpenEmbedding_inl.isOpenMap _ hU,
      g.isOpenEmbedding_inl.isOpenMap _ hV, mem_image_of_mem _ h1, mem_image_of_mem _ h2,
      (disjoint_image_iff g.inl_injective).mpr h3⟩
  · exact mixed _ _ hxy
  · obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := mixed _ _ hxy.symm
    exact ⟨V, U, hV, hU, h2, h1, h3.symm⟩
  · obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := t2_separation (x := b) (y := b') (fun e ↦ hxy (by rw [e]))
    exact ⟨g.inr '' U, g.inr '' V, g.isOpenEmbedding_inr.isOpenMap _ hU,
      g.isOpenEmbedding_inr.isOpenMap _ hV, mem_image_of_mem _ h1, mem_image_of_mem _ h2,
      (disjoint_image_iff g.inr_injective).mpr h3⟩

private theorem secondCountable [SecondCountableTopology A] [SecondCountableTopology B] :
    SecondCountableTopology g.Space := by
  have hA : SecondCountableTopology (range g.inl) :=
    g.isOpenEmbedding_inl.isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  have hB : SecondCountableTopology (range g.inr) :=
    g.isOpenEmbedding_inr.isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  let U : Bool → Set g.Space := fun s ↦ if s then range g.inl else range g.inr
  have hU : ∀ s, IsOpen (U s) := by
    rintro (_ | _)
    · exact g.isOpenEmbedding_inr.isOpen_range
    · exact g.isOpenEmbedding_inl.isOpen_range
  have : ∀ s, SecondCountableTopology (U s) := by
    rintro (_ | _) <;> assumption
  refine TopologicalSpace.secondCountableTopology_of_countable_cover hU
    (eq_univ_of_forall fun x ↦ ?_)
  rcases g.cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact mem_iUnion.mpr ⟨true, a, rfl⟩
  · exact mem_iUnion.mpr ⟨false, b, rfl⟩

private theorem connected [ConnectedSpace A] [ConnectedSpace B] [Nonempty W]
    : ConnectedSpace g.Space := by
  refine connectedSpace_iff_univ.mpr ?_
  rw [← g.range_union]
  refine (isConnected_range g.continuous_inl).union ?_ (isConnected_range g.continuous_inr)
  obtain ⟨w⟩ := ‹Nonempty W›
  exact ⟨_, ⟨_, rfl⟩, ⟨g.j w, (g.inl_i w).symm⟩⟩

private theorem locPathConnected [LocallyPathConnectedSpace A] [LocallyPathConnectedSpace B] :
    LocallyPathConnectedSpace g.Space :=
  (isQuotientMap_quotient_mk' (s := g.setoid)).locallyPathConnectedSpace

end GlueData
end
end MathlibExt.Topology.AsphericalHomologySphere

end

/-! The concrete spaces. -/

noncomputable section
open Set Topology Function

namespace MathlibExt.Topology.AsphericalHomologySphere

/-- the circle `ℝ/ℤ` -/
private abbrev S1 : Type := AddCircle (1 : ℝ)
/-- the torus -/
private abbrev T2 : Type := S1 × S1

private instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- unit complex number of an angle -/
private def ee (φ : S1) : ℂ := (AddCircle.toCircle φ : ℂ)

/-- the plane covering the torus, coordinates `z = x + y ζ`, `ζ = exp (iπ/3)` -/
private def dsc (z : ℂ) : T2 := (((z.re - z.im / √3 : ℝ) : S1), ((2 * z.im / √3 : ℝ) : S1))

/-- multiplication by `ζ` on the torus -/
private def Ah : T2 ≃ₜ T2 where
  toFun v := (-v.2, v.1 + v.2)
  invFun v := (v.1 + v.2, -v.1)
  left_inv v := by simp
  right_inv v := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- punctured torus -/
private abbrev F : Type := {v : T2 // v ≠ 0}
/-- pair of pants -/
private abbrev P : Type := {z : ℂ // z ≠ 1 ∧ z ≠ -1}
/-- punctured plane -/
private abbrev Cs : Type := {z : ℂ // z ≠ 0}
/-- positive reals -/
private abbrev Rp : Type := {x : ℝ // 0 < x}
/-- the height coordinate of the tube -/
private abbrev J : Type := ℝ
/-- the height coordinate of an end, a positive real -/
private abbrev J0 : Type := {h : ℝ // 0 < h}

private theorem Ah_zero : Ah 0 = 0 := by simp [Ah]

private theorem Ah_ne {v : T2} : v ≠ 0 ↔ Ah v ≠ 0 := by
  rw [ne_eq, ne_eq, ← Ah.injective.eq_iff, Ah_zero]

/-- the order 6 map of the punctured torus -/
private def AF : F ≃ₜ F := Ah.subtype fun _ ↦ Ah_ne

/-- `A` or the identity -/
private def Bh (ε : Bool) : T2 ≃ₜ T2 := if ε then Ah else Homeomorph.refl _
private def BF (ε : Bool) : F ≃ₜ F := if ε then AF else Homeomorph.refl _

/-- radius function `[0,∞) → [0,1/4)` -/
private def rr (X : ℝ) : ℝ := X / (4 * (1 + X))

/-- point of the torus at angle `φ` and radius parameter `X` -/
private def pt (φ : S1) (X : ℝ) : T2 := dsc (rr X * ee φ)

private theorem dp1_coe_isOpenQuotientMap :
    IsOpenMap (fun t : ℝ ↦ (t : S1)) ∧ Continuous (fun t : ℝ ↦ (t : S1)) ∧
      Surjective (fun t : ℝ ↦ (t : S1)) :=
  ⟨QuotientAddGroup.isOpenMap_coe, AddCircle.continuous_mk' 1, QuotientAddGroup.mk_surjective⟩

private theorem dp1_isOpenMap_of_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : Y → Z} (hf : Surjective f) (hf' : Continuous f)
    (h : IsOpenMap (g ∘ f)) : IsOpenMap g := by
  intro s hs
  rw [← image_preimage_eq s hf, ← image_comp]
  exact h _ (hs.preimage hf')

private theorem dp1_isOpenMap_of_comp_left {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : Y → Z} (hg : Injective g)
    (hg' : Continuous g) (h : IsOpenMap (g ∘ f)) : IsOpenMap f := by
  intro s hs
  rw [← preimage_image_eq (f '' s) hg, ← image_comp]
  exact (h _ hs).preimage hg'

private theorem dp1_isOpenMap_bool {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Bool → Y} (h : ∀ b, IsOpenMap fun x ↦ f (x, b)) : IsOpenMap f := by
  intro s hs
  have : f '' s = ⋃ b, (fun x ↦ f (x, b)) '' ((fun x ↦ (x, b)) ⁻¹' s) := by
    ext y
    simp only [mem_image, mem_iUnion, mem_preimage, Prod.exists]
    exact ⟨fun ⟨a, b, h, e⟩ ↦ ⟨b, a, h, e⟩, fun ⟨b, a, h, e⟩ ↦ ⟨a, b, h, e⟩⟩
  rw [this]
  exact isOpen_iUnion fun b ↦ h b _ (hs.preimage (by fun_prop))

private theorem continuous_ee : Continuous ee :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle
private theorem norm_ee (φ : S1) : ‖ee φ‖ = 1 := Circle.norm_coe _
private theorem ee_ne (φ : S1) : ee φ ≠ 0 := Circle.coe_ne_zero _
private theorem ee_add (φ ψ : S1) : ee (φ + ψ) = ee φ * ee ψ := by
  rw [ee, AddCircle.toCircle_add, Circle.coe_mul]; rfl
private theorem ee_coe (t : ℝ) : ee (t : S1) = Complex.exp (2 * Real.pi * t * Complex.I) := by
  rw [ee, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  push_cast
  rw [div_one]
private theorem ee_injective : Injective ee :=
  Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero)
/-- Every nonzero complex number admits a polar form `‖z‖ * ee φ`. -/
private theorem exists_ee {z : ℂ} (_hz : z ≠ 0) : ∃ φ, z = ‖z‖ * ee φ := by
  have hpi := Real.pi_ne_zero
  refine ⟨((z.arg / (2 * Real.pi) : ℝ) : S1), ?_⟩
  rw [ee_coe]
  have : (2 * Real.pi * ((z.arg / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = z.arg * Complex.I := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
    push_cast
    field_simp
  rw [this, Complex.norm_mul_exp_arg_mul_I]

private theorem dp1_sqrt3 : √3 * √3 = 3 ∧ √3 ≠ 0 :=
  ⟨Real.mul_self_sqrt (by norm_num), by positivity⟩

private theorem continuous_dsc : Continuous dsc :=
  ((AddCircle.continuous_mk' 1).comp (by fun_prop)).prodMk
    ((AddCircle.continuous_mk' 1).comp (by fun_prop))
private theorem dsc_add (z w : ℂ) : dsc (z + w) = dsc z + dsc w := by
  simp only [dsc, Prod.mk_add_mk, ← AddCircle.coe_add, Complex.add_re, Complex.add_im]
  congr 3 <;> ring
private theorem dsc_zero : dsc 0 = 0 := by simp [dsc]

/-- the coordinates `x, y` with `z = x + y ζ` -/
private def dp1L : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (z.re - z.im / √3, 2 * z.im / √3)
  invFun p := ((p.1 + p.2 / 2 : ℝ) : ℂ) + ((√3 / 2 * p.2 : ℝ) : ℂ) * Complex.I
  left_inv z := by
    obtain ⟨-, h⟩ := dp1_sqrt3
    apply Complex.ext
    · simp
      ring
    · simp [h]
  right_inv p := by
    obtain ⟨-, h⟩ := dp1_sqrt3
    ext <;> simp
    · field_simp
      ring
    · field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem isOpenMap_dsc : IsOpenMap dsc :=
  (dp1_coe_isOpenQuotientMap.1.prodMap dp1_coe_isOpenQuotientMap.1).comp dp1L.isOpenMap

private theorem dp1_dsc_eq_zero {z : ℂ} (hz : ‖z‖ < 1) (h : dsc z = 0) : z = 0 := by
  obtain ⟨h3, h0⟩ := dp1_sqrt3
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrArg Prod.fst h)
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrArg Prod.snd h)
  rw [zsmul_eq_mul, mul_one] at hm hn
  have e1 : z.im = √3 / 2 * n := by rw [hn]; field_simp
  have e2 : z.re = m + n / 2 := by rw [hm, hn]; field_simp; ring
  have e3 : (m : ℝ) ^ 2 + m * n + n ^ 2 < 1 := by
    have h1 : z.re * z.re + z.im * z.im < 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    rw [e1, e2] at h1
    nlinarith
  have e4 : m ^ 2 + m * n + n ^ 2 < 1 := by exact_mod_cast e3
  have e5 : n = 0 := by
    by_contra hne
    have : 0 < n ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * m + n)]
  have e6 : m = 0 := by
    subst e5
    by_contra hne
    have : 0 < m ^ 2 := by positivity
    nlinarith
  apply Complex.ext <;> simp [e1, e2, e5, e6]

/-- `dsc` is injective on the disc of radius `1/2` -/
private theorem dsc_inj {z w : ℂ} (hz : ‖z‖ < 1 / 2) (hw : ‖w‖ < 1 / 2) (h : dsc z = dsc w) : z =
    w := by
  refine sub_eq_zero.mp (dp1_dsc_eq_zero ((norm_sub_le z w).trans_lt (by linarith)) ?_)
  have := dsc_add (z - w) w
  rw [sub_add_cancel, h] at this
  simpa using this.symm
/-- the torus is the image of a disc -/
private theorem dsc_surj (v : T2) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ dsc z = v := by
  have key (a : S1) : ∃ x : ℝ, |x| ≤ 1 / 2 ∧ (x : S1) = a := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ⟨x - round x, abs_sub_round x, ?_⟩
    rw [AddCircle.coe_sub, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round x, by simp⟩
  obtain ⟨x, hx, h1⟩ := key v.1
  obtain ⟨y, hy, h2⟩ := key v.2
  obtain ⟨h3, h0⟩ := dp1_sqrt3
  refine ⟨dp1L.symm (x, y), ?_, ?_⟩
  · have : ‖dp1L.symm (x, y)‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [dp1L, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      rw [abs_le] at hx hy
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1),
        mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2),
        mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2),
        mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)]
    nlinarith [norm_nonneg (dp1L.symm (x, y))]
  · have := dp1L.apply_symm_apply (x, y)
    exact Prod.ext ((congrArg (fun p : ℝ × ℝ ↦ (p.1 : S1)) this).trans h1)
      ((congrArg (fun p : ℝ × ℝ ↦ (p.2 : S1)) this).trans h2)

private theorem dp1_exp : Complex.exp (Real.pi / 3 * Complex.I) = ⟨1 / 2, √3 / 2⟩ := by
  have : (Real.pi / 3 * Complex.I : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; rfl
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  apply Complex.ext <;> simp

private theorem Ah_dsc (z : ℂ) : Ah (dsc z) = dsc (Complex.exp (Real.pi / 3 * Complex.I) * z) := by
  obtain ⟨h3, h0⟩ := dp1_sqrt3
  rw [dp1_exp]
  simp only [Ah, dsc, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, ← AddCircle.coe_add,
    ← AddCircle.coe_neg, Complex.mul_re, Complex.mul_im]
  congr 2 <;> field_simp
  · linear_combination z.im * h3
  · ring
private theorem Bh_pt (ε : Bool) (φ : S1) (X : ℝ) :
    Bh ε (pt φ X) = pt (φ + ((if ε then 1 / 6 else 0 : ℝ) : S1)) X := by
  cases ε
  · simp [Bh]
  · simp only [Bh, ite_true, pt, Ah_dsc, ee_add, ee_coe]
    congr 1
    have : (2 * Real.pi * ((1 / 6 : ℝ) : ℂ) * Complex.I) = Real.pi / 3 * Complex.I := by
      push_cast; ring
    rw [this]; ring
private theorem rr_lt {X : ℝ} (h : 0 ≤ X) : 0 ≤ rr X ∧ rr X < 1 / 4 := by
  refine ⟨by unfold rr; positivity, ?_⟩
  rw [rr, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith
private theorem norm_rr_ee {X : ℝ} (h : 0 ≤ X) (φ : S1) : ‖(rr X : ℂ) * ee φ‖ = rr X := by
  rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_of_nonneg (rr_lt h).1]

private theorem dp1_rr_inv {r : ℝ} (h0 : 0 < r) (h : r < 1 / 4) :
    0 < 4 * r / (1 - 4 * r) ∧ rr (4 * r / (1 - 4 * r)) = r := by
  have h1 : 0 < 1 - 4 * r := by linarith
  refine ⟨by positivity, ?_⟩
  have h2 : 1 + 4 * r / (1 - 4 * r) = 1 / (1 - 4 * r) := by field_simp; ring
  rw [rr, h2]
  field_simp

/-- the punctured disc of radius `r < 1/4` in polar coordinates -/
private theorem exists_pt {z : ℂ} (h0 : z ≠ 0) (h : ‖z‖ < 1 / 4) : ∃ (φ : S1) (X : ℝ), 0 < X ∧
    ‖z‖ = rr X ∧ z = rr X * ee φ := by
  obtain ⟨φ, hφ⟩ := exists_ee h0
  obtain ⟨h1, h2⟩ := dp1_rr_inv (norm_pos_iff.mpr h0) h
  exact ⟨φ, _, h1, h2.symm, by rw [h2]; exact hφ⟩

private theorem dsc_ne_zero {z : ℂ} (h0 : z ≠ 0) (h : ‖z‖ < 1 / 2) : dsc z ≠ 0 :=
  fun e ↦ h0 (dp1_dsc_eq_zero (h.trans (by norm_num)) e)

private theorem dp1_rr_pos {X : ℝ} (h : 0 < X) : 0 < rr X := by unfold rr; positivity

private theorem pt_ne {φ : S1} {X : ℝ} (h : 0 < X) : pt φ X ≠ 0 := by
  refine dsc_ne_zero (mul_ne_zero ?_ (ee_ne φ)) ?_
  · exact_mod_cast (dp1_rr_pos h).ne'
  · rw [norm_rr_ee h.le]; linarith [(rr_lt h.le).2]

/-- the punctured disc in the punctured torus -/
private def po (p : S1 × Rp) : F := ⟨pt p.1 p.2, pt_ne p.2.2⟩

private theorem dp1_isOpen_F : IsOpen {v : T2 | v ≠ 0} := isOpen_ne

/-- the radius function as a homeomorphism -/
private def dp1rr : Rp ≃ₜ Ioo (0 : ℝ) (1 / 4) where
  toFun X := ⟨rr X, dp1_rr_pos X.2, (rr_lt X.2.le).2⟩
  invFun r := ⟨4 * r / (1 - 4 * r), (dp1_rr_inv r.2.1 r.2.2).1⟩
  left_inv X := by
    have := X.2
    apply Subtype.ext
    simp only [rr]
    have h : (1 : ℝ) + X ≠ 0 := by positivity
    field_simp
    ring
  right_inv r := Subtype.ext (dp1_rr_inv r.2.1 r.2.2).2
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold rr
    refine Continuous.div₀ (by fun_prop) (by fun_prop) fun X ↦ ?_
    have := X.2
    positivity
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.div₀ (by fun_prop) (by fun_prop) fun r ↦ ?_
    have := r.2.2
    linarith

private theorem dp1_continuous_rr : Continuous fun X : Rp ↦ rr X :=
  continuous_subtype_val.comp dp1rr.continuous

private theorem dp1_isOpenMap_rr : IsOpenMap fun X : Rp ↦ rr X :=
  isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap.comp dp1rr.isOpenMap

private theorem dp1_continuous_po : Continuous po := by
  refine Continuous.subtype_mk (continuous_dsc.comp ?_) _
  exact (Complex.continuous_ofReal.comp (dp1_continuous_rr.comp continuous_snd)).mul
    (continuous_ee.comp continuous_fst)

private theorem dp1_isOpenMap_log : IsOpenMap fun X : Rp ↦ Real.log (rr X) := by
  have h : IsOpenMap fun x : Ioi (0 : ℝ) ↦ Real.log x := by
    have he : (fun x : Ioi (0 : ℝ) ↦ Real.log x) = Real.expOrderIso.toHomeomorph.symm := by
      funext x
      rw [Homeomorph.eq_symm_apply]
      exact Subtype.ext (Real.exp_log x.2)
    rw [he]
    exact Homeomorph.isOpenMap _
  have h2 : IsOpenMap fun X : Rp ↦ (⟨rr X, dp1_rr_pos X.2⟩ : Ioi (0 : ℝ)) :=
    dp1_isOpenMap_of_comp_left Subtype.val_injective continuous_subtype_val dp1_isOpenMap_rr
  exact h.comp h2

private theorem dp1_isOpenMap_polar :
    IsOpenMap fun p : ℝ × Rp ↦ (rr p.2 : ℂ) * ee (p.1 : S1) := by
  have h1 : IsOpenMap fun p : ℝ × Rp ↦ (Real.log (rr p.2), 2 * Real.pi * p.1) := by
    have h : IsOpenMap fun t : ℝ ↦ 2 * Real.pi * t :=
      (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap
    exact (Homeomorph.prodComm ℝ ℝ).isOpenMap.comp (h.prodMap dp1_isOpenMap_log)
  have h2 := Complex.isOpenMap_exp.comp
    (Complex.equivRealProdCLM.symm.toHomeomorph.isOpenMap.comp h1)
  convert h2 using 1
  funext p
  have h3 : 0 < rr p.2 := dp1_rr_pos p.2.2
  simp only [comp_apply, ee_coe]
  change _ = Complex.exp ⟨Real.log (rr p.2), 2 * Real.pi * p.1⟩
  rw [Complex.mk_eq_add_mul_I, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h3]
  push_cast
  rfl

private theorem isOpenEmbedding_po : IsOpenEmbedding po := by
  refine .of_continuous_injective_isOpenMap dp1_continuous_po ?_ ?_
  · rintro ⟨φ, X⟩ ⟨ψ, Y⟩ h
    have h1 := dsc_inj (by rw [norm_rr_ee X.2.le]; linarith [(rr_lt X.2.le).2])
      (by rw [norm_rr_ee Y.2.le]; linarith [(rr_lt Y.2.le).2]) (congrArg Subtype.val h)
    have h2 : rr X = rr Y := by rw [← norm_rr_ee X.2.le φ, h1, norm_rr_ee Y.2.le]
    have h3 : X = Y := dp1rr.injective (Subtype.ext h2)
    subst h3
    have h4 : (rr X : ℂ) ≠ 0 := by exact_mod_cast (dp1_rr_pos X.2).ne'
    exact Prod.ext (ee_injective (mul_left_cancel₀ h4 h1)) rfl
  · refine dp1_isOpenMap_of_comp (f := Prod.map (fun t : ℝ ↦ (t : S1)) (id : Rp → Rp))
      (dp1_coe_isOpenQuotientMap.2.2.prodMap surjective_id)
      (dp1_coe_isOpenQuotientMap.2.1.prodMap continuous_id) ?_
    refine dp1_isOpenMap_of_comp_left Subtype.val_injective continuous_subtype_val ?_
    exact isOpenMap_dsc.comp dp1_isOpenMap_polar

private theorem range_po : range po = {v : F | ∃ z : ℂ, ‖z‖ < 1 / 4 ∧ dsc z = v} := by
  ext v
  constructor
  · rintro ⟨⟨φ, X⟩, rfl⟩
    exact ⟨_, by rw [norm_rr_ee X.2.le]; exact (rr_lt X.2.le).2, rfl⟩
  · rintro ⟨z, hz, h⟩
    have h0 : z ≠ 0 := by rintro rfl; exact v.2 (h.symm.trans dsc_zero)
    obtain ⟨φ, X, hX, -, e⟩ := exists_pt h0 hz
    exact ⟨(φ, ⟨X, hX⟩), Subtype.ext (by rw [← h, e]; rfl)⟩

/-! ### the closed surface of genus two -/

private def sgi (w : (S1 × Rp) × Bool) : F × Bool := (po w.1, w.2)
private def sgj (w : (S1 × Rp) × Bool) : S1 × ℝ := (w.1.1, if w.2 then (w.1.2 : ℝ) else -w.1.2)

private theorem isOpenEmbedding_sgi : IsOpenEmbedding sgi := isOpenEmbedding_po.prodMap .id

private theorem isOpenEmbedding_sgj : IsOpenEmbedding sgj := by
  have hv : IsOpenMap fun x : Rp ↦ (x : ℝ) :=
    (isOpen_Ioi (a := (0 : ℝ))).isOpenEmbedding_subtypeVal.isOpenMap
  refine .of_continuous_injective_isOpenMap ?_ ?_ (dp1_isOpenMap_bool ?_)
  · refine continuous_prod_of_discrete_right.mpr fun b ↦ ?_
    cases b <;> simp only [sgj, ite_true, Bool.false_eq_true, ite_false] <;> fun_prop
  · rintro ⟨⟨φ, X⟩, b⟩ ⟨⟨ψ, Y⟩, c⟩ h
    have h1 : φ = ψ := congrArg Prod.fst h
    have h2 : (if b then (X : ℝ) else -X) = if c then (Y : ℝ) else -Y := congrArg Prod.snd h
    have hX := X.2
    have hY := Y.2
    subst h1
    cases b <;> cases c <;> simp only [ite_true, Bool.false_eq_true, ite_false] at h2
    · rw [Subtype.ext (neg_injective h2)]
    · linarith
    · linarith
    · rw [Subtype.ext h2]
  · rintro (_ | _)
    · exact IsOpenMap.id.prodMap ((Homeomorph.neg ℝ).isOpenMap.comp hv)
    · exact IsOpenMap.id.prodMap hv

private def sg : GlueData (F × Bool) (S1 × ℝ) ((S1 × Rp) × Bool) :=
  ⟨sgi, sgj, isOpenEmbedding_sgi, isOpenEmbedding_sgj⟩

/-- the closed surface of genus two -/
private abbrev Sg : Type := sg.Space

/-- the blow-down map to the torus, collapsing the second half -/
private def pin : Sg → T2 := sg.desc (fun p ↦ if p.2 then (p.1 : T2) else 0)
    (fun p ↦ pt p.1 (max p.2 0))
  (by
    rintro ⟨⟨φ, X⟩, b⟩
    have hX := X.2
    cases b
    · change (0 : T2) = pt φ (max (-X) 0)
      rw [max_eq_right (by linarith)]
      simp [pt, rr, dsc_zero]
    · change pt φ X = pt φ (max X 0)
      rw [max_eq_left hX.le])

/-- the other blow-down map -/
private def pin' : Sg → T2 := sg.desc (fun p ↦ if p.2 then 0 else (p.1 : T2))
  (fun p ↦ pt p.1 (max (-p.2) 0)) (by
    rintro ⟨⟨φ, X⟩, b⟩
    have hX := X.2
    cases b
    · change pt φ X = pt φ (max (- -X) 0)
      rw [neg_neg, max_eq_left hX.le]
    · change (0 : T2) = pt φ (max (-X) 0)
      rw [max_eq_right (by linarith)]
      simp [pt, rr, dsc_zero])

private theorem dp1_continuous_pt {f : S1 × ℝ → ℝ} (hf : Continuous f) (h : ∀ p, 0 ≤ f p) :
    Continuous fun p : S1 × ℝ ↦ pt p.1 (f p) := by
  refine continuous_dsc.comp (.mul (Complex.continuous_ofReal.comp ?_)
    (continuous_ee.comp continuous_fst))
  unfold rr
  refine Continuous.div₀ (by fun_prop) (by fun_prop) fun p ↦ ?_
  have := h p
  positivity

private theorem continuous_pin : Continuous pin := by
  refine sg.continuous_desc _ _ _ (continuous_prod_of_discrete_right.mpr fun b ↦ ?_)
    (dp1_continuous_pt (by fun_prop) fun p ↦ le_max_right _ _)
  cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> fun_prop
private theorem continuous_pin' : Continuous pin' := by
  refine sg.continuous_desc _ _ _ (continuous_prod_of_discrete_right.mpr fun b ↦ ?_)
    (dp1_continuous_pt (by fun_prop) fun p ↦ le_max_right _ _)
  cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> fun_prop

/-! ### Mapping torus piece `E` -/

/-- Mapping torus of the order-six map `AF` on the punctured torus `F`. -/
private abbrev E : Type := Topology.MappingTorus AF

private theorem E_surjective : Surjective (Topology.MappingTorus.projection AF) := by
  intro y
  obtain ⟨p, hp⟩ := (Topology.MappingTorus.cylinder_presentation AF).1.surjective y
  exact ⟨_, hp⟩

private theorem phase_projection (t : ℝ) (v : F) :
    Topology.MappingTorus.phase AF (Topology.MappingTorus.projection AF (t, v)) = (t : S1) := by
  have h := Topology.MappingTorus.chart_coordinates AF t
  let s : Ioo (t - 1 / 2) (t + 1 / 2) := ⟨t, by constructor <;> linarith⟩
  rw [← h.2 s v]
  exact h.1 _ v

/-- radial compression of the punctured plane to the punctured disc of radius `1/4`, inverting
the radius -/
private def om (w : ℂ) : ℂ := w / (4 * ‖w‖ * (1 + ‖w‖))

private theorem dp1_norm_om (w : Cs) : ‖om w‖ = 1 / (4 * (1 + ‖(w : ℂ)‖)) := by
  have h : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr w.2
  have : om w = w / ((4 * ‖(w : ℂ)‖ * (1 + ‖(w : ℂ)‖) : ℝ) : ℂ) := by rw [om]; push_cast; rfl
  rw [this, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp

private theorem dp1_om (w : Cs) : om w ≠ 0 ∧ ‖om w‖ < 1 / 4 := by
  have h : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr w.2
  refine ⟨norm_pos_iff.mp ?_, ?_⟩ <;> rw [dp1_norm_om]
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- the rotation by `exp (iπt/3)` -/
private def dp1e (t : ℝ) : ℂ := Complex.exp (Real.pi * t / 3 * Complex.I)

private theorem dp1e_norm (t : ℝ) : ‖dp1e t‖ = 1 := by
  have : (Real.pi * t / 3 * Complex.I : ℂ) = ((Real.pi * t / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; rfl
  rw [dp1e, this, Complex.norm_exp_ofReal_mul_I]

private theorem dp1e_ne (t : ℝ) : dp1e t ≠ 0 := Complex.exp_ne_zero _

private theorem dp1e_add (s t : ℝ) : dp1e (s + t) = dp1e s * dp1e t := by
  rw [dp1e, dp1e, dp1e, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem dp1e_one : dp1e 1 = Complex.exp (Real.pi / 3 * Complex.I) := by
  simp [dp1e]

private theorem dp1e_om (w : Cs) (t : ℝ) : dp1e t * om w ≠ 0 ∧ ‖dp1e t * om w‖ < 1 / 4 :=
  ⟨mul_ne_zero (dp1e_ne t) (dp1_om w).1, by rw [norm_mul, dp1e_norm, one_mul]; exact (dp1_om w).2⟩

private theorem om_ne (w : Cs) (t : ℝ) :
    dsc (Complex.exp (Real.pi * t / 3 * Complex.I) * om w) ≠ 0 :=
  dsc_ne_zero (dp1e_om w t).1 ((dp1e_om w t).2.trans (by norm_num))

/-- the cusp of `E`, on the infinite cyclic cover -/
private def cu0 (w : Cs) (t : ℝ) : E :=
  Topology.MappingTorus.projection AF
    (t, ⟨dsc (Complex.exp (Real.pi * t / 3 * Complex.I) * om w), om_ne w t⟩)

private theorem dp1_AF (v : F) {z : ℂ} (h : (v : T2) = dsc z) :
    ((AF v : F) : T2) = dsc (dp1e 1 * z) := by
  rw [dp1e_one, ← Ah_dsc, ← h]; rfl

private theorem dp1_AF_symm (v : F) {z : ℂ} (h : (v : T2) = dsc z) :
    ((AF.symm v : F) : T2) = dsc (dp1e (-1) * z) := by
  apply Ah.injective
  have h1 : Ah (AF.symm v : F) = v := congrArg Subtype.val (AF.apply_symm_apply v)
  rw [h1, h, Ah_dsc, ← dp1e_one, ← mul_assoc, ← dp1e_add]
  simp [dp1e]

private theorem dp1_AF_zpow (k : ℤ) : ∀ (v : F) {z : ℂ}, (v : T2) = dsc z →
    (((AF ^ k) v : F) : T2) = dsc (dp1e k * z) := by
  induction k using Int.induction_on with
  | zero => intro v z h; simpa [dp1e] using h
  | succ n ih =>
    intro v z h
    rw [zpow_add_one, Homeomorph.mul_apply, ih _ (dp1_AF v h), ← mul_assoc, ← dp1e_add]
    push_cast; rfl
  | pred n ih =>
    intro v z h
    rw [zpow_sub_one, Homeomorph.mul_apply]
    have := ih _ (dp1_AF_symm v h)
    rw [← mul_assoc, ← dp1e_add] at this
    push_cast at this ⊢
    rw [sub_eq_add_neg]
    exact this

private theorem cu0_periodic (w : Cs) : Function.Periodic (cu0 w) 1 := by
  intro t
  refine ((Topology.MappingTorus.cyclic_cover AF).2 _ _).mpr ⟨1, Prod.ext ?_ (Subtype.ext ?_)⟩
  · simp [add_comm]
  · rw [dp1_AF_zpow 1 _ rfl]
    change dsc (dp1e (t + 1) * om w) = dsc (dp1e ((1 : ℤ) : ℝ) * (dp1e t * om w))
    rw [← mul_assoc, ← dp1e_add, Int.cast_one, add_comm]

/-- the cusp of `E` -/
private def cu (p : S1 × Cs) : E := (cu0_periodic p.2).lift p.1

private theorem dp1_isOpen_disc : IsOpen {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1 / 4} :=
  isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)

private theorem dp1_om_inv {z : ℂ} (h : z ≠ 0 ∧ ‖z‖ < 1 / 4) :
    z * (((1 / (4 * ‖z‖) - 1) / ‖z‖ : ℝ) : ℂ) ≠ 0 ∧
      ‖z * (((1 / (4 * ‖z‖) - 1) / ‖z‖ : ℝ) : ℂ)‖ = 1 / (4 * ‖z‖) - 1 := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.mpr h.1
  have h1 : 0 < 1 / (4 * ‖z‖) - 1 := by
    rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith [h.2]
  have h2 : 0 < (1 / (4 * ‖z‖) - 1) / ‖z‖ := by positivity
  refine ⟨mul_ne_zero h.1 (by exact_mod_cast h2.ne'), ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le]
  field_simp

private theorem dp1_om_left (w : Cs) :
    om w * (((1 / (4 * ‖om w‖) - 1) / ‖om w‖ : ℝ) : ℂ) = w := by
  have h : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr w.2
  have h1 : (‖(w : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have h2 : (1 + ‖(w : ℂ)‖ : ℂ) ≠ 0 := by
    have : 1 + ‖(w : ℂ)‖ ≠ 0 := by positivity
    exact_mod_cast this
  have h3 : (1 / (4 * ‖om w‖) - 1) / ‖om w‖ = 4 * ‖(w : ℂ)‖ * (1 + ‖(w : ℂ)‖) := by
    rw [dp1_norm_om]
    field_simp
    ring
  rw [h3, om]
  push_cast
  field_simp

private theorem dp1_om_right {z : ℂ} (hz : z ≠ 0 ∧ ‖z‖ < 1 / 4) :
    om (z * (((1 / (4 * ‖z‖) - 1) / ‖z‖ : ℝ) : ℂ)) = z := by
  have h : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
  have h4 : (1 / (4 * ‖z‖) - 1) / ‖z‖ ≠ 0 := by
    intro e
    exact (dp1_om_inv hz).1 (by rw [e]; simp)
  have h3 : 4 * (1 / (4 * ‖z‖) - 1) * (1 + (1 / (4 * ‖z‖) - 1)) =
      (1 / (4 * ‖z‖) - 1) / ‖z‖ := by
    field_simp
    ring
  have h5 := (dp1_om_inv hz).2
  have h6 : (((1 / (4 * ‖z‖) - 1) / ‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4
  have h7 : (4 * ((1 / (4 * ‖z‖) - 1 : ℝ) : ℂ) * (1 + ((1 / (4 * ‖z‖) - 1 : ℝ) : ℂ))) =
      (((1 / (4 * ‖z‖) - 1) / ‖z‖ : ℝ) : ℂ) := by
    exact_mod_cast congrArg (fun x : ℝ ↦ (x : ℂ)) h3
  rw [om, h5, h7, mul_div_cancel_right₀ _ h6]

/-- `om` is a homeomorphism onto the punctured disc -/
private def dp1om : Cs ≃ₜ {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1 / 4} where
  toFun w := ⟨om w, dp1_om w⟩
  invFun z := ⟨z * (((1 / (4 * ‖(z : ℂ)‖) - 1) / ‖(z : ℂ)‖ : ℝ) : ℂ), (dp1_om_inv z.2).1⟩
  left_inv w := Subtype.ext (dp1_om_left w)
  right_inv z := Subtype.ext (dp1_om_right z.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold om
    refine Continuous.div₀ (by fun_prop) (by fun_prop) fun w ↦ ?_
    have h : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr w.2
    have : 4 * ‖(w : ℂ)‖ * (1 + ‖(w : ℂ)‖) ≠ 0 := by positivity
    exact_mod_cast this
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.mul (Complex.continuous_ofReal.comp ?_)) _
    have h (z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1 / 4}) : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr z.2.1
    have h1 : Continuous fun z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1 / 4} ↦ 1 / (4 * ‖(z : ℂ)‖) :=
      Continuous.div₀ (by fun_prop) (by fun_prop) fun z ↦ mul_ne_zero (by norm_num) (h z)
    exact Continuous.div₀ (h1.sub continuous_const) (by fun_prop) h

/-- the rotations as a homeomorphism of `ℝ × ℂ` -/
private def dp1rot : ℝ × ℂ ≃ₜ ℝ × ℂ where
  toFun p := (p.1, dp1e p.1 * p.2)
  invFun p := (p.1, dp1e (-p.1) * p.2)
  left_inv p := by
    simp only [← mul_assoc, ← dp1e_add]
    simp [dp1e]
  right_inv p := by
    simp only [← mul_assoc, ← dp1e_add]
    simp [dp1e]
  continuous_toFun := by unfold dp1e; fun_prop
  continuous_invFun := by unfold dp1e; fun_prop

/-- the cusp on the infinite cyclic cover -/
private def dp1cu (p : ℝ × Cs) : ℝ × F := (p.1, ⟨dsc (dp1e p.1 * om p.2), om_ne p.2 p.1⟩)

private theorem dp1cu_eq (t : ℝ) (w : Cs) :
    cu ((t : S1), w) = Topology.MappingTorus.projection AF (dp1cu (t, w)) :=
  Function.Periodic.lift_coe (cu0_periodic w) t

private theorem dp1cu_cont_open : Continuous dp1cu ∧ IsOpenMap dp1cu := by
  have ho : IsOpenMap fun w : Cs ↦ om w :=
    dp1_isOpen_disc.isOpenEmbedding_subtypeVal.isOpenMap.comp dp1om.isOpenMap
  have hc : Continuous fun w : Cs ↦ om w := continuous_subtype_val.comp dp1om.continuous
  constructor
  · refine continuous_fst.prodMk (Continuous.subtype_mk (continuous_dsc.comp ?_) _)
    exact continuous_snd.comp (dp1rot.continuous.comp (continuous_id.prodMap hc))
  · refine dp1_isOpenMap_of_comp_left (g := Prod.map (id : ℝ → ℝ) (Subtype.val : F → T2))
      (injective_id.prodMap Subtype.val_injective) (continuous_id.prodMap continuous_subtype_val) ?_
    exact (IsOpenMap.id.prodMap isOpenMap_dsc).comp
      (dp1rot.isOpenMap.comp (IsOpenMap.id.prodMap ho))

private theorem isOpenEmbedding_cu : IsOpenEmbedding cu := by
  let q : ℝ × Cs → S1 × Cs := Prod.map (fun t : ℝ ↦ (t : S1)) id
  have hq : IsOpenMap q := dp1_coe_isOpenQuotientMap.1.prodMap IsOpenMap.id
  have hq' : Continuous q := dp1_coe_isOpenQuotientMap.2.1.prodMap continuous_id
  have hs : Surjective q := dp1_coe_isOpenQuotientMap.2.2.prodMap surjective_id
  have he : cu ∘ q = Topology.MappingTorus.projection AF ∘ dp1cu :=
    funext fun p ↦ dp1cu_eq p.1 p.2
  have hp := (Topology.MappingTorus.cyclic_cover AF).1.isLocalHomeomorph
  refine .of_continuous_injective_isOpenMap ?_ ?_ (dp1_isOpenMap_of_comp hs hq' ?_)
  · rw [(hq.isQuotientMap hq' hs).continuous_iff, he]
    exact hp.continuous.comp dp1cu_cont_open.1
  · intro a b h
    obtain ⟨⟨t, w⟩, rfl⟩ := hs a
    obtain ⟨⟨s, u⟩, rfl⟩ := hs b
    change cu ((t : S1), w) = cu ((s : S1), u) at h
    rw [dp1cu_eq, dp1cu_eq] at h
    obtain ⟨k, hk⟩ := ((Topology.MappingTorus.cyclic_cover AF).2 _ _).mp h
    have h1 : t = k + s := congrArg Prod.fst hk
    have h2 : dsc (dp1e t * om w) = _ := congrArg (fun p : ℝ × F ↦ (p.2 : T2)) hk
    dsimp only at h2
    rw [dp1_AF_zpow k (dp1cu (s, u)).2 rfl, ← mul_assoc, ← dp1e_add, ← h1] at h2
    have h3 := dsc_inj ((dp1e_om w t).2.trans (by norm_num))
      ((dp1e_om u t).2.trans (by norm_num)) h2
    have h4 : w = u := dp1om.injective (Subtype.ext (mul_left_cancel₀ (dp1e_ne t) h3))
    subst h4
    refine Prod.ext ?_ rfl
    change (t : S1) = (s : S1)
    rw [h1, AddCircle.coe_add, add_eq_right]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩
  · rw [he]
    exact hp.isOpenMap.comp dp1cu_cont_open.2

/-! ### the pieces `K` and `H` -/

/-- the point `X + i h` -/
private def zz (X h : ℝ) : ℂ := ⟨X, h⟩

/-- rotation angle of the twisted gluing -/
private def tw (ε : Bool) (z : ℂ) : ℝ := if ε then Complex.arg z / (6 * Real.pi) else 0

private theorem zz_sq_ne {X h : ℝ} (hX : X ≠ 0 ∨ h ≠ 0) : zz X h ^ 2 ≠ 0 := by
  refine pow_ne_zero _ fun e ↦ ?_
  have h1 := congrArg Complex.re e
  have h2 := congrArg Complex.im e
  simp only [zz, Complex.zero_re, Complex.zero_im] at h1 h2
  tauto

/-! general lemmas -/

/-- shear homeomorphism -/
private def shr {Y : Type} [TopologicalSpace Y] (f : Y → S1) (hf : Continuous f) :
    S1 × Y ≃ₜ S1 × Y where
  toFun p := (p.1 + f p.2, p.2)
  invFun p := (p.1 - f p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- a map out of a sigma type is an open embedding as soon as its parts are, with disjoint
images -/
private theorem sigma_emb {ι : Type} {X : ι → Type} {Y : Type} [∀ i, TopologicalSpace (X i)]
    [TopologicalSpace Y] {f : (Σ i, X i) → Y} (hf : ∀ i, IsOpenEmbedding fun x ↦ f ⟨i, x⟩)
    (hd : ∀ i j x y, f ⟨i, x⟩ = f ⟨j, y⟩ → i = j) : IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap (continuous_sigma fun i ↦ (hf i).continuous) ?_
    (isOpenMap_sigma.mpr fun i ↦ (hf i).isOpenMap)
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain rfl := hd i j x y h
  rw [(hf i).injective h]

/-- the same for a product with `Bool` -/
private theorem bool_emb {X Z Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : (X × Bool) × Z → Y}
    (h1 : IsOpenEmbedding fun p : X × Z ↦ f ((p.1, true), p.2))
    (h2 : IsOpenEmbedding fun p : X × Z ↦ f ((p.1, false), p.2))
    (hd : ∀ x y z z', f ((x, true), z) ≠ f ((y, false), z')) : IsOpenEmbedding f := by
  let e : (Σ _ : Bool, X × Z) ≃ₜ (X × Bool) × Z :=
    { toFun := fun p ↦ ((p.2.1, p.1), p.2.2)
      invFun := fun p ↦ ⟨p.1.2, (p.1.1, p.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_sigma fun i ↦ by fun_prop
      continuous_invFun := by
        have : Continuous fun q : Bool × (X × Z) ↦ (⟨q.1, q.2⟩ : Σ _ : Bool, X × Z) :=
          continuous_prod_of_discrete_left.mpr fun b ↦
            continuous_sigmaMk (σ := fun _ : Bool ↦ X × Z) (i := b)
        exact this.comp (f := fun p : (X × Bool) × Z ↦ (p.1.2, (p.1.1, p.2))) (by fun_prop) }
  have : IsOpenEmbedding (f ∘ e) := by
    refine sigma_emb (fun i ↦ ?_) ?_
    · cases i
      · exact h2
      · exact h1
    · rintro (_ | _) (_ | _) x y h
      · rfl
      · exact absurd h.symm (hd _ _ _ _)
      · exact absurd h (hd _ _ _ _)
      · rfl
  have h3 := this.comp e.symm.isOpenEmbedding
  rwa [comp_assoc, e.self_comp_symm, comp_id] at h3

/-- a map out of a glued space (times a parameter space) is an open embedding if it is so on
both pieces and only identifies the overlap -/
private theorem glue_emb {A B W Z Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace Y] (g : GlueData A B W)
    {f : g.Space × Z → Y} (h1 : IsOpenEmbedding fun p : A × Z ↦ f (g.inl p.1, p.2))
    (h2 : IsOpenEmbedding fun p : B × Z ↦ f (g.inr p.1, p.2))
    (hd : ∀ a b z z', f (g.inl a, z) = f (g.inr b, z') → z = z' ∧ ∃ w, g.i w = a ∧ g.j w = b) :
    IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap (g.continuous_prod f h1.continuous h2.continuous) ?_ ?_
  · rintro ⟨x, z⟩ ⟨x', z'⟩ h
    rcases g.cases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases g.cases x' with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have := h1.injective (a₁ := (a, z)) (a₂ := (b, z')) h
      rw [Prod.mk.injEq] at this; rw [this.1, this.2]
    · obtain ⟨rfl, w, rfl, rfl⟩ := hd _ _ _ _ h; rw [g.inl_i]
    · obtain ⟨rfl, w, rfl, rfl⟩ := hd _ _ _ _ h.symm; rw [g.inl_i]
    · have := h2.injective (a₁ := (a, z)) (a₂ := (b, z')) h
      rw [Prod.mk.injEq] at this; rw [this.1, this.2]
  · intro s hs
    have : f '' s = (fun p : A × Z ↦ f (g.inl p.1, p.2)) '' (Prod.map g.inl id ⁻¹' s) ∪
        (fun p : B × Z ↦ f (g.inr p.1, p.2)) '' (Prod.map g.inr id ⁻¹' s) := by
      ext y; constructor
      · rintro ⟨⟨x, z⟩, hx, rfl⟩
        rcases g.cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact Or.inl ⟨(a, z), hx, rfl⟩
        · exact Or.inr ⟨(b, z), hx, rfl⟩
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> exact ⟨_, hp, rfl⟩
    rw [this]
    exact (h1.isOpenMap _ (hs.preimage (g.continuous_inl.prodMap continuous_id))).union
      (h2.isOpenMap _ (hs.preimage (g.continuous_inr.prodMap continuous_id)))

private theorem isOpenEmbedding_zz : IsOpenEmbedding fun p : ℝ × ℝ ↦ zz p.1 p.2 :=
  Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding

private theorem zz_neg (X h : ℝ) : zz (-X) (-h) = -zz X h := by
  apply Complex.ext <;> simp [zz]

private theorem zz_inj {X h X' h' : ℝ} (e : zz X h = zz X' h') : X = X' ∧ h = h' :=
  Prod.mk.inj (isOpenEmbedding_zz.injective (a₁ := (X, h)) (a₂ := (X', h')) e)

private theorem continuousOn_tw (ε : Bool) : ContinuousOn (tw ε) Complex.slitPlane := by
  cases ε
  · exact continuousOn_const
  · exact fun z hz ↦ ((Complex.continuousAt_arg hz).div_const _).continuousWithinAt

/-- squaring together with a twist of the circle factor, on a region without antipodal points -/
private theorem tw_emb {Y : Type} [TopologicalSpace Y] (ε : Bool) {g : Y → ℂ}
    (hg : IsOpenEmbedding g) (h1 : ∀ y, g y ∈ Complex.slitPlane) (h2 : ∀ y y', g y ≠ -g y')
    (h0 : ∀ y, g y ^ 2 ≠ 0) :
    IsOpenEmbedding fun p : S1 × Y ↦
      ((p.1 + (tw ε (g p.2) : ℝ), ⟨g p.2 ^ 2, h0 p.2⟩) : S1 × Cs) := by
  have a : IsOpenEmbedding fun y ↦ (⟨g y ^ 2, h0 y⟩ : Cs) := by
    have hv : IsOpenEmbedding (Subtype.val : Cs → ℂ) := isOpen_ne.isOpenEmbedding_subtypeVal
    refine (hv.of_comp_iff _).mp ?_
    refine .of_continuous_injective_isOpenMap (hg.continuous.pow 2) ?_
      ((Complex.isOpenQuotientMap_pow 2).isOpenMap.comp hg.isOpenMap)
    intro y y' h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact hg.injective h
    · exact absurd h (h2 _ _)
  have b : Continuous fun y ↦ ((tw ε (g y) : ℝ) : S1) :=
    (AddCircle.continuous_mk' 1).comp ((continuousOn_tw ε).comp_continuous hg.continuous h1)
  exact ((IsOpenEmbedding.id (X := S1)).prodMap a).comp (shr _ b).isOpenEmbedding

private theorem isOpenEmbedding_Rp : IsOpenEmbedding (Subtype.val : Rp → ℝ) :=
  (isOpen_Ioi (a := (0 : ℝ))).isOpenEmbedding_subtypeVal

private def ksi (w : (S1 × Rp) × J) : F × J := (po w.1, w.2)
private def ksj (ε : Bool) (w : (S1 × Rp) × J) : S1 × Cs :=
  (w.1.1 + (tw ε (zz w.1.2 w.2) : ℝ), ⟨zz w.1.2 w.2 ^ 2, zz_sq_ne (Or.inl w.1.2.2.ne')⟩)

private theorem isOpenEmbedding_ksi : IsOpenEmbedding ksi := isOpenEmbedding_po.prodMap .id
private theorem isOpenEmbedding_ksj (ε : Bool) : IsOpenEmbedding (ksj ε) := by
  have h : IsOpenEmbedding fun p : Rp × J ↦ zz p.1 p.2 :=
    isOpenEmbedding_zz.comp (isOpenEmbedding_Rp.prodMap (IsOpenEmbedding.id (X := J)))
  have := tw_emb ε h (fun y ↦ Or.inl y.1.2) (fun y y' e ↦ ?_)
    (fun y ↦ zz_sq_ne (Or.inl y.1.2.ne'))
  · exact this.comp (Homeomorph.prodAssoc S1 Rp J).isOpenEmbedding
  · rw [← zz_neg] at e
    have := (zz_inj e).1
    have := y.1.2
    have := y'.1.2
    linarith

private def kg (ε : Bool) : GlueData (F × J) (S1 × Cs) ((S1 × Rp) × J) :=
  ⟨ksi, ksj ε, isOpenEmbedding_ksi, isOpenEmbedding_ksj ε⟩

/-- Space obtained by gluing `F × J` and `S1 × Cs` along `(S1 × Rp) × J` via `kg ε`. -/
private abbrev K (ε : Bool) : Type := (kg ε).Space

private def hg (ε : Bool) : GlueData (K ε) E (S1 × Cs) :=
  ⟨(kg ε).inr, cu, (kg ε).isOpenEmbedding_inr, isOpenEmbedding_cu⟩

/-- the three-manifold with one end, a surface of genus two -/
private abbrev H (ε : Bool) : Type := (hg ε).Space

private def J.neg (h : J0) : J := -(h : ℝ)
private def J.pos (h : J0) : J := (h : ℝ)

/-- the rotation done by `Bh` -/
private def rot (ε : Bool) : ℝ := if ε then 1 / 6 else 0

private theorem tw_opp (ε : Bool) {X h : ℝ} (hh : 0 < h) :
    tw ε (zz (-X) h) = rot ε + tw ε (zz X (-h)) := by
  cases ε
  · simp [tw, rot]
  · have e : zz (-X) h = -zz X (-h) := by rw [← zz_neg, neg_neg]
    have h1 : (zz X (-h)).im < 0 := neg_neg_of_pos hh
    simp only [tw, rot, ite_true]
    rw [e, Complex.arg_neg_eq_arg_add_pi_of_im_neg h1]
    field_simp
    ring

private theorem BF_po (ε : Bool) (φ : S1) (X : Rp) :
    BF ε (po (φ, X)) = po (φ + (rot ε : ℝ), X) := by
  apply Subtype.ext
  have := Bh_pt ε φ X
  cases ε
  · exact this
  · exact this

private theorem kg_glue (ε : Bool) (φ : S1) (X : Rp) (h : J) :
    (kg ε).inl (po (φ, X), h) = (kg ε).inr (φ + (tw ε (zz X h) : ℝ),
      ⟨zz X h ^ 2, zz_sq_ne (Or.inl X.2.ne')⟩) := (kg ε).inl_i ((φ, X), h)

private theorem ka0_compat (ε : Bool) (h : J0) (w : (S1 × Rp) × Bool) :
    (if (sgi w).2 then (kg ε).inl ((sgi w).1, J.pos h) else (kg ε).inl (BF ε (sgi w).1, J.neg h)) =
      (kg ε).inr ((sgj w).1 + (tw ε (zz (sgj w).2 h) : ℝ),
        ⟨zz (sgj w).2 h ^ 2, zz_sq_ne (Or.inr h.2.ne')⟩) := by
  obtain ⟨⟨φ, X⟩, _ | _⟩ := w
  · simp only [sgi, sgj, Bool.false_eq_true, ite_false]
    rw [BF_po, kg_glue]
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [J.neg]
      rw [tw_opp ε h.2, AddCircle.coe_add, add_assoc]
    · simp only [J.neg]
      rw [← neg_sq (zz (-(X : ℝ)) h), ← zz_neg, neg_neg]
  · simp only [sgi, sgj, ite_true]
    exact kg_glue ε φ X (J.pos h)

/-- the end of `K` -/
private def ka0 (ε : Bool) (h : J0) : Sg → K ε :=
  sg.desc (fun p ↦ if p.2 then (kg ε).inl (p.1, J.pos h) else (kg ε).inl (BF ε p.1, J.neg h))
    (fun p ↦ (kg ε).inr (p.1 + (tw ε (zz p.2 h) : ℝ),
      ⟨zz p.2 h ^ 2, zz_sq_ne (Or.inr h.2.ne')⟩)) (ka0_compat ε h)

/-- the end of `K` -/
private def kaK (ε : Bool) (p : Sg × J0) : K ε := ka0 ε p.2 p.1

private theorem isOpenEmbedding_pos : IsOpenEmbedding J.pos := isOpenEmbedding_Rp

private theorem isOpenEmbedding_neg : IsOpenEmbedding J.neg :=
  (Homeomorph.neg ℝ).isOpenEmbedding.comp isOpenEmbedding_Rp

private theorem kaK_inl (ε : Bool) (p : F × Bool) (h : J0) : kaK ε (sg.inl p, h) =
    if p.2 then (kg ε).inl (p.1, J.pos h) else (kg ε).inl (BF ε p.1, J.neg h) := rfl

private theorem kaK_inr (ε : Bool) (p : S1 × ℝ) (h : J0) : kaK ε (sg.inr p, h) =
    (kg ε).inr (p.1 + (tw ε (zz p.2 h) : ℝ), ⟨zz p.2 h ^ 2, zz_sq_ne (Or.inr h.2.ne')⟩) := rfl

private theorem kaK_emb_inl (ε : Bool) :
    IsOpenEmbedding fun p : (F × Bool) × J0 ↦ kaK ε (sg.inl p.1, p.2) := by
  refine bool_emb ?_ ?_ fun x y z z' h ↦ ?_
  · exact (kg ε).isOpenEmbedding_inl.comp
      ((IsOpenEmbedding.id (X := F)).prodMap isOpenEmbedding_pos)
  · exact (kg ε).isOpenEmbedding_inl.comp ((BF ε).isOpenEmbedding.prodMap isOpenEmbedding_neg)
  · have h1 := (kg ε).inl_injective (a₁ := (x, J.pos z)) (a₂ := (BF ε y, J.neg z')) h
    have h2 : (z : ℝ) = -z' := congrArg Prod.snd h1
    linarith [z.2, z'.2]

private theorem kaK_emb_inr (ε : Bool) :
    IsOpenEmbedding fun p : (S1 × ℝ) × J0 ↦ kaK ε (sg.inr p.1, p.2) := by
  have h : IsOpenEmbedding fun p : ℝ × J0 ↦ zz p.1 p.2 :=
    isOpenEmbedding_zz.comp ((IsOpenEmbedding.id (X := ℝ)).prodMap isOpenEmbedding_Rp)
  have := tw_emb ε h (fun y ↦ Or.inr y.2.2.ne') (fun y y' e ↦ ?_)
    (fun y ↦ zz_sq_ne (Or.inr y.2.2.ne'))
  · exact (kg ε).isOpenEmbedding_inr.comp
      (this.comp (Homeomorph.prodAssoc S1 ℝ J0).isOpenEmbedding)
  · rw [← zz_neg] at e
    have := (zz_inj e).2
    linarith [y.2.2, y'.2.2]

private theorem kaK_overlap (ε : Bool) (v : F) (b : Bool) (φ : S1) (X : ℝ) (h h' : J0)
    (e : kaK ε (sg.inl (v, b), h) = kaK ε (sg.inr (φ, X), h')) :
    h = h' ∧ ∃ w, sgi w = (v, b) ∧ sgj w = (φ, X) := by
  have key (u : F) (k : J) (e : (kg ε).inl (u, k) = kaK ε (sg.inr (φ, X), h')) :
      ∃ (ψ : S1) (Y : Rp), po (ψ, Y) = u ∧ ψ + (tw ε (zz Y k) : ℝ) = φ + (tw ε (zz X h') : ℝ) ∧
        (((Y : ℝ) = X ∧ k = h') ∨ ((Y : ℝ) = -X ∧ k = -h')) := by
    rw [kaK_inr] at e
    obtain ⟨⟨⟨ψ, Y⟩, k'⟩, h1, h2⟩ := (kg ε).inl_eq_inr.mp e
    obtain ⟨h3, rfl⟩ := Prod.mk.inj h1
    obtain ⟨h4, h5⟩ := Prod.mk.inj h2
    refine ⟨ψ, Y, h3, h4, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (congrArg Subtype.val h5) with h6 | h6
    · exact Or.inl (zz_inj h6)
    · rw [← zz_neg] at h6
      exact Or.inr (zz_inj h6)
  cases b
  · obtain ⟨ψ, Y, h1, h2, h3 | ⟨h3, h4⟩⟩ := key (BF ε v) (J.neg h) e
    · have : -(h : ℝ) = h' := h3.2
      linarith [h.2, h'.2]
    have h4 : h = h' := Subtype.ext (neg_injective h4)
    subst h4
    have h5 : X = -(Y : ℝ) := by rw [h3, neg_neg]
    subst h5
    refine ⟨rfl, ((ψ - (rot ε : ℝ), Y), false), ?_, ?_⟩
    · refine Prod.ext ((BF ε).injective ?_) rfl
      exact (BF_po ε _ Y).trans (by rw [sub_add_cancel, h1])
    · refine Prod.ext ?_ rfl
      rw [tw_opp ε h.2, AddCircle.coe_add, ← add_assoc] at h2
      change ψ - (rot ε : ℝ) = φ
      rw [add_right_cancel h2, add_sub_cancel_right]
  · obtain ⟨ψ, Y, h1, h2, ⟨h3, h4⟩ | h3⟩ := key v (J.pos h) e
    · have h4 : h = h' := Subtype.ext h4
      subst h3 h4
      exact ⟨rfl, ((ψ, Y), true), Prod.ext h1 rfl, Prod.ext (add_right_cancel h2) rfl⟩
    · have : (h : ℝ) = -h' := h3.2
      linarith [h.2, h'.2]

private theorem isOpenEmbedding_kaK (ε : Bool) : IsOpenEmbedding (kaK ε) :=
  glue_emb sg (kaK_emb_inl ε) (kaK_emb_inr ε)
    fun a b z z' h ↦ kaK_overlap ε a.1 a.2 b.1 b.2 z z' h

/-- the end of `H` -/
private def ka (ε : Bool) (p : Sg × J0) : H ε := (hg ε).inl (kaK ε p)

private theorem isOpenEmbedding_ka (ε : Bool) : IsOpenEmbedding (ka ε) :=
  (hg ε).isOpenEmbedding_inl.comp (isOpenEmbedding_kaK ε)

/-! ### the ends of the pair of pants -/

private def cc0 (θ : S1) (h : J0) : Fin 3 → ℂ
  | 0 => 1 + (h / (1 + h) : ℝ) * ee θ
  | 1 => -1 + (h / (1 + h) : ℝ) * ee θ
  | 2 => (3 * (1 + h) / h : ℝ) * ee θ

private theorem cc0_ne (j : Fin 3) (θ : S1) (h : J0) : cc0 θ h j ≠ 1 ∧ cc0 θ h j ≠ -1 := by
  have h0 : 0 < (h : ℝ) := h.2
  have hr : 0 < (h : ℝ) / (1 + h) ∧ (h : ℝ) / (1 + h) < 1 :=
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  have hs : 1 < 3 * (1 + (h : ℝ)) / h := by rw [one_lt_div h0]; linarith
  have hn {r : ℝ} (h : 0 < r) : ‖(r : ℂ) * ee θ‖ = r := by
    rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_of_nonneg h.le]
  have key {c : ℂ} (hc : ‖c‖ = 0 ∨ 1 ≤ ‖c‖) : ((h / (1 + h) : ℝ) : ℂ) * ee θ ≠ c := by
    rintro rfl
    rw [hn hr.1] at hc
    rcases hc with hc | hc <;> linarith [hr.1, hr.2]
  have key3 {c : ℂ} (hc : ‖c‖ = 1) : ((3 * (1 + h) / h : ℝ) : ℂ) * ee θ ≠ c := by
    rintro rfl
    rw [hn (one_pos.trans hs)] at hc
    linarith
  match j with
  | 0 =>
    refine ⟨fun (e : 1 + ((h / (1 + h) : ℝ) : ℂ) * ee θ = 1) ↦ key (c := 0) (by simp) ?_,
      fun (e : 1 + ((h / (1 + h) : ℝ) : ℂ) * ee θ = -1) ↦ key (c := -2) (by norm_num) ?_⟩
    · linear_combination e
    · linear_combination e
  | 1 =>
    refine ⟨fun (e : -1 + ((h / (1 + h) : ℝ) : ℂ) * ee θ = 1) ↦ key (c := 2) (by norm_num) ?_,
      fun (e : -1 + ((h / (1 + h) : ℝ) : ℂ) * ee θ = -1) ↦ key (c := 0) (by simp) ?_⟩
    · linear_combination e
    · linear_combination e
  | 2 => exact ⟨key3 (by simp), key3 (by simp)⟩

/-- the three ends of the pair of pants -/
private def cc (j : Fin 3) (p : S1 × J0) : P := ⟨cc0 p.1 p.2 j, cc0_ne j p.1 p.2⟩

/-- which piece is glued twistedly -/
private def eps (j : Fin 3) : Bool := j = 1

/-- twist functions of the gluing -/
private def ta : Fin 3 → Sg → S1
  | 0 => fun x ↦ (pin x).1
  | 1 => fun _ ↦ 0
  | 2 => fun x ↦ (pin x).2

/-! ### the four-manifold -/

/-- the overlap -/
private abbrev WM : Type := Σ _ : Fin 3, (Sg × J0) × S1

/-- the three handle pieces -/
private abbrev VM : Type := Σ j : Fin 3, H (eps j) × S1

private def mi (w : WM) : Sg × P := (w.2.1.1, cc w.1 (w.2.2 + ta w.1 w.2.1.1, w.2.1.2))
private def mj (w : WM) : VM := ⟨w.1, (ka (eps w.1) w.2.1, w.2.2)⟩

/-- polar coordinates -/
private theorem polar_emb : IsOpenEmbedding fun p : S1 × Rp ↦ (p.2 : ℂ) * ee p.1 := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_ee.comp continuous_fst)
  · rintro ⟨φ, X⟩ ⟨ψ, Y⟩ h
    have h : (X : ℂ) * ee φ = (Y : ℂ) * ee ψ := h
    have h1 : (X : ℝ) = Y := by
      have := congrArg (‖·‖) h
      simpa [norm_ee, abs_of_pos X.2, abs_of_pos Y.2] using this
    obtain rfl : X = Y := Subtype.ext h1
    have h2 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr X.2.ne'
    rw [ee_injective (mul_left_cancel₀ h2 h)]
  · let q : ℂ → S1 × Rp := fun z ↦
      (((z.im / (2 * Real.pi) : ℝ) : S1), ⟨Real.exp z.re, z.re.exp_pos⟩)
    have hq : Continuous q := by
      refine Continuous.prodMk ((AddCircle.continuous_mk' 1).comp (by fun_prop)) ?_
      exact Continuous.subtype_mk (by fun_prop) _
    have hs : Surjective q := by
      rintro ⟨φ, X⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective φ
      refine ⟨⟨Real.log X, 2 * Real.pi * t⟩, Prod.ext ?_ (Subtype.ext (Real.exp_log X.2))⟩
      change ((2 * Real.pi * t / (2 * Real.pi) : ℝ) : S1) = _
      rw [mul_div_cancel_left₀ _ (by positivity)]
    refine IsOpenMap.of_comp hq hs ?_
    convert Complex.isOpenMap_exp using 1
    ext1 z
    change ((Real.exp z.re : ℝ) : ℂ) * ee ((z.im / (2 * Real.pi) : ℝ) : S1) = _
    rw [ee_coe, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    conv_rhs => rw [← Complex.re_add_im z]
    push_cast
    field_simp

/-- the homeomorphism `x ↦ c / x` -/
private def divh (c : Rp) : Rp ≃ₜ Rp where
  toFun x := ⟨c / x, div_pos c.2 x.2⟩
  invFun x := ⟨c / x, div_pos c.2 x.2⟩
  left_inv _ := Subtype.ext (div_div_cancel₀ c.2.ne')
  right_inv _ := Subtype.ext (div_div_cancel₀ c.2.ne')
  continuous_toFun := Continuous.subtype_mk
    (continuous_const.div continuous_subtype_val fun ⟨_, h⟩ ↦ h.ne') _
  continuous_invFun := Continuous.subtype_mk
    (continuous_const.div continuous_subtype_val fun ⟨_, h⟩ ↦ h.ne') _

/-- radius of the two bounded ends -/
private def uu (h : J0) : Rp := ⟨h / (1 + h), div_pos h.2 (add_pos one_pos h.2)⟩

private theorem uu_lt (h : J0) : (uu h : ℝ) < 1 := by
  have := h.2
  exact (div_lt_one (by linarith)).mpr (by linarith)

private theorem uu_emb : IsOpenEmbedding uu := by
  let s : Rp → Rp := fun h ↦ ⟨1 + h, add_pos one_pos h.2⟩
  have hs : IsOpenEmbedding s := (isOpenEmbedding_Rp.of_comp_iff _).mp
    ((Homeomorph.addLeft (1 : ℝ)).isOpenEmbedding.comp isOpenEmbedding_Rp)
  refine (isOpenEmbedding_Rp.of_comp_iff _).mp ?_
  convert (Homeomorph.subLeft (1 : ℝ)).isOpenEmbedding.comp
    (isOpenEmbedding_Rp.comp ((divh ⟨1, one_pos⟩).isOpenEmbedding.comp hs)) using 1
  ext1 h
  have : (1 : ℝ) + h ≠ 0 := (add_pos one_pos h.2).ne'
  change (h : ℝ) / (1 + h) = 1 - 1 / (1 + h)
  field_simp
  ring

private theorem uu_inv (h : J0) : 3 * (1 + (h : ℝ)) / h = 3 / (uu h : ℝ) := by
  simp only [uu]
  rw [div_div_eq_mul_div]

private theorem cc_emb (j : Fin 3) : IsOpenEmbedding (cc j) := by
  have hP : IsOpen {z : ℂ | z ≠ 1 ∧ z ≠ -1} := isOpen_ne.inter isOpen_ne
  refine (hP.isOpenEmbedding_subtypeVal.of_comp_iff _).mp ?_
  have h1 := polar_emb.comp ((IsOpenEmbedding.id (X := S1)).prodMap uu_emb)
  have h2 := polar_emb.comp ((IsOpenEmbedding.id (X := S1)).prodMap
    ((divh ⟨3, three_pos⟩).isOpenEmbedding.comp uu_emb))
  fin_cases j
  · exact (Homeomorph.addLeft (1 : ℂ)).isOpenEmbedding.comp h1
  · exact (Homeomorph.addLeft (-1 : ℂ)).isOpenEmbedding.comp h1
  · convert h2 using 1
    ext1 ⟨θ, h⟩
    change ((3 * (1 + (h : ℝ)) / h : ℝ) : ℂ) * ee θ = ((3 / (uu h : ℝ) : ℝ) : ℂ) * ee θ
    rw [uu_inv]

/-- the three ends are disjoint -/
private theorem cc_disj {i j : Fin 3} {p q : S1 × J0} (h : cc i p = cc j q) : i = j := by
  have h : cc0 p.1 p.2 i = cc0 q.1 q.2 j := congrArg Subtype.val h
  have nu (p : S1 × J0) : ‖((uu p.2 : ℝ) : ℂ) * ee p.1‖ < 1 := by
    rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (uu p.2).2]
    exact uu_lt p.2
  have n0 (p : S1 × J0) : ‖cc0 p.1 p.2 0 - 1‖ < 1 := by
    have e : cc0 p.1 p.2 0 - 1 = ((uu p.2 : ℝ) : ℂ) * ee p.1 := add_sub_cancel_left _ _
    rw [e]; exact nu p
  have n1 (p : S1 × J0) : ‖cc0 p.1 p.2 1 + 1‖ < 1 := by
    have e : cc0 p.1 p.2 1 + 1 = ((uu p.2 : ℝ) : ℂ) * ee p.1 := neg_add_cancel_comm _ _
    rw [e]; exact nu p
  have n2 (p : S1 × J0) : 3 < ‖cc0 p.1 p.2 2‖ := by
    have h0 : 0 < (uu p.2 : ℝ) := (uu p.2).2
    change 3 < ‖((3 * (1 + (p.2 : ℝ)) / p.2 : ℝ) : ℂ) * ee p.1‖
    rw [uu_inv, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos three_pos h0), lt_div_iff₀ h0]
    linarith [uu_lt p.2]
  have a01 (z : ℂ) (h1 : ‖z - 1‖ < 1) (h2 : ‖z + 1‖ < 1) : False := by
    have := norm_sub_le (z + 1) (z - 1)
    rw [show z + 1 - (z - 1) = 2 by ring] at this
    norm_num at this
    linarith
  have a02 (z : ℂ) (h1 : ‖z - 1‖ < 1) (h2 : 3 < ‖z‖) : False := by
    have := norm_add_le (z - 1) 1
    rw [sub_add_cancel, norm_one] at this
    linarith
  have a12 (z : ℂ) (h1 : ‖z + 1‖ < 1) (h2 : 3 < ‖z‖) : False := by
    have := norm_sub_le (z + 1) 1
    rw [add_sub_cancel_right, norm_one] at this
    linarith
  fin_cases i <;> fin_cases j
  · rfl
  · exact (a01 _ (n0 p) (h ▸ n1 q)).elim
  · exact (a02 _ (n0 p) (h ▸ n2 q)).elim
  · exact (a01 _ (n0 q) (h ▸ n1 p)).elim
  · rfl
  · exact (a12 _ (n1 p) (h ▸ n2 q)).elim
  · exact (a02 _ (n0 q) (h ▸ n2 p)).elim
  · exact (a12 _ (n1 q) (h ▸ n2 p)).elim
  · rfl

private theorem continuous_ta (j : Fin 3) : Continuous (ta j) := by
  fin_cases j
  · exact continuous_fst.comp continuous_pin
  · exact continuous_const
  · exact continuous_snd.comp continuous_pin

/-- the coordinate change of `mi` -/
private def mih (j : Fin 3) : (Sg × J0) × S1 ≃ₜ Sg × (S1 × J0) where
  toFun p := (p.1.1, (p.2 + ta j p.1.1, p.1.2))
  invFun p := ((p.1, p.2.2), p.2.1 - ta j p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by have := continuous_ta j; fun_prop
  continuous_invFun := by have := continuous_ta j; fun_prop

private theorem isOpenEmbedding_mi : IsOpenEmbedding mi := by
  refine sigma_emb (fun j ↦ ?_) fun _ _ _ _ h ↦ cc_disj (congrArg Prod.snd h)
  exact ((IsOpenEmbedding.id (X := Sg)).prodMap (cc_emb j)).comp (mih j).isOpenEmbedding

private theorem isOpenEmbedding_mj : IsOpenEmbedding mj := by
  refine sigma_emb (fun j ↦ ?_) fun _ _ _ _ h ↦ congrArg Sigma.fst h
  exact IsOpenEmbedding.sigmaMk.comp ((isOpenEmbedding_ka (eps j)).prodMap .id)

private def mg : GlueData (Sg × P) VM WM := ⟨mi, mj, isOpenEmbedding_mi, isOpenEmbedding_mj⟩

/-- the closed four-manifold -/
private abbrev M : Type := mg.Space

end MathlibExt.Topology.AsphericalHomologySphere

end

section
/-! Definitions used by the asphericity part. -/

open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

/-- absolute extensor for closed subsets of compact Hausdorff spaces -/
private def AEc (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (L : Set K), IsClosed L →
    ∀ g : C(L, Y), ∃ G : C(K, Y), ∀ x : L, G x = g x

/-- every simply connected covering space is an absolute extensor -/
private def Asph (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (E : Type) [TopologicalSpace E] (p : E → X), IsCoveringMap p → SimplyConnectedSpace E → AEc E

/-- injectivity on fundamental groups at every base point, stated with loops -/
private def Pi1Inj {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : A → B) : Prop :=
  ∀ (hf : Continuous f) (a : A) (γ : Path a a),
    (γ.map hf).Homotopic (Path.refl (f a)) → γ.Homotopic (Path.refl a)

end MathlibExt.Topology.AsphericalHomologySphere

end

section
/-! Absolute extensors for closed subsets of compact Hausdorff spaces: closure properties. -/
open Set Topology Function
open scoped unitInterval
namespace MathlibExt.Topology.AsphericalHomologySphere

private theorem AEc.of_tietze (Y : Type) [TopologicalSpace Y] [TietzeExtension Y] : AEc Y := by
  intro K _ _ _ L hL g
  -- the instance may live in a higher universe, so extend over a lifted copy of `K`
  have : NormalSpace (ULift K) := Homeomorph.ulift.isClosedEmbedding.normalSpace
  have he : IsClosedEmbedding (fun x : L ↦ ULift.up (x : K)) :=
    Homeomorph.ulift.symm.isClosedEmbedding.comp hL.isClosedEmbedding_subtypeVal
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension he g
  exact ⟨⟨fun x ↦ G (ULift.up x), G.continuous.comp continuous_uliftUp⟩,
    fun x ↦ DFunLike.congr_fun hG x⟩

private theorem AEc.homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : AEc X) : AEc Y := by
  intro K _ _ _ L hL g
  obtain ⟨G, hG⟩ := h K L hL ⟨fun x ↦ e.symm (g x), e.symm.continuous.comp g.continuous⟩
  refine ⟨⟨fun x ↦ e (G x), e.continuous.comp G.continuous⟩, fun x ↦ ?_⟩
  simp [hG x]

private theorem AEc.prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : AEc X) (hY : AEc Y) : AEc (X × Y) := by
  intro K _ _ _ L hL g
  obtain ⟨G, hG⟩ := hX K L hL ⟨fun x ↦ (g x).1, continuous_fst.comp g.continuous⟩
  obtain ⟨G', hG'⟩ := hY K L hL ⟨fun x ↦ (g x).2, continuous_snd.comp g.continuous⟩
  refine ⟨⟨fun x ↦ (G x, G' x), G.continuous.prodMk G'.continuous⟩, fun x ↦ ?_⟩
  exact Prod.ext (hG x) (hG' x)

private theorem AEc.nonempty {X : Type} [TopologicalSpace X] (h : AEc X) : Nonempty X := by
  obtain ⟨G, -⟩ := h PUnit ∅ isClosed_empty ⟨fun x ↦ x.2.elim, by
    refine continuous_iff_continuousAt.2 fun x ↦ x.2.elim⟩
  exact ⟨G PUnit.unit⟩

/-- the extension property written with functions on the whole space -/
private theorem ext_onSet {X : Type} [TopologicalSpace X] {U : Set X} (h : AEc U)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {L : Set K} (hL : IsClosed L)
    {g : K → X} (hg : ContinuousOn g L) (hU : ∀ x ∈ L, g x ∈ U) :
    ∃ G : K → X, Continuous G ∧ (∀ x, G x ∈ U) ∧ EqOn G g L := by
  obtain ⟨G, hG⟩ := h K L hL ⟨fun x ↦ ⟨g x, hU x x.2⟩, hg.domRestrict.subtype_mk _⟩
  exact ⟨fun x ↦ G x, continuous_subtype_val.comp G.continuous, fun x ↦ (G x).2,
    fun x hx ↦ congrArg Subtype.val (hG ⟨x, hx⟩)⟩

/-- the extension property of the whole space written with functions -/
private theorem ext_onUniv {X : Type} [TopologicalSpace X] (h : AEc X)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {L : Set K} (hL : IsClosed L)
    {g : K → X} (hg : ContinuousOn g L) : ∃ G : K → X, Continuous G ∧ EqOn G g L := by
  obtain ⟨G, hG⟩ := h K L hL ⟨fun x ↦ g x, hg.domRestrict⟩
  exact ⟨G, G.continuous, fun x hx ↦ hG ⟨x, hx⟩⟩

/-- the converse of `ext_onSet` -/
private theorem ext_ofSet {X : Type} [TopologicalSpace X] [Nonempty X] {U : Set X}
    (h : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (L : Set K), IsClosed L →
      ∀ g : K → X, ContinuousOn g L → (∀ x ∈ L, g x ∈ U) →
        ∃ G : K → X, Continuous G ∧ (∀ x, G x ∈ U) ∧ EqOn G g L) : AEc U := by
  classical
  intro K _ _ _ L hL g
  let g' : K → X := fun x ↦ if hx : x ∈ L then g ⟨x, hx⟩ else Classical.arbitrary X
  have hg' : ∀ x : L, g' x = g x := fun x ↦ by simp [g']
  have hc : ContinuousOn g' L := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp g.continuous).congr fun x ↦ (hg' x).symm
  obtain ⟨G, h1, h2, h3⟩ := h K L hL g' hc fun x hx ↦ by
    rw [hg' ⟨x, hx⟩]; exact (g ⟨x, hx⟩).2
  exact ⟨⟨fun x ↦ ⟨G x, h2 x⟩, h1.subtype_mk _⟩, fun x ↦ Subtype.ext ((h3 x.2).trans (hg' x))⟩

/-- pasting `g0` on `K0` with `g` on `L1` -/
private theorem ext_paste {K X : Type} [TopologicalSpace K] [TopologicalSpace X] {K0 L1 : Set K}
    (hK0 : IsClosed K0) (hL1 : IsClosed L1) {g0 g : K → X} (h0 : ContinuousOn g0 K0)
    (h1 : ContinuousOn g L1) (h : ∀ x ∈ K0, x ∈ L1 → g0 x = g x) :
    ∃ f : K → X, ContinuousOn f (K0 ∪ L1) ∧ EqOn f g0 K0 ∧ EqOn f g L1 := by
  classical
  have e0 : EqOn (K0.piecewise g0 g) g0 K0 := piecewise_eqOn _ _ _
  have e1 : EqOn (K0.piecewise g0 g) g L1 := by
    intro x hx
    by_cases hx0 : x ∈ K0
    · rw [e0 hx0, h x hx0 hx]
    · exact piecewise_eq_of_notMem _ _ _ hx0
  exact ⟨_, (h0.congr e0).union_of_isClosed (h1.congr e1) hK0 hL1, e0, e1⟩

/-- union of two open extensors with extensor intersection -/
private theorem AEc.union {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V)
    (h1 : AEc U) (h2 : AEc V) (h3 : AEc (U ∩ V : Set X)) : AEc (U ∪ V : Set X) := by
  have : Nonempty X := h1.nonempty.map Subtype.val
  refine ext_ofSet fun K _ _ _ L hL g hg hUV ↦ ?_
  have hFU : IsClosed (L ∩ g ⁻¹' Vᶜ) := hg.preimage_isClosed_of_isClosed hL hV.isClosed_compl
  have hFV : IsClosed (L ∩ g ⁻¹' Uᶜ) := hg.preimage_isClosed_of_isClosed hL hU.isClosed_compl
  have hd : Disjoint (L ∩ g ⁻¹' Vᶜ) (L ∩ g ⁻¹' Uᶜ) :=
    Set.disjoint_left.2 fun x hx hx' ↦ (hUV x hx.1).elim hx'.2 hx.2
  obtain ⟨φ, hφ0, hφ1, -⟩ := exists_continuous_zero_one_of_isClosed hFU hFV hd
  have hK1 : IsClosed {x | φ x ≤ 1 / 2} := isClosed_le φ.continuous continuous_const
  have hK2 : IsClosed {x | 1 / 2 ≤ φ x} := isClosed_le continuous_const φ.continuous
  have hK0 : IsClosed {x | φ x = 1 / 2} := isClosed_eq φ.continuous continuous_const
  have gU : ∀ x ∈ L, φ x ≤ 1 / 2 → g x ∈ U := by
    intro x hx hle
    by_contra hn
    have : φ x = 1 := hφ1 ⟨hx, hn⟩
    norm_num [this] at hle
  have gV : ∀ x ∈ L, 1 / 2 ≤ φ x → g x ∈ V := by
    intro x hx hle
    by_contra hn
    have : φ x = 0 := hφ0 ⟨hx, hn⟩
    norm_num [this] at hle
  obtain ⟨G0, c0, m0, e0⟩ := ext_onSet h3 (hL.inter hK0) (hg.mono inter_subset_left)
    fun x hx ↦ ⟨gU x hx.1 (le_of_eq hx.2), gV x hx.1 (ge_of_eq hx.2)⟩
  obtain ⟨g1, c1, a1, b1⟩ := ext_paste hK0 (hL.inter hK1) c0.continuousOn
    (hg.mono inter_subset_left) fun x hx hx' ↦ e0 ⟨hx'.1, hx⟩
  obtain ⟨g2, c2, a2, b2⟩ := ext_paste hK0 (hL.inter hK2) c0.continuousOn
    (hg.mono inter_subset_left) fun x hx hx' ↦ e0 ⟨hx'.1, hx⟩
  obtain ⟨G1, C1, M1, E1⟩ := ext_onSet h1 (hK0.union (hL.inter hK1)) c1 (by
    rintro x (hx | hx)
    · rw [a1 hx]; exact (m0 x).1
    · rw [b1 hx]; exact gU x hx.1 hx.2)
  obtain ⟨G2, C2, M2, E2⟩ := ext_onSet h2 (hK0.union (hL.inter hK2)) c2 (by
    rintro x (hx | hx)
    · rw [a2 hx]; exact (m0 x).2
    · rw [b2 hx]; exact gV x hx.1 hx.2)
  obtain ⟨G, C, A, B⟩ := ext_paste hK1 hK2 C1.continuousOn C2.continuousOn (by
    intro x hx hx'
    have hx0 : φ x = 1 / 2 := le_antisymm hx hx'
    rw [E1 (Or.inl hx0), E2 (Or.inl hx0), a1 hx0, a2 hx0])
  have hcov : {x | φ x ≤ 1 / 2} ∪ {x | 1 / 2 ≤ φ x} = univ :=
    eq_univ_of_forall fun x ↦ le_total (φ x) (1 / 2)
  rw [hcov, continuousOn_univ] at C
  refine ⟨G, C, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rcases le_total (φ x) (1 / 2) with hx | hx
    · rw [A hx]; exact Or.inl (M1 x)
    · rw [B hx]; exact Or.inr (M2 x)
  · rcases le_total (φ x) (1 / 2) with hx' | hx'
    · rw [A hx', E1 (Or.inr ⟨hx, hx'⟩), b1 ⟨hx, hx'⟩]
    · rw [B hx', E2 (Or.inr ⟨hx, hx'⟩), b2 ⟨hx, hx'⟩]

/-- If every compact subset of `X` lies in an open `AEc` subset, then `X` is `AEc`. -/
private theorem AEc.of_exhaustion {X : Type} [TopologicalSpace X]
    (h : ∀ C : Set X, IsCompact C → ∃ S : Set X, IsOpen S ∧ C ⊆ S ∧ AEc S) : AEc X := by
  intro K _ _ _ L hL g
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  obtain ⟨S, -, hS, hA⟩ := h (range g) (isCompact_range g.continuous)
  obtain ⟨G, hG⟩ := hA K L hL ⟨fun x ↦ ⟨g x, hS ⟨x, rfl⟩⟩, g.continuous.subtype_mk _⟩
  exact ⟨⟨fun x ↦ G x, continuous_subtype_val.comp G.continuous⟩,
    fun x ↦ congrArg Subtype.val (hG x)⟩

/-- an open set into which compact sets can be pushed -/
private theorem AEc.push {Z : Type} [TopologicalSpace Z] (hZ : AEc Z) (Y : Set Z) (hY : IsOpen Y)
    (D : ℝ × Z → Z) (hD : Continuous D) (h0 : ∀ z, D (0, z) = z)
    (hpres : ∀ s, 0 ≤ s → ∀ z ∈ Y, D (s, z) ∈ Y)
    (hpush : ∀ C : Set Z, IsCompact C → ∃ s, 0 ≤ s ∧ ∀ z ∈ C, D (s, z) ∈ Y) : AEc Y := by
  have : Nonempty Z := hZ.nonempty
  refine ext_ofSet fun K _ _ _ L hL g hg hgY ↦ ?_
  obtain ⟨G, cG, eG⟩ := ext_onUniv hZ hL hg
  have hd : Disjoint L (G ⁻¹' Yᶜ) := Set.disjoint_left.2 fun x hx hx' ↦
    hx' (by rw [eG hx]; exact hgY x hx)
  obtain ⟨l, l0, l1, l2⟩ :=
    exists_continuous_zero_one_of_isClosed hL (hY.isClosed_compl.preimage cG) hd
  obtain ⟨s, hs, hsY⟩ := hpush (range G) (isCompact_range cG)
  refine ⟨fun k ↦ D (s * l k, G k), hD.comp ((continuous_const.mul l.continuous).prodMk cG),
    fun k ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases hk : G k ∈ Y
    · exact hpres _ (mul_nonneg hs (l2 k).1) _ hk
    · have : l k = 1 := l1 hk
      change D (s * l k, G k) ∈ Y
      rw [this, mul_one]
      exact hsY _ ⟨k, rfl⟩
  · have : l k = 0 := l0 hk
    change D (s * l k, G k) = g k
    rw [this, mul_zero, h0, eG hk]

/-- maps into an extensor that agree on a closed set are homotopic relative to it -/
private theorem ext_homotopicRel {X : Type} [TopologicalSpace X] (h : AEc X) {A : Type}
    [TopologicalSpace A] [CompactSpace A] [T2Space A] {S : Set A} (hS : IsClosed S)
    (f₀ f₁ : C(A, X)) (hf : ∀ a ∈ S, f₀ a = f₁ a) : f₀.HomotopicRel f₁ S := by
  have c0 : IsClosed ({x : I × A | x.1 = 0} ∪ {x | x.2 ∈ S}) :=
    (isClosed_eq continuous_fst continuous_const).union (hS.preimage continuous_snd)
  have c1 : IsClosed {x : I × A | x.1 = 1} := isClosed_eq continuous_fst continuous_const
  obtain ⟨g, cg, e0, e1⟩ := ext_paste c0 c1 (f₀.continuous.comp continuous_snd).continuousOn
    (f₁.continuous.comp continuous_snd).continuousOn (by
      rintro ⟨t, a⟩ (hx | hx) hx'
      · exact absurd (hx.symm.trans hx') zero_ne_one
      · exact hf a hx)
  obtain ⟨G, cG, eG⟩ := ext_onUniv h (c0.union c1) cg
  refine ⟨⟨⟨⟨G, cG⟩, fun a ↦ ?_, fun a ↦ ?_⟩, fun t a ha ↦ ?_⟩⟩
  · exact (eG (Or.inl (Or.inl rfl))).trans (e0 (Or.inl rfl))
  · exact (eG (Or.inr rfl)).trans (e1 rfl)
  · exact (eG (Or.inl (Or.inr ha))).trans (e0 (Or.inr ha))

/-- an extensor is path connected -/
private theorem ext_pathConnected {X : Type} [TopologicalSpace X] (h : AEc X)
    : PathConnectedSpace X := by
  refine ⟨h.nonempty, fun x y ↦ ?_⟩
  obtain ⟨g, cg, e0, e1⟩ := ext_paste (K := I) (isClosed_singleton (x := 0))
    (isClosed_singleton (x := 1)) (continuousOn_const (c := x)) (continuousOn_const (c := y))
    fun t ht ht' ↦ absurd (ht.symm.trans ht') zero_ne_one
  obtain ⟨G, cG, eG⟩ := ext_onUniv h (isClosed_singleton.union isClosed_singleton) cg
  exact ⟨⟨⟨G, cG⟩, (eG (Or.inl rfl)).trans (e0 rfl), (eG (Or.inr rfl)).trans (e1 rfl)⟩⟩

private theorem AEc.simplyConnected {X : Type} [TopologicalSpace X] (h : AEc X) :
    SimplyConnectedSpace X := by
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨ext_pathConnected h, fun {x y} p q ↦ ?_⟩
  refine ext_homotopicRel h (toFinite {0, 1}).isClosed p.toContinuousMap q.toContinuousMap ?_
  rintro t (rfl | rfl)
  · exact p.source.trans q.source.symm
  · exact p.target.trans q.target.symm

/-- the boundary of a finite-dimensional cube is closed -/
private theorem ext_isClosed_boundary {N : Type} [Finite N] : IsClosed (Cube.boundary N) := by
  have : Cube.boundary N = ⋃ i, {y | y i = 0 ∨ y i = 1} := by
    ext y; simp [Cube.boundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i ↦
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

private theorem AEc.subsingleton_homotopyGroup {X : Type} [TopologicalSpace X] (h : AEc X) (k : ℕ)
    (x : X) : Subsingleton (HomotopyGroup (Fin k) X x) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using Quotient.inductionOn with | _ f
  induction b using Quotient.inductionOn with | _ g
  exact Quotient.sound (ext_homotopicRel h ext_isClosed_boundary f.1 g.1
    fun y hy ↦ (f.2 y hy).trans (g.2 y hy).symm)

end MathlibExt.Topology.AsphericalHomologySphere

end

section
/-! Injectivity on fundamental groups: formal properties. -/
open Set Topology Function CategoryTheory
namespace MathlibExt.Topology.AsphericalHomologySphere
variable {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]

private theorem Pi1Inj.comp {g : B → D} {f : A → B} (hgc : Continuous g) (hfc : Continuous f)
    (hg : Pi1Inj g) (hf : Pi1Inj f) : Pi1Inj (g ∘ f) :=
  fun _ a γ h ↦ hf hfc a γ (hg hgc (f a) (γ.map hfc) h)

private theorem Pi1Inj.of_comp {g : B → D} {f : A → B} (hgc : Continuous g) (hfc : Continuous f)
    (h : Pi1Inj (g ∘ f)) : Pi1Inj f :=
  fun _ a γ hγ ↦ h (hgc.comp hfc) a γ (hγ.map ⟨g, hgc⟩)

private theorem piForm_id : Pi1Inj (id : A → A) := fun _ _ _ h ↦ h

private theorem Pi1Inj.homeo (e : A ≃ₜ B) : Pi1Inj e := by
  refine Pi1Inj.of_comp e.symm.continuous e.continuous ?_
  rw [e.symm_comp_self]
  exact piForm_id

private theorem Pi1Inj.covering {p : A → B} (hp : IsCoveringMap p) : Pi1Inj p := by
  intro hf a γ h
  refine (hp.homotopicRel_iff_comp (S := {0, 1}) ⟨0, .inl rfl, ?_⟩).2 h
  exact γ.source

private theorem Pi1Inj.simplyConnected [SimplyConnectedSpace A] (f : A → B) : Pi1Inj f :=
  fun _ _ _ _ ↦ SimplyConnectedSpace.paths_homotopic _ _

private theorem Pi1Inj.prodMap {A' B' : Type} [TopologicalSpace A'] [TopologicalSpace B']
    {f : A → B}
    {g : A' → B'} (hf : Continuous f) (hg : Continuous g) (h1 : Pi1Inj f) (h2 : Pi1Inj g) :
    Pi1Inj (Prod.map f g) := by
  rintro hfg ⟨a, a'⟩ γ h
  obtain ⟨H1⟩ := h1 hf a (γ.map continuous_fst) (h.map ⟨Prod.fst, continuous_fst⟩)
  obtain ⟨H2⟩ := h2 hg a' (γ.map continuous_snd) (h.map ⟨Prod.snd, continuous_snd⟩)
  exact ⟨Path.Homotopic.prodHomotopy H1 H2⟩

/-- a loop is null-homotopic iff its class in the fundamental groupoid is an identity -/
private theorem piForm_iff {X : Type} [TopologicalSpace X] {x : X} (γ : Path x x) :
    γ.Homotopic (Path.refl x) ↔
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) = 𝟙 _ :=
  (FundamentalGroupoid.fromPath_eq_iff_homotopic γ (Path.refl x)).symm

/-- homotopic maps -/
private theorem Pi1Inj.homotopic {f g : C(A, B)} (h : f.Homotopic g) (hf : Pi1Inj f)
    : Pi1Inj g := by
  obtain ⟨H⟩ := h
  intro hg a γ hγ
  refine hf f.continuous a γ ?_
  rw [piForm_iff] at hγ ⊢
  let η := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  have hn := η.naturality (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ))
  have hg1 : (FundamentalGroupoid.map g).map
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ)) = 𝟙 _ := hγ
  have hn' := hn.trans ((congrArg (η.app (FundamentalGroupoid.mk a) ≫ ·) hg1).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))
  exact (cancel_mono (η.app (FundamentalGroupoid.mk a))).1 hn'

/-- maps with a homotopy left inverse -/
private theorem Pi1Inj.of_leftInverse (f : C(A, B)) (r : C(B, A))
    (h : (r.comp f).Homotopic (ContinuousMap.id A)) : Pi1Inj f :=
  Pi1Inj.of_comp r.continuous f.continuous (Pi1Inj.homotopic h.symm piForm_id)

/-- it is enough to look at one point in each path component -/
private theorem Pi1Inj.of_joined {f : A → B} (S : Set A) (hS : ∀ a, ∃ s ∈ S, Joined s a)
    (h : ∀ (hf : Continuous f) (a : A) (_ : a ∈ S) (γ : Path a a),
      (γ.map hf).Homotopic (Path.refl (f a)) → γ.Homotopic (Path.refl a)) : Pi1Inj f := by
  intro hf a γ hγ
  obtain ⟨s, hs, ⟨p⟩⟩ := hS a
  have key := h hf s hs ((p.trans γ).trans p.symm) ?_
  · rw [piForm_iff] at key ⊢
    let P := FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)
    let G := FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ)
    have k1 : (P ≫ G) ≫ Groupoid.inv P = 𝟙 _ := key
    have k2 : P ≫ G = P ≫ 𝟙 _ := by
      have := congrArg (· ≫ P) k1
      simpa using this
    exact (cancel_epi P).1 k2
  · rw [piForm_iff] at hγ ⊢
    let P := FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p.map hf))
    let G := FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ.map hf))
    have hG : G = 𝟙 _ := hγ
    have k1 : (P ≫ G) ≫ Groupoid.inv P = 𝟙 _ := by rw [hG]; simp
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact k1

/-- the inclusion of a summand -/
private theorem piForm_sigmaMk {ι : Type} {B : ι → Type} [∀ i, TopologicalSpace (B i)] (i : ι) :
    Pi1Inj (Sigma.mk i : B i → Σ i, B i) := by
  classical
  intro hf b γ hγ
  let r : (Σ i, B i) → B i := fun x ↦ if hx : x.1 = i then hx ▸ x.2 else b
  have hr : Continuous r := by
    refine continuous_sigma fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      simpa [r] using continuous_id'
    · simpa [r, hj] using continuous_const
  have hri : r ∘ Sigma.mk i = id := by
    funext x
    simp [r]
  exact Pi1Inj.of_comp hr hf (hri ▸ piForm_id) hf b γ hγ

/-- a map out of a sum is injective on fundamental groups when it is so on each summand -/
private theorem Pi1Inj.sigmaDesc {ι : Type} {A : ι → Type} [∀ i, TopologicalSpace (A i)]
    (f : ∀ i, A i → B) (hf : ∀ i, Continuous (f i))
    (h : ∀ i, Pi1Inj (f i)) : Pi1Inj (fun x : Σ i, A i ↦ f x.1 x.2) := by
  rintro hF ⟨i, a⟩ γ hγ
  obtain ⟨j, g, hg, hgγ⟩ := γ.continuous.exists_lift_sigma
  have h0 : (⟨i, a⟩ : Σ i, A i) = ⟨j, g 0⟩ := γ.source.symm.trans (congrFun hgγ 0)
  obtain rfl : i = j := congrArg Sigma.fst h0
  have h1 : (⟨i, a⟩ : Σ i, A i) = ⟨i, g 1⟩ := γ.target.symm.trans (congrFun hgγ 1)
  let γ' : Path a a := ⟨⟨g, hg⟩, (sigma_mk_injective h0).symm, (sigma_mk_injective h1).symm⟩
  have hγ' : γ'.map continuous_sigmaMk = γ := by
    refine Path.ext (funext fun t ↦ ?_)
    exact (congrFun hgγ t).symm
  subst hγ'
  exact (h i (hf i) a γ' hγ).map ⟨Sigma.mk i, continuous_sigmaMk⟩

/-- sums over a discrete index -/
private theorem Pi1Inj.sigma {ι : Type} {A B : ι → Type} [∀ i, TopologicalSpace (A i)]
    [∀ i, TopologicalSpace (B i)] (f : ∀ i, A i → B i) (hf : ∀ i, Continuous (f i))
    (h : ∀ i, Pi1Inj (f i)) : Pi1Inj (fun x : Σ i, A i ↦ (⟨x.1, f x.1 x.2⟩ : Σ i, B i)) :=
  Pi1Inj.sigmaDesc (fun i x ↦ (⟨i, f i x⟩ : Σ i, B i)) (fun i ↦ continuous_sigmaMk.comp (hf i))
    fun i ↦ Pi1Inj.comp continuous_sigmaMk (hf i) (piForm_sigmaMk i) (h i)

end MathlibExt.Topology.AsphericalHomologySphere

end

section
/-! Vertex injectivity in the van Kampen theorem: if the overlap of two open sets injects on
fundamental groups into both, then both sets inject into the union. The proof builds a functor
to a permutation group which is faithful on loops of both pieces. -/

open Set Topology Function
open CategoryTheory hiding Injective
open MathlibExt.Topology.Homotopy.VanKampenWanted
namespace MathlibExt.Topology.AsphericalHomologySphere

/-! ### Free actions of a vertex group -/

/-- A free action of a vertex group, stabilised by a big set, is a multiple of the regular one. -/
private theorem piUnion_free_param {R X S : Type} [Groupoid.{0} R] (r : R) (act : (r ⟶ r) → X → X)
    (act_id : ∀ x, act (𝟙 r) x = x) (act_comp : ∀ g h x, act (g ≫ h) x = act h (act g x))
    (free : ∀ g x, act g x = x → g = 𝟙 r) [Nonempty X] [Infinite S] (m : X → S)
    (hm : Injective m) :
    ∃ Φ : (r ⟶ r) × S ≃ X × S,
      ∀ k k' s, Φ (k' ≫ k, s) = (act k (Φ (k', s)).1, (Φ (k', s)).2) := by
  classical
  let st : Setoid X :=
    { r := fun x y ↦ ∃ g, act g x = y
      iseqv :=
        ⟨fun x ↦ ⟨𝟙 r, act_id x⟩,
          fun {x y} ⟨g, hg⟩ ↦ ⟨inv g, by rw [← hg, ← act_comp, IsIso.hom_inv_id, act_id]⟩,
          fun {x y z} ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨g ≫ h, by rw [act_comp, hg, hh]⟩⟩ }
  let O := Quotient st
  have hO : Cardinal.mk O ≤ Cardinal.mk S :=
    (Cardinal.mk_le_of_surjective Quotient.mk_surjective).trans (Cardinal.mk_le_of_injective hm)
  have hO0 : Cardinal.mk O ≠ 0 := by
    have : Nonempty O := (inferInstance : Nonempty X).map (Quotient.mk st)
    exact Cardinal.mk_ne_zero O
  obtain ⟨e⟩ : Nonempty (S ≃ O × S) := by
    refine Cardinal.eq.1 ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (Cardinal.mul_eq_right (Cardinal.aleph0_le_mk S) hO hO0).symm
  let φ : (r ⟶ r) × S → X × S := fun p ↦ (act p.1 (Quotient.out (e p.2).1), (e p.2).2)
  have hφ : Bijective φ := by
    constructor
    · rintro ⟨k, s⟩ ⟨k', s'⟩ h
      have h1 : act k (Quotient.out (e s).1) = act k' (Quotient.out (e s').1) :=
        (Prod.ext_iff.1 h).1
      have h2 : (e s).2 = (e s').2 := (Prod.ext_iff.1 h).2
      have h3 : (e s).1 = (e s').1 := by
        rw [← Quotient.out_eq (e s).1, ← Quotient.out_eq (e s').1]
        refine Quotient.sound ⟨k ≫ inv k', ?_⟩
        rw [act_comp, h1, ← act_comp, IsIso.hom_inv_id, act_id]
      have h4 : s = s' := e.injective (Prod.ext h3 h2)
      subst h4
      have h5 : k ≫ inv k' = 𝟙 r := by
        refine free _ (Quotient.out (e s).1) ?_
        rw [act_comp, h1, ← act_comp, IsIso.hom_inv_id, act_id]
      have h6 : k = k' := by
        rw [← Category.comp_id k, ← IsIso.inv_hom_id k', ← Category.assoc, h5, Category.id_comp]
      rw [h6]
    · rintro ⟨x, s⟩
      obtain ⟨k, hk⟩ : ∃ k, act k (Quotient.out (Quotient.mk st x)) = x :=
        Quotient.exact (Quotient.out_eq (Quotient.mk st x))
      refine ⟨(k, e.symm (Quotient.mk st x, s)), ?_⟩
      simp only [φ, Equiv.apply_symm_apply, hk]
  refine ⟨Equiv.ofBijective φ hφ, fun k k' s ↦ ?_⟩
  simp only [Equiv.ofBijective_apply, φ, act_comp]

/-! ### The path fibration of a groupoid -/

/-- Injectivity of a functor on vertex groups. -/
private def LF {P Q : Type} [Groupoid.{0} P] [Groupoid.{0} Q] (F : P ⥤ Q) : Prop :=
  ∀ (x : P) (k : x ⟶ x), F.map k = 𝟙 _ → k = 𝟙 _

private abbrev PStar {P : Type} [Groupoid.{0} P] (p : P) : Type := Σ c : P, (c ⟶ p)

private def pact {P : Type} [Groupoid.{0} P] {p p' : P} (g : p ⟶ p') (x : PStar p) : PStar p' :=
  ⟨x.1, x.2 ≫ g⟩

private theorem pact_id {P : Type} [Groupoid.{0} P] {p : P} (x : PStar p) : pact (𝟙 p) x = x := by
  simp [pact]

private theorem pact_comp {P : Type} [Groupoid.{0} P] {p p' p'' : P} (g : p ⟶ p') (h : p' ⟶ p'')
    (x : PStar p) : pact (g ≫ h) x = pact h (pact g x) := by
  simp [pact]

private theorem pact_free {P : Type} [Groupoid.{0} P] {p : P} (g : p ⟶ p) (x : PStar p)
    (h : pact g x = x) : g = 𝟙 p := by
  obtain ⟨c, f⟩ := x
  have h1 : f ≫ g = f := by simpa [pact] using h
  rw [← Category.id_comp g, ← IsIso.inv_hom_id f, Category.assoc, h1]

/-- The action on the stabilised fibre as a bijection. -/
private noncomputable def pequiv {P : Type} [Groupoid.{0} P] (S : Type) {p p' : P} (g : p ⟶ p') :
    PStar p × S ≃ PStar p' × S where
  toFun x := (pact g x.1, x.2)
  invFun x := (pact (inv g) x.1, x.2)
  left_inv x := by simp [← pact_comp, pact_id]
  right_inv x := by simp [← pact_comp, pact_id]

private noncomputable def pperm {P : Type} [Groupoid.{0} P] (S : Type)
    (e : ∀ p : P, PStar p × S ≃ S) {p p' : P} (g : p ⟶ p') : Equiv.Perm S :=
  ((e p).symm.trans (pequiv S g)).trans (e p')

private theorem pperm_apply {P : Type} [Groupoid.{0} P] (S : Type) (e : ∀ p : P, PStar p × S ≃ S)
    {p p' : P} (g : p ⟶ p') (x : PStar p × S) :
    pperm S e g (e p x) = e p' (pact g x.1, x.2) := by
  simp [pperm, pequiv]

/-- The permutation representation given by bijections of the stabilised fibres with `S`. -/
private noncomputable def prep {P : Type} [Groupoid.{0} P] (S : Type)
    (e : ∀ p : P, PStar p × S ≃ S) :
    P ⥤ SingleObj (Equiv.Perm S) where
  obj _ := SingleObj.star _
  map {p p'} g := pperm S e g
  map_id p := by
    refine Equiv.ext fun s ↦ ?_
    obtain ⟨x, rfl⟩ := (e p).surjective s
    rw [pperm_apply, pact_id]
    rfl
  map_comp {p p' p''} g h := by
    refine Equiv.ext fun s ↦ ?_
    obtain ⟨x, rfl⟩ := (e p).surjective s
    change _ = pperm S e h (pperm S e g (e p x))
    rw [pperm_apply, pperm_apply, pperm_apply, pact_comp]

private theorem prep_LF {P : Type} [Groupoid.{0} P] (S : Type) [Nonempty S]
    (e : ∀ p : P, PStar p × S ≃ S) : LF (prep S e) := by
  intro p k hk
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  have h := pperm_apply S e k (⟨p, 𝟙 p⟩, s)
  have h1 : pperm S e k = 1 := hk
  rw [h1, Equiv.Perm.one_apply] at h
  exact pact_free k _ (congrArg Prod.fst ((e p).injective h)).symm

/-- Conjugation of a functor to a group by a function on objects. -/
private def pconj {Q H : Type} [Groupoid.{0} Q] [Group H] (F : Q ⥤ SingleObj H) (η : Q → H) :
    Q ⥤ SingleObj H where
  obj _ := SingleObj.star _
  map {q q'} g := ((η q')⁻¹ * (F.map g : H) * η q : H)
  map_id q := by
    rw [F.map_id, SingleObj.id_as_one, SingleObj.id_as_one, mul_one, inv_mul_cancel]
  map_comp {q q' q''} g h := by
    rw [F.map_comp, SingleObj.comp_as_mul, SingleObj.comp_as_mul]
    group

private theorem pconj_LF {Q H : Type} [Groupoid.{0} Q] [Group H] (F : Q ⥤ SingleObj H) (η : Q → H)
    (hF : LF F) : LF (pconj F η) := by
  intro q k hk
  refine hF q k ?_
  rw [SingleObj.id_as_one] at hk ⊢
  have h : (η q)⁻¹ * (F.map k : H) * η q = 1 := hk
  have h2 : (F.map k : H) = η q * ((η q)⁻¹ * (F.map k : H) * η q) * (η q)⁻¹ := by group
  exact h2.trans (by rw [h, mul_one, mul_inv_cancel])

/-! ### Comparing the two fibres over the overlap -/

/-- Natural bijection of the two stabilised fibres over the overlap. -/
private theorem piUnion_theta {P Q R S : Type} [Groupoid.{0} P] [Groupoid.{0} Q] [Groupoid.{0} R]
    [Infinite S] (I : R ⥤ P) (J : R ⥤ Q) (hI : LF I) (hJ : LF J)
    (mP : ∀ p : P, ∃ m : PStar p → S, Injective m) (mQ : ∀ q : Q, ∃ m : PStar q → S, Injective m) :
    ∃ θ : ∀ r : R, PStar (I.obj r) × S ≃ PStar (J.obj r) × S,
      ∀ (r r' : R) (g : r ⟶ r') (x : PStar (I.obj r) × S),
        θ r' (pequiv S (I.map g) x) = pequiv S (J.map g) (θ r x) := by
  classical
  -- at one object
  have h0 : ∀ r : R, ∃ θ : PStar (I.obj r) × S ≃ PStar (J.obj r) × S,
      ∀ (g : r ⟶ r) (x : PStar (I.obj r) × S),
        θ (pequiv S (I.map g) x) = pequiv S (J.map g) (θ x) := by
    intro r
    obtain ⟨m, hm⟩ := mP (I.obj r)
    obtain ⟨m', hm'⟩ := mQ (J.obj r)
    have : Nonempty (PStar (I.obj r)) := ⟨⟨_, 𝟙 _⟩⟩
    have : Nonempty (PStar (J.obj r)) := ⟨⟨_, 𝟙 _⟩⟩
    obtain ⟨Φ, hΦ⟩ := piUnion_free_param (S := S) r (fun g ↦ pact (I.map g))
      (fun x ↦ by rw [I.map_id, pact_id]) (fun g h x ↦ by rw [I.map_comp, pact_comp])
      (fun g x h ↦ hI r g (pact_free _ x h)) m hm
    obtain ⟨Ψ, hΨ⟩ := piUnion_free_param (S := S) r (fun g ↦ pact (J.map g))
      (fun x ↦ by rw [J.map_id, pact_id]) (fun g h x ↦ by rw [J.map_comp, pact_comp])
      (fun g x h ↦ hJ r g (pact_free _ x h)) m' hm'
    refine ⟨Φ.symm.trans Ψ, fun g x ↦ ?_⟩
    obtain ⟨⟨k, s⟩, rfl⟩ := Φ.surjective x
    have h1 : pequiv S (I.map g) (Φ (k, s)) = Φ (k ≫ g, s) := (hΦ g k s).symm
    have h2 : pequiv S (J.map g) (Ψ (k, s)) = Ψ (k ≫ g, s) := (hΨ g k s).symm
    simp only [h1, h2, Equiv.trans_apply, Equiv.symm_apply_apply]
  choose θ0 hθ0 using h0
  -- a base point in each component, with a chosen morphism from it
  let st : Setoid R :=
    { r := fun x y ↦ Nonempty (x ⟶ y)
      iseqv := ⟨fun x ↦ ⟨𝟙 x⟩, fun ⟨g⟩ ↦ ⟨inv g⟩, fun ⟨g⟩ ⟨h⟩ ↦ ⟨g ≫ h⟩⟩ }
  let b : R → R := fun r ↦ Quotient.out (Quotient.mk st r)
  have hb : ∀ r r' : R, (r ⟶ r') → b r = b r' := fun r r' g ↦
    congrArg Quotient.out (Quotient.sound (s := st) ⟨g⟩)
  have hc : ∀ r : R, Nonempty (b r ⟶ r) := fun r ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk st r))
  let c : ∀ r : R, b r ⟶ r := fun r ↦ (hc r).some
  have key : ∀ (s s' : R) (_ : s = s') (r r' : R) (c : s ⟶ r) (c' : s' ⟶ r') (g : r ⟶ r')
      (x : PStar (I.obj r) × S),
      pequiv S (J.map c') (θ0 s' (pequiv S (I.map (inv c')) (pequiv S (I.map g) x))) =
        pequiv S (J.map g) (pequiv S (J.map c) (θ0 s (pequiv S (I.map (inv c)) x))) := by
    rintro s _ rfl r r' c c' g x
    have cP : ∀ {p p' p'' : P} (g : p ⟶ p') (h : p' ⟶ p'') (x : PStar p × S),
        pequiv S h (pequiv S g x) = pequiv S (g ≫ h) x := fun g h x ↦ by
      simp [pequiv, pact_comp]
    have cQ : ∀ {p p' p'' : Q} (g : p ⟶ p') (h : p' ⟶ p'') (x : PStar p × S),
        pequiv S h (pequiv S g x) = pequiv S (g ≫ h) x := fun g h x ↦ by
      simp [pequiv, pact_comp]
    have h1 : pequiv S (I.map (inv c')) (pequiv S (I.map g) x) =
        pequiv S (I.map (c ≫ g ≫ inv c')) (pequiv S (I.map (inv c)) x) := by
      rw [cP, cP, ← I.map_comp, ← I.map_comp, IsIso.inv_hom_id_assoc]
    rw [h1, hθ0, cQ, cQ, ← J.map_comp, ← J.map_comp]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨fun r ↦ ((pequiv S (I.map (inv (c r)))).trans (θ0 (b r))).trans (pequiv S (J.map (c r))),
    fun r r' g x ↦ ?_⟩
  exact key (b r) (b r') (hb r r' g) r r' (c r) (c r') g x

/-- Two groupoids glued along a common subgroupoid have compatible representations by
permutations, both injective on vertex groups. -/
private theorem piUnion_amalg {P Q R : Type} [Groupoid.{0} P] [Groupoid.{0} Q] [Groupoid.{0} R]
    (I : R ⥤ P) (J : R ⥤ Q) (hI : LF I) (hJ : LF J) (hJo : Injective J.obj) :
    ∃ (S : Type) (F : P ⥤ SingleObj (Equiv.Perm S)) (F' : Q ⥤ SingleObj (Equiv.Perm S)),
      I ⋙ F = J ⋙ F' ∧ LF F ∧ LF F' := by
  classical
  let S : Type := ℕ ⊕ ((Σ p : P, PStar p) ⊕ (Σ q : Q, PStar q))
  have mP : ∀ p : P, ∃ m : PStar p → S, Injective m := fun p ↦
    ⟨fun x ↦ Sum.inr (Sum.inl ⟨p, x⟩),
      Sum.inr_injective.comp (Sum.inl_injective.comp sigma_mk_injective)⟩
  have mQ : ∀ q : Q, ∃ m : PStar q → S, Injective m := fun q ↦
    ⟨fun x ↦ Sum.inr (Sum.inr ⟨q, x⟩),
      Sum.inr_injective.comp (Sum.inr_injective.comp sigma_mk_injective)⟩
  have hcard : ∀ X : Type, Nonempty X → (∃ m : X → S, Injective m) → Nonempty (X × S ≃ S) := by
    rintro X hX ⟨m, hm⟩
    refine Cardinal.eq.1 ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_eq_right (Cardinal.aleph0_le_mk S) (Cardinal.mk_le_of_injective hm)
      (Cardinal.mk_ne_zero X)
  have eP : ∀ p : P, Nonempty (PStar p × S ≃ S) := fun p ↦ hcard _ ⟨⟨p, 𝟙 p⟩⟩ (mP p)
  have eQ : ∀ q : Q, Nonempty (PStar q × S ≃ S) := fun q ↦ hcard _ ⟨⟨q, 𝟙 q⟩⟩ (mQ q)
  let e : ∀ p : P, PStar p × S ≃ S := fun p ↦ (eP p).some
  let e' : ∀ q : Q, PStar q × S ≃ S := fun q ↦ (eQ q).some
  obtain ⟨θ, hθ⟩ := piUnion_theta (S := S) I J hI hJ mP mQ
  let η : R → Equiv.Perm S := fun r ↦ ((e (I.obj r)).symm.trans (θ r)).trans (e' (J.obj r))
  let η' : Q → Equiv.Perm S := Function.extend J.obj η (fun _ ↦ 1)
  have hη : ∀ r, η' (J.obj r) = η r := fun r ↦ hJo.extend_apply η _ r
  refine ⟨S, prep S e, pconj (prep S e') η', ?_, prep_LF S e, pconj_LF _ _ (prep_LF S e')⟩
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun r r' g ↦ ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change pperm S e (I.map g) =
    (η' (J.obj r'))⁻¹ * pperm S e' (J.map g) * η' (J.obj r)
  rw [hη, hη, mul_assoc, eq_inv_mul_iff_mul_eq]
  ext s
  obtain ⟨x, rfl⟩ := (e (I.obj r)).surjective s
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, pperm_apply]
  have h1 : η r (e (I.obj r) x) = e' (J.obj r) (θ r x) := by simp [η]
  have h2 : η r' (e (I.obj r') (pact (I.map g) x.1, x.2)) =
      e' (J.obj r') (θ r' (pequiv S (I.map g) x)) := by simp [η, pequiv]
  rw [h1, h2, pperm_apply, hθ]
  rfl

/-! ### Translation to spaces -/

private theorem LF.comp {P Q R : Type} [Groupoid.{0} P] [Groupoid.{0} Q] [Groupoid.{0} R]
    {F : P ⥤ Q} {G : Q ⥤ R} (hF : LF F) (hG : LF G) : LF (F ⋙ G) := fun x k hk ↦ hF x k (hG _ _ hk)

private theorem LF.of_comp {P Q R : Type} [Groupoid.{0} P] [Groupoid.{0} Q] [Groupoid.{0} R]
    {F : P ⥤ Q} {G : Q ⥤ R} (h : LF (F ⋙ G)) : LF F := fun x k hk ↦ h x k (by
  rw [Functor.comp_map, hk, G.map_id]; rfl)

private theorem LF.homeo {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    LF (FundamentalGroupoid.map (e : C(A, B))) := by
  refine LF.of_comp (G := FundamentalGroupoid.map (e.symm : C(B, A))) ?_
  rw [← FundamentalGroupoid.map_comp, Homeomorph.symm_comp_toContinuousMap,
    FundamentalGroupoid.map_id]
  exact fun x k hk ↦ hk

private theorem LF_iff_pi1Inj {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    LF (FundamentalGroupoid.map f) ↔ Pi1Inj f := by
  constructor
  · intro h hf a γ hγ
    exact Quotient.exact (h ⟨a⟩ (Path.Homotopic.Quotient.mk γ) (Quotient.sound hγ))
  · rintro h ⟨a⟩ k hk
    induction k using Path.Homotopic.Quotient.ind with | mk γ =>
    exact Quotient.sound (h f.continuous a γ (Quotient.exact hk))

/-- **Vertex injectivity.** `X` is the union of the open images of `A` and `B`, with overlap the
image of `W` (nothing is connected here). If `W` injects on fundamental groups into both pieces
then both pieces inject into `X`. -/
private theorem pi1Inj_union {X A B W : Type} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace W] (a : A → X) (b : B → X) (i : W → A) (j : W → B)
    (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) (hi : IsOpenEmbedding i)
    (hj : IsOpenEmbedding j) (hij : ∀ w, a (i w) = b (j w)) (hc : range a ∪ range b = univ)
    (hW : range a ∩ range b ⊆ range (a ∘ i)) (pi : Pi1Inj i) (pj : Pi1Inj j) :
    Pi1Inj a ∧ Pi1Inj b := by
  let U := range a
  let V := range b
  let eA : A ≃ₜ U := ha.isEmbedding.toHomeomorph
  let eB : B ≃ₜ V := hb.isEmbedding.toHomeomorph
  have hr : range (a ∘ i) = U ∩ V := by
    refine Subset.antisymm ?_ hW
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨i w, rfl⟩, ⟨j w, (hij w).symm⟩⟩
  let eW : W ≃ₜ ↥(U ∩ V) :=
    (ha.comp hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  have heW : ∀ w, (eW w : X) = a (i w) := fun w ↦ rfl
  have hI : LF (FundamentalGroupoid.map (inclusionInterLeft U V)) := by
    have h : inclusionInterLeft U V =
        (eA : C(A, U)).comp ((⟨i, hi.continuous⟩ : C(W, A)).comp (eW.symm : C(↥(U ∩ V), W))) := by
      ext x
      obtain ⟨w, rfl⟩ := eW.surjective x
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, Homeomorph.symm_apply_apply]
      rfl
    rw [h, FundamentalGroupoid.map_comp, FundamentalGroupoid.map_comp]
    exact ((LF.homeo eW.symm).comp ((LF_iff_pi1Inj _).2 pi)).comp (LF.homeo eA)
  have hJ : LF (FundamentalGroupoid.map (inclusionInterRight U V)) := by
    have h : inclusionInterRight U V =
        (eB : C(B, V)).comp ((⟨j, hj.continuous⟩ : C(W, B)).comp (eW.symm : C(↥(U ∩ V), W))) := by
      ext x
      obtain ⟨w, rfl⟩ := eW.surjective x
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, Homeomorph.symm_apply_apply]
      exact hij w
    rw [h, FundamentalGroupoid.map_comp, FundamentalGroupoid.map_comp]
    exact ((LF.homeo eW.symm).comp ((LF_iff_pi1Inj _).2 pj)).comp (LF.homeo eB)
  have hJo : Injective (FundamentalGroupoid.map (inclusionInterRight U V)).obj := by
    rintro ⟨x⟩ ⟨y⟩ h
    have h1 : inclusionInterRight U V x = inclusionInterRight U V y :=
      congrArg FundamentalGroupoid.as h
    exact congrArg FundamentalGroupoid.mk (inclusion_injective inter_subset_right h1)
  obtain ⟨S, F, F', hFF, hF, hF'⟩ := piUnion_amalg _ _ hI hJ hJo
  obtain ⟨-, Φ, ⟨hΦU, hΦV⟩, -⟩ := seifert_vanKampen_fundamentalGroupoid_universalProperty
    ha.isOpen_range hb.isOpen_range hc F F' hFF
  have hU : LF (FundamentalGroupoid.map (inclusionSub (X := X) U)) :=
    LF.of_comp (G := Φ) (by rw [hΦU]; exact hF)
  have hV : LF (FundamentalGroupoid.map (inclusionSub (X := X) V)) :=
    LF.of_comp (G := Φ) (by rw [hΦV]; exact hF')
  constructor
  · refine (LF_iff_pi1Inj ⟨a, ha.continuous⟩).1 ?_
    have h : (⟨a, ha.continuous⟩ : C(A, X)) = (inclusionSub (X := X) U).comp (eA : C(A, U)) := rfl
    rw [h, FundamentalGroupoid.map_comp]
    exact (LF.homeo eA).comp hU
  · refine (LF_iff_pi1Inj ⟨b, hb.continuous⟩).1 ?_
    have h : (⟨b, hb.continuous⟩ : C(B, X)) = (inclusionSub (X := X) V).comp (eB : C(B, V)) := rfl
    rw [h, FundamentalGroupoid.map_comp]
    exact (LF.homeo eB).comp hV

end MathlibExt.Topology.AsphericalHomologySphere

end

section
/-! Asphericity: formal properties. -/

open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

/-- one extensor covering space is enough -/
private theorem Asph.of_cover {X E₀ : Type} [TopologicalSpace X] [TopologicalSpace E₀]
    [LocallyPathConnectedSpace X] [PathConnectedSpace X] (p : E₀ → X) (hp : IsCoveringMap p)
    (h : AEc E₀) : Asph X := by
  intro E _ q hq hE
  have := h.simplyConnected
  obtain ⟨H, -⟩ := hp.exists_homeomorph_of_simplyConnectedSpace hq
  exact h.homeo H

/-- asphericity descends along covering maps -/
private theorem Asph.of_covering {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyPathConnectedSpace X] (q : Y → X) (hq : IsCoveringMap q) (hs : Surjective q)
    (h : Asph Y) : Asph X := by
  intro E _ p hp hE
  have := hp.locallyPathConnectedSpace
  obtain ⟨e⟩ : Nonempty E := inferInstance
  obtain ⟨y, hy⟩ := hs (p e)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hq.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e y hy
  replace hF : q ∘ F = p := hF
  exact h E F (hq.of_comp_of_locallyConnectedSpace (hF ▸ hp) F.continuous) hE

private theorem Asph.homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : Asph X) : Asph Y :=
  fun E _ p hp hE ↦ h E (e.symm ∘ p) (hp.homeomorph_comp e.symm) hE

private theorem Asph.prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyPathConnectedSpace X] [PathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    [LocallyPathConnectedSpace Y] [PathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y]
    (hX : Asph X) (hY : Asph Y) : Asph (X × Y) := by
  obtain ⟨E, _, p, hE, hp, -⟩ := UniversalCover.exists_isCoveringMap_simplyConnectedSpace (X := X)
  obtain ⟨F, _, q, hF, hq, -⟩ := UniversalCover.exists_isCoveringMap_simplyConnectedSpace (X := Y)
  exact .of_cover (Prod.map p q) (hp.prodMap hq) ((hX E p hp hE).prod (hY F q hq hF))

/-- disjoint unions -/
private theorem Asph.disjoint {ι : Type} {Y : Type} {X : ι → Type} [TopologicalSpace Y]
    [∀ i, TopologicalSpace (X i)] (f : ∀ i, X i → Y) (hf : ∀ i, IsOpenEmbedding (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j))) (hc : ∀ y, ∃ i x, f i x = y)
    (h : ∀ i, Asph (X i)) : Asph Y := by
  intro E _ p hp hE
  obtain ⟨e⟩ : Nonempty E := inferInstance
  obtain ⟨i, x, hx⟩ := hc (p e)
  have hcl : IsClopen (range (f i)) := by
    refine ⟨isOpen_compl_iff.mp ?_, (hf i).isOpen_range⟩
    have : (range (f i))ᶜ = ⋃ j : {j // j ≠ i}, range (f j) := by
      ext y
      simp only [mem_compl_iff, mem_iUnion, Subtype.exists, exists_prop]
      refine ⟨fun hy ↦ ?_, fun ⟨j, hj, hy⟩ hy' ↦ disjoint_left.mp (hd j i hj) hy hy'⟩
      obtain ⟨j, z, hz⟩ := hc y
      exact ⟨j, fun hj ↦ hy (hj ▸ ⟨z, hz⟩), z, hz⟩
    exact this ▸ isOpen_iUnion fun j ↦ (hf j).isOpen_range
  have huniv : p ⁻¹' range (f i) = univ :=
    (hcl.preimage hp.continuous).eq_univ ⟨e, x, hx⟩
  let g : E ≃ₜ p ⁻¹' range (f i) := (Homeomorph.Set.univ E).symm.trans (.setCongr huniv.symm)
  let k : X i ≃ₜ range (f i) := (hf i).isEmbedding.toHomeomorph
  exact h i E _
    (((hp.restrictPreimage (range (f i))).comp_homeomorph g).homeomorph_comp k.symm) hE

/-- spaces that are extensors themselves -/
private theorem Asph.of_AEc {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (h : AEc X) : Asph X := by
  have := h.simplyConnected
  exact .of_cover _ (Homeomorph.refl X).isCoveringMap h

private theorem Asph.circle : Asph (AddCircle (1 : ℝ)) := by
  have : LocallyPathConnectedSpace (AddCircle (1 : ℝ)) :=
    inferInstanceAs (LocallyPathConnectedSpace (Quotient _))
  have : PathConnectedSpace (AddCircle (1 : ℝ)) :=
    inferInstanceAs (PathConnectedSpace (Quotient _))
  exact .of_cover _ (AddCircle.isCoveringMap_coe (1 : ℝ)) (AEc.of_tietze.{0} ℝ)

private theorem Asph.subsingleton_homotopyGroup {X : Type} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] [PathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    (h : Asph X) (k : ℕ) (hk : 2 ≤ k) (x : X) : Subsingleton (HomotopyGroup (Fin k) X x) := by
  obtain ⟨E, _, p, hE, hp, hs⟩ := UniversalCover.exists_isCoveringMap_simplyConnectedSpace (X := X)
  obtain ⟨e, rfl⟩ := hs x
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  have := (h E p hp hE).subsingleton_homotopyGroup k e
  exact (IsCoveringMap.mapOfEq_bijective (N := Fin k)
    (p := ⟨p, hp.continuous⟩) hp e).surjective.subsingleton

end MathlibExt.Topology.AsphericalHomologySphere

end

section
/-! Gluing aspherical spaces along incompressible open pieces: the Bass–Serre tree argument on a
simply connected covering space, exhausted by finite connected unions of tiles. -/
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

section
variable {E : Type} [TopologicalSpace E]

/-- a point of the frontier of a relatively clopen part of `U ∩ V` lies outside `U` or `V` -/
private theorem aspunion_frontier {U V P : Set E} (hP : IsOpen P) (hQ : IsOpen ((U ∩ V) \ P))
    {x : E} (hx : x ∈ frontier P) : x ∉ U ∨ x ∉ V := by
  rw [hP.frontier_eq] at hx
  by_contra! h
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx.1 _ hQ ⟨h, hx.2⟩
  exact hy.2 hy'

/-- the function `phi` cut off to a relatively clopen part `P` of `U ∩ V` lifts modulo `1` -/
private theorem aspunion_lift [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {U V P : Set E} (phi : C(E, ℝ)) (h0 : ∀ x ∉ V, phi x = 0) (h1 : ∀ x ∉ U, phi x = 1)
    (hP : IsOpen P) (hQ : IsOpen ((U ∩ V) \ P)) :
    ∃ g : C(E, ℝ), (∀ x ∈ P, ∃ n : ℤ, g x = phi x + n) ∧ ∀ x ∉ P, ∃ n : ℤ, g x = n := by
  classical
  let G : C(E, AddCircle (1 : ℝ)) :=
    ⟨fun x ↦ if x ∈ P then ((phi x : ℝ) : AddCircle (1 : ℝ)) else ((0 : ℝ) : AddCircle (1 : ℝ)), by
      refine Continuous.if (fun x hx ↦ ?_) ?_ continuous_const
      · rcases aspunion_frontier hP hQ hx with h | h
        · rw [h1 x h, AddCircle.coe_period, AddCircle.coe_zero]
        · rw [h0 x h]
      · exact (AddCircle.continuous_mk' 1).comp phi.continuous⟩
  obtain ⟨x0⟩ : Nonempty E := inferInstance
  obtain ⟨e0, he0⟩ := QuotientAddGroup.mk_surjective (G x0)
  obtain ⟨g, ⟨-, hg⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts G x0 e0 he0
  have key : ∀ x (r : ℝ), G x = (r : AddCircle (1 : ℝ)) → ∃ n : ℤ, g x = r + n := by
    intro x r h
    have h2 : ((g x : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ)) := (congrFun hg x).trans h
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨n, hn⟩ := h2
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  refine ⟨g, fun x hx ↦ key x _ (ite_eq_left hx), fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := key x 0 (ite_eq_right hx)
  exact ⟨n, by rw [hn, zero_add]⟩

/-- Overlap preconnectedness: a tile meets a preconnected union of other tiles in a preconnected
set (possibly empty). -/
private theorem aspunion_overlap [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {U V SU SV T : Set E} (phi : C(E, ℝ)) (h0 : ∀ x ∉ V, phi x = 0) (h1 : ∀ x ∉ U, phi x = 1)
    (hSU : IsOpen SU) (hSV : IsOpen SV) (hSVV : SV ⊆ V)
    (hR : IsOpen ((U ∩ V) \ (T ∩ SV)))
    (hS : IsPreconnected (SU ∪ SV)) (hT : IsOpen T) (hTU : T ⊆ U)
    (hTc : IsPreconnected T) (hTS : Disjoint T SU) : IsPreconnected (T ∩ SV) := by
  classical
  intro u v hu hv huv hRu hRv
  by_contra hne
  obtain ⟨x, hxR, hxu⟩ := hRu
  obtain ⟨y, hyR, hyv⟩ := hRv
  have hd : ∀ z ∈ T ∩ SV, z ∈ u → z ∈ v → False := fun z h h' h'' ↦ hne ⟨z, h, h', h''⟩
  set P : Set E := (T ∩ SV) ∩ u with hPd
  have hP : IsOpen P := (hT.inter hSV).inter hu
  have hQ : IsOpen ((U ∩ V) \ P) := by
    have : (U ∩ V) \ P = ((U ∩ V) \ (T ∩ SV)) ∪ ((T ∩ SV) ∩ v) := by
      ext z
      constructor
      · rintro ⟨hz, hz'⟩
        by_cases hzR : z ∈ T ∩ SV
        · exact Or.inr ⟨hzR, (huv hzR).resolve_left fun h ↦ hz' ⟨hzR, h⟩⟩
        · exact Or.inl ⟨hz, hzR⟩
      · rintro (⟨hz, hz'⟩ | ⟨hz, hz'⟩)
        · exact ⟨hz, fun h ↦ hz' h.1⟩
        · exact ⟨⟨hTU hz.1, hSVV hz.2⟩, fun h ↦ hd z hz h.2 hz'⟩
    rw [this]
    exact hR.union ((hT.inter hSV).inter hv)
  obtain ⟨g, hgP, hgn⟩ := aspunion_lift phi h0 h1 hP hQ
  have hyP : y ∉ P := fun h ↦ hd y hyR h.2 hyv
  have hxP : x ∈ P := ⟨hxR, hxu⟩
  have hdisc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
  -- on `T`
  have e1 : g x - phi x = g y := by
    have := hTc.constant_of_mapsTo hdisc (f := fun z ↦ g z - if z ∈ P then phi z else 0) ?_ ?_
      hxR.1 hyR.1
    · simpa [hxP, hyP] using this
    · refine g.continuous.continuousOn.sub (ContinuousOn.if (fun z hz ↦ ?_)
        phi.continuous.continuousOn continuousOn_const)
      exact h0 z ((aspunion_frontier hP hQ hz.2).resolve_left fun h ↦ h (hTU hz.1))
    · intro z _
      by_cases hz : z ∈ P
      · obtain ⟨n, hn⟩ := hgP z hz
        exact ⟨n, by simp [hz, hn]⟩
      · obtain ⟨n, hn⟩ := hgn z hz
        exact ⟨n, by simp [hz, hn]⟩
  -- on `SU ∪ SV`
  have e2 : g x - (phi x - 1) = g y := by
    have := hS.constant_of_mapsTo hdisc (f := fun z ↦ g z - if z ∈ P then phi z - 1 else 0) ?_ ?_
      (Or.inr hxR.2) (Or.inr hyR.2)
    · simpa [hxP, hyP] using this
    · refine g.continuous.continuousOn.sub (ContinuousOn.if (fun z hz ↦ ?_)
        (phi.continuous.sub continuous_const).continuousOn continuousOn_const)
      have hzV : z ∈ V := by
        rcases hz.1 with h | h
        · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz.2.1 _ hSU h
          exact (disjoint_left.1 hTS hw'.1.1 hw).elim
        · exact hSVV h
      rw [h1 z ((aspunion_frontier hP hQ hz.2).resolve_right fun h ↦ h hzV), sub_self]
    · intro z _
      by_cases hz : z ∈ P
      · obtain ⟨n, hn⟩ := hgP z hz
        exact ⟨n + 1, by simp only [hz, ite_true, hn]; push_cast; ring⟩
      · obtain ⟨n, hn⟩ := hgn z hz
        exact ⟨n, by simp [hz, hn]⟩
  linarith

/-- unions of tiles which are connected extensors containing the base point -/
private structure AspunionGood (U V : Set E) (x0 : E) (SU SV : Set E) : Prop where
  oU : IsOpen SU
  oV : IsOpen SV
  sU : SU ⊆ U
  sV : SV ⊆ V
  cU : IsOpen (U \ SU)
  cV : IsOpen (V \ SV)
  conn : IsPreconnected (SU ∪ SV)
  base : x0 ∈ SU ∪ SV
  ext : AEc (SU ∪ SV : Set E)

private theorem AspunionGood.symm {U V SU SV : Set E} {x0 : E} (h : AspunionGood U V x0 SU SV) :
    AspunionGood V U x0 SV SU := by
  refine ⟨h.oV, h.oU, h.sV, h.sU, h.cV, h.cU, ?_, ?_, ?_⟩ <;> rw [union_comm]
  exacts [h.conn, h.base, h.ext]

/-- the tile of a point -/
private theorem aspunion_tile [LocallyConnectedSpace E] {U : Set E} (hU : IsOpen U) {x : E}
    (hx : x ∈ U) : ∃ T, x ∈ T ∧ IsOpen T ∧ T ⊆ U ∧ IsOpen (U \ T) ∧ IsConnected T := by
  refine ⟨connectedComponentIn U x, mem_connectedComponentIn hx, hU.connectedComponentIn,
    connectedComponentIn_subset _ _, ?_, isConnected_connectedComponentIn_iff.2 hx⟩
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨hy, hy'⟩
  refine ⟨connectedComponentIn U y,
    fun z hz ↦ ⟨connectedComponentIn_subset _ _ hz, fun hz' ↦ hy' ?_⟩, hU.connectedComponentIn,
      mem_connectedComponentIn hy⟩
  rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hy

/-- adding one tile -/
private theorem aspunion_step [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {U V SU SV T : Set E} {x0 : E} (phi : C(E, ℝ)) (h0 : ∀ x ∉ V, phi x = 0)
    (h1 : ∀ x ∉ U, phi x = 1) (hU : IsOpen U) (hV : IsOpen V)
    (AU : ∀ T : Set E, T ⊆ U → IsOpen T → IsOpen (U \ T) → IsConnected T → AEc T)
    (AW : ∀ D : Set E, D ⊆ U ∩ V → IsOpen D → IsOpen ((U ∩ V) \ D) → IsConnected D → AEc D)
    (h : AspunionGood U V x0 SU SV) (hT : IsOpen T) (hTU : T ⊆ U) (hTo : IsOpen (U \ T))
    (hTc : IsConnected T) (hm : (T ∩ (SU ∪ SV)).Nonempty) :
    ∃ SU', AspunionGood U V x0 SU' SV ∧ SU ∪ SV ∪ T ⊆ SU' ∪ SV := by
  by_cases hd : Disjoint T SU
  · have hR : IsOpen ((U ∩ V) \ (T ∩ SV)) := by
      have : (U ∩ V) \ (T ∩ SV) = ((U \ T) ∩ V) ∪ ((V \ SV) ∩ U) := by
        ext z; simp only [mem_sdiff, mem_inter_iff, mem_union]; tauto
      rw [this]
      exact (hTo.inter hV).union (h.cV.inter hU)
    have hne : (T ∩ SV).Nonempty := by
      obtain ⟨z, hz, hz' | hz'⟩ := hm
      · exact (disjoint_left.1 hd hz hz').elim
      · exact ⟨z, hz, hz'⟩
    have hc := aspunion_overlap phi h0 h1 h.oU h.oV h.sV hR h.conn hT hTU hTc.isPreconnected hd
    have hI : (SU ∪ SV) ∩ T = T ∩ SV := by
      ext z
      constructor
      · rintro ⟨hz | hz, hz'⟩
        · exact (disjoint_left.1 hd hz' hz).elim
        · exact ⟨hz', hz⟩
      · rintro ⟨hz, hz'⟩
        exact ⟨Or.inr hz', hz⟩
    have hun : SU ∪ T ∪ SV = SU ∪ SV ∪ T := union_right_comm _ _ _
    refine ⟨SU ∪ T, ⟨h.oU.union hT, h.oV, union_subset h.sU hTU, h.sV, ?_, h.cV, ?_, ?_, ?_⟩,
      hun.ge⟩
    · have : U \ (SU ∪ T) = (U \ SU) ∩ (U \ T) := by
        ext z; simp only [mem_sdiff, mem_inter_iff, mem_union]; tauto
      rw [this]
      exact h.cU.inter hTo
    · rw [hun]
      obtain ⟨z, hz, hz'⟩ := hne
      exact h.conn.union z (Or.inr hz') hz hTc.isPreconnected
    · rw [hun]; exact Or.inl h.base
    · rw [hun]
      refine AEc.union (h.oU.union h.oV) hT h.ext (AU T hTU hT hTo hTc) ?_
      rw [hI]
      exact AW _ (fun z hz ↦ ⟨hTU hz.1, h.sV hz.2⟩) (hT.inter h.oV) hR ⟨hne, hc⟩
  · refine ⟨SU, h, union_subset subset_rfl (subset_union_of_subset_left ?_ _)⟩
    obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 hd
    refine hTc.isPreconnected.subset_left_of_subset_union h.oU h.cU disjoint_sdiff_right ?_
      ⟨z, hz, hz'⟩
    intro w hw
    by_cases hw' : w ∈ SU
    exacts [Or.inl hw', Or.inr ⟨hTU hw, hw'⟩]

/-- a simply connected space covered by two open sets whose components, and the components of
the overlap, are extensors -/
private theorem aspunion_tree [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {U V : Set E} (phi : C(E, ℝ)) (h0 : ∀ x ∉ V, phi x = 0)
    (h1 : ∀ x ∉ U, phi x = 1) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (AU : ∀ T : Set E, T ⊆ U → IsOpen T → IsOpen (U \ T) → IsConnected T → AEc T)
    (AV : ∀ T : Set E, T ⊆ V → IsOpen T → IsOpen (V \ T) → IsConnected T → AEc T)
    (AW : ∀ D : Set E, D ⊆ U ∩ V → IsOpen D → IsOpen ((U ∩ V) \ D) → IsConnected D → AEc D) :
    AEc E := by
  obtain ⟨x0⟩ : Nonempty E := inferInstance
  let Good (S : Set E) : Prop := ∃ SU SV, AspunionGood U V x0 SU SV ∧ S = SU ∪ SV
  -- every point has a tile that can be added to every good set it meets
  have tile (x : E) : ∃ T, x ∈ T ∧ IsOpen T ∧
      ∀ S, Good S → (T ∩ S).Nonempty → ∃ S', Good S' ∧ S ∪ T ⊆ S' := by
    rcases (hUV.ge (mem_univ x) : x ∈ U ∪ V) with hx | hx
    · obtain ⟨T, hxT, hT, hTU, hTo, hTc⟩ := aspunion_tile hU hx
      refine ⟨T, hxT, hT, ?_⟩
      rintro _ ⟨SU, SV, h, rfl⟩ hm
      obtain ⟨SU', h', hs⟩ := aspunion_step phi h0 h1 hU hV AU AW h hT hTU hTo hTc hm
      exact ⟨_, ⟨SU', SV, h', rfl⟩, hs⟩
    · obtain ⟨T, hxT, hT, hTU, hTo, hTc⟩ := aspunion_tile hV hx
      refine ⟨T, hxT, hT, ?_⟩
      rintro _ ⟨SU, SV, h, rfl⟩ hm
      obtain ⟨SV', h', hs⟩ := aspunion_step (1 - phi) (fun x hx ↦ by simp [h1 x hx])
        (fun x hx ↦ by simp [h0 x hx]) hV hU AV (by simpa only [inter_comm V U] using AW)
        h.symm hT hTU hTo hTc (by rwa [union_comm])
      refine ⟨_, ⟨SU, SV', h'.symm, rfl⟩, ?_⟩
      rwa [union_comm SU SV, union_comm SU SV']
  -- there is a good set
  have start : ∃ S, Good S := by
    rcases (hUV.ge (mem_univ x0) : x0 ∈ U ∪ V) with hx | hx
    · obtain ⟨T, hxT, hT, hTU, hTo, hTc⟩ := aspunion_tile hU hx
      refine ⟨T, T, ∅, ⟨hT, isOpen_empty, hTU, empty_subset _, hTo, by simpa, ?_, ?_, ?_⟩, ?_⟩
      all_goals rw [union_empty]
      exacts [hTc.isPreconnected, hxT, AU T hTU hT hTo hTc]
    · obtain ⟨T, hxT, hT, hTU, hTo, hTc⟩ := aspunion_tile hV hx
      refine ⟨T, ∅, T, ⟨isOpen_empty, hT, empty_subset _, hTU, by simpa, hTo, ?_, ?_, ?_⟩, ?_⟩
      all_goals rw [empty_union]
      exacts [hTc.isPreconnected, hxT, AV T hTU hT hTo hTc]
  -- every point can be reached
  let O : Set E := {x | ∀ S, Good S → ∃ S', Good S' ∧ S ⊆ S' ∧ x ∈ S'}
  have hO : ∀ x, ∃ T, x ∈ T ∧ IsOpen T ∧ (∀ y ∈ T, y ∈ O → T ⊆ O) := by
    intro x
    obtain ⟨T, hxT, hT, h⟩ := tile x
    refine ⟨T, hxT, hT, fun y hy hyO z hz S hS ↦ ?_⟩
    obtain ⟨S', hS', hss, hyS⟩ := hyO S hS
    obtain ⟨S'', hS'', hs⟩ := h S' hS' ⟨y, hy, hyS⟩
    exact ⟨S'', hS'', hss.trans (subset_union_left.trans hs), hs (Or.inr hz)⟩
  have hOc : IsClopen O := by
    refine ⟨⟨isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_⟩,
      isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_⟩
    · obtain ⟨T, hxT, hT, h⟩ := hO x
      exact ⟨T, fun y hy hyO ↦ hx (h y hy hyO hxT), hT, hxT⟩
    · obtain ⟨T, hxT, hT, h⟩ := hO x
      exact ⟨T, h x hxT hx, hT, hxT⟩
  have hx0 : x0 ∈ O := by
    rintro S ⟨SU, SV, h, rfl⟩
    exact ⟨_, ⟨SU, SV, h, rfl⟩, subset_rfl, h.base⟩
  have hOu : O = univ := hOc.eq_univ ⟨x0, hx0⟩
  refine AEc.of_exhaustion fun C hC ↦ ?_
  have : ∀ S, Good S → ∃ S', Good S' ∧ S ∪ C ⊆ S' := by
    refine hC.induction_on (p := fun C ↦ ∀ S, Good S → ∃ S', Good S' ∧ S ∪ C ⊆ S') ?_ ?_ ?_ ?_
    · exact fun S hS ↦ ⟨S, hS, by simp⟩
    · intro s t hst ht S hS
      obtain ⟨S', hS', h⟩ := ht S hS
      exact ⟨S', hS', (union_subset_union_right _ hst).trans h⟩
    · intro s t hs ht S hS
      obtain ⟨S', hS', h⟩ := hs S hS
      obtain ⟨S'', hS'', h'⟩ := ht S' hS'
      refine ⟨S'', hS'', ?_⟩
      rw [← union_assoc]
      exact (union_subset_union_left _ h).trans h'
    · intro x _
      obtain ⟨T, hxT, hT, h⟩ := tile x
      refine ⟨T, mem_nhdsWithin_of_mem_nhds (hT.mem_nhds hxT), fun S hS ↦ ?_⟩
      obtain ⟨S', hS', hss, hxS⟩ := (hOu.ge (mem_univ x) : x ∈ O) S hS
      obtain ⟨S'', hS'', hs⟩ := h S' hS' ⟨x, hxT, hxS⟩
      exact ⟨S'', hS'', (union_subset_union_left _ hss).trans hs⟩
  obtain ⟨S, hS⟩ := start
  obtain ⟨_, ⟨SU, SV, h, rfl⟩, hs⟩ := this S hS
  exact ⟨_, h.oU.union h.oV, subset_union_right.trans hs, h.ext⟩

end

private theorem aspunion_loop {K X : Type} [TopologicalSpace K] [TopologicalSpace X]
    {f g : K → X} (h : f = g) (hf : Continuous f) (hg : Continuous g) {x : K} (c : Path x x)
    (hc : (c.map hf).Homotopic (Path.refl (f x))) : (c.map hg).Homotopic (Path.refl (g x)) := by
  subst h
  exact hc

/-- a component of the preimage of an open piece in a simply connected covering space -/
private theorem aspunion_piece {X E A : Type} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace A] [SimplyConnectedSpace E] [LocallyPathConnectedSpace X] {q : E → X}
    (hq : IsCoveringMap q) {a : A → X} (ha : IsOpenEmbedding a) (pa : Pi1Inj a) (hA : Asph A)
    {D : Set E} (hD : D ⊆ q ⁻¹' range a) (hDo : IsOpen D) (hDc : IsOpen ((q ⁻¹' range a) \ D))
    (hDn : IsConnected D) : AEc D := by
  have := hq.locallyPathConnectedSpace
  let Y : Set E := q ⁻¹' range a
  have hY : IsOpen Y := ha.isOpen_range.preimage hq.continuous
  have := hY.locallyPathConnectedSpace
  let e : range a ≃ₜ A := ha.toIsEmbedding.toHomeomorph.symm
  let r : Y → A := e ∘ (range a).restrictPreimage q
  have hr : IsCoveringMap r := (hq.restrictPreimage (range a)).homeomorph_comp e
  have har (y : Y) : a (r y) = q y := by
    have : a (r y) = (e.symm (r y) : X) := rfl
    rw [this]
    simp [r]
  obtain ⟨u, hu⟩ := hDn.nonempty
  let u' : Y := ⟨u, hD hu⟩
  let K : Set Y := connectedComponent u'
  have hK : ((↑) : Y → E) '' K = D := by
    apply subset_antisymm
    · refine (isPreconnected_connectedComponent.image _
        continuous_subtype_val.continuousOn).subset_left_of_subset_union hDo hDc
          disjoint_sdiff_right ?_ ⟨u, ⟨u', mem_connectedComponent, rfl⟩, hu⟩
      rintro _ ⟨z, -, rfl⟩
      by_cases hz : (z : E) ∈ D
      exacts [Or.inl hz, Or.inr ⟨z.2, hz⟩]
    · have h1 : IsPreconnected (((↑) : Y → E) ⁻¹' D) := by
        rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
          inter_eq_right.2 hD]
        exact hDn.isPreconnected
      intro z hz
      exact ⟨⟨z, hD hz⟩, h1.subset_connectedComponent (x := u') hu hz, rfl⟩
  have hp : IsCoveringMap (K.domRestrict r) := hr.domRestrict_connectedComponent u'
  have hKo : IsOpen K := isOpen_connectedComponent
  have := hKo.locallyPathConnectedSpace
  have hcs : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hpc : PathConnectedSpace K := PathConnectedSpace.of_locallyPathConnectedSpace
  have hs : SimplyConnectedSpace K := by
    refine simply_connected_iff_loops_nullhomotopic.2 ⟨hpc, fun x c ↦ ?_⟩
    refine Pi1Inj.covering hp hp.continuous x c (pa ha.continuous _ _ ?_)
    let j : C(K, E) := ⟨fun x ↦ x.1.1, by fun_prop⟩
    have hc : (c.map j.continuous).Homotopic (Path.refl (j x)) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have hc' := hc.map (⟨q, hq.continuous⟩ : C(E, X))
    exact aspunion_loop (funext fun y : K ↦ (har y.1).symm) (hq.continuous.comp j.continuous)
      (ha.continuous.comp hp.continuous) c hc'
  exact AEc.homeo ((IsEmbedding.subtypeVal.homeomorphImage K).trans (Homeomorph.setCongr hK))
    (hA K _ hp hs)

/-- **Gluing aspherical spaces.** All three spaces may be disconnected. -/
private theorem asph_union {X A B W : Type} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace W] [NormalSpace X] [LocallyPathConnectedSpace X]
    (a : A → X) (b : B → X) (i : W → A) (j : W → B)
    (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) (hi : IsOpenEmbedding i)
    (_hj : IsOpenEmbedding j) (hij : ∀ w, a (i w) = b (j w)) (hc : range a ∪ range b = univ)
    (hW : range a ∩ range b ⊆ range (a ∘ i)) (pa : Pi1Inj a) (pb : Pi1Inj b)
    (pi : Pi1Inj (a ∘ i)) (hA : Asph A) (hB : Asph B) (hWa : Asph W) : Asph X := by
  intro E _ q hq _
  have := hq.locallyPathConnectedSpace
  have hW' : range (a ∘ i) = range a ∩ range b := by
    refine subset_antisymm ?_ hW
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨i w, rfl⟩, ⟨j w, (hij w).symm⟩⟩
  obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed hb.isOpen_range.isClosed_compl
    ha.isOpen_range.isClosed_compl (by
      rw [disjoint_compl_left_iff_subset, compl_subset_iff_union]; exact hc)
  refine aspunion_tree (U := q ⁻¹' range a) (V := q ⁻¹' range b) (f.comp ⟨q, hq.continuous⟩)
    (fun x hx ↦ h0 hx) (fun x hx ↦ h1 hx) (ha.isOpen_range.preimage hq.continuous)
    (hb.isOpen_range.preimage hq.continuous) (by rw [← preimage_union, hc, preimage_univ])
    (fun T h1 h2 h3 h4 ↦ aspunion_piece hq ha pa hA h1 h2 h3 h4)
    (fun T h1 h2 h3 h4 ↦ aspunion_piece hq hb pb hB h1 h2 h3 h4) ?_
  rw [← preimage_inter, ← hW']
  exact fun T h1 h2 h3 h4 ↦ aspunion_piece hq (ha.comp hi) pi hWa h1 h2 h3 h4

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! The pieces are second countable, path connected manifolds. -/
noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

/-- being a topological `n`-manifold (local Euclidean charts only) -/
private def Mfd (n : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X)

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}

/-- it is enough to give one chart around each point -/
private theorem mfdA_mk (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)),
    x ∈ e.source) : Mfd n X := by
  choose e he using h
  exact ⟨{ atlas := range e
           chartAt := e
           mem_chart_source := he
           chart_mem_atlas := fun x ↦ ⟨x, rfl⟩ }⟩

private theorem mfdA_chart (h : Mfd n X) (x : X) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source := by
  obtain ⟨c⟩ := h
  exact ⟨chartAt _ x, mem_chart_source _ x⟩

/-- pull a chart back along an open partial homeomorphism -/
private theorem mfdA_pull (h : Mfd n Y) (e : OpenPartialHomeomorph X Y) {x : X}
    (hx : x ∈ e.source) :
    ∃ c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ c.source := by
  obtain ⟨c, hc⟩ := mfdA_chart h (e x)
  exact ⟨e.trans c, by simpa using And.intro hx hc⟩

private theorem Mfd.locPath (h : Mfd n X) : LocallyPathConnectedSpace X := by
  obtain ⟨c⟩ := h
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) X

private theorem Mfd.semi (h : Mfd n X) : SemilocallySimplyConnectedSpace X := by
  obtain ⟨c⟩ := h
  exact ChartedSpace.semilocallySimplyConnectedSpace (EuclideanSpace ℝ (Fin n)) X

private theorem Mfd.homeo (e : X ≃ₜ Y) (h : Mfd n X) : Mfd n Y :=
  mfdA_mk fun y ↦ mfdA_pull h e.symm.toOpenPartialHomeomorph (x := y) (mem_univ y)

private theorem Mfd.prod (hX : Mfd m X) (hY : Mfd n Y) : Mfd (m + n) (X × Y) := by
  refine mfdA_mk fun p ↦ ?_
  obtain ⟨c, hc⟩ := mfdA_chart hX p.1
  obtain ⟨d, hd⟩ := mfdA_chart hY p.2
  have : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    Prod.continuousSMul
  let L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (m + n)) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨(c.prod d).trans L.toHomeomorph.toOpenPartialHomeomorph,
    by simpa using And.intro hc hd⟩

/-- the image of a manifold under a local homeomorphism -/
private theorem mfdA_image {f : X → Y} (hf : IsLocalHomeomorph f) (h : Mfd n X) (x : X) :
    ∃ c : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)), f x ∈ c.source := by
  obtain ⟨e, hx, rfl⟩ := hf x
  exact mfdA_pull h e.symm (e.map_source hx)

/-- open pieces covering `Y` -/
private theorem Mfd.of_cover {ι : Type} {Xs : ι → Type} [∀ i, TopologicalSpace (Xs i)]
    (f : ∀ i, Xs i → Y) (hf : ∀ i, IsOpenEmbedding (f i)) (hc : ∀ y, ∃ i x, f i x = y)
    (h : ∀ i, Mfd n (Xs i)) : Mfd n Y := by
  refine mfdA_mk fun y ↦ ?_
  obtain ⟨i, x, rfl⟩ := hc y
  exact mfdA_image (hf i).isLocalHomeomorph (h i) x

private theorem Mfd.of_isOpenEmbedding {f : X → Y} (hf : IsOpenEmbedding f) (h : Mfd n Y)
    : Mfd n X := by
  refine mfdA_mk fun x ↦ ?_
  have : Nonempty X := ⟨x⟩
  exact mfdA_pull h (hf.toOpenPartialHomeomorph f) (x := x) (by simp)

private theorem mfdA_lin {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (h : Module.finrank ℝ V = n) : Mfd n V := by
  let L : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [h])
  exact mfdA_mk fun x ↦ ⟨L.toHomeomorph.toOpenPartialHomeomorph, mem_univ x⟩

private theorem Mfd.real : Mfd 1 ℝ := mfdA_lin (by simp)
private theorem Mfd.complex : Mfd 2 ℂ := mfdA_lin Complex.finrank_real_complex

/-- the image of a surjective local homeomorphism -/
private theorem mfdA_surj {f : X → Y} (hf : IsLocalHomeomorph f) (hs : Surjective f)
    (h : Mfd n X) : Mfd n Y := by
  refine mfdA_mk fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hs y
  exact mfdA_image hf h x

private theorem Mfd.circle : Mfd 1 S1 :=
  mfdA_surj (AddCircle.isLocalHomeomorph_coe (1 : ℝ)) QuotientAddGroup.mk_surjective Mfd.real

private theorem mfdA_glue {A B W : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace W] (g : GlueData A B W) (hA : Mfd n A) (hB : Mfd n B) :
    Mfd n g.Space := by
  refine mfdA_mk fun x ↦ ?_
  rcases g.cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact mfdA_image g.isOpenEmbedding_inl.isLocalHomeomorph hA a
  · exact mfdA_image g.isOpenEmbedding_inr.isLocalHomeomorph hB b

private theorem mfdA_sub {p : X → Prop} (hp : IsOpen {x | p x}) (h : Mfd n X) :
    Mfd n {x // p x} := .of_isOpenEmbedding hp.isOpenEmbedding_subtypeVal h

private theorem mfdA_bool (h : Mfd n X) : Mfd n (X × Bool) := by
  refine .of_cover (Xs := fun _ : Bool ↦ X) (fun b x ↦ (x, b)) (fun b ↦ ?_)
    (fun y ↦ ⟨y.2, y.1, rfl⟩) fun _ ↦ h
  refine .of_continuous_injective_isOpenMap (by fun_prop) (fun x y hxy ↦ congrArg Prod.fst hxy)
    fun s hs ↦ ?_
  have : (fun x : X ↦ (x, b)) '' s = s ×ˢ {b} := by
    ext ⟨x, c⟩; simp [eq_comm]
  rw [this]
  exact hs.prod (isOpen_discrete _)
end

/-! ### the pieces are manifolds -/

private theorem mfd_F : Mfd 2 F := mfdA_sub isOpen_ne (Mfd.circle.prod Mfd.circle)
private theorem mfd_P : Mfd 2 P := mfdA_sub (isOpen_ne.inter isOpen_ne) Mfd.complex
private theorem mfdA_Cs : Mfd 2 Cs := mfdA_sub isOpen_ne Mfd.complex
private theorem mfd_Sg : Mfd 2 Sg := mfdA_glue sg (mfdA_bool mfd_F) (Mfd.circle.prod Mfd.real)

private theorem mfdA_cover : IsCoveringMap (Topology.MappingTorus.projection AF) :=
  (Topology.MappingTorus.cyclic_cover AF).1

private theorem mfd_E : Mfd 3 E :=
  mfdA_surj mfdA_cover.isLocalHomeomorph E_surjective (Mfd.real.prod mfd_F)
private theorem mfd_K (ε : Bool) : Mfd 3 (K ε) :=
  mfdA_glue (kg ε) (mfd_F.prod Mfd.real) (Mfd.circle.prod mfdA_Cs)
private theorem mfd_H (ε : Bool) : Mfd 3 (H ε) := mfdA_glue (hg ε) (mfd_K ε) mfd_E
private theorem mfdA_VM : Mfd 4 VM := by
  let f : ∀ j : Fin 3, H (eps j) × S1 → VM := fun j y ↦ ⟨j, y⟩
  exact .of_cover f (fun j ↦ .sigmaMk (σ := fun j : Fin 3 ↦ H (eps j) × S1) (i := j))
    (fun ⟨j, y⟩ ↦ ⟨j, y, rfl⟩) fun j ↦ (mfd_H (eps j)).prod Mfd.circle
private theorem mfd_M : Mfd 4 M := mfdA_glue mg (mfd_Sg.prod mfd_P) mfdA_VM

/-! ### second countability -/

private instance mfdA_sc_S1 : SecondCountableTopology S1 :=
  QuotientAddGroup.isOpenQuotientMap_mk.secondCountableTopology

private instance sc_Sg : SecondCountableTopology Sg := sg.secondCountable
private instance sc_E : SecondCountableTopology E :=
  IsOpenQuotientMap.secondCountableTopology
    ⟨E_surjective, mfdA_cover.continuous, mfdA_cover.isLocalHomeomorph.isOpenMap⟩
private instance sc_K (ε : Bool) : SecondCountableTopology (K ε) := (kg ε).secondCountable
private instance sc_H (ε : Bool) : SecondCountableTopology (H ε) := (hg ε).secondCountable
private instance sc_M : SecondCountableTopology M := mg.secondCountable

/-! ### path connectedness -/

/-- a union of path connected pieces, all meeting the image of one path connected space -/
private theorem mfdA_pc {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    [PathConnectedSpace B] (b : B → X) (hb : Continuous b)
    (h : ∀ x, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : PathConnectedSpace Z) (f : Z → X),
      Continuous f ∧ x ∈ range f ∧ ∃ z c, f z = b c) : PathConnectedSpace X := by
  obtain ⟨c0⟩ := ‹PathConnectedSpace B›.nonempty
  have key : ∀ x, Joined x (b c0) := by
    intro x
    obtain ⟨Z, _, _, f, hf, ⟨z0, rfl⟩, z, c, hz⟩ := h x
    have h1 : Joined (f z0) (f z) := (PathConnectedSpace.joined z0 z).map hf
    rw [hz] at h1
    exact h1.trans ((PathConnectedSpace.joined c c0).map hb)
  exact ⟨⟨b c0⟩, fun x y ↦ (key x).trans (key y).symm⟩

/-- gluing two path connected spaces -/
private theorem mfdA_pc_glue {A B W : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace W] (g : GlueData A B W) [PathConnectedSpace A] [PathConnectedSpace B]
    (w : W) : PathConnectedSpace g.Space := by
  refine mfdA_pc g.inr g.continuous_inr fun x ↦ ?_
  rcases g.cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨A, _, ‹_›, g.inl, g.continuous_inl, ⟨a, rfl⟩, g.i w, g.j w, g.inl_i w⟩
  · exact ⟨B, _, ‹_›, g.inr, g.continuous_inr, ⟨b, rfl⟩, b, b, rfl⟩

private theorem mfdA_ne_zero {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : (t : S1) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
  have hk' : (k : ℝ) = t := by simpa using hk
  have h1 : (0 : ℤ) < k := by exact_mod_cast hk' ▸ h.1
  have h2 : k < (1 : ℤ) := by exact_mod_cast hk' ▸ h.2
  lia

private theorem mfdA_exists_Ioo {x : S1} (h : x ≠ 0) : ∃ t ∈ Ioo (0 : ℝ) 1, (t : S1) = x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h1 : ((Int.fract t : ℝ) : S1) = (t : S1) := AddCircle.coe_fract t
  refine ⟨Int.fract t, ⟨lt_of_le_of_ne (Int.fract_nonneg t) fun h0 ↦ h ?_, Int.fract_lt_one t⟩, h1⟩
  rw [← h0] at h1
  simpa using h1.symm

private instance pc_F : PathConnectedSpace F := by
  let q : ℝ × ℝ → T2 := fun p ↦ ((p.1 : S1), (p.2 : S1))
  have hq : Continuous q :=
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)
  have h1 : IsPathConnected (q '' (Ioo (0 : ℝ) 1 ×ˢ univ)) :=
    (((convex_Ioo (0 : ℝ) 1).prod convex_univ).isPathConnected
      ⟨(1 / 2, 0), by norm_num⟩).image hq
  have h2 : IsPathConnected (q '' (univ ×ˢ Ioo (0 : ℝ) 1)) :=
    ((convex_univ.prod (convex_Ioo (0 : ℝ) 1)).isPathConnected
      ⟨(0, 1 / 2), by norm_num⟩).image hq
  have h3 := h1.union h2 ⟨q (1 / 2, 1 / 2), ⟨_, by norm_num, rfl⟩, ⟨_, by norm_num, rfl⟩⟩
  refine (isPathConnected_iff_pathConnectedSpace (F := {v : T2 | v ≠ 0})).mp ?_
  convert h3 using 1
  ext ⟨x, y⟩
  constructor
  · intro h
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy ↦ h (by rw [hx, hy]; rfl)
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨t, ht, rfl⟩ := mfdA_exists_Ioo hy
      exact Or.inr ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := mfdA_exists_Ioo hx
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact Or.inl ⟨(s, t), ⟨hs, mem_univ _⟩, rfl⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩) h0
    · exact mfdA_ne_zero hp.1 (congrArg Prod.fst (h.trans h0))
    · exact mfdA_ne_zero hp.2 (congrArg Prod.snd (h.trans h0))

private theorem mfdA_rank : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]; norm_num

private instance pc_P : PathConnectedSpace P := by
  have h := ((Set.toFinite ({1, -1} : Set ℂ)).countable).isPathConnected_compl_of_one_lt_rank
    mfdA_rank
  refine (isPathConnected_iff_pathConnectedSpace (F := {z : ℂ | z ≠ 1 ∧ z ≠ -1})).mp ?_
  convert h using 1
  ext z; simp

private instance mfdA_pc_Cs : PathConnectedSpace Cs :=
  (isPathConnected_iff_pathConnectedSpace (F := {z : ℂ | z ≠ 0})).mp
    (isPathConnected_compl_singleton_of_one_lt_rank mfdA_rank 0)

private instance mfdA_pc_S1 : PathConnectedSpace S1 :=
  QuotientAddGroup.mk_surjective.pathConnectedSpace (AddCircle.continuous_mk' (1 : ℝ))

private instance pc_Sg : PathConnectedSpace Sg := by
  refine mfdA_pc sg.inr sg.continuous_inr fun x ↦ ?_
  rcases sg.cases x with ⟨⟨v, s⟩, rfl⟩ | ⟨b, rfl⟩
  · let w : (S1 × Rp) × Bool := ((0, ⟨1, one_pos⟩), s)
    exact ⟨F, _, pc_F, fun v ↦ sg.inl (v, s), sg.continuous_inl.comp (by fun_prop), ⟨v, rfl⟩,
      po w.1, sg.j w, sg.inl_i w⟩
  · exact ⟨S1 × ℝ, _, inferInstance, sg.inr, sg.continuous_inr, ⟨b, rfl⟩, b, b, rfl⟩

private instance pc_E : PathConnectedSpace E :=
  E_surjective.pathConnectedSpace mfdA_cover.continuous

private instance pc_K (ε : Bool) : PathConnectedSpace (K ε) :=
  mfdA_pc_glue (kg ε) ((0, ⟨1, one_pos⟩), (0 : ℝ))

private instance pc_H (ε : Bool) : PathConnectedSpace (H ε) :=
  mfdA_pc_glue (hg ε) ((0, ⟨(1 : ℂ), one_ne_zero⟩) : S1 × Cs)

private instance pc_M : PathConnectedSpace M := by
  refine mfdA_pc mg.inl mg.continuous_inl fun x ↦ ?_
  rcases mg.cases x with ⟨a, rfl⟩ | ⟨⟨j, y⟩, rfl⟩
  · exact ⟨Sg × P, _, inferInstance, mg.inl, mg.continuous_inl, ⟨a, rfl⟩, a, a, rfl⟩
  · obtain ⟨s⟩ := pc_Sg.nonempty
    let w : WM := ⟨j, (s, ⟨1, one_pos⟩), 0⟩
    exact ⟨H (eps j) × S1, _, inferInstance, fun y ↦ mg.inr ⟨j, y⟩,
      mg.continuous_inr.comp continuous_sigmaMk, ⟨y, rfl⟩,
      (ka (eps j) w.2.1, 0), mg.i w, (mg.inl_i w).symm⟩

/-- Hausdorff second countable manifolds are normal -/
private theorem normal_of_mfd {X : Type} [TopologicalSpace X] {n : ℕ} (h : Mfd n X) [T2Space X]
    [SecondCountableTopology X] : NormalSpace X := by
  obtain ⟨c⟩ := h
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) X
  infer_instance

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Radius function on the torus; the surface `Sg` is compact Hausdorff. -/

noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

/-- a glued space is Hausdorff if continuous functions separate the exceptional pairs -/
private theorem mfdb_t2_of_sep {A B W : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace W] (g : GlueData A B W) [T2Space A] [T2Space B] {Y : Type}
    [TopologicalSpace Y] [T2Space Y]
    (h : ∀ a b, a ∉ range g.i → b ∉ range g.j → ∃ f : g.Space → Y, Continuous f ∧
      f (g.inl a) ≠ f (g.inr b)) : T2Space g.Space := by
  refine g.t2 fun a b ha hb ↦ ?_
  obtain ⟨f, hf, hne⟩ := h a b ha hb
  obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := t2_separation hne
  refine ⟨_, _, hU.preimage (hf.comp g.continuous_inl), hV.preimage (hf.comp g.continuous_inr),
    h1, h2, fun w hw hw' ↦ ?_⟩
  have hw1 : f (g.inl (g.i w)) ∈ U := hw
  rw [g.inl_i] at hw1
  exact Set.disjoint_left.mp h3 hw1 hw'

/-- distance to `0` in the plane, cut off at `1/4` -/
private def mfdbNu (v : T2) : ℝ := min (1 / 4) (Metric.infDist 0 (dsc ⁻¹' {v}))

private theorem mfdb_nu_nonneg (v : T2) : 0 ≤ mfdbNu v := le_min (by norm_num) Metric.infDist_nonneg

private theorem mfdb_nu_le (v : T2) : mfdbNu v ≤ 1 / 4 := min_le_left _ _

private theorem mfdb_dsc_surjective : Surjective dsc := fun v ↦ by
  obtain ⟨z, _, h⟩ := dsc_surj v; exact ⟨z, h⟩

private theorem mfdb_nu_dsc {z : ℂ} (h : ‖z‖ < 1 / 4) : mfdbNu (dsc z) = ‖z‖ := by
  have h1 : Metric.infDist 0 (dsc ⁻¹' {dsc z}) = ‖z‖ := by
    refine le_antisymm ?_ ((Metric.le_infDist ⟨z, rfl⟩).mpr fun w hw ↦ ?_)
    · simpa using Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) (s := dsc ⁻¹' {dsc z})
        (y := z) rfl
    · by_contra hlt
      have hlt' : ‖w‖ < ‖z‖ := by simpa using hlt
      have : w = z := dsc_inj (by linarith) (by linarith) hw
      rw [this] at hlt'; exact lt_irrefl _ hlt'
  rw [mfdbNu, h1]; exact min_eq_right h.le

private theorem mfdb_exists_of_nu_lt {v : T2} (h : mfdbNu v < 1 / 4) :
    ∃ z : ℂ, ‖z‖ < 1 / 4 ∧ dsc z = v := by
  have h1 : Metric.infDist 0 (dsc ⁻¹' {v}) < 1 / 4 := by
    by_contra h2
    exact absurd h (by rw [mfdbNu, min_eq_left (not_lt.mp h2)]; exact lt_irrefl _)
  obtain ⟨z, hz, hz'⟩ := (Metric.infDist_lt_iff (s := dsc ⁻¹' {v})
    (mfdb_dsc_surjective v)).mp h1
  exact ⟨z, by simpa using hz', hz⟩

private theorem mfdb_continuous_nu : Continuous mfdbNu := by
  have hq : IsQuotientMap dsc :=
    isOpenMap_dsc.isQuotientMap continuous_dsc mfdb_dsc_surjective
  refine hq.continuous_iff.mpr ?_
  have : mfdbNu ∘ dsc = fun z ↦ min (1 / 4) (Metric.infDist z (dsc ⁻¹' {0})) := by
    funext z
    have hi : Isometry fun w : ℂ ↦ z - w := Isometry.of_dist_eq fun a b ↦ dist_sub_left z a b
    have h1 : dsc ⁻¹' {dsc z} = (fun w : ℂ ↦ z - w) '' (dsc ⁻¹' {0}) := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, mem_image]
      constructor
      · intro hw
        refine ⟨z - w, ?_, by ring⟩
        have := dsc_add (z - w) w
        rw [sub_add_cancel, hw] at this
        exact right_eq_add.mp this
      · rintro ⟨u, hu, rfl⟩
        have := dsc_add (z - u) u
        rw [sub_add_cancel, hu, add_zero] at this
        exact this.symm
    have h2 := Metric.infDist_image hi (x := z) (t := dsc ⁻¹' {0})
    simp only [comp_apply, mfdbNu, h1]
    rw [← h2, sub_self]
  rw [this]
  exact continuous_const.min (Metric.continuous_infDist_pt _)

private theorem mfdb_nu_zero : mfdbNu 0 = 0 := by
  have := mfdb_nu_dsc (z := 0) (by norm_num)
  rwa [dsc_zero, norm_zero] at this

private theorem mfdb_nu_pos {v : T2} (h : v ≠ 0) : 0 < mfdbNu v := by
  refine lt_of_le_of_ne (mfdb_nu_nonneg v) fun h0 ↦ h ?_
  obtain ⟨z, hz, rfl⟩ := mfdb_exists_of_nu_lt (v := v) (by rw [← h0]; norm_num)
  rw [mfdb_nu_dsc hz] at h0
  rw [norm_eq_zero.mp h0.symm, dsc_zero]

private theorem mfdb_norm_exp (t : ℝ) (z : ℂ) : ‖Complex.exp (t * Complex.I) * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem mfdb_nu_Ah_le (v : T2) : mfdbNu (Ah v) ≤ mfdbNu v := by
  by_cases h : mfdbNu v < 1 / 4
  · obtain ⟨z, hz, rfl⟩ := mfdb_exists_of_nu_lt h
    have h1 : ‖Complex.exp (Real.pi / 3 * Complex.I) * z‖ = ‖z‖ := by
      have := mfdb_norm_exp (Real.pi / 3) z
      push_cast at this; exact this
    rw [Ah_dsc, mfdb_nu_dsc hz, mfdb_nu_dsc (by rw [h1]; exact hz), h1]
  · exact (mfdb_nu_le _).trans (not_lt.mp h)

private theorem mfdb_Ah_six (v : T2) : Ah (Ah (Ah (Ah (Ah (Ah v))))) = v := by
  rcases v with ⟨a, b⟩
  have h (a b : S1) : Ah (a, b) = (-b, a + b) := rfl
  simp only [h]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> abel

private theorem mfdb_nu_Ah (v : T2) : mfdbNu (Ah v) = mfdbNu v := by
  refine le_antisymm (mfdb_nu_Ah_le v) ?_
  conv_lhs => rw [← mfdb_Ah_six v]
  iterate 4 refine (mfdb_nu_Ah_le _).trans ?_
  exact mfdb_nu_Ah_le _

private theorem mfdb_nu_pt (φ : S1) {X : ℝ} (h : 0 ≤ X) : mfdbNu (pt φ X) = rr X := by
  have h1 := norm_rr_ee h φ
  rw [pt, mfdb_nu_dsc (by rw [h1]; exact (rr_lt h).2), h1]

private theorem mfdb_exists_po {v : F} (h : mfdbNu v < 1 / 4) : ∃ (φ : S1) (X : Rp), po (φ, X) =
    v := by
  obtain ⟨z, hz, hv⟩ := mfdb_exists_of_nu_lt h
  have : v ∈ range po := by rw [range_po]; exact ⟨z, hz, hv⟩
  obtain ⟨⟨φ, X⟩, h⟩ := this
  exact ⟨φ, X, h⟩

private theorem mfdb_nu_po (φ : S1) (X : Rp) : mfdbNu (po (φ, X) : T2) = rr X := mfdb_nu_pt φ X.2.le

private theorem mfdb_nu_eq {v : F} (h : v ∉ range po) : mfdbNu v = 1 / 4 := by
  refine le_antisymm (mfdb_nu_le _) (not_lt.mp fun h1 ↦ h ?_)
  obtain ⟨φ, X, h⟩ := mfdb_exists_po h1
  exact ⟨_, h⟩

private theorem mfdb_rr_eq {X : ℝ} (h : 0 ≤ X) : 1 - 4 * rr X = 1 / (1 + X) := by
  rw [rr]; field_simp; ring

/-- compact pieces of the punctured torus -/
private theorem mfdb_compact_F {c : ℝ} (hc : 0 < c) : IsCompact {v : F | c ≤ mfdbNu v} := by
  rw [Subtype.isCompact_iff]
  have : Subtype.val '' {v : F | c ≤ mfdbNu v} = {v : T2 | c ≤ mfdbNu v} := by
    ext v; constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hv
      refine ⟨⟨v, ?_⟩, hv, rfl⟩
      rintro rfl
      have hv' : c ≤ mfdbNu 0 := hv
      rw [mfdb_nu_zero] at hv'; linarith
  rw [this]
  exact (isClosed_le continuous_const mfdb_continuous_nu).isCompact

private instance t2_Sg : T2Space Sg := by
  refine mfdb_t2_of_sep sg (Y := T2) ?_
  rintro ⟨v, s⟩ ⟨φ, r⟩ - hb
  have hr : r = 0 := by
    by_contra hr
    refine hb ?_
    rcases lt_or_gt_of_ne hr with h | h
    · refine ⟨((φ, ⟨-r, by linarith⟩), false), ?_⟩
      change ((φ, if false then _ else - (-r)) : S1 × ℝ) = _
      simp
    · exact ⟨((φ, ⟨r, h⟩), true), rfl⟩
  subst hr
  have h0 : pt φ 0 = 0 := by simp [pt, rr, dsc_zero]
  cases s
  · refine ⟨pin', continuous_pin', ?_⟩
    change (v : T2) ≠ pt φ (max (-0) 0)
    simpa [h0] using v.2
  · refine ⟨pin, continuous_pin, ?_⟩
    change (v : T2) ≠ pt φ (max 0 0)
    simpa [h0] using v.2

private theorem mfdb_compact_Sg : CompactSpace Sg := by
  have h1 : IsCompact (sg.inl '' ({v : F | 1 / 8 ≤ mfdbNu v} ×ˢ (univ : Set Bool))) :=
    ((mfdb_compact_F (by norm_num)).prod isCompact_univ).image sg.continuous_inl
  have h2 : IsCompact (sg.inr '' ((univ : Set S1) ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_univ.prod isCompact_Icc).image sg.continuous_inr
  refine ⟨(h1.union h2).of_isClosed_subset isClosed_univ fun x _ ↦ ?_⟩
  have key (φ : S1) (r : ℝ) (hr : 1 < |r|) : ∃ s v, sg.inl (v, s) = sg.inr (φ, r) ∧
      1 / 8 ≤ mfdbNu (v : F) := by
    have h8 (X : ℝ) (hX : 1 < X) : 1 / 8 ≤ rr X := by
      rw [rr, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    rcases lt_abs.mp hr with h | h
    · refine ⟨true, po (φ, ⟨r, by linarith⟩), sg.inl_i ((φ, ⟨r, by linarith⟩), true), ?_⟩
      rw [mfdb_nu_po]; exact h8 _ h
    · refine ⟨false, po (φ, ⟨-r, by linarith⟩),
        (sg.inl_i ((φ, ⟨-r, by linarith⟩), false)).trans ?_, ?_⟩
      · change sg.inr (φ, if false then _ else - (-r)) = _
        simp
      · rw [mfdb_nu_po]; exact h8 _ h
  have hinr (φ : S1) (r : ℝ) : sg.inr (φ, r) ∈
      sg.inl '' ({v : F | 1 / 8 ≤ mfdbNu v} ×ˢ (univ : Set Bool)) ∪
      sg.inr '' ((univ : Set S1) ×ˢ Icc (-1 : ℝ) 1) := by
    by_cases hr : 1 < |r|
    · obtain ⟨s, v, h, h'⟩ := key φ r hr
      exact Or.inl ⟨(v, s), ⟨h', mem_univ _⟩, h⟩
    · exact Or.inr ⟨(φ, r), ⟨mem_univ _, abs_le.mp (not_lt.mp hr)⟩, rfl⟩
  rcases sg.cases x with ⟨⟨v, s⟩, rfl⟩ | ⟨⟨φ, r⟩, rfl⟩
  · by_cases hv : 1 / 8 ≤ mfdbNu v
    · exact Or.inl ⟨(v, s), ⟨hv, mem_univ _⟩, rfl⟩
    · obtain ⟨φ, X, rfl⟩ := mfdb_exists_po (v := v) (by linarith)
      have : sg.inl (po (φ, X), s) = sg.inr (sgj ((φ, X), s)) := sg.inl_i ((φ, X), s)
      rw [this]; exact hinr _ _
  · exact hinr φ r

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! The trefoil exterior `E` is Hausdorff; the radius and height functions on it. -/

noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere
open Topology.MappingTorus

/-- the projection of the infinite cyclic cover of `E` -/
private def mfdbPr (p : ℝ × F) : E := Topology.MappingTorus.projection AF p

private theorem mfdb_continuous_pr : Continuous mfdbPr :=
    (Topology.MappingTorus.projection AF).continuous

private theorem mfdb_exists_pr (y : E) : ∃ t : ℝ, ∃ v : F, 0 ≤ t ∧ t ≤ 1 ∧ mfdbPr (t, v) = y := by
  obtain ⟨⟨t, v⟩, h⟩ := (cylinder_presentation AF).1.surjective y
  exact ⟨t, v, t.2.1, t.2.2, h⟩

private theorem mfdb_pr_surjective : Surjective mfdbPr := fun y ↦ by
  obtain ⟨t, v, _, _, h⟩ := mfdb_exists_pr y; exact ⟨_, h⟩

private theorem mfdb_isQuotientMap_pr : IsQuotientMap mfdbPr :=
  (cyclic_cover AF).1.isLocalHomeomorph.isOpenMap.isQuotientMap mfdb_continuous_pr
    mfdb_pr_surjective

private instance t2_E : T2Space E := by
  refine ⟨fun x y hxy ↦ ?_⟩
  by_cases h : phase AF x = phase AF y
  · obtain ⟨r, hr⟩ : ∃ r, phase AF x ∈ arc r := by
      have := (open_arcs).2 ▸ mem_univ (phase AF x)
      exact mem_iUnion.mp this
    have : T2Space (phase AF ⁻¹' arc r) := (chart AF r).t2Space
    have ho : IsOpen (phase AF ⁻¹' arc r) := (open_arcs.1 r).preimage (phase AF).continuous
    obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := t2_separation
      (x := (⟨x, hr⟩ : phase AF ⁻¹' arc r)) (y := ⟨y, by rw [mem_preimage, ← h]; exact hr⟩)
      (fun e ↦ hxy (congrArg Subtype.val e))
    exact ⟨_, _, ho.isOpenEmbedding_subtypeVal.isOpenMap _ hU,
      ho.isOpenEmbedding_subtypeVal.isOpenMap _ hV, mem_image_of_mem _ h1, mem_image_of_mem _ h2,
      (disjoint_image_iff Subtype.val_injective).mpr h3⟩
  · obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := t2_separation h
    exact ⟨_, _, hU.preimage (phase AF).continuous, hV.preimage (phase AF).continuous, h1, h2,
      h3.preimage _⟩

private theorem mfdb_nu_AF (v : F) : mfdbNu (AF v) = mfdbNu v := mfdb_nu_Ah v

private theorem mfdb_nu_AF_zpow (k : ℤ) (v : F) : mfdbNu ((AF ^ k) v) = mfdbNu v := by
  induction k using Int.induction_on generalizing v with
  | zero => rfl
  | succ n ih => rw [zpow_add_one]; exact (ih _).trans (mfdb_nu_AF v)
  | pred n ih =>
    rw [zpow_sub_one]
    refine (ih _).trans ?_
    have := mfdb_nu_AF (AF⁻¹ v)
    refine this.symm.trans ?_
    exact congrArg (fun w : F ↦ mfdbNu w) (AF.apply_symm_apply v)

/-- radius function on `E`, with values in `(0,1]` -/
private def mfdbR (y : E) : ℝ := 4 * mfdbNu (surjInv mfdb_pr_surjective y).2

private theorem mfdb_R_pr (t : ℝ) (v : F) : mfdbR (mfdbPr (t, v)) = 4 * mfdbNu v := by
  have h := surjInv_eq mfdb_pr_surjective (mfdbPr (t, v))
  obtain ⟨k, hk⟩ := ((cyclic_cover AF).2 (t, v) _).mp h
  rw [mfdbR, hk]
  exact congrArg (4 * ·) (mfdb_nu_AF_zpow k v)

private theorem mfdb_continuous_R : Continuous mfdbR := by
  refine mfdb_isQuotientMap_pr.continuous_iff.mpr ?_
  have : mfdbR ∘ mfdbPr = fun p ↦ 4 * mfdbNu p.2 := by
    funext ⟨t, v⟩; exact mfdb_R_pr t v
  rw [this]
  exact continuous_const.mul (mfdb_continuous_nu.comp (continuous_subtype_val.comp continuous_snd))

private theorem mfdb_R_pos (y : E) : 0 < mfdbR y := by
  obtain ⟨⟨t, v⟩, rfl⟩ := mfdb_pr_surjective y
  rw [mfdb_R_pr]; have := mfdb_nu_pos v.2; positivity

private theorem mfdb_exp_eq (t : ℝ) : Complex.exp (Real.pi * t / 3 * Complex.I) =
    Complex.exp ((Real.pi * t / 3 : ℝ) * Complex.I) := by push_cast; rfl

private theorem mfdb_cu_coe (t : ℝ) (w : Cs) : cu ((t : S1), w) = mfdbPr (t,
    ⟨dsc (Complex.exp (Real.pi * t / 3 * Complex.I) * om w), om_ne w t⟩) :=
  (cu0_periodic w).lift_coe t

private theorem mfdb_R_cu (p : S1 × Cs) : mfdbR (cu p) = 1 / (1 + ‖(p.2 : ℂ)‖) := by
  obtain ⟨φ, w⟩ := p
  induction φ using QuotientAddGroup.induction_on with
  | H t =>
    have h : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr w.2
    have h1 : ‖Complex.exp (Real.pi * t / 3 * Complex.I) * om w‖ = 1 / (4 * (1 + ‖(w : ℂ)‖)) := by
      rw [mfdb_exp_eq, mfdb_norm_exp, dp1_norm_om]
    have h2 : 1 / (4 * (1 + ‖(w : ℂ)‖)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    refine (congrArg mfdbR (mfdb_cu_coe t w)).trans ?_
    rw [mfdb_R_pr]
    dsimp only
    rw [mfdb_nu_dsc (by rw [h1]; exact h2), h1]
    field_simp

/-- `om` is onto the punctured disc -/
private theorem mfdb_exists_om {u : ℂ} (h0 : u ≠ 0) (h : ‖u‖ < 1 / 4) : ∃ w : Cs, om w = u := by
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr h0
  set c : ℝ := (1 / (4 * ‖u‖) - 1) / ‖u‖ with hc
  have hc0 : 0 < c := by
    refine div_pos (sub_pos.mpr ?_) hu
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hn : ‖(c : ℂ) * u‖ = 1 / (4 * ‖u‖) - 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le, hc]; field_simp
  refine ⟨⟨c * u, mul_ne_zero (by exact_mod_cast hc0.ne') h0⟩, ?_⟩
  have h1 : 4 * ‖(c : ℂ) * u‖ * (1 + ‖(c : ℂ) * u‖) = c := by
    rw [hn, hc]; field_simp; ring
  have h2 : (4 * (‖(c : ℂ) * u‖ : ℂ) * (1 + (‖(c : ℂ) * u‖ : ℂ))) = (c : ℂ) := by
    exact_mod_cast congrArg (fun x : ℝ ↦ (x : ℂ)) h1
  change (c : ℂ) * u / (4 * (‖(c : ℂ) * u‖ : ℂ) * (1 + (‖(c : ℂ) * u‖ : ℂ))) = u
  rw [h2]
  exact mul_div_cancel_left₀ u (by exact_mod_cast hc0.ne')

private theorem mfdb_exists_cu {y : E} (h : mfdbR y < 1) : ∃ p, cu p = y := by
  obtain ⟨⟨t, v⟩, rfl⟩ := mfdb_pr_surjective y
  rw [mfdb_R_pr] at h
  obtain ⟨z, hz, hv⟩ := mfdb_exists_of_nu_lt (v := (v : T2)) (by linarith)
  have hz0 : z ≠ 0 := by rintro rfl; exact v.2 (by rw [← hv, dsc_zero])
  set e := Complex.exp (Real.pi * t / 3 * Complex.I) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hn : ‖e⁻¹ * z‖ = ‖z‖ := by
    rw [norm_mul, norm_inv, he, mfdb_exp_eq, Complex.norm_exp_ofReal_mul_I]; simp
  obtain ⟨w, hw⟩ := mfdb_exists_om (mul_ne_zero (inv_ne_zero he0) hz0) (by rw [hn]; exact hz)
  refine ⟨((t : S1), w), (mfdb_cu_coe t w).trans ?_⟩
  congr 2
  apply Subtype.ext
  change dsc (e * om w) = v
  rw [hw, mul_inv_cancel_left₀ he0, hv]

private theorem mfdb_compact_E {c : ℝ} (hc : 0 < c) : IsCompact {y : E | c ≤ mfdbR y} := by
  have h : IsCompact (mfdbPr '' (Icc (0 : ℝ) 1 ×ˢ {v : F | c / 4 ≤ mfdbNu v})) :=
    (isCompact_Icc.prod (mfdb_compact_F (by positivity))).image mfdb_continuous_pr
  refine h.of_isClosed_subset (isClosed_le continuous_const mfdb_continuous_R) fun y hy ↦ ?_
  obtain ⟨t, v, h0, h1, rfl⟩ := mfdb_exists_pr y
  have hy' : c ≤ mfdbR (mfdbPr (t, v)) := hy
  rw [mfdb_R_pr] at hy'
  exact ⟨(t, v), ⟨⟨h0, h1⟩, by change c / 4 ≤ _; linarith⟩, rfl⟩

/-- `|Im √w|` -/
private def mfdbIm (w : ℂ) : ℝ := √((‖w‖ - w.re) / 2)

private theorem mfdb_continuous_Im : Continuous mfdbIm := by
  unfold mfdbIm; fun_prop

private theorem mfdb_Im_nonneg (w : ℂ) : 0 ≤ mfdbIm w := Real.sqrt_nonneg _

private theorem mfdb_Im_le (w : ℂ) : mfdbIm w ≤ √‖w‖ := by
  refine Real.sqrt_le_sqrt ?_
  have := (abs_le.mp (Complex.abs_re_le_norm w)).1
  linarith

private theorem mfdb_norm_zz_sq (X h : ℝ) : ‖zz X h ^ 2‖ = X ^ 2 + h ^ 2 := by
  rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]; simp [zz]; ring

private theorem mfdb_Im_zz_sq (X h : ℝ) : mfdbIm (zz X h ^ 2) = |h| := by
  have : (zz X h ^ 2).re = X ^ 2 - h ^ 2 := by simp [zz, sq, Complex.mul_re]
  rw [mfdbIm, mfdb_norm_zz_sq, this, ← Real.sqrt_sq_eq_abs]
  congr 1; ring

/-- the height function on `E` -/
private def mfdbhE : E → ℝ := Function.extend cu (fun p ↦ mfdbIm p.2) 0

private theorem mfdb_hE_cu (p : S1 × Cs) : mfdbhE (cu p) = mfdbIm p.2 :=
  isOpenEmbedding_cu.injective.extend_apply _ _ p

private theorem mfdb_hE_le (y : E) : mfdbhE y ≤ √(1 / mfdbR y - 1) := by
  by_cases h : ∃ p, cu p = y
  · obtain ⟨p, rfl⟩ := h
    rw [mfdb_hE_cu, mfdb_R_cu, one_div_one_div, add_sub_cancel_left]
    exact mfdb_Im_le _
  · rw [mfdbhE, Function.extend_apply' _ _ _ h]; exact Real.sqrt_nonneg _

private theorem mfdb_hE_nonneg (y : E) : 0 ≤ mfdbhE y := by
  by_cases h : ∃ p, cu p = y
  · obtain ⟨p, rfl⟩ := h
    rw [mfdb_hE_cu]; exact mfdb_Im_nonneg _
  · rw [mfdbhE, Function.extend_apply' _ _ _ h]; exact le_rfl

private theorem mfdb_R_le (y : E) : mfdbR y ≤ 1 := by
  obtain ⟨⟨t, v⟩, rfl⟩ := mfdb_pr_surjective y
  rw [mfdb_R_pr]; have := mfdb_nu_le v; linarith

private theorem mfdb_continuous_hE : Continuous mfdbhE := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  by_cases h : ∃ p, cu p = y
  · obtain ⟨p, rfl⟩ := h
    refine (isOpenEmbedding_cu.continuousAt_iff (x := p)).mp ?_
    have : mfdbhE ∘ cu = fun p : S1 × Cs ↦ mfdbIm p.2 := funext mfdb_hE_cu
    rw [this]
    exact (mfdb_continuous_Im.comp (continuous_subtype_val.comp continuous_snd)).continuousAt
  · have h1 : mfdbR y = 1 := by
      refine le_antisymm (mfdb_R_le y) (not_lt.mp fun h1 ↦ h (mfdb_exists_cu h1))
    have h0 : mfdbhE y = 0 := Function.extend_apply' _ _ _ h
    have hc : Continuous fun y ↦ √(1 / mfdbR y - 1) :=
      ((continuous_const.div mfdb_continuous_R fun y ↦ (mfdb_R_pos y).ne').sub
        continuous_const).sqrt
    have ht := hc.tendsto y
    simp only [h1, div_one, sub_self, Real.sqrt_zero] at ht
    rw [ContinuousAt, h0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht mfdb_hE_nonneg
      mfdb_hE_le

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! The pieces `K` and `H` are Hausdorff; the height function on `H`. -/

noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

/-- radius function on the tube `F × J` -/
private def mfdbRF (p : F × J) : ℝ :=
  (1 - 4 * mfdbNu p.1) ^ 2 / ((1 - 4 * mfdbNu p.1) ^ 2 * (1 + p.2 ^ 2) + 16 * mfdbNu p.1 ^ 2)

private theorem mfdb_continuous_nuF : Continuous fun p : F × J ↦ mfdbNu (p.1 : T2) :=
  mfdb_continuous_nu.comp (continuous_subtype_val.comp continuous_fst)

private theorem mfdb_continuous_RF : Continuous mfdbRF := by
  have h1 := mfdb_continuous_nuF
  have h2 : Continuous fun p : F × J ↦ (p.2 : ℝ) := continuous_snd
  refine ((continuous_const.sub (continuous_const.mul h1)).pow 2).div
    ((((continuous_const.sub (continuous_const.mul h1)).pow 2).mul
      (continuous_const.add (h2.pow 2))).add (continuous_const.mul (h1.pow 2))) fun p ↦ ?_
  have := mfdb_nu_pos p.1.2
  positivity

private theorem mfdb_RF_po (φ : S1) (X : Rp) (h : J) :
    mfdbRF (po (φ, X), h) = 1 / (1 + ((X : ℝ) ^ 2 + (h : ℝ) ^ 2)) := by
  have hX : 0 < (X : ℝ) := X.2
  have h1 : (4 : ℝ) * mfdbNu (po (φ, X)) = X / (1 + X) := by
    rw [mfdb_nu_po, rr]; field_simp
  have h2 : (16 : ℝ) * mfdbNu (po (φ, X)) ^ 2 = (X / (1 + X)) ^ 2 := by rw [← h1]; ring
  have h3 : (1 : ℝ) - X / (1 + X) = 1 / (1 + X) := by field_simp; ring
  change _ / _ = _
  dsimp only
  rw [h2, h1, h3]
  field_simp
  ring

variable (ε : Bool)

/-- radius function on `K` -/
private def mfdbRK : K ε → ℝ := (kg ε).desc mfdbRF (fun p ↦ 1 / (1 + ‖(p.2 : ℂ)‖)) (by
  rintro ⟨⟨φ, X⟩, h⟩
  change mfdbRF (po (φ, X), h) = 1 / (1 + ‖zz X h ^ 2‖)
  rw [mfdb_RF_po, mfdb_norm_zz_sq])

private theorem mfdb_continuous_RK : Continuous (mfdbRK ε) := by
  refine (kg ε).continuous_desc _ _ _ mfdb_continuous_RF ?_
  refine continuous_const.div (continuous_const.add
    (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))) fun p ↦ ?_
  exact (add_pos_of_pos_of_nonneg one_pos (norm_nonneg (p.2 : ℂ))).ne'

private theorem mfdb_RK_inl {v : F} (hv : v ∉ range po) (h : J) : mfdbRK ε ((kg ε).inl (v, h)) =
    0 := by
  change mfdbRF (v, h) = 0
  have := mfdb_nu_eq hv
  simp [mfdbRF, this]

private instance t2_K (ε : Bool) : T2Space (K ε) := by
  refine mfdb_t2_of_sep (kg ε) (Y := ℝ) ?_
  rintro ⟨v, h⟩ b ha -
  refine ⟨mfdbRK ε, mfdb_continuous_RK ε, ?_⟩
  rw [mfdb_RK_inl ε (fun ⟨w, hw⟩ ↦ ha ⟨(w, h), Prod.ext hw rfl⟩)]
  change 0 ≠ 1 / (1 + ‖(b.2 : ℂ)‖)
  positivity

/-- radius function on `H` -/
private def mfdbRH : H ε → ℝ := (hg ε).desc (mfdbRK ε) mfdbR fun p ↦ (mfdb_R_cu p).symm

private theorem mfdb_continuous_RH : Continuous (mfdbRH ε) :=
  (hg ε).continuous_desc _ _ _ (mfdb_continuous_RK ε) mfdb_continuous_R

private instance t2_H (ε : Bool) : T2Space (H ε) := by
  refine mfdb_t2_of_sep (hg ε) (Y := ℝ) fun a b ha _ ↦ ?_
  refine ⟨mfdbRH ε, mfdb_continuous_RH ε, ?_⟩
  have hb : mfdbRH ε ((hg ε).inr b) ≠ 0 := (mfdb_R_pos b).ne'
  have ha0 : mfdbRH ε ((hg ε).inl a) = 0 := by
    change mfdbRK ε a = 0
    rcases (kg ε).cases a with ⟨⟨v, h⟩, rfl⟩ | ⟨p, rfl⟩
    · refine mfdb_RK_inl ε (fun ⟨w, hw⟩ ↦ ha ⟨ksj ε (w, h), ?_⟩) h
      subst hw
      exact ((kg ε).inl_i (w, h)).symm
    · exact absurd ⟨p, rfl⟩ ha
  rw [ha0]; exact hb.symm

/-! ### the height function -/

/-- height function on `K` -/
private def mfdbhK : K ε → ℝ := (kg ε).desc (fun p ↦ |(p.2 : ℝ)|) (fun p ↦ mfdbIm p.2) (by
  rintro ⟨⟨φ, X⟩, h⟩
  exact (mfdb_Im_zz_sq X h).symm)

/-- height function on `H` -/
private def mfdbhH : H ε → ℝ := (hg ε).desc (mfdbhK ε) mfdbhE fun p ↦ (mfdb_hE_cu p).symm

private theorem mfdb_continuous_hH : Continuous (mfdbhH ε) := by
  refine (hg ε).continuous_desc _ _ _ ?_ mfdb_continuous_hE
  exact (kg ε).continuous_desc _ _ _ (continuous_abs.comp continuous_snd)
    (mfdb_continuous_Im.comp (continuous_subtype_val.comp continuous_snd))

private theorem mfdb_hH_nonneg (y : H ε) : 0 ≤ mfdbhH ε y := by
  rcases (hg ε).cases y with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rcases (kg ε).cases a with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact abs_nonneg _
    · exact mfdb_Im_nonneg _
  · exact mfdb_hE_nonneg b

private theorem mfdb_hH_ka (x : Sg) (h : J0) : mfdbhH ε (ka ε (x, h)) = h := by
  have hh : 0 < (h : ℝ) := h.2
  rcases sg.cases x with ⟨⟨v, s⟩, rfl⟩ | ⟨⟨φ, X⟩, rfl⟩
  · cases s
    · change |(-(h : ℝ))| = h
      rw [abs_neg, abs_of_pos hh]
    · change |((h : ℝ))| = h
      exact abs_of_pos hh
  · change mfdbIm (zz X h ^ 2) = h
    rw [mfdb_Im_zz_sq, abs_of_pos hh]

private theorem mfdb_exists_sqrt (w : ℂ) : ∃ X h : ℝ, zz X h ^ 2 = w := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) (by norm_num)
  exact ⟨z.re, z.im, hz⟩

private theorem mfdb_zz_neg_sq (X h : ℝ) : zz (-X) (-h) ^ 2 = zz X h ^ 2 := by
  have : zz (-X) (-h) = -zz X h := Complex.ext rfl rfl
  rw [this, neg_sq]

private theorem mfdb_exists_ka_inr (p : S1 × Cs) (hp : 0 < mfdbIm p.2) :
    ∃ q, kaK ε q = (kg ε).inr p := by
  obtain ⟨φ, w, hw⟩ := p
  have key (X h : ℝ) (hh : 0 < h) (e : zz X h ^ 2 = w) :
      ∃ q, kaK ε q = (kg ε).inr (φ, ⟨w, hw⟩) := by
    subst e
    refine ⟨(sg.inr (φ - (tw ε (zz X h) : ℝ), X), ⟨h, hh⟩), ?_⟩
    refine congrArg (kg ε).inr (Prod.ext ?_ rfl)
    exact sub_add_cancel _ _
  obtain ⟨X, h, e⟩ := mfdb_exists_sqrt w
  have h1 : 0 < |h| := by
    have : 0 < mfdbIm w := hp
    rwa [← e, mfdb_Im_zz_sq] at this
  rcases lt_abs.mp h1 with h2 | h2
  · exact key X h h2 e
  · exact key (-X) (-h) h2 (by rw [mfdb_zz_neg_sq, e])

private theorem mfdb_exists_ka {y : H ε} (hy : 0 < mfdbhH ε y) : ∃ q, ka ε q = y := by
  rcases (hg ε).cases y with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rcases (kg ε).cases a with ⟨⟨v, h⟩, rfl⟩ | ⟨p, rfl⟩
    · have hy' : 0 < |(h : ℝ)| := hy
      rcases lt_abs.mp hy' with h2 | h2
      · exact ⟨(sg.inl (v, true), ⟨h, h2⟩), rfl⟩
      · refine ⟨(sg.inl ((BF ε).symm v, false), ⟨-h, h2⟩), ?_⟩
        refine congrArg (hg ε).inl (congrArg (kg ε).inl (Prod.ext ?_ ?_))
        · exact (BF ε).apply_symm_apply v
        · exact neg_neg (h : ℝ)
    · obtain ⟨q, hq⟩ := mfdb_exists_ka_inr ε p hy
      exact ⟨q, congrArg (hg ε).inl hq⟩
  · have hb : 0 < mfdbhE b := hy
    by_cases h : ∃ p, cu p = b
    · obtain ⟨p, rfl⟩ := h
      rw [mfdb_hE_cu] at hb
      obtain ⟨q, hq⟩ := mfdb_exists_ka_inr ε p hb
      exact ⟨q, (congrArg (hg ε).inl hq).trans ((hg ε).inl_i p)⟩
    · rw [mfdbhE, Function.extend_apply' _ _ _ h] at hb
      exact absurd hb (lt_irrefl _)

/-- far points of the cusp with small height are in the tube -/
private theorem mfdb_exists_tube {c : ℝ} (p : S1 × Cs) (h1 : mfdbIm p.2 ≤ c)
    (h2 : 1 + c ^ 2 < ‖(p.2 : ℂ)‖) :
    ∃ (v : F) (h : J), 1 / 8 ≤ mfdbNu v ∧ |(h : ℝ)| ≤ c ∧ (kg ε).inl (v, h) = (kg ε).inr p := by
  obtain ⟨φ, w, hw⟩ := p
  have key (X h : ℝ) (hX : 0 < X) (e : zz X h ^ 2 = w) : ∃ (v : F) (h : J),
      1 / 8 ≤ mfdbNu v ∧ |(h : ℝ)| ≤ c ∧ (kg ε).inl (v, h) = (kg ε).inr (φ, ⟨w, hw⟩) := by
    subst e
    have h1' : |h| ≤ c := by rw [← mfdb_Im_zz_sq X h]; exact h1
    have h2' : 1 + c ^ 2 < X ^ 2 + h ^ 2 := by rw [← mfdb_norm_zz_sq X h]; exact h2
    have h3 : h ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h1').1]) (abs_le.mp h1').2
    have h4 : 1 < X := by nlinarith
    refine ⟨po (φ - (tw ε (zz X h) : ℝ), ⟨X, hX⟩), h, ?_, h1', ?_⟩
    · rw [mfdb_nu_po, rr, div_le_div_iff₀ (by norm_num) (by change 0 < 4 * (1 + X); linarith)]
      change 1 * (4 * (1 + X)) ≤ X * 8
      linarith
    · refine ((kg ε).inl_i ((φ - (tw ε (zz X h) : ℝ), ⟨X, hX⟩), h)).trans ?_
      refine congrArg (kg ε).inr (Prod.ext ?_ rfl)
      exact sub_add_cancel _ _
  obtain ⟨X, h, e⟩ := mfdb_exists_sqrt w
  rcases lt_trichotomy X 0 with h3 | h3 | h3
  · exact key (-X) (-h) (by linarith) (by rw [mfdb_zz_neg_sq, e])
  · exfalso
    subst h3 e
    have h1' : |h| ≤ c := by rw [← mfdb_Im_zz_sq 0 h]; exact h1
    have h2' : 1 + c ^ 2 < 0 ^ 2 + h ^ 2 := by rw [← mfdb_norm_zz_sq 0 h]; exact h2
    have h3 : h ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h1').1]) (abs_le.mp h1').2
    linarith
  · exact key X h h3 e

private theorem mfdb_compact_H (c : ℝ) : IsCompact {y : H ε | mfdbhH ε y ≤ c} := by
  have h1 : IsCompact ((hg ε).inl '' ((kg ε).inl ''
      ({v : F | 1 / 8 ≤ mfdbNu v} ×ˢ Icc (-c : ℝ) c))) :=
    (((mfdb_compact_F (by norm_num)).prod isCompact_Icc).image (kg ε).continuous_inl).image
      (hg ε).continuous_inl
  have h2 : IsCompact ((hg ε).inr '' {y : E | 1 / (2 + c ^ 2) ≤ mfdbR y}) :=
    (mfdb_compact_E (by positivity)).image (hg ε).continuous_inr
  refine (h1.union h2).of_isClosed_subset
    (isClosed_le (mfdb_continuous_hH ε) continuous_const) fun y hy ↦ ?_
  have tube (v : F) (h : J) (hv : 1 / 8 ≤ mfdbNu v) (hh : |(h : ℝ)| ≤ c) :
      (hg ε).inl ((kg ε).inl (v, h)) ∈ (hg ε).inl '' ((kg ε).inl ''
      ({v : F | 1 / 8 ≤ mfdbNu v} ×ˢ Icc (-c : ℝ) c)) :=
    ⟨_, ⟨(v, h), ⟨hv, abs_le.mp hh⟩, rfl⟩, rfl⟩
  have cusp (p : S1 × Cs) (hp : mfdbIm p.2 ≤ c) : (hg ε).inr (cu p) ∈
      (hg ε).inl '' ((kg ε).inl '' ({v : F | 1 / 8 ≤ mfdbNu v} ×ˢ Icc (-c : ℝ) c)) ∪
      (hg ε).inr '' {y : E | 1 / (2 + c ^ 2) ≤ mfdbR y} := by
    by_cases h : 1 + c ^ 2 < ‖(p.2 : ℂ)‖
    · obtain ⟨v, h, hv, hh, e⟩ := mfdb_exists_tube ε p hp h
      have e' : (hg ε).inl ((kg ε).inr p) = (hg ε).inr (cu p) := (hg ε).inl_i p
      rw [← e', ← e]
      exact Or.inl (tube v h hv hh)
    · refine Or.inr ⟨_, ?_, rfl⟩
      change _ ≤ mfdbR (cu p)
      rw [mfdb_R_cu]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rcases (hg ε).cases y with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rcases (kg ε).cases a with ⟨⟨v, h⟩, rfl⟩ | ⟨p, rfl⟩
    · have hh : |(h : ℝ)| ≤ c := hy
      by_cases hv : 1 / 8 ≤ mfdbNu v
      · exact Or.inl (tube v h hv hh)
      · obtain ⟨φ, X, rfl⟩ := mfdb_exists_po (v := v) (by linarith)
        have e : (kg ε).inl (po (φ, X), h) = (kg ε).inr (ksj ε ((φ, X), h)) :=
          (kg ε).inl_i ((φ, X), h)
        rw [e, show (hg ε).inl ((kg ε).inr (ksj ε ((φ, X), h))) = (hg ε).inr (cu _) from
          (hg ε).inl_i _]
        refine cusp _ ?_
        change mfdbIm (zz X h ^ 2) ≤ c
        rw [mfdb_Im_zz_sq]; exact hh
    · rw [show (hg ε).inl ((kg ε).inr p) = (hg ε).inr (cu p) from (hg ε).inl_i p]
      exact cusp p hy
  · by_cases hb : 1 / (2 + c ^ 2) ≤ mfdbR b
    · exact Or.inr ⟨b, hb, rfl⟩
    · have hlt : mfdbR b < 1 := by
        refine (not_le.mp hb).trans_le ?_
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg c]
      obtain ⟨p, rfl⟩ := mfdb_exists_cu hlt
      refine cusp p ?_
      rw [← mfdb_hE_cu]; exact hy

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! The height function on the pair of pants. -/

noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

/-- height function on the pair of pants, `1` outside the three ends -/
private def mfdbhP0 (z : ℂ) : ℝ := min 1 (min ‖z - 1‖ (min ‖z + 1‖ (3 / max ‖z‖ 1)))

private theorem mfdb_continuous_hP0 : Continuous mfdbhP0 := by
  refine continuous_const.min (Continuous.min (by fun_prop) (Continuous.min (by fun_prop) ?_))
  refine continuous_const.div (continuous_norm.max continuous_const) fun z ↦ ?_
  have : (0 : ℝ) < max ‖z‖ 1 := lt_max_of_lt_right one_pos
  exact this.ne'

private theorem mfdb_norm_ofReal_mul_ee {s : ℝ} (hs : 0 ≤ s) (θ : S1) : ‖(s : ℂ) * ee θ‖ = s := by
  rw [norm_mul, norm_ee, Complex.norm_real, Real.norm_of_nonneg hs, mul_one]

private theorem mfdb_ratio (h : J0) : 0 < (h : ℝ) / (1 + h) ∧ (h : ℝ) / (1 + h) < 1 := by
  have : 0 < (h : ℝ) := h.2
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

private theorem mfdb_hP_near {z : ℂ} {s : ℝ} (hs : s < 1) (h : ‖z - 1‖ = s ∨ ‖z + 1‖ = s) :
    mfdbhP0 z = s := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  have t1 : 2 ≤ ‖z - 1‖ + ‖z + 1‖ := by
    have := norm_sub_le (z + 1) (z - 1)
    rw [show z + 1 - (z - 1) = 2 by ring, h2] at this; linarith
  have hz : ‖z‖ ≤ 2 := by
    rcases h with h | h
    · have := norm_add_le (z - 1) 1
      rw [sub_add_cancel, h, norm_one] at this; linarith
    · have := norm_sub_le (z + 1) 1
      rw [add_sub_cancel_right, h, norm_one] at this; linarith
  have h3 : 1 ≤ 3 / max ‖z‖ 1 := by
    rw [le_div_iff₀ (lt_max_of_lt_right one_pos), one_mul]
    exact max_le (by linarith) (by norm_num)
  rcases h with h | h
  · rw [mfdbhP0, h, min_eq_left (b := min ‖z + 1‖ _) (le_min (by linarith) (by linarith)),
      min_eq_right hs.le]
  · rw [mfdbhP0, h, min_eq_left (b := 3 / _) (by linarith), min_eq_right (a := ‖z - 1‖)
      (by linarith), min_eq_right hs.le]

private theorem mfdb_hP_far {z : ℂ} {s : ℝ} (h0 : 0 < s) (hs : s < 1) (h : ‖z‖ = 3 / s) :
    mfdbhP0 z = s := by
  have h3 : 3 < ‖z‖ := by rw [h, lt_div_iff₀ h0]; linarith
  have h1 : ‖z‖ ≤ ‖z - 1‖ + 1 := by simpa using norm_add_le (z - 1) 1
  have h2 : ‖z‖ ≤ ‖z + 1‖ + 1 := by simpa using norm_sub_le (z + 1) 1
  have h4 : 3 / max ‖z‖ 1 = s := by
    rw [max_eq_left (by linarith), h]; field_simp
  rw [mfdbhP0, h4, min_eq_right (a := ‖z + 1‖) (by linarith), min_eq_right (a := ‖z - 1‖)
    (by linarith), min_eq_right hs.le]

private theorem mfdb_hP_cc (j : Fin 3) (θ : S1) (h : J0) :
    mfdbhP0 (cc j (θ, h)) = (h : ℝ) / (1 + h) := by
  obtain ⟨h0, h1⟩ := mfdb_ratio h
  have hh : 0 < (h : ℝ) := h.2
  match j with
  | 0 =>
    refine mfdb_hP_near h1 (Or.inl ?_)
    change ‖(1 + ((h / (1 + h) : ℝ) : ℂ) * ee θ) - 1‖ = _
    rw [add_sub_cancel_left]; exact mfdb_norm_ofReal_mul_ee h0.le θ
  | 1 =>
    refine mfdb_hP_near h1 (Or.inr ?_)
    change ‖(-1 + ((h / (1 + h) : ℝ) : ℂ) * ee θ) + 1‖ = _
    rw [neg_add_cancel_comm]; exact mfdb_norm_ofReal_mul_ee h0.le θ
  | 2 =>
    refine mfdb_hP_far h0 h1 ?_
    change ‖((3 * (1 + h) / h : ℝ) : ℂ) * ee θ‖ = _
    rw [mfdb_norm_ofReal_mul_ee (by positivity)]
    field_simp

private theorem mfdb_exists_ratio {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    ∃ h : J0, (h : ℝ) / (1 + h) = s := by
  have h2 : 0 < 1 - s := by linarith
  refine ⟨⟨s / (1 - s), by positivity⟩, ?_⟩
  change s / (1 - s) / (1 + s / (1 - s)) = s
  field_simp; ring

private theorem mfdb_exists_cc {z : P} (h : mfdbhP0 z < 1) : ∃ j θ h, cc j (θ, h) = z := by
  obtain ⟨z, hz1, hz2⟩ := z
  have h' : ‖z - 1‖ < 1 ∨ ‖z + 1‖ < 1 ∨ 3 / max ‖z‖ 1 < 1 := by
    have : mfdbhP0 z < 1 := h
    simpa [mfdbhP0, min_lt_iff] using this
  rcases h' with h1 | h1 | h1
  · have hz : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    obtain ⟨θ, hθ⟩ := exists_ee hz
    obtain ⟨h, hh⟩ := mfdb_exists_ratio (norm_pos_iff.mpr hz) h1
    refine ⟨0, θ, h, Subtype.ext ?_⟩
    change 1 + ((h / (1 + h) : ℝ) : ℂ) * ee θ = z
    rw [hh, ← hθ]; ring
  · have hz : z + 1 ≠ 0 := fun e ↦ hz2 (eq_neg_of_add_eq_zero_left e)
    obtain ⟨θ, hθ⟩ := exists_ee hz
    obtain ⟨h, hh⟩ := mfdb_exists_ratio (norm_pos_iff.mpr hz) h1
    refine ⟨1, θ, h, Subtype.ext ?_⟩
    change -1 + ((h / (1 + h) : ℝ) : ℂ) * ee θ = z
    rw [hh, ← hθ]; ring
  · have h3 : 3 < ‖z‖ := by
      rw [div_lt_one (lt_max_of_lt_right one_pos)] at h1
      rcases lt_max_iff.mp h1 with h2 | h2
      · exact h2
      · norm_num at h2
    have hz : z ≠ 0 := by rintro rfl; simp at h3; linarith
    obtain ⟨θ, hθ⟩ := exists_ee hz
    obtain ⟨h, hh⟩ := mfdb_exists_ratio (s := 3 / ‖z‖) (by positivity)
      (by rw [div_lt_one (by linarith)]; exact h3)
    refine ⟨2, θ, h, Subtype.ext ?_⟩
    change ((3 * (1 + h) / h : ℝ) : ℂ) * ee θ = z
    have h0 : 0 < (h : ℝ) := h.2
    have : (3 * (1 + h) / h : ℝ) = ‖z‖ := by
      have h4 : (3 * (1 + h) / h : ℝ) = 3 / (h / (1 + h)) := by field_simp
      rw [h4, hh]; field_simp
    rw [this, ← hθ]

private theorem mfdb_compact_P : IsCompact {z : P | 1 / 2 ≤ mfdbhP0 z} := by
  rw [Subtype.isCompact_iff]
  have : Subtype.val '' {z : P | 1 / 2 ≤ mfdbhP0 z} = {z : ℂ | 1 / 2 ≤ mfdbhP0 z} := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hz
      have hz' : 1 / 2 ≤ mfdbhP0 z := hz
      refine ⟨⟨z, ?_, ?_⟩, hz, rfl⟩
      · rintro rfl
        have := hz'.trans ((min_le_right _ _).trans (min_le_left _ _))
        norm_num at this
      · rintro rfl
        have := hz'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        norm_num at this
  rw [this]
  refine (isCompact_closedBall (0 : ℂ) 6).of_isClosed_subset
    (isClosed_le continuous_const mfdb_continuous_hP0) fun z hz ↦ ?_
  have hz' : 1 / 2 ≤ mfdbhP0 z := hz
  have h1 := hz'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [le_div_iff₀ (lt_max_of_lt_right one_pos)] at h1
  rw [mem_closedBall_zero_iff]
  linarith [le_max_left ‖z‖ 1]

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! The glued four-manifold `M` is compact Hausdorff. -/

noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

/-- height function on `M`, with values in `[0,1]` -/
private def mfdbhM : M → ℝ := mg.desc (fun p ↦ mfdbhP0 p.2)
  (fun y ↦ mfdbhH (eps y.1) y.2.1 / (1 + mfdbhH (eps y.1) y.2.1)) (by
    rintro ⟨j, ⟨x, h⟩, θ⟩
    change mfdbhP0 (cc j (θ + ta j x, h)) = mfdbhH (eps j) (ka (eps j) (x, h)) /
      (1 + mfdbhH (eps j) (ka (eps j) (x, h)))
    rw [mfdb_hP_cc, mfdb_hH_ka])

private theorem mfdb_continuous_hM : Continuous mfdbhM := by
  refine mg.continuous_desc _ _ _
    (mfdb_continuous_hP0.comp (continuous_subtype_val.comp continuous_snd)) ?_
  refine continuous_sigma fun j ↦ ?_
  have h : Continuous fun y : H (eps j) × S1 ↦ mfdbhH (eps j) y.1 :=
    (mfdb_continuous_hH (eps j)).comp continuous_fst
  exact h.div (continuous_const.add h) fun y ↦ by
    have := mfdb_hH_nonneg (eps j) y.1; positivity

private theorem mfdb_exists_mi {x : Sg} {z : P} (hz : mfdbhP0 z < 1) : ∃ w, mi w = (x, z) ∧
    ∃ j q, mj w = ⟨j, q⟩ ∧ mfdbhH (eps j) q.1 / (1 + mfdbhH (eps j) q.1) = mfdbhP0 z := by
  obtain ⟨j, θ, h, rfl⟩ := mfdb_exists_cc hz
  refine ⟨⟨j, (x, h), θ - ta j x⟩, ?_, j, _, rfl, ?_⟩
  · change (x, cc j (θ - ta j x + ta j x, h)) = _
    rw [sub_add_cancel]
  · change mfdbhH (eps j) (ka (eps j) (x, h)) / (1 + mfdbhH (eps j) (ka (eps j) (x, h))) = _
    rw [mfdb_hP_cc, mfdb_hH_ka]

private instance t2_M : T2Space M := by
  refine mfdb_t2_of_sep mg (Y := ℝ) ?_
  rintro ⟨x, z⟩ ⟨j, y, θ⟩ ha -
  refine ⟨mfdbhM, mfdb_continuous_hM, ?_⟩
  have h1 : ¬ mfdbhP0 z < 1 := fun h ↦ by
    obtain ⟨w, hw, _⟩ := mfdb_exists_mi (x := x) h
    exact ha ⟨w, hw⟩
  have h2 : mfdbhH (eps j) y / (1 + mfdbhH (eps j) y) < 1 := by
    have := mfdb_hH_nonneg (eps j) y
    rw [div_lt_one (by positivity)]; linarith
  change mfdbhP0 z ≠ mfdbhH (eps j) y / (1 + mfdbhH (eps j) y)
  exact fun h ↦ h1 (h ▸ h2)

private instance compact_M : CompactSpace M := by
  have : CompactSpace Sg := mfdb_compact_Sg
  have h1 : IsCompact (mg.inl '' ((univ : Set Sg) ×ˢ {z : P | 1 / 2 ≤ mfdbhP0 z})) :=
    (isCompact_univ.prod mfdb_compact_P).image mg.continuous_inl
  have h2 : IsCompact (⋃ j : Fin 3, mg.inr '' (Sigma.mk j ''
      ({y : H (eps j) | mfdbhH (eps j) y ≤ 1} ×ˢ (univ : Set S1)))) :=
    isCompact_iUnion fun j ↦ (((mfdb_compact_H (eps j) 1).prod isCompact_univ).image
      continuous_sigmaMk).image mg.continuous_inr
  refine ⟨(h1.union h2).of_isClosed_subset isClosed_univ fun m _ ↦ ?_⟩
  rcases mg.cases m with ⟨⟨x, z⟩, rfl⟩ | ⟨⟨j, y, θ⟩, rfl⟩
  · by_cases hz : 1 / 2 ≤ mfdbhP0 z
    · exact Or.inl ⟨(x, z), ⟨mem_univ _, hz⟩, rfl⟩
    · obtain ⟨w, hw, j, q, hj, hq⟩ := mfdb_exists_mi (x := x) (z := z) (by linarith)
      have e : mg.inl (mi w) = mg.inr (mj w) := mg.inl_i w
      rw [← hw, e, hj]
      refine Or.inr (mem_iUnion.mpr ⟨j, _, ⟨q, ⟨?_, mem_univ _⟩, rfl⟩, rfl⟩)
      have h0 := mfdb_hH_nonneg (eps j) q.1
      have h3 : mfdbhH (eps j) q.1 / (1 + mfdbhH (eps j) q.1) < 1 / 2 := by rw [hq]; linarith
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at h3
      change mfdbhH (eps j) q.1 ≤ 1
      linarith
  · by_cases hy : mfdbhH (eps j) y ≤ 1
    · exact Or.inr (mem_iUnion.mpr ⟨j, _, ⟨(y, θ), ⟨hy, mem_univ _⟩, rfl⟩, rfl⟩)
    · obtain ⟨⟨x, h⟩, rfl⟩ := mfdb_exists_ka (eps j) (y := y) (by linarith)
      rw [mfdb_hH_ka] at hy
      have e : mg.inl (mi ⟨j, (x, h), θ⟩) = mg.inr ⟨j, (ka (eps j) (x, h), θ)⟩ := mg.inl_i _
      rw [← e]
      refine Or.inl ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩
      change 1 / 2 ≤ mfdbhP0 (cc j (θ + ta j x, h))
      have : 0 < (h : ℝ) := h.2
      rw [mfdb_hP_cc, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Asphericity of the punctured torus, the pair of pants and the surface of genus two, and
injectivity on fundamental groups of their ends and halves. -/

noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

/-! ### generalities -/

/-- open star-shaped sets are extensors -/
private theorem aec_star {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TietzeExtension.{0, 0} E] {U : Set E} (hU : IsOpen U) {c : E} (hc : c ∈ U)
    (h : StarConvex ℝ c U) : AEc U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU c hc
  refine (AEc.of_tietze.{0} E).push U hU (fun p ↦ c + Real.exp (-p.1) • (p.2 - c)) (by fun_prop)
    (by simp) (fun s hs z hz ↦ ?_) fun C hC ↦ ?_
  · have h1 : Real.exp (-s) ≤ 1 := by simpa using hs
    have := h hz (sub_nonneg.2 h1) (Real.exp_pos _).le (by ring)
    convert this using 1
    module
  · obtain ⟨R, hR0, hR⟩ := hC.isBounded.subset_ball_lt 0 c
    refine ⟨max 0 (Real.log (R / ε)), le_max_left _ _, fun z hz ↦ hb ?_⟩
    have h2 : ‖z - c‖ < R := by simpa [dist_eq_norm] using hR hz
    have h3 : R / ε ≤ Real.exp (max 0 (Real.log (R / ε))) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact le_max_right _ _
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      Real.abs_exp, Real.exp_neg, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hε] at h3
    linarith

private theorem aec_Rp : AEc Rp :=
  aec_star (U := {x : ℝ | 0 < x}) (c := 1) isOpen_Ioi (mem_Ioi.2 one_pos)
    ((convex_Ioi (0 : ℝ)).starConvex (mem_Ioi.2 one_pos))

private theorem aec_J0 : AEc J0 := aec_Rp

private theorem pi_fst {X C : Type} [TopologicalSpace X] [TopologicalSpace C]
    (h : Pi1Inj (fun _ : C ↦ PUnit.unit.{1})) : Pi1Inj (Prod.fst : X × C → X) :=
  Pi1Inj.comp (g := Homeomorph.prodPUnit X) (f := Prod.map id fun _ ↦ PUnit.unit)
    (Homeomorph.continuous _) (continuous_id.prodMap continuous_const)
    (.homeo (Homeomorph.prodPUnit X))
    (.prodMap continuous_id continuous_const (.homeo (Homeomorph.refl X)) h)

private theorem pi_fst_aec {X C : Type} [TopologicalSpace X] [TopologicalSpace C] (h : AEc C) :
    Pi1Inj (Prod.fst : X × C → X) :=
  have := h.simplyConnected
  pi_fst (.simplyConnected _)

private theorem pi_fst_bool {X : Type} [TopologicalSpace X] :
    Pi1Inj (Prod.fst : X × Bool → X) := by
  refine pi_fst fun _ a γ _ ↦ ?_
  have : γ = Path.refl a := by
    refine Path.ext (funext fun t ↦ ?_)
    exact (γ.continuous.isConst_of_preconnectedSpace t 0).trans γ.source
  rw [this]

private theorem isOpenEmbedding_bool {X : Type} [TopologicalSpace X] (b : Bool) :
    IsOpenEmbedding (fun x : X ↦ (x, b)) := by
  refine .of_continuous_injective_isOpenMap (by fun_prop) (fun x y h ↦ (Prod.mk.inj h).1)
    fun s hs ↦ ?_
  have : (fun x : X ↦ (x, b)) '' s = s ×ˢ {b} := by
    ext ⟨x, c⟩; simp [eq_comm]
  rw [this]
  exact hs.prod (isOpen_discrete _)

private theorem asph_bool {X : Type} [TopologicalSpace X] (h : Asph X) : Asph (X × Bool) := by
  refine Asph.disjoint (X := fun _ : Bool ↦ X) (fun b x ↦ (x, b)) isOpenEmbedding_bool
    (fun b c hbc ↦ ?_) (fun y ↦ ⟨y.2, y.1, rfl⟩) fun _ ↦ h
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  exact hbc (Prod.mk.inj h).2.symm

/-! ### the angle map -/

/-- the angle of a nonzero complex number -/
private def ang (z : Cs) : S1 := (AddCircle.homeomorphCircle one_ne_zero).symm
  ⟨(z : ℂ) / ‖(z : ℂ)‖, by simp [Submonoid.unitSphere, z.2]⟩

private theorem continuous_ang : Continuous ang := by
  refine (Homeomorph.continuous _).comp (Continuous.subtype_mk ?_ _)
  exact continuous_subtype_val.div (by fun_prop) fun z ↦ by simpa using z.2

private theorem ee_ang (z : Cs) : ee (ang z) = (z : ℂ) / ‖(z : ℂ)‖ := by
  rw [ee, ← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact congrArg Subtype.val (Homeomorph.apply_symm_apply _ _)

private theorem ang_eq {z : Cs} {r : ℝ} {φ : S1} (hr : 0 < r) (h : (z : ℂ) = r * ee φ) :
    ang z = φ := by
  apply ee_injective
  have h2 : ‖(z : ℂ)‖ = r := by rw [h, norm_mul, norm_ee]; simp [abs_of_pos hr]
  rw [ee_ang, h2, h, mul_div_cancel_left₀]
  exact_mod_cast hr.ne'

/-! ### the punctured torus -/

/-- the punctured circle -/
private abbrev Cut : Type := {x : S1 // x ≠ 0}

private theorem isOpen_cut : IsOpen {x : S1 | x ≠ 0} := isOpen_ne

private theorem aec_cut : AEc Cut := by
  have h : AEc (Ioo (0 : ℝ) (0 + 1)) :=
    aec_star (c := 1 / 2) isOpen_Ioo (by constructor <;> norm_num)
      ((convex_Ioo (0 : ℝ) (0 + 1)).starConvex (by constructor <;> norm_num))
  exact h.homeo (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).toHomeomorphSourceTarget

private theorem mfd_cut : Mfd 1 Cut :=
  Mfd.circle.of_isOpenEmbedding isOpen_cut.isOpenEmbedding_subtypeVal

private theorem isOpenEmbedding_F : IsOpenEmbedding (Subtype.val : F → T2) :=
  isOpen_ne.isOpenEmbedding_subtypeVal

private def fa (p : Cut × S1) : F := ⟨(p.1, p.2), fun h ↦ p.1.2 (Prod.mk.inj h).1⟩
private def fb (p : S1 × Cut) : F := ⟨(p.1, p.2), fun h ↦ p.2.2 (Prod.mk.inj h).2⟩

private theorem isOpenEmbedding_fa : IsOpenEmbedding fa :=
  .of_comp _ isOpenEmbedding_F (isOpen_cut.isOpenEmbedding_subtypeVal.prodMap .id)

private theorem isOpenEmbedding_fb : IsOpenEmbedding fb :=
  .of_comp _ isOpenEmbedding_F (IsOpenEmbedding.id.prodMap isOpen_cut.isOpenEmbedding_subtypeVal)

private theorem asph_F : Asph F := by
  have := aec_cut.simplyConnected
  have := (aec_cut.prod aec_cut).simplyConnected
  have := mfd_cut.locPath
  have := mfd_cut.semi
  have := Mfd.circle.locPath
  have := Mfd.circle.semi
  have := mfd_F.locPath
  refine asph_union (W := Cut × Cut) fa fb (Prod.map id Subtype.val) (Prod.map Subtype.val id)
    isOpenEmbedding_fa isOpenEmbedding_fb
    (IsOpenEmbedding.id.prodMap isOpen_cut.isOpenEmbedding_subtypeVal)
    (isOpen_cut.isOpenEmbedding_subtypeVal.prodMap .id) (fun _ ↦ rfl) ?_ ?_ ?_ ?_
    (.simplyConnected _) ((Asph.of_AEc aec_cut).prod .circle) (Asph.circle.prod (.of_AEc aec_cut))
    ((Asph.of_AEc aec_cut).prod (.of_AEc aec_cut))
  · refine eq_univ_of_forall ?_
    rintro ⟨⟨x, y⟩, h⟩
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by rintro rfl; exact h (by rw [hx]; rfl)
      exact .inr ⟨(x, ⟨y, hy⟩), rfl⟩
    · exact .inl ⟨(⟨x, hx⟩, y), rfl⟩
  · rintro _ ⟨⟨⟨x, y⟩, rfl⟩, ⟨x', y'⟩, h⟩
    have h2 := (Prod.mk.inj (congrArg Subtype.val h)).2
    exact ⟨(x, ⟨y, fun h3 ↦ y'.2 (h2.trans h3)⟩), rfl⟩
  · refine Pi1Inj.of_comp (g := fun v : F ↦ (v : T2).2) (by fun_prop)
      isOpenEmbedding_fa.continuous ?_
    exact (pi_fst_aec aec_cut).comp (g := Prod.fst) continuous_fst (Homeomorph.continuous _)
      (.homeo (Homeomorph.prodComm Cut S1))
  · exact Pi1Inj.of_comp (g := fun v : F ↦ (v : T2).1) (by fun_prop)
      isOpenEmbedding_fb.continuous (pi_fst_aec aec_cut)

/-- the linear coordinates of `dsc` -/
private def dl : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (z.re - z.im / √3, 2 * z.im / √3)
  invFun p := ⟨p.1 + p.2 / 2, p.2 * √3 / 2⟩
  left_inv z := by
    apply Complex.ext
    · simp only; ring
    · simp only; field_simp
  right_inv p := by
    ext
    · simp only; field_simp; ring
    · simp only; field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have : (fun p : ℝ × ℝ ↦ (⟨p.1 + p.2 / 2, p.2 * √3 / 2⟩ : ℂ)) =
      fun p ↦ ((p.1 + p.2 / 2 : ℝ) : ℂ) + (p.2 * √3 / 2 : ℝ) * Complex.I := by
      ext p; exact Complex.mk_eq_add_mul_I _ _
    rw [this]
    fun_prop

private theorem isCoveringMap_dsc : IsCoveringMap dsc :=
  ((AddCircle.isCoveringMap_coe (1 : ℝ)).prodMap
    (AddCircle.isCoveringMap_coe (1 : ℝ))).comp_homeomorph dl

/-- the plane minus the lattice -/
private abbrev Cl : Type := {z : ℂ // dsc z ≠ 0}
private def ql (z : Cl) : F := ⟨dsc z, z.2⟩
private theorem isCoveringMap_ql : IsCoveringMap ql :=
  isCoveringMap_dsc.restrictPreimage {v | v ≠ 0}

private def lpo (p : S1 × Rp) : Cl := ⟨rr p.2 * ee p.1, pt_ne p.2.2⟩
private theorem continuous_lpo : Continuous lpo := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.mul ?_ (continuous_ee.comp continuous_fst)
  refine Complex.continuous_ofReal.comp (f := fun p : S1 × Rp ↦ rr p.2) ?_
  exact Continuous.div₀ (f := fun p : S1 × Rp ↦ (p.2 : ℝ))
    (g := fun p ↦ 4 * (1 + (p.2 : ℝ))) (by fun_prop) (by fun_prop) fun p ↦ by
      have : 0 < (p.2 : ℝ) := p.2.2
      positivity

private theorem Cl.ne (z : Cl) : (z : ℂ) ≠ 0 := fun h ↦ z.2 (by rw [h, dsc_zero])

private theorem pi_lpo : Pi1Inj lpo := by
  refine Pi1Inj.of_comp (g := fun z : Cl ↦ ang ⟨z, z.ne⟩)
    (continuous_ang.comp (Continuous.subtype_mk continuous_subtype_val _)) continuous_lpo ?_
  convert pi_fst_aec (X := S1) aec_Rp using 1
  ext p
  have : 0 < (p.2 : ℝ) := p.2.2
  exact ang_eq (r := rr p.2) (by unfold rr; positivity) rfl

private theorem pi_po : Pi1Inj po :=
  Pi1Inj.comp (g := ql) (f := lpo) isCoveringMap_ql.continuous continuous_lpo
    (.covering isCoveringMap_ql) pi_lpo

/-- the boundary circle of the punctured torus has infinite order -/
private theorem pi_a : Pi1Inj (fun φ : S1 ↦ po (φ, ⟨1, one_pos⟩)) := by
  refine Pi1Inj.comp (g := po) (f := fun φ : S1 ↦ (φ, (⟨1, one_pos⟩ : Rp)))
    isOpenEmbedding_po.continuous (by fun_prop) pi_po ?_
  exact Pi1Inj.of_comp (g := Prod.fst) continuous_fst (by fun_prop) (.homeo (Homeomorph.refl S1))

/-! ### the surface of genus two -/

private theorem pi_sgi : Pi1Inj sgi :=
  .prodMap isOpenEmbedding_po.continuous continuous_id pi_po (.homeo (Homeomorph.refl Bool))

private theorem pi_sgj : Pi1Inj sgj := by
  refine Pi1Inj.of_comp (g := Prod.fst) continuous_fst isOpenEmbedding_sgj.continuous ?_
  exact Pi1Inj.comp (g := (Prod.fst : S1 × Rp → S1)) (f := (Prod.fst : (S1 × Rp) × Bool → _))
    continuous_fst continuous_fst (pi_fst_aec aec_Rp) pi_fst_bool

private theorem pi_sg : Pi1Inj sg.inl ∧ Pi1Inj sg.inr :=
  pi1Inj_union sg.inl sg.inr sg.i sg.j sg.isOpenEmbedding_inl sg.isOpenEmbedding_inr sg.hi sg.hj
    sg.inl_i sg.range_union sg.range_inter.le pi_sgi pi_sgj

/-- the two halves of the surface are injective -/
private theorem pi_half (s : Bool) : Pi1Inj (fun v : F ↦ sg.inl (v, s)) :=
  pi_sg.1.comp (f := fun v : F ↦ (v, s)) sg.continuous_inl (by fun_prop)
    (.of_comp (g := Prod.fst) continuous_fst (by fun_prop) (.homeo (Homeomorph.refl F)))

private theorem asph_Sg : Asph Sg := by
  have := normal_of_mfd mfd_Sg
  have := mfd_Sg.locPath
  have := Mfd.circle.locPath
  have := Mfd.circle.semi
  have := aec_Rp.simplyConnected
  have hR : Mfd 1 Rp := Mfd.real.of_isOpenEmbedding
    (isOpen_Ioi (a := (0 : ℝ))).isOpenEmbedding_subtypeVal
  have := hR.locPath
  have := hR.semi
  have := Mfd.real.semi
  exact asph_union sg.inl sg.inr sg.i sg.j sg.isOpenEmbedding_inl sg.isOpenEmbedding_inr sg.hi
    sg.hj sg.inl_i sg.range_union sg.range_inter.le pi_sg.1 pi_sg.2
    (pi_sg.1.comp sg.continuous_inl sg.hi.continuous pi_sgi) (asph_bool asph_F)
    (Asph.circle.prod (.of_AEc (.of_tietze.{0} ℝ))) (asph_bool (Asph.circle.prod (.of_AEc aec_Rp)))

/-! ### the pair of pants -/

/-- half plane minus a point -/
private abbrev Hp : Type := {w : ℂ // w ≠ 0 ∧ -3 / 2 < w.re}

private theorem continuous_hang : Continuous fun w : Hp ↦ ang ⟨w, w.2.1⟩ :=
  continuous_ang.comp (Continuous.subtype_mk continuous_subtype_val _)

/-- The angle map on the punctured half-plane is injective on `π₁`. -/
private theorem pi_hang : Pi1Inj fun w : Hp ↦ ang ⟨w, w.2.1⟩ := by
  have h1 (φ : S1) : -3 / 2 < (ee φ).re := by
    have := Complex.abs_re_le_norm (ee φ)
    rw [norm_ee, abs_le] at this
    linarith [this.1]
  refine Pi1Inj.of_leftInverse ⟨_, continuous_hang⟩
    ⟨fun φ ↦ ⟨ee φ, ee_ne φ, h1 φ⟩, continuous_ee.subtype_mk _⟩ ⟨?_⟩
  have hc : Continuous fun p : unitInterval × Hp ↦
      ((1 - p.1 : ℝ) / ‖(p.2 : ℂ)‖ + p.1 : ℝ) := by
    refine Continuous.add (Continuous.div₀ (f := fun p : unitInterval × Hp ↦ (1 - p.1 : ℝ))
      (g := fun p ↦ ‖(p.2 : ℂ)‖) (by fun_prop) (by fun_prop) fun p ↦ ?_) (by fun_prop)
    exact norm_ne_zero_iff.2 p.2.2.1
  have hpos (p : unitInterval × Hp) : 0 < ((1 - p.1 : ℝ) / ‖(p.2 : ℂ)‖ + p.1 : ℝ) := by
    have h0 : 0 < ‖(p.2 : ℂ)‖ := norm_pos_iff.2 p.2.2.1
    rcases p.1.2.1.eq_or_lt with h | h
    · rw [← h]; simpa using h0
    · have : 0 ≤ (1 - p.1 : ℝ) / ‖(p.2 : ℂ)‖ := div_nonneg (by linarith [p.1.2.2]) h0.le
      linarith
  refine
    { toFun := fun p ↦ ⟨((1 - p.1 : ℝ) / ‖(p.2 : ℂ)‖ + p.1 : ℝ) * (p.2 : ℂ), ?_, ?_⟩
      continuous_toFun := ?_
      map_zero_left := fun w ↦ ?_
      map_one_left := fun w ↦ ?_ }
  · exact mul_ne_zero (by exact_mod_cast (hpos p).ne') p.2.2.1
  · have h0 : 0 < ‖(p.2 : ℂ)‖ := norm_pos_iff.2 p.2.2.1
    have h2 := (abs_le.1 (Complex.abs_re_le_norm (p.2 : ℂ))).1
    have h3 := p.2.2.2
    have h4 := p.1.2.1
    have h5 := p.1.2.2
    have h6 : -1 ≤ (p.2 : ℂ).re / ‖(p.2 : ℂ)‖ := by rw [le_div_iff₀ h0]; linarith
    rw [Complex.re_ofReal_mul]
    have h7 : ((1 - p.1 : ℝ) / ‖(p.2 : ℂ)‖ + p.1) * (p.2 : ℂ).re =
      (1 - p.1 : ℝ) * ((p.2 : ℂ).re / ‖(p.2 : ℂ)‖) + p.1 * (p.2 : ℂ).re := by ring
    rw [h7]
    nlinarith [mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 h5),
      mul_le_mul_of_nonneg_left h3.le h4]
  · exact Continuous.subtype_mk ((Complex.continuous_ofReal.comp hc).mul (by fun_prop)) _
  · apply Subtype.ext
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [ee_ang]
    simp [div_eq_inv_mul]
  · apply Subtype.ext
    simp

private theorem isOpen_Hp : IsOpen {w : ℂ | w ≠ 0 ∧ -3 / 2 < w.re} :=
  (isOpen_ne (x := (0 : ℂ))).inter ((isOpen_Ioi (a := (-3 / 2 : ℝ))).preimage Complex.continuous_re)

private theorem asph_Hp : Asph Hp := by
  let t : Set Cs := {z | -3 / 2 < (z : ℂ).re}
  have ht : IsOpen t := isOpen_lt (by fun_prop) (by fun_prop)
  let g : t ≃ₜ Hp :=
    { toFun := fun z ↦ ⟨z.1.1, z.1.2, z.2⟩
      invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let U : Set ℂ := {w | -3 / 2 < (Complex.exp w).re}
  have hU : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have hp : IsCoveringMap (fun w : U ↦ (⟨Complex.exp w, w.1.exp_ne_zero, w.2⟩ : Hp)) :=
    (Complex.isCoveringMap_exp.restrictPreimage t).homeomorph_comp g
  have hre (s : ℝ) (z : ℂ) : (Complex.exp (z - s)).re = Real.exp (-s) * (Complex.exp z).re := by
    rw [sub_eq_neg_add, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.re_ofReal_mul]
  have hA : AEc U := by
    refine (AEc.of_tietze.{0} ℂ).push U hU (fun p ↦ p.2 - p.1) (by fun_prop) (by simp)
      (fun s hs z hz ↦ ?_) fun C hC ↦ ?_
    · have hz' : -3 / 2 < (Complex.exp z).re := hz
      have h1 : Real.exp (-s) ≤ 1 := by simpa using hs
      change -3 / 2 < (Complex.exp (z - s)).re
      rw [hre]
      nlinarith [Real.exp_pos (-s)]
    · obtain ⟨R, hR0, hR⟩ := hC.isBounded.subset_ball_lt 0 0
      refine ⟨R, hR0.le, fun z hz ↦ ?_⟩
      have h1 : ‖z‖ < R := by simpa using hR hz
      change -3 / 2 < (Complex.exp (z - R)).re
      have h2 := (abs_le.1 (Complex.abs_re_le_norm (Complex.exp (z - R)))).1
      rw [Complex.norm_exp] at h2
      have h3 : Real.exp ((z - R).re) ≤ 1 := by
        rw [Real.exp_le_one_iff, Complex.sub_re, Complex.ofReal_re]
        linarith [Complex.re_le_norm z]
      linarith
  have := hA.simplyConnected
  have hs : Surjective (fun w : U ↦ (⟨Complex.exp w, w.1.exp_ne_zero, w.2⟩ : Hp)) := by
    rintro ⟨w, h0, h1⟩
    refine ⟨⟨Complex.log w, ?_⟩, Subtype.ext (Complex.exp_log h0)⟩
    change -3 / 2 < (Complex.exp (Complex.log w)).re
    rwa [Complex.exp_log h0]
  have := hs.pathConnectedSpace hp.continuous
  have : LocallyPathConnectedSpace Hp := isOpen_Hp.locallyPathConnectedSpace
  exact .of_cover _ hp hA

private theorem isOpen_P : IsOpen {z : ℂ | z ≠ 1 ∧ z ≠ -1} := isOpen_ne.inter isOpen_ne


private def pa (w : Hp) : P := ⟨1 + w, by
  refine ⟨by simpa using w.2.1, fun h ↦ ?_⟩
  have h1 := congrArg Complex.re h
  have h2 := w.2.2
  simp at h1
  linarith⟩

private def pb (w : Hp) : P := ⟨-1 - w, by
  refine ⟨fun h ↦ ?_, fun h ↦ w.2.1 ?_⟩
  · have h1 := congrArg Complex.re h
    have h2 := w.2.2
    simp at h1
    linarith
  · linear_combination -h⟩

private theorem isOpenEmbedding_pa : IsOpenEmbedding pa :=
  .of_comp _ isOpen_P.isOpenEmbedding_subtypeVal
    ((Homeomorph.addLeft (1 : ℂ)).isOpenEmbedding.comp isOpen_Hp.isOpenEmbedding_subtypeVal)

private theorem isOpenEmbedding_pb : IsOpenEmbedding pb :=
  .of_comp _ isOpen_P.isOpenEmbedding_subtypeVal
    ((Homeomorph.subLeft (-1 : ℂ)).isOpenEmbedding.comp isOpen_Hp.isOpenEmbedding_subtypeVal)

/-- the overlap strip -/
private abbrev St : Type := {w : ℂ // -3 / 2 < w.re ∧ w.re < -1 / 2}

private theorem isOpen_St : IsOpen {w : ℂ | -3 / 2 < w.re ∧ w.re < -1 / 2} :=
  (isOpen_Ioo (a := (-3 / 2 : ℝ)) (b := -1 / 2)).preimage Complex.continuous_re

private theorem aec_St : AEc St := by
  refine aec_star (c := -1) isOpen_St (by constructor <;> norm_num) (Convex.starConvex ?_ ?_)
  · exact (convex_halfSpace_re_gt (-3 / 2)).inter (convex_halfSpace_re_lt (-1 / 2))
  · constructor <;> norm_num

private theorem St.ne (w : St) : (w : ℂ) ≠ 0 := fun h ↦ by
  have := w.2.2; rw [h] at this; norm_num at this

private def si (w : St) : Hp := ⟨w, w.ne, w.2.1⟩
private def sj (w : St) : Hp := ⟨-2 - w, by
  have h1 := w.2.1
  have h2 := w.2.2
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h3 := congrArg Complex.re h
    simp at h3
    linarith
  · simp
    linarith⟩

private theorem isOpenEmbedding_si : IsOpenEmbedding si :=
  .of_comp _ isOpen_Hp.isOpenEmbedding_subtypeVal isOpen_St.isOpenEmbedding_subtypeVal
private theorem isOpenEmbedding_sj : IsOpenEmbedding sj :=
  .of_comp _ isOpen_Hp.isOpenEmbedding_subtypeVal
    ((Homeomorph.subLeft (-2 : ℂ)).isOpenEmbedding.comp isOpen_St.isOpenEmbedding_subtypeVal)

/-- the angle around `1` -/
private def an1 (z : P) : S1 := ang ⟨z - 1, sub_ne_zero.2 z.2.1⟩
private theorem continuous_an1 : Continuous an1 :=
  continuous_ang.comp (Continuous.subtype_mk (by fun_prop) _)
/-- the angle around `-1` -/
private def an2 (z : P) : S1 := ang ⟨z + 1, fun h ↦ z.2.2 (eq_neg_of_add_eq_zero_left h)⟩
private theorem continuous_an2 : Continuous an2 :=
  continuous_ang.comp (Continuous.subtype_mk (by fun_prop) _)

private theorem pi_pa : Pi1Inj pa := by
  refine Pi1Inj.of_comp continuous_an1 isOpenEmbedding_pa.continuous ?_
  convert pi_hang using 1
  ext w
  exact congrArg ang (Subtype.ext (add_sub_cancel_left _ _))

private theorem pi_pb : Pi1Inj pb := by
  refine Pi1Inj.of_comp (g := fun z : P ↦ ang ⟨-1 - z, fun h ↦ z.2.2 (sub_eq_zero.1 h).symm⟩)
    (continuous_ang.comp (Continuous.subtype_mk (by fun_prop) _)) isOpenEmbedding_pb.continuous ?_
  convert pi_hang using 1
  ext w
  exact congrArg ang (Subtype.ext (sub_sub_cancel _ _))

private theorem asph_P : Asph P := by
  have := aec_St.simplyConnected
  have := mfd_P.locPath
  have := isOpen_St.locallyPathConnectedSpace
  refine asph_union pa pb si sj isOpenEmbedding_pa isOpenEmbedding_pb isOpenEmbedding_si
    isOpenEmbedding_sj (fun w ↦ Subtype.ext ?_) ?_ ?_ pi_pa pi_pb (.simplyConnected _) asph_Hp
    asph_Hp (.of_AEc aec_St)
  · change (1 : ℂ) + w = -1 - (-2 - w)
    ring
  · refine eq_univ_of_forall fun z ↦ ?_
    by_cases hz : -1 / 2 < (z : ℂ).re
    · refine .inl ⟨⟨z - 1, sub_ne_zero.2 z.2.1, ?_⟩, Subtype.ext (add_sub_cancel _ _)⟩
      rw [Complex.sub_re, Complex.one_re]; linarith
    · refine .inr ⟨⟨-1 - z, fun h ↦ z.2.2 (sub_eq_zero.1 h).symm, ?_⟩,
        Subtype.ext (sub_sub_cancel _ _)⟩
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
  · rintro _ ⟨⟨w, rfl⟩, w', h⟩
    refine ⟨⟨w, w.2.2, ?_⟩, rfl⟩
    have h1 : -1 - (w' : ℂ) = 1 + w := congrArg Subtype.val h
    have h2 := congrArg Complex.re h1
    have h3 := w'.2.2
    simp at h2
    linarith

/-- the radii of the three ends -/
private def cr (j : Fin 3) (h : ℝ) : ℝ := if j = 2 then 3 * (1 + h) / h else h / (1 + h)

private theorem cr_pos (j : Fin 3) (h : J0) : 0 < cr j h := by
  have h0 : 0 < (h : ℝ) := h.2
  unfold cr
  split_ifs <;> positivity

private theorem continuous_cr (j : Fin 3) :
    Continuous fun p : S1 × J0 ↦ (cr j p.2 : ℂ) * ee p.1 := by
  refine Continuous.mul (Complex.continuous_ofReal.comp ?_) (continuous_ee.comp continuous_fst)
  have h0 (p : S1 × J0) : 0 < (p.2 : ℝ) := p.2.2
  unfold cr
  split_ifs
  · exact Continuous.div₀ (f := fun p : S1 × J0 ↦ 3 * (1 + (p.2 : ℝ))) (g := fun p ↦ (p.2 : ℝ))
      (by fun_prop) (by fun_prop) fun p ↦ (h0 p).ne'
  · exact Continuous.div₀ (f := fun p : S1 × J0 ↦ (p.2 : ℝ)) (g := fun p ↦ 1 + (p.2 : ℝ))
      (by fun_prop) (by fun_prop) fun p ↦ by have := h0 p; positivity

private theorem cc_zero (p : S1 × J0) : (cc 0 p : ℂ) = 1 + cr 0 p.2 * ee p.1 := rfl
private theorem cc_one (p : S1 × J0) : (cc 1 p : ℂ) = -1 + cr 1 p.2 * ee p.1 := rfl
private theorem cc_two (p : S1 × J0) : (cc 2 p : ℂ) = cr 2 p.2 * ee p.1 := rfl

private theorem continuous_cc (j : Fin 3) : Continuous (cc j) := by
  refine continuous_induced_rng.2 ?_
  match j with
  | 0 => exact (continuous_const.add (continuous_cr 0)).congr fun p ↦ (cc_zero p).symm
  | 1 => exact (continuous_const.add (continuous_cr 1)).congr fun p ↦ (cc_one p).symm
  | 2 => exact (continuous_cr 2).congr fun p ↦ (cc_two p).symm

private theorem outer_ne (t : unitInterval) (p : S1 × J0) :
    (cr 2 p.2 : ℂ) * ee p.1 - ((t : ℝ) : ℂ) ≠ 0 := fun h ↦ by
  have h0 : 0 < (p.2 : ℝ) := p.2.2
  have h1 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_mul, norm_ee, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (cr_pos 2 _), abs_of_nonneg t.2.1, mul_one] at h1
  have h2 : 3 < cr 2 p.2 := by
    simp only [cr, ite_true]
    rw [lt_div_iff₀ h0]
    linarith
  linarith [t.2.2]

private theorem continuous_outer : Continuous fun q : unitInterval × (S1 × J0) ↦
    ang ⟨_, outer_ne q.1 q.2⟩ := by
  refine continuous_ang.comp (Continuous.subtype_mk ?_ _)
  exact ((continuous_cr 2).comp continuous_snd).sub
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))

private theorem pi_cc_two : Pi1Inj (cc 2) := by
  refine Pi1Inj.of_comp continuous_an1 (continuous_cc 2) ?_
  refine Pi1Inj.homotopic (f := ⟨Prod.fst, continuous_fst⟩)
    (g := ⟨an1 ∘ cc 2, continuous_an1.comp (continuous_cc 2)⟩) ⟨?_⟩ (pi_fst_aec aec_J0)
  exact
    { toFun := fun q ↦ ang ⟨_, outer_ne q.1 q.2⟩
      continuous_toFun := continuous_outer
      map_zero_left := fun p ↦ ang_eq (cr_pos 2 p.2) (by simp)
      map_one_left := fun p ↦ congrArg ang (Subtype.ext (by simp [cc_two])) }

private theorem pi_cc_zero : Pi1Inj (cc 0) := by
  refine Pi1Inj.of_comp continuous_an1 (continuous_cc 0) ?_
  convert pi_fst_aec (X := S1) aec_J0 using 1
  ext p
  exact ang_eq (cr_pos 0 p.2) (by simp [cc_zero])

private theorem pi_cc_one : Pi1Inj (cc 1) := by
  refine Pi1Inj.of_comp continuous_an2 (continuous_cc 1) ?_
  convert pi_fst_aec (X := S1) aec_J0 using 1
  ext p
  exact ang_eq (cr_pos 1 p.2) (by simp [cc_one])

/-- the three ends of the pair of pants are injective -/
private theorem pi_cc (j : Fin 3) : Pi1Inj (cc j) :=
  match j with
  | 0 => pi_cc_zero
  | 1 => pi_cc_one
  | 2 => pi_cc_two

end MathlibExt.Topology.AsphericalHomologySphere

end

section
/-! Formal lemmas on `Pi1Inj` used for the pieces of `M`. -/
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere
variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- restrict to a deformation retract of the source -/
private theorem aspgeob_ret {A0 : Type} [TopologicalSpace A0] (f : C(A, B)) (s : C(A0, A))
    (r : C(A, A0))
    (h : (s.comp r).Homotopic (ContinuousMap.id A)) (hs : Pi1Inj (f.comp s)) : Pi1Inj f := by
  have hr : Pi1Inj r := Pi1Inj.of_leftInverse r s h
  have h1 : Pi1Inj ((f.comp s).comp r) :=
    Pi1Inj.comp (g := f.comp s) (f := r) (f.comp s).continuous r.continuous hs hr
  refine Pi1Inj.homotopic ?_ h1
  have := (ContinuousMap.Homotopic.refl f).comp h
  simpa using this

private theorem aspgeob_fst (hC : ∀ (c : C) (γ : Path c c), γ.Homotopic (Path.refl c)) :
    Pi1Inj (Prod.fst : A × C → A) := by
  rintro hf ⟨a, c⟩ γ h
  obtain ⟨F⟩ := h
  obtain ⟨G⟩ := hC c (γ.map continuous_snd)
  exact ⟨(Path.Homotopic.prodHomotopy F G).cast (by ext <;> rfl) (by ext <;> rfl)⟩

private theorem aspgeob_loop_bool {c : Bool} (γ : Path c c) (t : unitInterval) : γ t = c := by
  have := isPreconnected_univ.constant (γ.continuous.continuousOn (s := univ))
    (mem_univ t) (mem_univ 0)
  exact this.trans γ.source

private theorem aspgeob_fst_bool : Pi1Inj (Prod.fst : A × Bool → A) :=
  aspgeob_fst fun c γ ↦ by
    rw [show γ = Path.refl c from Path.ext (funext fun t ↦ aspgeob_loop_bool γ t)]

private theorem aspgeob_fst_sc [SimplyConnectedSpace C] : Pi1Inj (Prod.fst : A × C → A) :=
  aspgeob_fst fun _ _ ↦ SimplyConnectedSpace.paths_homotopic _ _

private theorem aspgeob_bool (f : A × Bool → B) (h : ∀ s, Pi1Inj fun a ↦ f (a, s)) : Pi1Inj f := by
  rintro hf ⟨a, s⟩ γ hγ
  have hs : Continuous (fun x : A ↦ (x, s)) := by fun_prop
  obtain ⟨γ1, e⟩ : ∃ γ1 : Path a a, γ = γ1.map hs := by
    refine ⟨γ.map continuous_fst, Path.ext (funext fun t ↦ Prod.ext rfl ?_)⟩
    exact aspgeob_loop_bool (γ.map continuous_snd) t
  subst e
  exact (h s (hf.comp hs) a γ1 hγ).map ⟨_, hs⟩

/-- pull-back to coverings -/
private theorem aspgeob_cover {A' B' : Type} [TopologicalSpace A'] [TopologicalSpace B']
    {p : A' → A}
    {q : B' → B} {f : A → B} {f' : A' → B'} (hp : IsCoveringMap p) (hs : Surjective p)
    (hq : IsCoveringMap q) (hf' : Continuous f') (hc : ∀ x, q (f' x) = f (p x))
    (hj : ∀ x y, p x = p y → f' x = f' y → x = y) (h : Pi1Inj f') : Pi1Inj f := by
  intro hf a γ hγ
  obtain ⟨a', rfl⟩ := hs a
  let Γ := hp.liftPath γ a' γ.source
  have hΓ : ∀ t, p (Γ t) = γ t := fun t ↦ congrFun (hp.liftPath_lifts γ a' γ.source) t
  have h0 : Γ 0 = a' := hp.liftPath_zero γ a' γ.source
  have h1 : Γ 1 = a' := by
    refine hj _ _ ((hΓ 1).trans γ.target) ?_
    have e0 : (γ.map hf).toContinuousMap 0 = q (f' a') := by
      rw [hc]; exact (γ.map hf).source
    have e0' : (Path.refl (f (p a'))).toContinuousMap 0 = q (f' a') := (hc a').symm
    have e1 := hq.liftPath_apply_one_eq_of_homotopicRel hγ (f' a') e0 e0'
    have e2 : (⟨f', hf'⟩ : C(A', B')).comp Γ =
        hq.liftPath (γ.map hf).toContinuousMap (f' a') e0 := by
      rw [hq.eq_liftPath_iff']
      refine ⟨funext fun t ↦ ?_, congrArg f' h0⟩
      exact (hc _).trans (congrArg f (hΓ t))
    have e3 : ContinuousMap.const _ (f' a') =
        hq.liftPath (Path.refl (f (p a'))).toContinuousMap (f' a') e0' := by
      rw [hq.eq_liftPath_iff']
      exact ⟨funext fun t ↦ hc a', rfl⟩
    rw [← e2, ← e3] at e1
    exact e1
  let Γ' : Path a' a' := ⟨Γ, h0, h1⟩
  have e : γ = Γ'.map hp.continuous := Path.ext (funext fun t ↦ (hΓ t).symm)
  have hfp : Pi1Inj (f ∘ p) := by
    have := Pi1Inj.comp hq.continuous hf' (Pi1Inj.covering hq) h
    rwa [show q ∘ f' = f ∘ p from funext hc] at this
  have := hfp (hf.comp hp.continuous) a' Γ' (by rw [e] at hγ; exact hγ)
  rw [e]
  exact this.map ⟨p, hp.continuous⟩

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Elementary spaces: the half line, the punctured plane in polar coordinates. -/
noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

/-- the half line is a line -/
private def aspgeobRp : ℝ ≃ₜ Rp := Real.expOrderIso.toHomeomorph

private instance aspgeob_sc_Rp : SimplyConnectedSpace Rp :=
  have : ContractibleSpace Rp := aspgeobRp.symm.contractibleSpace
  inferInstance

private theorem aspgeob_mfd_Rp : Mfd 1 Rp := Mfd.homeo aspgeobRp Mfd.real

private theorem aspgeob_real : Asph ℝ := Asph.of_AEc (AEc.of_tietze.{0} ℝ)
private theorem aspgeob_Rp : Asph Rp := Asph.homeo aspgeobRp aspgeob_real

/-- polar coordinates -/
private def aspgeobPolar : Cs ≃ₜ S1 × ℝ where
  toFun w := (ang w, Real.log ‖(w : ℂ)‖)
  invFun p := ⟨(Real.exp p.2 : ℝ) * ee p.1,
    mul_ne_zero (by exact_mod_cast (Real.exp_pos p.2).ne') (ee_ne _)⟩
  left_inv w := by
    have := norm_ne_zero_iff.mpr w.2
    refine Subtype.ext ?_
    have h : ((‖(w : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this
    simp only [ee_ang, Real.exp_log (norm_pos_iff.mpr w.2)]
    field_simp
  right_inv p := by
    refine Prod.ext (ang_eq (Real.exp_pos _) rfl) ?_
    simp only [norm_mul, norm_ee, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos p.2).le, Real.log_exp]
  continuous_toFun := by
    refine continuous_ang.prodMk ?_
    exact (continuous_subtype_val.norm).log fun w ↦ norm_ne_zero_iff.mpr w.2
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have := continuous_ee
    fun_prop

private instance aspgeob_pc_Cs : PathConnectedSpace Cs :=
  aspgeobPolar.symm.surjective.pathConnectedSpace aspgeobPolar.symm.continuous

/-- products of aspherical connected manifolds -/
private theorem aspgeob_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] {m n : ℕ} (mX : Mfd m X) (mY : Mfd n Y)
    (hX : Asph X) (hY : Asph Y) : Asph (X × Y) := by
  have := mX.locPath
  have := mY.locPath
  have := mX.semi
  have := mY.semi
  exact Asph.prod hX hY

private theorem aspgeob_Cs : Asph Cs :=
  Asph.homeo aspgeobPolar.symm (aspgeob_prod Mfd.circle Mfd.real Asph.circle aspgeob_real)

private theorem aspgeob_SCs : Asph (S1 × Cs) :=
  aspgeob_prod Mfd.circle mfdA_Cs Asph.circle aspgeob_Cs

private theorem aspgeob_ann : Asph (S1 × Rp) :=
  aspgeob_prod Mfd.circle aspgeob_mfd_Rp Asph.circle aspgeob_Rp

private theorem aspgeob_tube : Asph ((S1 × Rp) × J) :=
  aspgeob_prod (Mfd.circle.prod aspgeob_mfd_Rp) Mfd.real aspgeob_ann aspgeob_real

private theorem aspgeob_FJ : Asph (F × J) := aspgeob_prod mfd_F Mfd.real asph_F aspgeob_real

private theorem asph_E : Asph E := by
  have := mfd_E.locPath
  refine Asph.of_covering (Topology.MappingTorus.projection AF)
    (Topology.MappingTorus.cyclic_cover AF).1 ?_
    (aspgeob_prod Mfd.real mfd_F aspgeob_real asph_F)
  exact E_surjective

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! The cusp of the trefoil exterior. -/
noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

private theorem aspgeob_continuous_om : Continuous fun w : Cs ↦ om w := by
  have hd : Continuous fun w : Cs ↦ (4 * ‖(w : ℂ)‖ * (1 + ‖(w : ℂ)‖) : ℂ) := by fun_prop
  refine Continuous.div (f := fun w : Cs ↦ (w : ℂ)) continuous_subtype_val hd fun w ↦ ?_
  have h : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr w.2
  have h2 : 4 * ‖(w : ℂ)‖ * (1 + ‖(w : ℂ)‖) ≠ 0 := by positivity
  exact_mod_cast h2

/-- the rotated cusp on the fibre -/
private def aspgeobR (p : ℝ × Cs) : F :=
  ⟨dsc (Complex.exp (Real.pi * p.1 / 3 * Complex.I) * om p.2), om_ne p.2 p.1⟩

private theorem aspgeob_continuous_R : Continuous aspgeobR := by
  refine Continuous.subtype_mk (continuous_dsc.comp ?_) _
  exact Continuous.mul (by fun_prop) (aspgeob_continuous_om.comp continuous_snd)

private theorem aspgeob_om_polar (φ : S1) : om (aspgeobPolar.symm (φ, 0)) = (rr 1 : ℝ) * ee φ := by
  have h : ((aspgeobPolar.symm (φ, 0) : Cs) : ℂ) = ee φ := by
    change ((Real.exp 0 : ℝ) : ℂ) * ee φ = ee φ
    simp
  rw [h, om, norm_ee, rr]
  push_cast
  ring

/-- one meridian circle in the fibre -/
private theorem aspgeob_R0 : Pi1Inj (fun w : Cs ↦ aspgeobR (0, w)) := by
  have hc : Continuous fun w : Cs ↦ aspgeobR (0, w) := aspgeob_continuous_R.comp (by fun_prop)
  have hs : Continuous fun φ : S1 ↦ aspgeobPolar.symm (φ, 0) :=
    aspgeobPolar.symm.continuous.comp (by fun_prop)
  refine aspgeob_ret ⟨_, hc⟩ ⟨_, hs⟩ ⟨ang, continuous_ang⟩ ⟨?_⟩ ?_
  · exact
      { toFun := fun x ↦ aspgeobPolar.symm ((aspgeobPolar x.2).1, (x.1 : ℝ) * (aspgeobPolar x.2).2)
        continuous_toFun := by
          have := aspgeobPolar.continuous
          exact aspgeobPolar.symm.continuous.comp (by fun_prop)
        map_zero_left := fun x ↦ by simp; rfl
        map_one_left := fun x ↦ by simp }
  · convert pi_a using 1
    funext φ
    refine Subtype.ext ?_
    change dsc (_ * om (aspgeobPolar.symm (φ, 0))) = dsc _
    rw [aspgeob_om_polar]
    simp

/-- the cusp on the infinite cyclic cover -/
private def aspgeobCu (p : ℝ × Cs) : ℝ × F := (p.1, aspgeobR p)

private theorem aspgeob_continuous_Cu : Continuous aspgeobCu :=
    continuous_fst.prodMk aspgeob_continuous_R

private theorem aspgeob_pi_Cu : Pi1Inj aspgeobCu := by
  have h0 : Pi1Inj (Prod.map (id : ℝ → ℝ) fun w : Cs ↦ aspgeobR (0, w)) :=
    Pi1Inj.prodMap continuous_id (aspgeob_continuous_R.comp (by fun_prop)) piForm_id aspgeob_R0
  have hc : Continuous (Prod.map (id : ℝ → ℝ) fun w : Cs ↦ aspgeobR (0, w)) :=
    continuous_id.prodMap (aspgeob_continuous_R.comp (by fun_prop))
  refine Pi1Inj.homotopic (f := ⟨_, hc⟩) (g := ⟨_, aspgeob_continuous_Cu⟩) ⟨?_⟩ h0
  exact
    { toFun := fun x ↦ (x.2.1, aspgeobR ((x.1 : ℝ) * x.2.1, x.2.2))
      continuous_toFun := by
        refine Continuous.prodMk (by fun_prop) (aspgeob_continuous_R.comp (by fun_prop))
      map_zero_left := fun x ↦ by simp [Prod.map]
      map_one_left := fun x ↦ by simp [aspgeobCu] }

/-- the cusp of the trefoil exterior is incompressible -/
private theorem pi_cu : Pi1Inj cu := by
  refine aspgeob_cover (p := Prod.map (fun t : ℝ ↦ (t : S1)) (id : Cs → Cs))
    (q := Topology.MappingTorus.projection AF) (f' := aspgeobCu)
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).prodMap (Homeomorph.refl Cs).isCoveringMap)
    (Prod.map_surjective.mpr ⟨QuotientAddGroup.mk_surjective, surjective_id⟩)
    (Topology.MappingTorus.cyclic_cover AF).1 aspgeob_continuous_Cu (fun x ↦ rfl) ?_
    aspgeob_pi_Cu
  intro x y h1 h2
  exact Prod.ext (congrArg (fun z : ℝ × F ↦ z.1) h2) (congrArg (fun z : S1 × Cs ↦ z.2) h1)

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! The piece `K`. -/
noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

private theorem aspgeob_continuous_tw (ε : Bool) :
    Continuous fun p : Rp × J ↦ tw ε (zz p.1 p.2) := by
  have hz : Continuous fun p : Rp × J ↦ zz p.1 p.2 := by
    refine Complex.equivRealProdCLM.symm.continuous.comp
      (g := fun q : ℝ × ℝ ↦ Complex.equivRealProdCLM.symm q)
      (f := fun p : Rp × J ↦ ((p.1 : ℝ), p.2)) ?_
    fun_prop
  cases ε
  · simpa [tw] using continuous_const
  · simp only [tw, ite_true]
    refine Continuous.div_const ?_ _
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    exact (Complex.continuousAt_arg (Or.inl p.1.2)).comp hz.continuousAt

private theorem aspgeob_ksi : Pi1Inj ksi :=
  Pi1Inj.prodMap isOpenEmbedding_po.continuous continuous_id pi_po piForm_id

private theorem aspgeob_ksj (ε : Bool) : Pi1Inj (ksj ε) := by
  have hc := (isOpenEmbedding_ksj ε).continuous
  refine Pi1Inj.of_comp (g := (Prod.fst : S1 × Cs → S1)) continuous_fst hc ?_
  have h0 : Pi1Inj (fun w : (S1 × Rp) × J ↦ w.1.1) :=
    Pi1Inj.comp (g := (Prod.fst : S1 × Rp → S1)) (f := (Prod.fst : (S1 × Rp) × J → S1 × Rp))
      continuous_fst continuous_fst aspgeob_fst_sc aspgeob_fst_sc
  refine Pi1Inj.homotopic (f := ⟨fun w : (S1 × Rp) × J ↦ w.1.1, by fun_prop⟩)
    (g := ⟨_, continuous_fst.comp hc⟩) ⟨?_⟩ h0
  have ht := aspgeob_continuous_tw ε
  exact
    { toFun := fun x ↦ x.2.1.1 + (((x.1 : ℝ) * tw ε (zz x.2.1.2 x.2.2) : ℝ) : S1)
      continuous_toFun := by
        refine (by fun_prop : Continuous fun x : unitInterval × ((S1 × Rp) × J) ↦ x.2.1.1).add
          ((AddCircle.continuous_mk' (1 : ℝ)).comp ?_)
        refine Continuous.mul (by fun_prop) ?_
        exact ht.comp (by fun_prop :
          Continuous fun x : unitInterval × ((S1 × Rp) × J) ↦ (x.2.1.2, x.2.2))
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp [ksj] }

private theorem aspgeob_kg (ε : Bool) : Pi1Inj (kg ε).inl ∧ Pi1Inj (kg ε).inr :=
  pi1Inj_union (kg ε).inl (kg ε).inr (kg ε).i (kg ε).j (kg ε).isOpenEmbedding_inl
    (kg ε).isOpenEmbedding_inr (kg ε).hi (kg ε).hj (kg ε).inl_i (kg ε).range_union
    (kg ε).range_inter.subset aspgeob_ksi (aspgeob_ksj ε)

/-- the torus end of `K` is incompressible -/
private theorem pi_Kcusp (ε : Bool) : Pi1Inj (kg ε).inr := (aspgeob_kg ε).2

private theorem asph_K (ε : Bool) : Asph (K ε) := by
  have := (mfd_K ε).locPath
  have := normal_of_mfd (mfd_K ε)
  exact asph_union (kg ε).inl (kg ε).inr (kg ε).i (kg ε).j (kg ε).isOpenEmbedding_inl
    (kg ε).isOpenEmbedding_inr (kg ε).hi (kg ε).hj (kg ε).inl_i (kg ε).range_union
    (kg ε).range_inter.subset (aspgeob_kg ε).1 (aspgeob_kg ε).2
    (Pi1Inj.comp (kg ε).continuous_inl (kg ε).hi.continuous (aspgeob_kg ε).1 aspgeob_ksi)
    aspgeob_FJ aspgeob_SCs aspgeob_tube

/-! ### the end of `K` -/

/-- overlap of the end and the tube -/
private def aspgeobI (w : (F × J0) × Bool) : Sg × J0 := (sg.inl (w.1.1, w.2), w.1.2)
private def aspgeobJ (ε : Bool) (w : (F × J0) × Bool) : F × J :=
  if w.2 then (w.1.1, J.pos w.1.2) else (BF ε w.1.1, J.neg w.1.2)

private theorem aspgeob_isOpenEmbedding_I : IsOpenEmbedding aspgeobI := by
  let e : (F × J0) × Bool ≃ₜ (F × Bool) × J0 :=
    { toFun := fun w ↦ ((w.1.1, w.2), w.1.2)
      invFun := fun w ↦ ((w.1.1, w.2), w.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (sg.isOpenEmbedding_inl.prodMap .id).comp e.isOpenEmbedding

private theorem aspgeob_kaK_I (ε : Bool) (w : (F × J0) × Bool) :
    kaK ε (aspgeobI w) = (kg ε).inl (aspgeobJ ε w) := by
  rcases w with ⟨⟨v, h⟩, s⟩
  cases s <;> rfl

private theorem aspgeob_continuous_J (ε : Bool) : Continuous (aspgeobJ ε) := by
  refine continuous_prod_of_discrete_right.mpr fun s ↦ ?_
  have := (BF ε).continuous
  cases s
  · change Continuous fun a : F × J0 ↦ ((BF ε a.1, -(a.2 : ℝ)) : F × J)
    fun_prop
  · change Continuous fun a : F × J0 ↦ ((a.1, (a.2 : ℝ)) : F × J)
    fun_prop

private theorem aspgeob_isOpenEmbedding_J (ε : Bool) : IsOpenEmbedding (aspgeobJ ε) := by
  have h : IsOpenEmbedding ((kg ε).inl ∘ aspgeobJ ε) := by
    have := (isOpenEmbedding_kaK ε).comp aspgeob_isOpenEmbedding_I
    rwa [show kaK ε ∘ aspgeobI = (kg ε).inl ∘ aspgeobJ ε from funext (aspgeob_kaK_I ε)] at this
  exact IsOpenEmbedding.of_comp _ (kg ε).isOpenEmbedding_inl h

private theorem aspgeob_pi_I : Pi1Inj aspgeobI := by
  refine aspgeob_bool _ fun s ↦ ?_
  exact Pi1Inj.prodMap (f := fun v : F ↦ sg.inl (v, s)) (g := (id : J0 → J0))
    (sg.continuous_inl.comp (by fun_prop)) continuous_id (pi_half s) piForm_id

private theorem aspgeob_pi_J (ε : Bool) : Pi1Inj (aspgeobJ ε) := by
  have hc := aspgeob_continuous_J ε
  refine aspgeob_bool _ fun s ↦ ?_
  refine Pi1Inj.of_comp (g := (Prod.fst : F × J → F)) continuous_fst
    (hc.comp (by fun_prop : Continuous fun a : F × J0 ↦ (a, s))) ?_
  cases s
  · exact Pi1Inj.comp (g := BF ε) (f := (Prod.fst : F × J0 → F)) (BF ε).continuous
      continuous_fst (Pi1Inj.homeo _) aspgeob_fst_sc
  · exact aspgeob_fst_sc (A := F) (C := J0)

private theorem aspgeob_root {w : ℂ} (hw : w ≠ 0) :
    ∃ z : ℂ, z ^ 2 = w ∧ (0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact hw hz.symm
  rcases lt_trichotomy z.im 0 with h | h | h
  · exact ⟨-z, by simpa using hz, Or.inl (by simpa using h)⟩
  · have hr : z.re ≠ 0 := fun h' ↦ hz0 (Complex.ext h' h)
    rcases hr.lt_or_gt with h' | h'
    · exact ⟨-z, by simpa using hz, Or.inr ⟨by simpa using h, by simpa using h'⟩⟩
    · exact ⟨z, hz, Or.inr ⟨h, h'⟩⟩
  · exact ⟨z, hz, Or.inl h⟩

private theorem aspgeob_cover_K (ε : Bool) : range (kaK ε) ∪ range (kg ε).inl = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  rcases (kg ε).cases x with ⟨a, rfl⟩ | ⟨⟨φ, w, hw⟩, rfl⟩
  · exact Or.inr ⟨a, rfl⟩
  · obtain ⟨z, rfl, h | ⟨h, h'⟩⟩ := aspgeob_root hw
    · refine Or.inl ⟨(sg.inr (φ - (tw ε z : ℝ), z.re), ⟨z.im, h⟩), ?_⟩
      change (kg ε).inr _ = _
      refine congrArg _ (Prod.ext ?_ (Subtype.ext rfl))
      exact sub_add_cancel φ _
    · refine Or.inr ⟨ksi ((φ - (tw ε z : ℝ), ⟨z.re, h'⟩), 0), ?_⟩
      refine ((kg ε).inl_i _).trans (congrArg _ ?_)
      have hz : zz z.re 0 = z := Complex.ext rfl h.symm
      refine Prod.ext ?_ (Subtype.ext ?_)
      · change φ - _ + ((tw ε (zz z.re 0) : ℝ) : S1) = φ
        rw [hz, sub_add_cancel]
      · change zz z.re 0 ^ 2 = z ^ 2
        rw [hz]

private theorem aspgeob_sq {X h X' h' : ℝ} (hX : 0 < X) (e : zz X h ^ 2 = zz X' h' ^ 2) :
    X' ≠ 0 := by
  rintro rfl
  have h1 := congrArg Complex.re e
  have h2 := congrArg Complex.im e
  simp only [zz, sq, Complex.mul_re, Complex.mul_im] at h1 h2
  have h3 : h = 0 := by
    have : X * h = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hX.ne'
  subst h3
  nlinarith

private theorem aspgeob_inter_K (ε : Bool) :
    range (kaK ε) ∩ range (kg ε).inl ⊆ range (kaK ε ∘ aspgeobI) := by
  rintro _ ⟨⟨⟨x, h⟩, rfl⟩, ⟨a, ha⟩⟩
  rcases sg.cases x with ⟨⟨v, s⟩, rfl⟩ | ⟨⟨φ, X⟩, rfl⟩
  · exact ⟨((v, h), s), rfl⟩
  · change (kg ε).inl a = (kg ε).inr _ at ha
    obtain ⟨⟨⟨φ', X'⟩, h'⟩, -, hw⟩ := (kg ε).inl_eq_inr.mp ha
    have h2 : zz X' h' ^ 2 = zz X h ^ 2 := congrArg (fun p : S1 × Cs ↦ (p.2 : ℂ)) hw
    have hX := aspgeob_sq X'.2 h2
    rcases hX.lt_or_gt with hX | hX
    · refine ⟨((po (φ, ⟨-X, neg_pos.mpr hX⟩), h), false), ?_⟩
      refine congrArg (fun y ↦ kaK ε (y, h))
        ((sg.inl_i ((φ, ⟨-X, neg_pos.mpr hX⟩), false)).trans ?_)
      refine congrArg sg.inr (Prod.ext rfl ?_)
      simp [sg, sgj]
    · refine ⟨((po (φ, ⟨X, hX⟩), h), true), ?_⟩
      refine congrArg (fun y ↦ kaK ε (y, h)) ((sg.inl_i ((φ, ⟨X, hX⟩), true)).trans ?_)
      refine congrArg sg.inr (Prod.ext rfl ?_)
      simp [sg, sgj]

/-- the end of `K` is incompressible -/
private theorem pi_kaK (ε : Bool) : Pi1Inj (kaK ε) :=
  (pi1Inj_union (kaK ε) (kg ε).inl aspgeobI (aspgeobJ ε) (isOpenEmbedding_kaK ε)
    (kg ε).isOpenEmbedding_inl aspgeob_isOpenEmbedding_I (aspgeob_isOpenEmbedding_J ε)
    (aspgeob_kaK_I ε) (aspgeob_cover_K ε) (aspgeob_inter_K ε) aspgeob_pi_I
    (aspgeob_pi_J ε)).1

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Asphericity of `E`, `K`, `H` and `M`; incompressibility of their ends. -/
noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

private theorem aspgeob_hg (ε : Bool) : Pi1Inj (hg ε).inl ∧ Pi1Inj (hg ε).inr :=
  pi1Inj_union (hg ε).inl (hg ε).inr (hg ε).i (hg ε).j (hg ε).isOpenEmbedding_inl
    (hg ε).isOpenEmbedding_inr (hg ε).hi (hg ε).hj (hg ε).inl_i (hg ε).range_union
    (hg ε).range_inter.subset (pi_Kcusp ε) pi_cu

private theorem asph_H (ε : Bool) : Asph (H ε) := by
  have := (mfd_H ε).locPath
  have := normal_of_mfd (mfd_H ε)
  exact asph_union (hg ε).inl (hg ε).inr (hg ε).i (hg ε).j (hg ε).isOpenEmbedding_inl
    (hg ε).isOpenEmbedding_inr (hg ε).hi (hg ε).hj (hg ε).inl_i (hg ε).range_union
    (hg ε).range_inter.subset (aspgeob_hg ε).1 (aspgeob_hg ε).2
    (Pi1Inj.comp (hg ε).continuous_inl (hg ε).hi.continuous (aspgeob_hg ε).1 (pi_Kcusp ε))
    (asph_K ε) asph_E aspgeob_SCs

private theorem pi_ka (ε : Bool) : Pi1Inj (ka ε) :=
  Pi1Inj.comp (hg ε).continuous_inl (isOpenEmbedding_kaK ε).continuous (aspgeob_hg ε).1 (pi_kaK ε)

/-- the shear of the overlap -/
private def aspgeobShear (j : Fin 3) : (Sg × J0) × S1 ≃ₜ Sg × (S1 × J0) where
  toFun w := (w.1.1, (w.2 + ta j w.1.1, w.1.2))
  invFun w := ((w.1, w.2.2), w.2.1 - ta j w.1)
  left_inv w := by simp
  right_inv w := by simp
  continuous_toFun := by have := continuous_ta j; fun_prop
  continuous_invFun := by have := continuous_ta j; fun_prop

private theorem aspgeob_mi : Pi1Inj mi := by
  have hc : ∀ j, Continuous (Prod.map (id : Sg → Sg) (cc j)) := fun j ↦
    continuous_id.prodMap (continuous_cc j)
  refine Pi1Inj.sigmaDesc (A := fun _ : Fin 3 ↦ (Sg × J0) × S1)
    (fun j ↦ Prod.map (id : Sg → Sg) (cc j) ∘ aspgeobShear j)
    (fun j ↦ (hc j).comp (aspgeobShear j).continuous) fun j ↦ ?_
  exact Pi1Inj.comp (hc j) (aspgeobShear j).continuous
    (Pi1Inj.prodMap continuous_id (continuous_cc j) piForm_id (pi_cc j)) (Pi1Inj.homeo _)

private theorem aspgeob_mj : Pi1Inj mj := by
  have hc : ∀ j, Continuous (Prod.map (ka (eps j)) (id : S1 → S1)) := fun j ↦
    (isOpenEmbedding_ka _).continuous.prodMap continuous_id
  exact Pi1Inj.sigma (A := fun _ : Fin 3 ↦ (Sg × J0) × S1) (B := fun j ↦ H (eps j) × S1)
    (fun j ↦ Prod.map (ka (eps j)) (id : S1 → S1)) hc fun j ↦
    Pi1Inj.prodMap (isOpenEmbedding_ka _).continuous continuous_id (pi_ka _) piForm_id

private theorem aspgeob_sigma {X : Fin 3 → Type} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, Asph (X i)) :
    Asph (Σ i, X i) := by
  refine Asph.disjoint (fun i ↦ (Sigma.mk i : X i → Σ i, X i)) (fun i ↦ .sigmaMk) ?_
    (fun y ↦ ⟨y.1, y.2, rfl⟩) h
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact hij (congrArg Sigma.fst hy).symm

private theorem aspgeob_VM : Asph VM :=
  aspgeob_sigma fun _ ↦ aspgeob_prod (mfd_H _) Mfd.circle (asph_H _) Asph.circle

private theorem aspgeob_WM : Asph WM :=
  aspgeob_sigma fun _ ↦ aspgeob_prod (mfd_Sg.prod aspgeob_mfd_Rp) Mfd.circle
    (aspgeob_prod mfd_Sg aspgeob_mfd_Rp asph_Sg aspgeob_Rp) Asph.circle

private theorem asph_M : Asph M := by
  have := mfd_M.locPath
  have := normal_of_mfd mfd_M
  have h := pi1Inj_union mg.inl mg.inr mg.i mg.j mg.isOpenEmbedding_inl mg.isOpenEmbedding_inr
    mg.hi mg.hj mg.inl_i mg.range_union mg.range_inter.subset aspgeob_mi aspgeob_mj
  exact asph_union mg.inl mg.inr mg.i mg.j mg.isOpenEmbedding_inl mg.isOpenEmbedding_inr
    mg.hi mg.hj mg.inl_i mg.range_union mg.range_inter.subset h.1 h.2
    (Pi1Inj.comp mg.continuous_inl mg.hi.continuous h.1 aspgeob_mi)
    (aspgeob_prod mfd_Sg mfd_P asph_Sg asph_P) aspgeob_VM aspgeob_WM

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Integral singular homology as modules, for spaces in `Type`. -/

noncomputable section
open CategoryTheory AlgebraicTopology Topology Set
namespace MathlibExt.Topology.AsphericalHomologySphere

/-- integral singular homology as an integer-graded theory -/
private abbrev Th : TopPair.HomologyTheoryData.{0} (ModuleCat.{0} ℤ) :=
  singularHomologyIntData (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ)

/-- homology in degree `n` -/
private def HH (n : ℤ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ := (Th.H n).obj
    (TopCat.of X)

/-- the induced map -/
private def hmap (n : ℤ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    HH n X →ₗ[ℤ] HH n Y := ((Th.H n).map (TopCat.ofHom f)).hom

/-- an open cover by two pieces, with the overlap, given by open embeddings -/
private structure Sq (X A B W : Type) [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace W] where
  a : C(A, X)
  b : C(B, X)
  i : C(W, A)
  j : C(W, B)
  ha : IsOpenEmbedding a
  hb : IsOpenEmbedding b
  hi : IsOpenEmbedding i
  hj : IsOpenEmbedding j
  hij : ∀ w, a (i w) = b (j w)
  hc : range a ∪ range b = univ
  hW : range a ∩ range b ⊆ range (a ∘ i)

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Homology interface, first half: functoriality, homotopy invariance, degree zero, finite
disjoint unions, the Mayer–Vietoris sequence of a square of open embeddings, the circle. -/
noncomputable section
open CategoryTheory AlgebraicTopology Topology Set Function
namespace MathlibExt.Topology.AsphericalHomologySphere
variable {X Y Z A B W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W]

private theorem hmap_id (n : ℤ) (x : HH n X) : hmap n (ContinuousMap.id X) x = x := by
  change ((Th.H n).map (𝟙 (TopCat.of X))).hom x = x
  rw [(Th.H n).map_id]; rfl

private theorem hmap_comp (n : ℤ) (g : C(Y, Z)) (f : C(X, Y)) (x : HH n X) :
    hmap n (g.comp f) x = hmap n g (hmap n f x) := by
  change ((Th.H n).map (TopCat.ofHom f ≫ TopCat.ofHom g)).hom x = _
  rw [(Th.H n).map_comp]; rfl

private theorem hmap_homotopic (n : ℤ) {f g : C(X, Y)} (h : f.Homotopic g) : hmap n f =
    hmap n g := by
  have H : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := h.some
  exact congrArg ModuleCat.Hom.hom
    (TopPair.HomologyPretheory.absoluteMap_eq_of_homotopy Th H n)

/-- a homotopy equivalence is bijective on homology -/
private theorem hmap_bijective (n : ℤ) (f : C(X, Y)) (g : C(Y, X))
    (h1 : (g.comp f).Homotopic (ContinuousMap.id X))
    (h2 : (f.comp g).Homotopic (ContinuousMap.id Y)) : Bijective (hmap n f) := by
  refine bijective_iff_has_inverse.2 ⟨hmap n g, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [← hmap_comp, hmap_homotopic n h1, hmap_id]
  · rw [← hmap_comp, hmap_homotopic n h2, hmap_id]

private theorem HH_neg (n : ℤ) (hn : n < 0) (X : Type) [TopologicalSpace X] : Subsingleton
    (HH n X) :=
  ModuleCat.subsingleton_of_isZero
    (isZero_singularHomologyIntFunctor_of_neg (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) n hn _)

private theorem HH_contractible (n : ℤ) (hn : n ≠ 0) (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] :
    Subsingleton (HH n X) :=
  ModuleCat.subsingleton_of_isZero (TopPair.OrdinaryHomologyTheory.isZero_of_contractible
    (singularHomologyIntTheory (ModuleCat.of ℤ ℤ)) n hn X)

/-- constant maps vanish in nonzero degree -/
private theorem hmap_const (n : ℤ) (hn : n ≠ 0) (y : Y) (x : HH n X) :
    hmap n (ContinuousMap.const X y) x = 0 := by
  have := HH_contractible n hn Unit
  have h : ContinuousMap.const X y =
    (ContinuousMap.const Unit y).comp (ContinuousMap.const X ()) := rfl
  rw [h, hmap_comp, Subsingleton.elim (hmap n (ContinuousMap.const X ()) x) 0, map_zero]

/-- the comparison with natural-number degrees -/
private def natIso (n : ℕ) (X : Type) [TopologicalSpace X] : HH n X ≅
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) :=
  (singularHomologyNatToIntIso (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) n).app (TopCat.of X)

/-- degree zero of path-connected spaces -/
private theorem HH_zero_iso (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    Nonempty (HH 0 X ≃ₗ[ℤ] ℤ) := by
  have : PathConnectedSpace (TopCat.of X) := ‹_›
  have h : IsIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ)) := inferInstance
  exact ⟨(natIso 0 X ≪≫ asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ))).toLinearEquiv⟩

private theorem hmap_zero_bijective [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) :
    Bijective (hmap 0 f) := by
  have : PathConnectedSpace (TopCat.of X) := ‹_›
  have : PathConnectedSpace (TopCat.of Y) := ‹_›
  have h := TopCat.isIso_singularHomologyMap_zero_of_pathConnected (TopCat.ofHom f)
    (ModuleCat.of ℤ ℤ)
  have h' : IsIso ((Th.H 0).map (TopCat.ofHom f)) :=
    (NatIso.isIso_map_iff (singularHomologyNatToIntIso (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 0)
      (TopCat.ofHom f)).2 h
  exact (asIso ((Th.H 0).map (TopCat.ofHom f))).toLinearEquiv.bijective

section
open Limits

private instance {J : Type} :
    (colim (J := Discrete J) (C := ModuleCat.{0} ℤ)).PreservesHomology := by
  have : PreservesFiniteLimits (colim (J := Discrete J) (C := ModuleCat.{0} ℤ)) := inferInstance
  have : PreservesFiniteColimits (colim (J := Discrete J) (C := ModuleCat.{0} ℤ)) := inferInstance
  infer_instance

private instance {J : Type} (n : ℕ) : PreservesColimitsOfShape (Discrete J)
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)) := by
  have h : (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ) =
      (singularChainComplexFunctor (C := ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n := rfl
  rw [h]
  infer_instance

/-- a finite coproduct of modules, elementwise -/
private theorem bij_of_cofan {ι : Type} [Fintype ι] {M : ι → ModuleCat.{0} ℤ} (c : Cofan M)
    (hc : IsColimit c) : Bijective (fun x : ∀ i, M i ↦ ∑ i, (c.inj i).hom (x i)) := by
  classical
  let p : ∀ i, c.pt ⟶ M i := fun i ↦ Cofan.IsColimit.desc hc
    (fun j ↦ if h : j = i then eqToHom (by rw [h]) else 0)
  have hp : ∀ i j (x : M j), (p i).hom ((c.inj j).hom x) =
      if h : j = i then h ▸ x else 0 := by
    intro i j x
    have := congrArg (fun f ↦ f.hom x) (Cofan.IsColimit.fac hc
      (fun j ↦ if h : j = i then eqToHom (by rw [h]) else 0) j)
    refine this.trans ?_
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hs : ∑ i, p i ≫ c.inj i = 𝟙 c.pt := by
    refine Cofan.IsColimit.hom_ext hc _ _ fun j ↦ ?_
    ext x
    have : ∑ i, (c.inj i).hom (if h : j = i then h ▸ x else 0) = (c.inj j).hom x := by
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [dite_eq_right (Ne.symm hi), map_zero])
        (by simp), dite_eq_left rfl]
    simpa [ModuleCat.hom_sum, hp] using this
  have h1 : ∀ i (x : ∀ i, M i), (p i).hom (∑ j, (c.inj j).hom (x j)) = x i := by
    intro i x
    rw [map_sum, Finset.sum_eq_single i (fun j _ hj ↦ by rw [hp, dite_eq_right hj]) (by simp), hp,
      dite_eq_left rfl]
  refine ⟨fun x y h ↦ funext fun i ↦ ?_, fun y ↦ ⟨fun i ↦ (p i).hom y, ?_⟩⟩
  · rw [← h1 i x, ← h1 i y]; exact congrArg _ h
  · have := congrArg (fun f ↦ f.hom y) hs
    simpa [ModuleCat.hom_sum] using this

end

/-- finite disjoint unions -/
private theorem HH_sigma {ι : Type} [Fintype ι] (Xs : ι → Type) [∀ i, TopologicalSpace (Xs i)]
    (n : ℤ) :
    Bijective (fun c : ∀ i, HH n (Xs i) ↦
      ∑ i, hmap n (⟨Sigma.mk i, continuous_sigmaMk⟩ : C(Xs i, Σ i, Xs i)) (c i)) := by
  rcases lt_or_ge n 0 with hn | hn
  · have := fun i ↦ HH_neg n hn (Xs i)
    have := HH_neg n hn (Σ i, Xs i)
    exact ⟨injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have : Limits.PreservesColimitsOfShape (Discrete ι) (Th.H (k : ℤ)) :=
      Limits.preservesColimitsOfShape_of_natIso
        (singularHomologyNatToIntIso (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) k).symm
    have h := Limits.isColimitCofanMkObjOfIsColimit (Th.H (k : ℤ)) _ _
      (TopCat.sigmaCofanIsColimit (fun i ↦ TopCat.of (Xs i)))
    exact bij_of_cofan _ h


/-! ### exactness through a biproduct, elementwise -/

section biprod
open Limits
variable {P Q M N : ModuleCat.{0} ℤ}

private theorem bp_exists (a : P) (b : Q) : ∃ y : (P ⊞ Q : ModuleCat.{0} ℤ),
    (biprod.fst : P ⊞ Q ⟶ P).hom y = a ∧ (biprod.snd : P ⊞ Q ⟶ Q).hom y = b := by
  refine ⟨(biprod.inl : P ⟶ P ⊞ Q).hom a + (biprod.inr : Q ⟶ P ⊞ Q).hom b, ?_, ?_⟩
  · have h1 := congrArg (fun k ↦ k.hom a) (biprod.inl_fst (X := P) (Y := Q))
    have h2 := congrArg (fun k ↦ k.hom b) (biprod.inr_fst (X := P) (Y := Q))
    rw [map_add]
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero a)
  · have h1 := congrArg (fun k ↦ k.hom a) (biprod.inl_snd (X := P) (Y := Q))
    have h2 := congrArg (fun k ↦ k.hom b) (biprod.inr_snd (X := P) (Y := Q))
    rw [map_add]
    exact (congrArg₂ (· + ·) h1 h2).trans (zero_add b)

private theorem bp_eq (y : (P ⊞ Q : ModuleCat.{0} ℤ)) :
    (biprod.inl : P ⟶ P ⊞ Q).hom ((biprod.fst : P ⊞ Q ⟶ P).hom y) +
      (biprod.inr : Q ⟶ P ⊞ Q).hom ((biprod.snd : P ⊞ Q ⟶ Q).hom y) = y :=
  congrArg (fun k ↦ k.hom y) (biprod.total (X := P) (Y := Q))

private theorem bp_ext {y z : (P ⊞ Q : ModuleCat.{0} ℤ)}
    (h1 : (biprod.fst : P ⊞ Q ⟶ P).hom y = (biprod.fst : P ⊞ Q ⟶ P).hom z)
    (h2 : (biprod.snd : P ⊞ Q ⟶ Q).hom y = (biprod.snd : P ⊞ Q ⟶ Q).hom z) : y = z := by
  rw [← bp_eq y, ← bp_eq z, h1, h2]

private theorem desc_ap (f : P ⟶ N) (g : Q ⟶ N) (y : (P ⊞ Q : ModuleCat.{0} ℤ)) :
    (biprod.desc f g).hom y =
      f.hom ((biprod.fst : P ⊞ Q ⟶ P).hom y) + g.hom ((biprod.snd : P ⊞ Q ⟶ Q).hom y) := by
  conv_lhs => rw [← bp_eq y, map_add]
  exact congrArg₂ (· + ·)
    (congrArg (fun k ↦ k.hom ((biprod.fst : P ⊞ Q ⟶ P).hom y)) (biprod.inl_desc f g))
    (congrArg (fun k ↦ k.hom ((biprod.snd : P ⊞ Q ⟶ Q).hom y)) (biprod.inr_desc f g))

private theorem lift_fst_ap (f : M ⟶ P) (g : M ⟶ Q) (w : M) :
    (biprod.fst : P ⊞ Q ⟶ P).hom ((biprod.lift f g).hom w) = f.hom w :=
  congrArg (fun k ↦ k.hom w) (biprod.lift_fst f g)

private theorem lift_snd_ap (f : M ⟶ P) (g : M ⟶ Q) (w : M) :
    (biprod.snd : P ⊞ Q ⟶ Q).hom ((biprod.lift f (-g)).hom w) = -g.hom w :=
  congrArg (fun k ↦ k.hom w) (biprod.lift_snd f (-g))

private theorem exact_desc_right (f : P ⟶ N) (g : Q ⟶ N) (d : N ⟶ M)
    (h : Exact (biprod.desc f g).hom d.hom) :
    Exact (fun p : P × Q ↦ f.hom p.1 - g.hom p.2) d.hom := by
  intro x
  rw [h x]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨((biprod.fst : P ⊞ Q ⟶ P).hom y, -(biprod.snd : P ⊞ Q ⟶ Q).hom y), by
      simp only [desc_ap, map_neg, sub_neg_eq_add]⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    obtain ⟨y, h1, h2⟩ := bp_exists a (-b)
    exact ⟨y, by simp only [desc_ap, h1, h2, map_neg, sub_eq_add_neg]⟩

private theorem lift_zero_iff (f : M ⟶ P) (g : M ⟶ Q) (w : M) :
    (biprod.lift f (-g)).hom w = 0 ↔ (f.hom w, g.hom w) = 0 := by
  constructor
  · intro h
    have h1 := lift_fst_ap f (-g) w
    have h2 := lift_snd_ap f g w
    rw [h, map_zero] at h1 h2
    exact Prod.ext h1.symm (neg_eq_zero.1 h2.symm)
  · intro h
    refine bp_ext ?_ ?_
    · rw [lift_fst_ap, map_zero]; exact congrArg Prod.fst h
    · rw [lift_snd_ap, map_zero, neg_eq_zero]; exact congrArg Prod.snd h

private theorem exact_lift_left (f : M ⟶ P) (g : M ⟶ Q) (d : N ⟶ M)
    (h : Exact d.hom (biprod.lift f (-g)).hom) :
    Exact d.hom (fun w ↦ (f.hom w, g.hom w)) := by
  intro w
  rw [← h w]
  exact (lift_zero_iff f g w).symm

private theorem exact_mid (f : M ⟶ P) (g : M ⟶ Q) (f' : P ⟶ N) (g' : Q ⟶ N)
    (h : Exact (biprod.lift f (-g)).hom (biprod.desc f' g').hom) :
    Exact (fun w ↦ (f.hom w, g.hom w)) (fun p : P × Q ↦ f'.hom p.1 - g'.hom p.2) := by
  rintro ⟨a, b⟩
  obtain ⟨y, h1, h2⟩ := bp_exists a (-b)
  have e : f'.hom a - g'.hom b = (biprod.desc f' g').hom y := by
    rw [desc_ap, h1, h2, map_neg, sub_eq_add_neg]
  change f'.hom a - g'.hom b = 0 ↔ _
  rw [e, h y]
  constructor
  · rintro ⟨w, rfl⟩
    rw [lift_fst_ap] at h1
    rw [lift_snd_ap] at h2
    exact ⟨w, Prod.ext h1 (neg_injective h2)⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, bp_ext ?_ ?_⟩
    · rw [lift_fst_ap, h1]; exact congrArg Prod.fst hw
    · rw [lift_snd_ap, h2]; exact congrArg (fun p ↦ -p.2) hw

end biprod

/-! ### the cover attached to a square -/

namespace Sq

private theorem interior_cover' (S : Sq X A B W) :
    (univ : Set X) ⊆ interior (range S.a) ∪ interior (range S.b) := by
  rw [S.ha.isOpen_range.interior_eq, S.hb.isOpen_range.interior_eq, S.hc]

/-- the ordered cover -/
private def cov (S : Sq X A B W) : OrderedTwoSetCover.{0} :=
  ⟨TopCat.of X, range S.a, range S.b, S.interior_cover'⟩

private def eA (S : Sq X A B W) : C(A, range S.a) := ⟨rangeFactorization S.a, by fun_prop⟩
private def eB (S : Sq X A B W) : C(B, range S.b) := ⟨rangeFactorization S.b, by fun_prop⟩

private theorem mem_inter (S : Sq X A B W) (w : W) : S.a (S.i w) ∈ range S.a ∩ range S.b :=
  ⟨⟨_, rfl⟩, ⟨S.j w, (S.hij w).symm⟩⟩

private def hW' (S : Sq X A B W) : W ≃ₜ (range S.a ∩ range S.b : Set X) := by
  refine Equiv.toHomeomorphOfIsInducing (Equiv.ofBijective
    (fun w ↦ ⟨S.a (S.i w), S.mem_inter w⟩) ⟨fun v w h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩) ?_
  · exact S.hi.injective (S.ha.injective (congrArg Subtype.val h))
  · obtain ⟨w, hw⟩ := S.hW hx
    exact ⟨w, Subtype.ext hw⟩
  · exact (IsInducing.subtypeVal.of_comp_iff).1 (S.ha.comp S.hi).isInducing

private def eW (S : Sq X A B W) : C(W, (range S.a ∩ range S.b : Set X)) := S.hW'
private def eWi (S : Sq X A B W) : C((range S.a ∩ range S.b : Set X), W) := S.hW'.symm

private theorem eW_bij (S : Sq X A B W) (n : ℤ) : Bijective (hmap n S.eW) :=
  hmap_bijective n S.eW S.eWi (by
    rw [show S.eWi.comp S.eW = ContinuousMap.id W from
      ContinuousMap.ext fun x ↦ S.hW'.symm_apply_apply x]) (by
    rw [show S.eW.comp S.eWi = ContinuousMap.id _ from
      ContinuousMap.ext fun x ↦ S.hW'.apply_symm_apply x])

private theorem eA_bij (S : Sq X A B W) (n : ℤ) : Bijective (hmap n S.eA) := by
  let e := S.ha.isEmbedding.toHomeomorph
  refine hmap_bijective n S.eA (e.symm : C(range S.a, A)) ?_ ?_
  · rw [show (e.symm : C(range S.a, A)).comp S.eA = ContinuousMap.id A from
      ContinuousMap.ext fun x ↦ e.symm_apply_apply x]
  · rw [show S.eA.comp (e.symm : C(range S.a, A)) = ContinuousMap.id _ from
      ContinuousMap.ext fun x ↦ e.apply_symm_apply x]

private theorem eB_bij (S : Sq X A B W) (n : ℤ) : Bijective (hmap n S.eB) := by
  let e := S.hb.isEmbedding.toHomeomorph
  refine hmap_bijective n S.eB (e.symm : C(range S.b, B)) ?_ ?_
  · rw [show (e.symm : C(range S.b, B)).comp S.eB = ContinuousMap.id B from
      ContinuousMap.ext fun x ↦ e.symm_apply_apply x]
  · rw [show S.eB.comp (e.symm : C(range S.b, B)) = ContinuousMap.id _ from
      ContinuousMap.ext fun x ↦ e.apply_symm_apply x]

/-- change of degree -/
private def cst {n n' : ℤ} (h : n = n') (X : Type) [TopologicalSpace X] : HH n X →ₗ[ℤ] HH n' X :=
  h ▸ LinearMap.id

private theorem mv_exact (S : Sq X A B W) (m : ℤ) : (Th.mayerVietorisSequence m S.cov).Exact :=
  TopPair.HomologyTheoryData.IsExact.exact_mayerVietorisSequence Th m S.cov

/-- Continuous inclusion maps of the open cover. -/
private def iA (S : Sq X A B W) : C(range S.a, X) := ⟨Subtype.val, continuous_subtype_val⟩
private def iB (S : Sq X A B W) : C(range S.b, X) := ⟨Subtype.val, continuous_subtype_val⟩
private def jA (S : Sq X A B W) : C((range S.a ∩ range S.b : Set X), range S.a) :=
  ContinuousMap.inclusion inter_subset_left
private def jB (S : Sq X A B W) : C((range S.a ∩ range S.b : Set X), range S.b) :=
  ContinuousMap.inclusion inter_subset_right

private def bd (S : Sq X A B W) (m : ℤ) :
    HH m X →ₗ[ℤ] HH (m - 1) (range S.a ∩ range S.b : Set X) :=
  ((Th.mayerVietorisBoundaryNatTrans m).app S.cov).hom

private theorem ex1 (S : Sq X A B W) (m : ℤ) :
    Exact (fun w ↦ (hmap m S.jA w, hmap m S.jB w))
      (fun p : HH m (range S.a) × HH m (range S.b) ↦ hmap m S.iA p.1 - hmap m S.iB p.2) :=
  exact_mid _ _ _ _ ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((S.mv_exact m).exact 0))

private theorem ex2 (S : Sq X A B W) (m : ℤ) :
    Exact (fun p : HH m (range S.a) × HH m (range S.b) ↦ hmap m S.iA p.1 - hmap m S.iB p.2)
      (S.bd m) :=
  exact_desc_right _ _ _ ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((S.mv_exact m).exact 1))

private theorem ex3 (S : Sq X A B W) (m : ℤ) :
    Exact (S.bd m) (fun w ↦ (hmap (m - 1) S.jA w, hmap (m - 1) S.jB w)) :=
  exact_lift_left _ _ _ ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((S.mv_exact m).exact 2))

private theorem hmap_iA (S : Sq X A B W) (n : ℤ) (x : HH n A) :
    hmap n S.iA (hmap n S.eA x) = hmap n S.a x := by
  rw [← hmap_comp]; rfl
private theorem hmap_iB (S : Sq X A B W) (n : ℤ) (x : HH n B) :
    hmap n S.iB (hmap n S.eB x) = hmap n S.b x := by
  rw [← hmap_comp]; rfl
private theorem hmap_jA (S : Sq X A B W) (n : ℤ) (w : HH n W) :
    hmap n S.jA (hmap n S.eW w) = hmap n S.eA (hmap n S.i w) := by
  rw [← hmap_comp, ← hmap_comp]; rfl
private theorem hmap_jB (S : Sq X A B W) (n : ℤ) (w : HH n W) :
    hmap n S.jB (hmap n S.eW w) = hmap n S.eB (hmap n S.j w) := by
  rw [← hmap_comp, ← hmap_comp,
    show S.jB.comp S.eW = S.eB.comp S.j from ContinuousMap.ext fun x ↦ Subtype.ext (S.hij x)]

private theorem eWi_eW (S : Sq X A B W) (n : ℤ) (w : HH n W) :
    hmap n S.eWi (hmap n S.eW w) = w := by
  rw [← hmap_comp, show S.eWi.comp S.eW = ContinuousMap.id W from
    ContinuousMap.ext fun x ↦ S.hW'.symm_apply_apply x, hmap_id]

private theorem eW_eWi (S : Sq X A B W) (n : ℤ) (w : HH n (range S.a ∩ range S.b : Set X)) :
    hmap n S.eW (hmap n S.eWi w) = w := by
  rw [← hmap_comp, show S.eW.comp S.eWi = ContinuousMap.id _ from
    ContinuousMap.ext fun x ↦ S.hW'.apply_symm_apply x, hmap_id]

private theorem pair_zero_iff (S : Sq X A B W) (n : ℤ) (w : HH n W) :
    (hmap n S.jA (hmap n S.eW w), hmap n S.jB (hmap n S.eW w)) = 0 ↔
      (hmap n S.i w, hmap n S.j w) = 0 := by
  rw [hmap_jA, hmap_jB, Prod.mk_eq_zero, Prod.mk_eq_zero,
    map_eq_zero_iff _ (S.eA_bij n).1, map_eq_zero_iff _ (S.eB_bij n).1]

end Sq

/-- the Mayer–Vietoris boundary -/
private def Sq.bdy (S : Sq X A B W) (m n : ℤ) (h : n + 1 = m) : HH m X →ₗ[ℤ] HH n W :=
  (hmap n S.eWi).comp ((cst (by omega) _).comp (S.bd m))

private theorem Sq.bdy_eq (S : Sq X A B W) (m : ℤ) (h : m - 1 + 1 = m) (x : HH m X) :
    S.bdy m (m - 1) h x = hmap (m - 1) S.eWi (S.bd m x) := rfl

private theorem Sq.exact₁ (S : Sq X A B W) (n : ℤ) :
    Exact (fun w : HH n W ↦ (hmap n S.i w, hmap n S.j w))
      (fun p : HH n A × HH n B ↦ hmap n S.a p.1 - hmap n S.b p.2) := by
  rintro ⟨x, y⟩
  have h := S.ex1 n (hmap n S.eA x, hmap n S.eB y)
  simp only [hmap_iA, hmap_iB] at h
  change hmap n S.a x - hmap n S.b y = 0 ↔ _
  rw [h]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := (S.eW_bij n).2 w
    simp only [hmap_jA, hmap_jB, Prod.mk.injEq] at hw
    exact ⟨w, Prod.ext ((S.eA_bij n).1 hw.1) ((S.eB_bij n).1 hw.2)⟩
  · rintro ⟨w, hw⟩
    simp only [Prod.mk.injEq] at hw
    exact ⟨hmap n S.eW w, by simp only [hmap_jA, hmap_jB, hw.1, hw.2]⟩

private theorem Sq.exact₂ (S : Sq X A B W) (m n : ℤ) (h : n + 1 = m) :
    Exact (fun p : HH m A × HH m B ↦ hmap m S.a p.1 - hmap m S.b p.2) (S.bdy m n h) := by
  obtain rfl : n = m - 1 := by omega
  intro x
  have e : S.bdy m (m - 1) h x = 0 ↔ S.bd m x = 0 := by
    rw [bdy_eq]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩
    rw [← S.eW_eWi (m - 1) (S.bd m x), h0, map_zero]
  rw [e, S.ex2 m x]
  constructor
  · rintro ⟨⟨p, q⟩, rfl⟩
    obtain ⟨p, rfl⟩ := (S.eA_bij m).2 p
    obtain ⟨q, rfl⟩ := (S.eB_bij m).2 q
    exact ⟨(p, q), by simp only [hmap_iA, hmap_iB]⟩
  · rintro ⟨⟨p, q⟩, rfl⟩
    exact ⟨(hmap m S.eA p, hmap m S.eB q), by simp only [hmap_iA, hmap_iB]⟩

private theorem Sq.exact₃ (S : Sq X A B W) (m n : ℤ) (h : n + 1 = m) :
    Exact (S.bdy m n h) (fun w : HH n W ↦ (hmap n S.i w, hmap n S.j w)) := by
  obtain rfl : n = m - 1 := by omega
  intro w
  change (hmap (m - 1) S.i w, hmap (m - 1) S.j w) = 0 ↔ _
  rw [← pair_zero_iff]
  refine (S.ex3 m (hmap (m - 1) S.eW w)).trans ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [bdy_eq, hx, eWi_eW]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, by rw [bdy_eq, eW_eWi]⟩

private theorem Sq.bdy_naturality {X' A' B' W' : Type} [TopologicalSpace X'] [TopologicalSpace A']
    [TopologicalSpace B'] [TopologicalSpace W'] (S : Sq X A B W) (S' : Sq X' A' B' W')
    (fX : C(X, X')) (fA : C(A, A')) (fB : C(B, B')) (fW : C(W, W'))
    (e1 : ∀ x, fX (S.a x) = S'.a (fA x)) (e2 : ∀ x, fX (S.b x) = S'.b (fB x))
    (e3 : ∀ w, fA (S.i w) = S'.i (fW w)) (m n : ℤ) (h : n + 1 = m) (x : HH m X) :
    S'.bdy m n h (hmap m fX x) = hmap n fW (S.bdy m n h x) := by
  obtain rfl : n = m - 1 := by omega
  have hl : MapsTo fX (range S.a) (range S'.a) := by
    rintro _ ⟨x, rfl⟩; exact ⟨fA x, (e1 x).symm⟩
  have hr : MapsTo fX (range S.b) (range S'.b) := by
    rintro _ ⟨x, rfl⟩; exact ⟨fB x, (e2 x).symm⟩
  let F : S.cov ⟶ S'.cov := ⟨TopCat.ofHom fX, hl, hr⟩
  let G : C((range S.a ∩ range S.b : Set X), (range S'.a ∩ range S'.b : Set X')) :=
    ⟨fun z ↦ ⟨fX z.1, hl z.2.1, hr z.2.2⟩, by fun_prop⟩
  have hn : S'.bd m (hmap m fX x) = hmap (m - 1) G (S.bd m x) :=
    congrArg (fun k ↦ k.hom x) ((Th.mayerVietorisBoundaryNatTrans m).naturality F)
  have hG : S'.eWi.comp G = fW.comp S.eWi := by
    refine ContinuousMap.ext fun z ↦ ?_
    obtain ⟨w, rfl⟩ := S.hW'.surjective z
    change S'.hW'.symm (G (S.hW' w)) = fW (S.hW'.symm (S.hW' w))
    rw [S.hW'.symm_apply_apply, S'.hW'.symm_apply_eq]
    exact Subtype.ext ((e1 _).trans (congrArg S'.a (e3 w)))
  rw [bdy_eq, bdy_eq, hn, ← hmap_comp, hG, hmap_comp]

/-- if the overlap is homology equivalent to one piece, the other piece is homology equivalent
to the whole -/
private theorem Sq.bijective_a (S : Sq X A B W) (h : ∀ n, Bijective (hmap n S.j)) (n : ℤ) :
    Bijective (hmap n S.a) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨w, hw⟩ := (S.exact₁ n (x, 0)).1 (by simp only [hx, map_zero, sub_zero])
    simp only [Prod.mk.injEq] at hw
    have hw0 : w = 0 := (h n).1 (by rw [hw.2, map_zero])
    rw [← hw.1, hw0, map_zero]
  · intro x
    have hn : n - 1 + 1 = n := by omega
    have h3 := (S.exact₃ n (n - 1) hn (S.bdy n (n - 1) hn x)).2 ⟨x, rfl⟩
    have h0 : S.bdy n (n - 1) hn x = 0 :=
      (h (n - 1)).1 (by rw [map_zero]; exact congrArg Prod.snd h3)
    obtain ⟨⟨p, q⟩, hp⟩ := (S.exact₂ n (n - 1) hn x).1 h0
    obtain ⟨w, rfl⟩ := (h n).2 q
    have h1 := (S.exact₁ n (hmap n S.i w, hmap n S.j w)).2 ⟨w, rfl⟩
    refine ⟨p - hmap n S.i w, ?_⟩
    rw [map_sub, sub_eq_zero.1 h1, ← hp]

/-! ### the circle -/

private def circleHomeo : S1 ≃ₜ TopCat.sphere.{0} 1 := by
  let L := Complex.orthonormalBasisOneI.repr
  let e : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    L.toHomeomorph.subtype (fun x ↦ by
      change x ∈ Metric.sphere (0 : ℂ) 1 ↔ L x ∈ Metric.sphere 0 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, L.norm_map])
  exact ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans e).trans
    Homeomorph.ulift.symm

private def circleIso (n : ℤ) : HH n S1 ≅ (Th.H n).obj (TopCat.sphere.{0} 1) :=
  (Th.H n).mapIso (TopCat.isoOfHomeo (X := TopCat.of S1) circleHomeo)

private theorem HH_circle_one : Nonempty (HH 1 S1 ≃ₗ[ℤ] ℤ) :=
  ⟨(circleIso 1 ≪≫
    (singularHomologyNatToIntIso (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 1).app _ ≪≫
    ((reducedSingularHomologyFunctorIso (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 1
      one_ne_zero).app _).symm ≪≫
    reducedSphereHomologyIso.{0} (ModuleCat.of ℤ ℤ) 1).toLinearEquiv⟩

private theorem HH_circle_high (n : ℤ) (hn : 2 ≤ n) : Subsingleton (HH n S1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  have hk : k ≠ 0 := by omega
  have : TotallyDisconnectedSpace ↥(TopCat.sphere.{0} 0) := inferInstance
  have h0 : Limits.IsZero ((Th.H (k : ℤ)).obj (TopCat.sphere.{0} 0)) :=
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) k
      (ModuleCat.of ℤ ℤ) (TopCat.sphere.{0} 0) hk).of_iso
      ((singularHomologyNatToIntIso (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) k).app _)
  exact ModuleCat.subsingleton_of_isZero ((h0.of_iso
    (TopPair.OrdinaryHomologyTheory.sphereSuspensionIso
      (singularHomologyIntTheory (ModuleCat.of ℤ ℤ)) 0 k hk)).of_iso (circleIso _))

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Homology of products with the circle (slant product, shears, addition of maps to the circle)
and with the pair of pants. -/
noncomputable section
open CategoryTheory AlgebraicTopology Topology Set Function
open scoped MonoidalCategory
namespace MathlibExt.Topology.AsphericalHomologySphere
variable {X Y Z A B W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W]

/-- the projection `X × S¹ → X` -/
private def prX (X : Type) [TopologicalSpace X] : C(X × S1, X) := ⟨Prod.fst, continuous_fst⟩
/-- the graph `X → X × S¹` of a map to the circle -/
private def gr (τ : C(X, S1)) : C(X, X × S1) := ⟨fun x ↦ (x, τ x), by fun_prop⟩
/-- the shear of `X × S¹` along a map to the circle -/
private def shear (τ : C(X, S1)) : C(X × S1, X × S1) := ⟨fun p ↦ (p.1, p.2 + τ p.1), by fun_prop⟩
/-- product of a map with the identity of the circle -/
private def xS (f : C(X, Y)) : C(X × S1, Y × S1) := f.prodMap (ContinuousMap.id S1)

/-- the circle as a round sphere -/
private def cs : S1 ≃ₜ TopCat.sphere.{0} 1 :=
  let L := Complex.orthonormalBasisOneI.repr
  let e : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    L.toHomeomorph.subtype fun z ↦ by
      change z ∈ Metric.sphere (0 : ℂ) 1 ↔ L z ∈ Metric.sphere 0 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, L.norm_map]
  (AddCircle.homeomorphCircle one_ne_zero).trans (e.trans Homeomorph.ulift.symm)

/-- comparison of the products with the two circles -/
private def cX (X : Type) [TopologicalSpace X] :
    TopCat.of (X × S1) ⟶ TopCat.of X ⊗ TopCat.sphere.{0} 1 :=
  TopCat.ofHom ⟨fun p ↦ (p.1, cs p.2), by fun_prop⟩

private def cXi (X : Type) [TopologicalSpace X] :
    TopCat.of X ⊗ TopCat.sphere.{0} 1 ⟶ TopCat.of (X × S1) :=
  TopCat.ofHom ⟨fun p ↦ (p.1, cs.symm p.2), by fun_prop⟩

private theorem cX_cXi (X : Type) [TopologicalSpace X] : cX X ≫ cXi X = 𝟙 _ := by
  ext p
  · rfl
  · exact cs.symm_apply_apply p.2

private theorem cXi_cX (X : Type) [TopologicalSpace X] : cXi X ≫ cX X = 𝟙 _ := by
  apply TopCat.hom_ext
  ext p : 1
  exact Prod.ext rfl (cs.apply_symm_apply p.2)

/-- the splitting isomorphism for the round circle -/
private def sph (X : TopCat.{0}) (m : ℤ) :
    (Th.H m).obj (X ⊗ TopCat.sphere.{0} 1) ≅
      (Th.H m).obj X ⊞ (Th.H (m - ((1 : ℕ) : ℤ))).obj X :=
  (SphereProduct.splitting Th 1 m).app X

private theorem sph_fst (X : TopCat.{0}) (m : ℤ) : (sph X m).hom ≫ Limits.biprod.fst =
    (Th.H m).map (CartesianMonoidalCategory.fst X (TopCat.sphere.{0} 1)) :=
  SphereProduct.splitting_fst X Th 1 m

private theorem sph_inl (X : TopCat.{0}) (m : ℤ) : Limits.biprod.inl ≫ (sph X m).inv =
    (Th.H m).map ((ρ_ X).inv ≫ X ◁ TopCat.sphereBasepoint 1) :=
  SphereProduct.inl_splitting_inv X Th 1 m

private theorem sph_nat {X Y : TopCat.{0}} (f : X ⟶ Y) (m : ℤ) :
    (Th.H m).map (f ▷ TopCat.sphere.{0} 1) ≫ (sph Y m).hom =
      (sph X m).hom ≫ Limits.biprod.map ((Th.H m).map f) ((Th.H (m - ((1 : ℕ) : ℤ))).map f) :=
  (SphereProduct.splitting Th 1 m).hom.naturality f

/-- the splitting isomorphism -/
private def spl (X : Type) [TopologicalSpace X] (m : ℤ) :
    (Th.H m).obj (TopCat.of (X × S1)) ≅
      (Th.H m).obj (TopCat.of X) ⊞ (Th.H (m - ((1 : ℕ) : ℤ))).obj (TopCat.of X) :=
  (Th.H m).mapIso ⟨cX X, cXi X, cX_cXi X, cXi_cX X⟩ ≪≫ sph (TopCat.of X) m

private theorem spl_fst (X : Type) [TopologicalSpace X] (m : ℤ) :
    (spl X m).hom ≫ Limits.biprod.fst = (Th.H m).map (TopCat.ofHom (prX X)) := by
  rw [spl, Iso.trans_hom, Category.assoc, sph_fst, Functor.mapIso_hom, ← Functor.map_comp]; rfl

/-- the point of the circle used by the splitting -/
private def cb : S1 := cs.symm (ULift.up (northPt 1))

private theorem spl_inl (X : Type) [TopologicalSpace X] (m : ℤ) :
    Limits.biprod.inl ≫ (spl X m).inv =
      (Th.H m).map (TopCat.ofHom (gr (ContinuousMap.const X cb))) := by
  rw [spl, Iso.trans_inv, ← Category.assoc, sph_inl, Functor.mapIso_inv, ← Functor.map_comp]; rfl

private theorem spl_nat (f : C(X, Y)) (m : ℤ) :
    (Th.H m).map (TopCat.ofHom (xS f)) ≫ (spl Y m).hom ≫ Limits.biprod.snd =
      (spl X m).hom ≫ Limits.biprod.snd ≫
        (Th.H (m - ((1 : ℕ) : ℤ))).map (TopCat.ofHom f) := by
  have e : (Th.H m).map (TopCat.ofHom (xS f)) ≫ (Th.H m).map (cX Y) =
      (Th.H m).map (cX X) ≫ (Th.H m).map (TopCat.ofHom f ▷ TopCat.sphere.{0} 1) := by
    rw [← Functor.map_comp, ← Functor.map_comp]; rfl
  simp only [spl, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% e, reassoc_of% (sph_nat (TopCat.ofHom f) m), Limits.biprod.map_snd]

/-- the slant product as a morphism -/
private def slm (X : Type) [TopologicalSpace X] (m n : ℤ) (h : n + 1 = m) :
    (Th.H m).obj (TopCat.of (X × S1)) ⟶ (Th.H n).obj (TopCat.of X) :=
  (spl X m).hom ≫ Limits.biprod.snd ≫
    eqToHom (by rw [show m - ((1 : ℕ) : ℤ) = n by push_cast; omega])

private theorem slm_eq (X : Type) [TopologicalSpace X] (m : ℤ) (h : m - ((1 : ℕ) : ℤ) + 1 = m) :
    slm X m _ h = (spl X m).hom ≫ Limits.biprod.snd := by
  simp [slm]

/-- slant product with the circle -/
private def sl (X : Type) [TopologicalSpace X] (m n : ℤ) (h : n + 1 = m) : HH m
    (X × S1) →ₗ[ℤ] HH n X :=
  (slm X m n h).hom

private theorem sl_naturality (f : C(X, Y)) (m n : ℤ) (h : n + 1 = m) (x : HH m (X × S1)) :
    sl Y m n h (hmap m (xS f) x) = hmap n f (sl X m n h x) := by
  obtain rfl : m - ((1 : ℕ) : ℤ) = n := by push_cast; omega
  have key : (Th.H m).map (TopCat.ofHom (xS f)) ≫ slm Y m _ h =
      slm X m _ h ≫ (Th.H _).map (TopCat.ofHom f) := by
    rw [slm_eq, slm_eq, spl_nat, Category.assoc]
  exact congrArg (fun t ↦ t.hom x) key

private theorem app_eq {M N : ModuleCat.{0} ℤ} {f g : M ⟶ N} (h : f = g) (x : M) :
    f.hom x = g.hom x := by rw [h]

private theorem bij_aux {T U V : ModuleCat.{0} ℤ} (e : T ≅ U ⊞ V) (p : T ⟶ U) (q : T ⟶ V)
    (hp : e.hom ≫ Limits.biprod.fst = p) (hq : e.hom ≫ Limits.biprod.snd = q) :
    Bijective (fun x : T ↦ (p.hom x, q.hom x)) := by
  subst hp hq
  let i1 : U ⟶ T := Limits.biprod.inl ≫ e.inv
  let i2 : V ⟶ T := Limits.biprod.inr ≫ e.inv
  have a5 : (e.hom ≫ Limits.biprod.fst) ≫ i1 + (e.hom ≫ Limits.biprod.snd) ≫ i2 = 𝟙 _ := by
    have : e.hom ≫ (Limits.biprod.fst ≫ Limits.biprod.inl + Limits.biprod.snd ≫
      Limits.biprod.inr) ≫ e.inv = 𝟙 _ := by rw [Limits.biprod.total]; simp
    rw [← this, Preadditive.add_comp, Preadditive.comp_add]
    simp only [i1, i2, Category.assoc]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun p ↦ i1.hom p.1 + i2.hom p.2, fun x ↦ app_eq a5 x, fun p ↦ Prod.ext ?_ ?_⟩
  · refine (map_add _ _ _).trans ?_
    exact (congrArg₂ (· + ·) (app_eq (show i1 ≫ e.hom ≫ Limits.biprod.fst = 𝟙 U by simp [i1]) p.1)
      (app_eq (show i2 ≫ e.hom ≫ Limits.biprod.fst = 0 by simp [i2]) p.2)).trans (add_zero _)
  · refine (map_add _ _ _).trans ?_
    exact (congrArg₂ (· + ·) (app_eq (show i1 ≫ e.hom ≫ Limits.biprod.snd = 0 by simp [i1]) p.1)
      (app_eq (show i2 ≫ e.hom ≫ Limits.biprod.snd = 𝟙 V by simp [i2]) p.2)).trans (zero_add _)

private theorem sl_bijective (X : Type) [TopologicalSpace X] (m n : ℤ) (h : n + 1 = m) :
    Bijective (fun x : HH m (X × S1) ↦ (hmap m (prX X) x, sl X m n h x)) := by
  obtain rfl : m - ((1 : ℕ) : ℤ) = n := by push_cast; omega
  exact bij_aux (spl X m) _ _ (spl_fst X m) (slm_eq X m h).symm

/-- another constant section gives the same map -/
private theorem hmap_gr_const (c d : S1) (m : ℤ) :
    hmap m (gr (ContinuousMap.const X c)) = hmap m (gr (ContinuousMap.const X d)) := by
  obtain ⟨γ⟩ : Joined c d := PathConnectedSpace.joined c d
  exact hmap_homotopic m ⟨⟨⟨fun p ↦ (p.2, γ p.1), by fun_prop⟩, fun x ↦ by simp [gr],
    fun x ↦ by simp [gr]⟩⟩

private theorem sl_const (c : S1) (m n : ℤ) (h : n + 1 = m) (x : HH m X) :
    sl X m n h (hmap m (gr (ContinuousMap.const X c)) x) = 0 := by
  obtain rfl : m - ((1 : ℕ) : ℤ) = n := by push_cast; omega
  rw [hmap_gr_const c cb]
  have key : (Th.H m).map (TopCat.ofHom (gr (ContinuousMap.const X cb))) ≫ slm X m _ h = 0 := by
    rw [slm_eq, ← spl_inl, Category.assoc, Iso.inv_hom_id_assoc, Limits.biprod.inl_snd]
  exact congrArg (fun t ↦ t.hom x) key

/-! ### generation, the addition lemma and shears -/

/-- a class on `X × S¹` whose slant product comes from `A` is a class from `A × S¹` plus a class
on the zero section -/
private theorem gen (f : C(A, X)) (m n : ℤ) (h : n + 1 = m) (z : HH m (X × S1)) (u : HH n A)
    (hu : hmap n f u = sl X m n h z) : ∃ (y : HH m (A × S1)) (w : HH m X),
      z = hmap m (xS f) y + hmap m (gr (ContinuousMap.const X 0)) w := by
  obtain ⟨y, hy⟩ := (sl_bijective A m n h).2 (0, u)
  have hy2 : sl A m n h y = u := (Prod.ext_iff.mp hy).2
  refine ⟨y, hmap m (prX X) (z - hmap m (xS f) y), ?_⟩
  rw [← sub_eq_iff_eq_add']
  apply (sl_bijective X m n h).1
  refine Prod.ext ?_ ?_
  · change _ = hmap m (prX X) (hmap m (gr (ContinuousMap.const X 0)) _)
    rw [← hmap_comp, show (prX X).comp (gr (ContinuousMap.const X 0)) = ContinuousMap.id X from rfl,
      hmap_id]
  · change sl X m n h (_ - _) = sl X m n h (hmap m (gr (ContinuousMap.const X 0)) _)
    rw [sl_const, map_sub, sl_naturality, hy2, hu, sub_self]

/-- addition in the circle, relative to `X` -/
private def ad (X : Type) [TopologicalSpace X] : C((X × S1) × S1, X × S1) :=
  ⟨fun p ↦ (p.1.1, p.1.2 + p.2), by fun_prop⟩
/-- the second circle coordinate -/
private def p13 (X : Type) [TopologicalSpace X] : C((X × S1) × S1, X × S1) :=
  ⟨fun p ↦ (p.1.1, p.2), by fun_prop⟩

/-- the zero section -/
private abbrev z0 (X : Type) [TopologicalSpace X] : C(X, X × S1) := gr (ContinuousMap.const X 0)

private def Adds (X : Type) [TopologicalSpace X] (m n : ℤ) (h : n + 1 = m)
    (z : HH m ((X × S1) × S1)) : Prop :=
  sl X m n h (hmap m (ad X) z) =
    sl X m n h (hmap m (prX (X × S1)) z) + sl X m n h (hmap m (p13 X) z)

private theorem Adds.add {m n : ℤ} {h : n + 1 = m} {z z' : HH m ((X × S1) × S1)}
    (hz : Adds X m n h z) (hz' : Adds X m n h z') : Adds X m n h (z + z') := by
  unfold Adds at *
  simp only [map_add, hz, hz']; abel

private theorem adds_z0 (m n : ℤ) (h : n + 1 = m) (y : HH m (X × S1)) :
    Adds X m n h (hmap m (z0 (X × S1)) y) := by
  have e1 : (ad X).comp (z0 (X × S1)) = ContinuousMap.id _ := by
    ext p <;> simp [ad, gr]
  have e2 : (prX (X × S1)).comp (z0 (X × S1)) = ContinuousMap.id _ := rfl
  have e3 : (p13 X).comp (z0 (X × S1)) = (z0 X).comp (prX X) := rfl
  unfold Adds
  rw [← hmap_comp, ← hmap_comp, ← hmap_comp, e1, e2, e3, hmap_comp, sl_const, add_zero]

private theorem adds_xS_z0 (m n : ℤ) (h : n + 1 = m) (y : HH m (X × S1)) :
    Adds X m n h (hmap m (xS (z0 X)) y) := by
  have e1 : (ad X).comp (xS (z0 X)) = ContinuousMap.id _ := by
    ext p <;> simp [ad, gr, xS]
  have e2 : (prX (X × S1)).comp (xS (z0 X)) = (z0 X).comp (prX X) := rfl
  have e3 : (p13 X).comp (xS (z0 X)) = ContinuousMap.id _ := rfl
  unfold Adds
  rw [← hmap_comp, ← hmap_comp, ← hmap_comp, e1, e2, e3, hmap_comp m _ (prX X), sl_const, zero_add]

private theorem adds_xS_xS [ContractibleSpace A] (f : C(A, X)) (m n : ℤ) (h : n + 1 = m)
    (hn : n ≠ 0) (y : HH m ((A × S1) × S1)) : Adds X m n h (hmap m (xS (xS f)) y) := by
  have := HH_contractible n hn A
  have e0 : ∀ y : HH m (A × S1), sl X m n h (hmap m (xS f) y) = 0 := fun y ↦ by
    rw [sl_naturality, Subsingleton.elim (sl A m n h y) 0, map_zero]
  have e1 : (ad X).comp (xS (xS f)) = (xS f).comp (ad A) := rfl
  have e2 : (prX (X × S1)).comp (xS (xS f)) = (xS f).comp (prX (A × S1)) := rfl
  have e3 : (p13 X).comp (xS (xS f)) = (xS f).comp (p13 A) := rfl
  unfold Adds
  rw [← hmap_comp, ← hmap_comp, ← hmap_comp, e1, e2, e3, hmap_comp, hmap_comp, hmap_comp,
    e0, e0, e0, add_zero]

/-- a class whose slant product lives on the zero section -/
private theorem adds_of_z0 (m n : ℤ) (h : n + 1 = m) (z : HH m ((X × S1) × S1)) (u : HH n X)
    (hu : hmap n (z0 X) u = sl (X × S1) m n h z) : Adds X m n h z := by
  obtain ⟨y, w, rfl⟩ := gen (z0 X) m n h z u hu
  exact (adds_xS_z0 m n h y).add (adds_z0 m n h w)

/-- the addition lemma -/
private theorem adds [PathConnectedSpace X] (m n : ℤ) (h : n + 1 = m) (hm : m ≤ 2)
    (z : HH m ((X × S1) × S1)) : Adds X m n h z := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have := HH_neg n hn X
    exact Subsingleton.elim _ _
  · obtain ⟨u, hu⟩ := (hmap_zero_bijective (z0 X)).2 (sl (X × S1) m 0 h z)
    exact adds_of_z0 m 0 h z u hu
  · obtain rfl : n = 1 := by omega
    obtain ⟨x0⟩ : Nonempty X := inferInstance
    let c : C(PUnit, X) := ContinuousMap.const _ x0
    obtain ⟨v, hv⟩ := (hmap_zero_bijective c).2 (sl X 1 0 (zero_add 1) (sl (X × S1) m 1 h z))
    obtain ⟨y, w, hyw⟩ := gen c 1 0 (zero_add 1) (sl (X × S1) m 1 h z) v hv
    obtain ⟨y', hy'⟩ := (sl_bijective (PUnit × S1) m 1 h).2 (0, y)
    have hy2 : sl (PUnit × S1) m 1 h y' = y := (Prod.ext_iff.mp hy').2
    have hz : Adds X m 1 h (z - hmap m (xS (xS c)) y') := by
      refine adds_of_z0 m 1 h _ w ?_
      rw [map_sub, sl_naturality, hy2, hyw, add_sub_cancel_left]
    have := hz.add (adds_xS_xS c m 1 h one_ne_zero y')
    rwa [sub_add_cancel] at this

/-- effect of a shear, in degrees one and two -/
private theorem sl_shear [PathConnectedSpace X] (τ : C(X, S1)) (m n : ℤ) (h : n + 1 = m)
    (hm : m ≤ 2)
    (x : HH m (X × S1)) : sl X m n h (hmap m (shear τ) x) =
      sl X m n h x + sl X m n h (hmap m (gr τ) (hmap m (prX X) x)) := by
  have := adds m n h hm (hmap m (gr (τ.comp (prX X))) x)
  unfold Adds at this
  rw [← hmap_comp, ← hmap_comp, ← hmap_comp] at this
  rw [← hmap_comp]
  refine this.trans ?_
  rw [show (prX (X × S1)).comp (gr (τ.comp (prX X))) = ContinuousMap.id _ from rfl, hmap_id]
  rfl

/-- maps to the circle add up in degree one -/
private theorem hmap_add_circle (f g : C(X, S1)) (x : HH 1 X) :
    hmap 1 (f + g) x = hmap 1 f x + hmap 1 g x := by
  let a : C(S1 × S1, S1) := ⟨fun p ↦ p.1 + p.2, by fun_prop⟩
  let q : C(S1 × S1, S1) := ⟨Prod.snd, continuous_snd⟩
  have key : ∀ z : HH 1 (S1 × S1), hmap 1 a z = hmap 1 (prX S1) z + hmap 1 q z := by
    intro z
    let c : C(PUnit, S1) := ContinuousMap.const _ 0
    obtain ⟨u, hu⟩ := (hmap_zero_bijective c).2 (sl S1 1 0 (zero_add 1) z)
    obtain ⟨y, w, rfl⟩ := gen c 1 0 (zero_add 1) z u hu
    have e1 : a.comp (xS c) = q.comp (xS c) := by ext p; simp [a, q, c, xS]
    have e2 : (prX S1).comp (xS c) = ContinuousMap.const _ 0 := rfl
    have e3 : a.comp (z0 S1) = ContinuousMap.id _ := by ext p; simp [a, gr]
    have e4 : (prX S1).comp (z0 S1) = ContinuousMap.id _ := rfl
    have e5 : q.comp (z0 S1) = ContinuousMap.const _ 0 := rfl
    simp only [map_add, ← hmap_comp, e1, e2, e3, e4, e5, hmap_const 1 one_ne_zero, hmap_id]
    abel
  have := key (hmap 1 (f.prodMk g) x)
  rwa [← hmap_comp, ← hmap_comp, ← hmap_comp] at this

private theorem hmap_neg_circle (f : C(X, S1)) (x : HH 1 X) : hmap 1 (-f) x = - hmap 1 f x := by
  have h := hmap_add_circle f (-f) x
  rw [add_neg_cancel, show (0 : C(X, S1)) = ContinuousMap.const X 0 from rfl,
    hmap_const 1 one_ne_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-! ### products with the pair of pants -/

/-- the angle of a complex number, in `ℝ/ℤ` -/
private def argC (w : ℂ) : S1 := ((Complex.arg w / (2 * Real.pi) : ℝ) : S1)

private theorem ang_cont {w : ℂ} (hw : w ≠ 0) : ContinuousAt argC w := by
  have h := (AddCircle.homeomorphAddCircle (2 * Real.pi) (1 : ℝ) Real.two_pi_pos.ne'
    one_ne_zero).continuous.continuousAt.comp (Complex.continuousAt_arg_coe_angle hw)
  refine h.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  change ((Complex.arg z * ((2 * Real.pi)⁻¹ * 1) : ℝ) : S1) = _
  rw [mul_one]; rfl

private theorem ang_comp {T : Type} [TopologicalSpace T] {f : T → ℂ} (hf : Continuous f)
    (h0 : ∀ t, f t ≠ 0) : Continuous fun t ↦ argC (f t) :=
  continuous_iff_continuousAt.mpr fun t ↦
    ContinuousAt.comp (f := f) (ang_cont (h0 t)) hf.continuousAt

private theorem ee_argC (w : ℂ) : (‖w‖ : ℂ) * ee (argC w) = w := by
  have : ee (argC w) = Complex.exp (Complex.arg w * Complex.I) := by
    rw [argC, ee_coe]; congr 1; push_cast
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [this, Complex.norm_mul_exp_arg_mul_I]

private theorem ang_ee {r : ℝ} (hr : 0 < r) (θ : S1) : argC (r * ee θ) = θ := by
  have h := ee_argC (r * ee θ)
  rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le] at h
  exact ee_injective (mul_left_cancel₀ (by exact_mod_cast hr.ne') h)

/-- the two winding maps of the pair of pants: angle around `1` and around `-1` -/
private def wi (l : Fin 2) : C(P, S1) := by
  exact ⟨fun z ↦ ((Complex.arg ((z : ℂ) - ![1, -1] l) / (2 * Real.pi) : ℝ) : S1), by
    refine ang_comp (by fun_prop) fun z ↦ sub_ne_zero.mpr ?_
    fin_cases l
    · exact z.2.1
    · exact z.2.2⟩
private def prP (X : Type) [TopologicalSpace X] : C(X × P, X) := ⟨Prod.fst, continuous_fst⟩
private def xP (X : Type) [TopologicalSpace X] (l : Fin 2) : C(X × P, X × S1) :=
  (ContinuousMap.id X).prodMap (wi l)

/-! ### the pieces -/

/-- half plane minus a point; `σ = ±1` -/
private abbrev Q (σ : ℝ) : Type := {z : ℂ // z ≠ σ ∧ -1 / 2 < σ * z.re}
/-- the strip -/
private abbrev StP : Type := {z : ℂ // -1 / 2 < z.re ∧ z.re < 1 / 2}

/-- the angle around the puncture -/
private def qf (σ : ℝ) : C(Q σ, S1) :=
  ⟨fun z ↦ argC ((z : ℂ) - σ), ang_comp (by fun_prop) fun z ↦ sub_ne_zero.mpr z.2.1⟩

private theorem Q_ne {σ : ℝ} (hσ : σ * σ = 1) {z : ℂ} (hz : -1 / 2 < σ * z.re) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 - t : ℂ) * (z + σ) + t * σ ≠ 0 := by
  intro h
  have h2 : (1 - t) * (z.re + σ) + t * σ = 0 := by simpa using congrArg Complex.re h
  have h3 : (1 - t) * (σ * z.re + 1) + t = 0 := by linear_combination σ * h2 - hσ
  rcases h0.lt_or_eq with h | rfl
  · have := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ σ * z.re + 1 by linarith)
    linarith
  · linarith

/-- the angle around the other puncture -/
private def qf' (σ : ℝ) (hσ : σ * σ = 1) : C(Q σ, S1) :=
  ⟨fun z ↦ argC ((z : ℂ) + σ), ang_comp (by fun_prop) fun z ↦ by
    simpa using Q_ne hσ z.2.2 0 le_rfl zero_le_one⟩

private theorem qf'_null (σ : ℝ) (hσ : σ * σ = 1) :
    (qf' σ hσ).Homotopic (ContinuousMap.const _ (argC σ)) := by
  refine ⟨⟨⟨fun p ↦ argC ((1 - (p.1 : ℝ) : ℂ) * ((p.2 : ℂ) + σ) + (p.1 : ℝ) * σ), ?_⟩, ?_, ?_⟩⟩
  · exact ang_comp (by fun_prop) fun p ↦ Q_ne hσ p.2.2.2 p.1 p.1.2.1 p.1.2.2
  · intro x; simp [qf']
  · intro x; simp

/-- the small circle around the puncture -/
private def qg (σ : ℝ) (hσ : σ * σ = 1) : C(S1, Q σ) :=
  ⟨fun θ ↦ ⟨σ + ((1 / 2 : ℝ) : ℂ) * ee θ, by
    constructor
    · intro h
      have : ((1 / 2 : ℝ) : ℂ) * ee θ = 0 := by linear_combination h
      exact ee_ne θ ((mul_eq_zero.mp this).resolve_left (by norm_num))
    · have h1 := Complex.abs_re_le_norm (ee θ)
      rw [norm_ee] at h1
      have h2 := abs_le.mp h1
      have : σ = 1 ∨ σ = -1 := mul_self_eq_one_iff.mp hσ
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      rcases this with rfl | rfl <;> linarith [h2.1, h2.2]⟩, by
    have := continuous_ee
    fun_prop⟩

private theorem qf_qg (σ : ℝ) (hσ : σ * σ = 1) : (qf σ).comp (qg σ hσ) = ContinuousMap.id S1 := by
  ext θ
  change argC (_ + _ - _) = θ
  rw [add_sub_cancel_left, ang_ee (by norm_num)]

private theorem Q_scale {σ : ℝ} (hσ : σ * σ = 1) (z : Q σ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (σ : ℂ) + ((t + (1 - t) * (1 / (2 * ‖(z : ℂ) - σ‖)) : ℝ) : ℂ) * (z - σ) ≠ σ ∧
    -1 / 2 < σ * ((σ : ℂ) + ((t + (1 - t) * (1 / (2 * ‖(z : ℂ) - σ‖)) : ℝ) : ℂ) * (z - σ)).re := by
  have hN : 0 < ‖(z : ℂ) - σ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr z.2.1)
  have ha := z.2.2
  have hs : σ = 1 ∨ σ = -1 := mul_self_eq_one_iff.mp hσ
  have hr : |((z : ℂ) - σ).re| ≤ ‖(z : ℂ) - σ‖ := Complex.abs_re_le_norm _
  have hsc : 0 < t + (1 - t) * (1 / (2 * ‖(z : ℂ) - σ‖)) := by
    have : 0 < 1 / (2 * ‖(z : ℂ) - σ‖) := by positivity
    rcases h1.lt_or_eq with h | rfl
    · have := mul_pos (sub_pos.mpr h) this
      linarith
    · norm_num
  constructor
  · intro h
    have : ((t + (1 - t) * (1 / (2 * ‖(z : ℂ) - σ‖)) : ℝ) : ℂ) * (z - σ) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact hsc.ne' (by exact_mod_cast h)
    · exact z.2.1 (sub_eq_zero.mp h)
  · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    have h3 : -(1 / 2) ≤ 1 / (2 * ‖(z : ℂ) - σ‖) * (σ * ((z : ℂ) - σ).re) := by
      have : -‖(z : ℂ) - σ‖ ≤ σ * ((z : ℂ) - σ).re := by
        have h1 : |σ| = 1 := by rcases hs with hs | hs <;> rw [hs] <;> norm_num
        have h2 := neg_abs_le (σ * ((z : ℂ) - σ).re)
        rw [abs_mul, h1, one_mul] at h2
        linarith
      calc -(1 / 2) = 1 / (2 * ‖(z : ℂ) - σ‖) * (-‖(z : ℂ) - σ‖) := by field_simp
        _ ≤ _ := by gcongr
    have h4 : -(3 / 2) < σ * ((z : ℂ) - σ).re := by
      rw [Complex.sub_re, Complex.ofReal_re, mul_sub, hσ]; linarith
    have h5 : t * -(3 / 2) ≤ t * (σ * ((z : ℂ) - σ).re) := by gcongr
    have h6 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h1)
    have h7 : -(3 / 2) < t * (σ * ((z : ℂ) - σ).re) +
        (1 - t) * (1 / (2 * ‖(z : ℂ) - σ‖) * (σ * ((z : ℂ) - σ).re)) := by
      rcases h0.lt_or_eq with h | rfl
      · have := mul_lt_mul_of_pos_left h4 h
        linarith
      · linarith
    linear_combination h7 - hσ

private theorem qg_qf (σ : ℝ) (hσ : σ * σ = 1) :
    ((qg σ hσ).comp (qf σ)).Homotopic (ContinuousMap.id (Q σ)) := by
  refine ⟨⟨⟨fun p ↦ ⟨_, Q_scale hσ p.2 p.1 p.1.2.1 p.1.2.2⟩, ?_⟩, ?_, ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    have : ∀ p : unitInterval × Q σ, 2 * ‖(p.2 : ℂ) - σ‖ ≠ 0 := fun p ↦
      mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr p.2.2.1))
    fun_prop (disch := assumption)
  · intro z
    apply Subtype.ext
    have hN : (‖(z : ℂ) - σ‖ : ℂ) ≠ 0 :=
      by exact_mod_cast norm_ne_zero_iff.mpr (sub_ne_zero.mpr z.2.1)
    change (σ : ℂ) + _ * _ = σ + _ * ee (argC (z - σ))
    congr 1
    have hw := ee_argC ((z : ℂ) - σ)
    generalize ee (argC ((z : ℂ) - σ)) = u at hw ⊢
    have h0 : ((((0 : unitInterval) : ℝ) + (1 - ((0 : unitInterval) : ℝ)) *
        (1 / (2 * ‖(z : ℂ) - σ‖)) : ℝ) : ℂ) = 1 / (2 * (‖(z : ℂ) - σ‖ : ℂ)) := by
      push_cast; simp
    refine (congrArg (· * ((z : ℂ) - σ)) h0).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff (mul_ne_zero two_ne_zero hN)]
    push_cast
    linear_combination -hw
  · intro z
    apply Subtype.ext
    change (σ : ℂ) + _ * _ = z
    simp

/-! ### products with the pieces -/

private def xq (X : Type) [TopologicalSpace X] (q : C(A, B)) : C(X × A, X × B) :=
  (ContinuousMap.id X).prodMap q
private def pq (X A : Type) [TopologicalSpace X] [TopologicalSpace A] : C(X × A, X) :=
  ⟨Prod.fst, continuous_fst⟩

private theorem xq_homotopic {q q' : C(A, B)} (h : q.Homotopic q') :
    (xq X q).Homotopic (xq X q') := by
  obtain ⟨H⟩ := h
  exact ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id X)).prodMap H⟩

private theorem xq_bij (q : C(A, S1)) (g : C(S1, A)) (h1 : (g.comp q).Homotopic (.id A))
    (h2 : q.comp g = .id S1) (m n : ℤ) (h : n + 1 = m) :
    Bijective fun x : HH m (X × A) ↦ (hmap m (pq X A) x, sl X m n h (hmap m (xq X q) x)) := by
  have hb : Bijective (hmap m (xq X q)) :=
    hmap_bijective m _ (xq X g) (xq_homotopic h1)
      (by rw [show (xq X q).comp (xq X g) = xq X (q.comp g) from rfl, h2]; exact .refl _)
  have := (sl_bijective X m n h).comp hb
  convert this using 2 with x
  change _ = (hmap m (prX X) (hmap m (xq X q) x), _)
  rw [← hmap_comp]; rfl

private theorem xq_null (q : C(A, S1)) (c : S1) (hq : q.Homotopic (.const A c)) (m n : ℤ)
    (h : n + 1 = m) (x : HH m (X × A)) : sl X m n h (hmap m (xq X q) x) = 0 := by
  rw [hmap_homotopic m (xq_homotopic hq),
    show xq X (.const A c) = (gr (.const X c)).comp (pq X A) from rfl, hmap_comp, sl_const]

private theorem strip_bij (n : ℤ) : Bijective (hmap n (pq X StP)) := by
  refine hmap_bijective n _ ⟨fun x ↦ (x, ⟨0, by norm_num⟩), by fun_prop⟩ ?_ (.refl _)
  refine ⟨⟨⟨fun p ↦ (p.2.1, ⟨(p.1 : ℝ) * (p.2.2 : ℂ), ?_⟩), ?_⟩, ?_, ?_⟩⟩
  · have h1 := p.2.2.2.1
    have h2 := p.2.2.2.2
    have h3 := p.1.2.1
    have h4 := p.1.2.2
    rw [Complex.re_ofReal_mul]
    constructor <;> nlinarith
  · fun_prop
  · intro x; exact Prod.ext rfl (Subtype.ext (by simp))
  · intro x; exact Prod.ext rfl (Subtype.ext (by simp))

/-! ### the cover -/

private theorem emb {p q : ℂ → Prop} (hp : IsOpen {z | p z}) (hq : IsOpen {z | q z})
    (h : ∀ z, p z → q z) :
    IsOpenEmbedding (fun z : {z // p z} ↦ (⟨z, h z z.2⟩ : {z // q z})) :=
  .of_comp _ hq.isOpenEmbedding_subtypeVal hp.isOpenEmbedding_subtypeVal

private theorem open_Q (σ : ℝ) : IsOpen {z : ℂ | z ≠ σ ∧ -1 / 2 < σ * z.re} :=
  isOpen_ne.inter (isOpen_lt (f := fun _ : ℂ ↦ (-1 / 2 : ℝ)) (g := fun z ↦ σ * z.re)
    continuous_const (continuous_const.mul Complex.continuous_re))
private theorem open_St : IsOpen {z : ℂ | -1 / 2 < z.re ∧ z.re < 1 / 2} :=
  (isOpen_lt (f := fun _ : ℂ ↦ (-1 / 2 : ℝ)) continuous_const Complex.continuous_re).inter
    (isOpen_lt (g := fun _ : ℂ ↦ (1 / 2 : ℝ)) Complex.continuous_re continuous_const)

private theorem Q1_P (z : ℂ) (h : z ≠ (1 : ℝ) ∧ -1 / 2 < 1 * z.re) : z ≠ 1 ∧ z ≠ -1 := by
  refine ⟨by simpa using h.1, ?_⟩
  rintro rfl
  norm_num at h
private theorem Q2_P (z : ℂ) (h : z ≠ (-1 : ℝ) ∧ -1 / 2 < -1 * z.re) : z ≠ 1 ∧ z ≠ -1 := by
  refine ⟨?_, by simpa using h.1⟩
  rintro rfl
  norm_num at h
private theorem St_Q1 (z : ℂ) (h : -1 / 2 < z.re ∧ z.re < 1 / 2) :
    z ≠ (1 : ℝ) ∧ -1 / 2 < 1 * z.re := by
  refine ⟨?_, by linarith [h.1]⟩
  rintro rfl
  norm_num at h
private theorem St_Q2 (z : ℂ) (h : -1 / 2 < z.re ∧ z.re < 1 / 2) :
    z ≠ (-1 : ℝ) ∧ -1 / 2 < -1 * z.re := by
  refine ⟨?_, by linarith [h.2]⟩
  rintro rfl
  norm_num at h

private def mk {p q : ℂ → Prop} (h : ∀ z, p z → q z) : C({z // p z}, {z // q z}) :=
  ⟨fun z ↦ ⟨z, h z z.2⟩, by fun_prop⟩

/-- the cover of `X × P` -/
private def psq (X : Type) [TopologicalSpace X] :
    Sq (X × P) (X × Q 1) (X × Q (-1)) (X × StP) where
  a := xq X (mk Q1_P)
  b := xq X (mk Q2_P)
  i := xq X (mk St_Q1)
  j := xq X (mk St_Q2)
  ha := IsOpenEmbedding.id.prodMap (emb (open_Q 1) isOpen_P Q1_P)
  hb := IsOpenEmbedding.id.prodMap (emb (open_Q (-1)) isOpen_P Q2_P)
  hi := IsOpenEmbedding.id.prodMap (emb open_St (open_Q 1) St_Q1)
  hj := IsOpenEmbedding.id.prodMap (emb open_St (open_Q (-1)) St_Q2)
  hij _ := rfl
  hc := by
    refine eq_univ_of_forall fun ⟨x, z⟩ ↦ ?_
    rcases lt_or_ge (-1 / 2) (z : ℂ).re with h | h
    · exact .inl ⟨(x, ⟨z, by simpa using z.2.1, by linarith⟩), rfl⟩
    · exact .inr ⟨(x, ⟨z, by simpa using z.2.2, by linarith⟩), rfl⟩
  hW := by
    rintro ⟨x, z⟩ ⟨⟨⟨x1, z1⟩, h1⟩, ⟨x2, z2⟩, h2⟩
    have e1 : (z1 : ℂ) = z := congrArg (fun p : X × P ↦ (p.2 : ℂ)) h1
    have e2 : (z2 : ℂ) = z := congrArg (fun p : X × P ↦ (p.2 : ℂ)) h2
    have h3 := z1.2.2
    have h4 := z2.2.2
    rw [e1] at h3
    rw [e2] at h4
    exact ⟨(x, ⟨z, by linarith, by linarith⟩), rfl⟩

private theorem e_a0 : (xP X 0).comp (psq X).a = xq X (qf 1) := by
  ext p
  · rfl
  · change argC ((p.2 : ℂ) - 1) = argC ((p.2 : ℂ) - ((1 : ℝ) : ℂ))
    simp
private theorem e_a1 : (xP X 1).comp (psq X).a = xq X (qf' 1 (by norm_num)) := by
  ext p
  · rfl
  · change argC ((p.2 : ℂ) - -1) = argC ((p.2 : ℂ) + ((1 : ℝ) : ℂ))
    simp
private theorem e_b0 : (xP X 0).comp (psq X).b = xq X (qf' (-1) (by norm_num)) := by
  ext p
  · rfl
  · change argC ((p.2 : ℂ) - 1) = argC ((p.2 : ℂ) + ((-1 : ℝ) : ℂ))
    simp [sub_eq_add_neg]
private theorem e_b1 : (xP X 1).comp (psq X).b = xq X (qf (-1)) := by
  ext p
  · rfl
  · change argC ((p.2 : ℂ) - -1) = argC ((p.2 : ℂ) - ((-1 : ℝ) : ℂ))
    simp

private theorem ij_inj (m : ℤ) (w : HH m (X × StP)) (h : hmap m (psq X).i w = 0) : w = 0 := by
  apply (strip_bij m).1
  rw [show pq X StP = (pq X (Q 1)).comp (psq X).i from rfl, hmap_comp, h, map_zero, map_zero]

/-- every class on `X × P` comes from the two pieces -/
private theorem ab_surj (m : ℤ) (x : HH m (X × P)) :
    ∃ p q, x = hmap m (psq X).a p - hmap m (psq X).b q := by
  have hm : m - 1 + 1 = m := by ring
  have h0 : (psq X).bdy m (m - 1) hm x = 0 := by
    apply ij_inj
    have h1 := ((psq X).exact₃ m (m - 1) hm).apply_apply_eq_zero x
    exact (Prod.ext_iff.mp h1).1
  obtain ⟨⟨p, q⟩, h2⟩ := ((psq X).exact₂ m (m - 1) hm x).mp h0
  exact ⟨p, q, h2.symm⟩

private theorem pants_bijective (X : Type) [TopologicalSpace X] (m n : ℤ) (h : n + 1 = m) :
    Bijective (fun x : HH m (X × P) ↦ (hmap m (prP X) x, sl X m n h (hmap m (xP X 0) x),
      sl X m n h (hmap m (xP X 1) x))) := by
  have BA := xq_bij (X := X) (qf 1) (qg 1 (by norm_num)) (qg_qf 1 _) (qf_qg 1 _) m n h
  have BB := xq_bij (X := X) (qf (-1)) (qg (-1) (by norm_num)) (qg_qf (-1) _) (qf_qg (-1) _) m n h
  have key : ∀ p q, (hmap m (prP X) (hmap m (psq X).a p - hmap m (psq X).b q),
      sl X m n h (hmap m (xP X 0) (hmap m (psq X).a p - hmap m (psq X).b q)),
      sl X m n h (hmap m (xP X 1) (hmap m (psq X).a p - hmap m (psq X).b q))) =
      (hmap m (pq X _) p - hmap m (pq X _) q, sl X m n h (hmap m (xq X (qf 1)) p),
        - sl X m n h (hmap m (xq X (qf (-1))) q)) := by
    intro p q
    simp only [map_sub, ← hmap_comp, e_a0, e_a1, e_b0, e_b1]
    rw [xq_null _ _ (qf'_null 1 _), xq_null _ _ (qf'_null (-1) _), sub_zero, zero_sub]
    rfl
  have hsq : (psq X).a.comp (psq X).i = (psq X).b.comp (psq X).j := rfl
  constructor
  · intro x y hxy
    obtain ⟨p, q, hpq⟩ := ab_surj m (x - y)
    rw [← sub_eq_zero, hpq]
    obtain ⟨g1, g23⟩ := Prod.ext_iff.mp hxy
    obtain ⟨g2, g3⟩ := Prod.ext_iff.mp g23
    have hk := key p q
    simp only [← hpq, map_sub] at g1 g2 g3 hk
    rw [g1, g2, g3, sub_self, sub_self, sub_self] at hk
    obtain ⟨h1, h23⟩ := Prod.ext_iff.mp hk
    obtain ⟨h2, h3⟩ := Prod.ext_iff.mp h23
    obtain ⟨w, hw⟩ := (strip_bij m).2 (hmap m (pq X _) p)
    have hi : hmap m (psq X).i w = p := by
      refine BA.1 (Prod.ext ?_ ?_)
      · change hmap m (pq X _) (hmap m (psq X).i w) = hmap m (pq X _) p
        rw [← hw, ← hmap_comp]; rfl
      · change sl X m n h (hmap m (xq X (qf 1)) (hmap m (psq X).i w)) =
          sl X m n h (hmap m (xq X (qf 1)) p)
        rw [show sl X m n h (hmap m (xq X (qf 1)) p) = 0
            from h2.symm, ← e_a0, hmap_comp, ← hmap_comp m (psq X).a, hsq,
          hmap_comp, ← hmap_comp m (xP X 0), e_b0, xq_null _ _ (qf'_null (-1) _)]
    have hj : hmap m (psq X).j w = q := by
      refine BB.1 (Prod.ext ?_ ?_)
      · change hmap m (pq X _) (hmap m (psq X).j w) = hmap m (pq X _) q
        rw [show hmap m (pq X _) q = _ from (sub_eq_zero.mp h1.symm).symm, ← hw, ← hmap_comp]; rfl
      · change sl X m n h (hmap m (xq X (qf (-1))) (hmap m (psq X).j w)) =
          sl X m n h (hmap m (xq X (qf (-1))) q)
        rw [show sl X m n h (hmap m (xq X (qf (-1))) q) = 0
            from neg_eq_zero.mp h3.symm, ← e_b1, hmap_comp, ← hmap_comp m (psq X).b, ← hsq,
          hmap_comp, ← hmap_comp m (xP X 1), e_a1, xq_null _ _ (qf'_null 1 _)]
    exact ((psq X).exact₁ m (p, q)).mpr ⟨w, Prod.ext hi hj⟩
  · rintro ⟨u, v, v'⟩
    obtain ⟨p, hp⟩ := BA.2 (u, v)
    obtain ⟨q, hq⟩ := BB.2 (0, -v')
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hp
    obtain ⟨h3, h4⟩ := Prod.ext_iff.mp hq
    refine ⟨hmap m (psq X).a p - hmap m (psq X).b q, (key p q).trans ?_⟩
    refine Prod.ext ?_ (Prod.ext h2 ?_)
    · exact (congrArg₂ (· - ·) h1 h3).trans (sub_zero u)
    · exact (congrArg Neg.neg h4).trans (neg_neg v')

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Homology of the torus, the punctured torus and the surface of genus two. -/
noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

/-- coordinate projections of the torus -/
private def p1 : C(T2, S1) := ⟨Prod.fst, continuous_fst⟩
private def p2 : C(T2, S1) := ⟨Prod.snd, continuous_snd⟩
private def Fi : C(F, T2) := ⟨Subtype.val, continuous_subtype_val⟩
private def cpin : C(Sg, T2) := ⟨pin, continuous_pin⟩
private def cpin' : C(Sg, T2) := ⟨pin', continuous_pin'⟩
private def cB (ε : Bool) : C(T2, T2) := ⟨Bh ε, (Bh ε).continuous⟩

section
variable {X Y Z A B W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W]

private theorem homGeoA_comp {g : C(Y, Z)} {f : C(X, Y)} {k : C(X, Z)} (h : ∀ x, g (f x) = k x)
    (n : ℤ)
    (x : HH n X) : hmap n g (hmap n f x) = hmap n k x := by
  rw [← hmap_comp]; congr 2; exact ContinuousMap.ext h

private theorem homGeoA_factor (n : ℤ) (f : C(X, Y)) (g : C(Y, Z)) (k : C(X, Z))
    (h : ∀ x, g (f x) = k x)
    (hY : Subsingleton (HH n Y)) (x : HH n X) : hmap n k x = 0 := by
  rw [← homGeoA_comp h, Subsingleton.elim (hmap n f x) 0, map_zero]

private theorem homGeoA_const (n : ℤ) (hn : n ≠ 0) (f : C(X, Y)) (y : Y) (h : ∀ x, f x = y)
    (x : HH n X) :
    hmap n f x = 0 := by
  obtain rfl : f = ContinuousMap.const X y := ContinuousMap.ext h
  exact hmap_const n hn y x

private theorem homGeoA_homeo (n : ℤ) (e : X ≃ₜ Y) (f : C(X, Y)) (hf : ∀ x, f x = e x) :
    Bijective (hmap n f) := by
  refine hmap_bijective n f ⟨e.symm, e.symm.continuous⟩ ?_ ?_
  · rw [show ContinuousMap.comp ⟨e.symm, e.symm.continuous⟩ f = ContinuousMap.id X from
      ContinuousMap.ext fun x ↦ by simp [hf]]
  · rw [show f.comp ⟨e.symm, e.symm.continuous⟩ = ContinuousMap.id Y from
      ContinuousMap.ext fun x ↦ by simp [hf]]

/-- a contractible factor can be dropped -/
private theorem homGeoA_fst (n : ℤ) (X C : Type) [TopologicalSpace X] [TopologicalSpace C]
    [ContractibleSpace C] : Bijective (hmap n (ContinuousMap.fst : C(X × C, X))) := by
  obtain ⟨c, hc⟩ := id_nullhomotopic C
  refine hmap_bijective n _ ((ContinuousMap.id X).prodMk (ContinuousMap.const X c)) ?_ ?_
  · exact ((ContinuousMap.Homotopic.refl (ContinuousMap.id X)).prodMap hc).symm
  · exact ContinuousMap.Homotopic.refl _

private theorem homGeoA_snd (n : ℤ) (X C : Type) [TopologicalSpace X] [TopologicalSpace C]
    [ContractibleSpace C] : Bijective (hmap n (ContinuousMap.snd : C(C × X, X))) := by
  have h := (homGeoA_fst n X C).comp (homGeoA_homeo n (Homeomorph.prodComm C X)
    ⟨Prod.swap, continuous_swap⟩ fun _ ↦ rfl)
  convert h using 1
  funext x
  exact (homGeoA_comp (fun _ ↦ rfl) n x).symm

/-- vanishing from Mayer–Vietoris -/
private theorem homGeoA_mv_zero (S : Sq X A B W) (m n : ℤ) (h : n + 1 = m)
    (hA : Subsingleton (HH m A))
    (hB : Subsingleton (HH m B)) (hW : Subsingleton (HH n W)) : Subsingleton (HH m X) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨p, rfl⟩ := (S.exact₂ m n h x).mp (Subsingleton.elim _ _)
  simp only [Subsingleton.elim p.1 0, Subsingleton.elim p.2 0, map_zero, sub_zero]

/-- the boundary map is bijective when the pieces do not contribute -/
private theorem homGeoA_mv_bdy (S : Sq X A B W) (m n : ℤ) (h : n + 1 = m)
    (hA : Subsingleton (HH m A))
    (hB : Subsingleton (HH m B)) (hi : ∀ w, hmap n S.i w = 0) (hj : ∀ w, hmap n S.j w = 0) :
    Bijective (S.bdy m n h) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨p, rfl⟩ := (S.exact₂ m n h x).mp hx
    simp only [Subsingleton.elim p.1 0, Subsingleton.elim p.2 0, map_zero, sub_zero]
  · intro w
    exact (S.exact₃ m n h w).mp (Prod.ext (hi w) (hj w))

/-- the pieces give everything when the overlap does not contribute -/
private theorem homGeoA_mv_sum (S : Sq X A B W) (m n : ℤ) (h : n + 1 = m)
    (hi : ∀ w, hmap m S.i w = 0)
    (hj : ∀ w, hmap m S.j w = 0) (hn : Injective (hmap n S.i)) :
    Bijective (fun p : HH m A × HH m B ↦ hmap m S.a p.1 - hmap m S.b p.2) := by
  constructor
  · intro p q hpq
    have h0 : hmap m S.a (p - q).1 - hmap m S.b (p - q).2 = 0 := by
      have e : hmap m S.a p.1 - hmap m S.b p.2 = hmap m S.a q.1 - hmap m S.b q.2 := hpq
      rw [Prod.fst_sub, Prod.snd_sub, map_sub, map_sub, sub_sub_sub_comm, e, sub_self]
    obtain ⟨w, hw⟩ := (S.exact₁ m (p - q)).mp h0
    refine sub_eq_zero.mp (hw.symm.trans (Prod.ext (hi w) (hj w)))
  · intro x
    refine (S.exact₂ m n h x).mp (hn ?_)
    have := (S.exact₃ m n h (S.bdy m n h x)).mpr ⟨x, rfl⟩
    rw [map_zero]; exact congrArg Prod.fst this

end

private instance homGeoA_Rp : ContractibleSpace Rp :=
  (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.mpr one_pos⟩

/-! ## Homology of the torus. -/

/-- the circle in the second factor -/
private def ax : C(Unit × S1, T2) := xS (ContinuousMap.const Unit (0 : S1))

private theorem T2_decomp (x : HH 1 T2) : ∃ y : HH 1 (Unit × S1),
    x = hmap 1 (gr (ContinuousMap.const S1 (0 : S1))) (hmap 1 p1 x) + hmap 1 ax y := by
  obtain ⟨c, hc⟩ := (hmap_zero_bijective (ContinuousMap.const Unit (0 : S1))).2 (sl S1 1 0 rfl x)
  obtain ⟨y, hy⟩ := (sl_bijective Unit 1 0 rfl).2 (0, c)
  have hy2 : sl Unit 1 0 rfl y = c := congrArg Prod.snd hy
  refine ⟨y, (sl_bijective S1 1 0 rfl).1 (Prod.ext ?_ ?_)⟩
  · change hmap 1 (prX S1) x = hmap 1 (prX S1) _
    rw [map_add, homGeoA_comp (k := ContinuousMap.id S1) (fun _ ↦ rfl), hmap_id,
      homGeoA_comp (k := ContinuousMap.const _ 0) (fun _ ↦ rfl), hmap_const 1 one_ne_zero, add_zero]
    rfl
  · change sl S1 1 0 rfl x = sl S1 1 0 rfl _
    rw [map_add, sl_const, zero_add (sl S1 1 0 rfl _), ax, sl_naturality, hy2, hc]

/-- first homology of the torus in coordinates -/
private theorem HH_T2_one : Bijective (fun x : HH 1 T2 ↦ (hmap 1 p1 x, hmap 1 p2 x)) := by
  have hax : Bijective (hmap 1 (ContinuousMap.snd : C(Unit × S1, S1))) := homGeoA_snd 1 S1 Unit
  have h2 (y : HH 1 (Unit × S1)) : hmap 1 p2 (hmap 1 ax y) = hmap 1 ContinuousMap.snd y :=
    homGeoA_comp (fun _ ↦ rfl) 1 y
  constructor
  · intro x x' h
    obtain ⟨h1, h2'⟩ := Prod.ext_iff.mp h
    refine sub_eq_zero.mp ?_
    have h1' : hmap 1 p1 (x - x') = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h1
    have h2' : hmap 1 p2 (x - x') = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h2'
    obtain ⟨y, hy⟩ := T2_decomp (x - x')
    rw [h1', map_zero, zero_add] at hy
    rw [hy, h2] at h2'
    rw [hy, hax.1 (h2'.trans (map_zero _).symm), map_zero]
  · rintro ⟨u, v⟩
    obtain ⟨y, rfl⟩ := hax.2 v
    refine ⟨hmap 1 (gr (ContinuousMap.const S1 (0 : S1))) u + hmap 1 ax y, Prod.ext ?_ ?_⟩
    · change hmap 1 p1 _ = u
      rw [map_add, homGeoA_comp (k := ContinuousMap.id S1) (fun _ ↦ rfl), hmap_id,
        homGeoA_comp (k := ContinuousMap.const _ 0) (fun _ ↦ rfl), hmap_const 1 one_ne_zero,
        add_zero]
    · change hmap 1 p2 _ = _
      rw [map_add, homGeoA_comp (k := ContinuousMap.const _ 0) (fun _ ↦ rfl),
        hmap_const 1 one_ne_zero, zero_add, h2]

/-- The slant product `HH 2 T2 → HH 1 S1` is bijective. -/
private theorem homGeoA_sl_T2 : Bijective (sl S1 2 1 rfl : HH 2 T2 → HH 1 S1) := by
  have h := sl_bijective S1 2 1 rfl
  have := HH_circle_high 2 le_rfl
  constructor
  · intro x y hxy
    exact h.1 (Prod.ext (Subsingleton.elim _ _) hxy)
  · intro y
    obtain ⟨x, hx⟩ := h.2 (0, y)
    exact ⟨x, congrArg Prod.snd hx⟩

private theorem HH_T2_two : Nonempty (HH 2 T2 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨e⟩ := HH_circle_one
  exact ⟨(LinearEquiv.ofBijective _ homGeoA_sl_T2).trans e⟩

private theorem homGeoA_T2_high (n : ℤ) (hn : 3 ≤ n) : Subsingleton (HH n T2) := by
  have h := sl_bijective S1 n (n - 1) (by omega)
  have := HH_circle_high n (by omega)
  have := HH_circle_high (n - 1) (by omega)
  exact h.1.subsingleton

/-- slant products along coordinates -/
private theorem homGeoA_sl_coord {X : Type} [TopologicalSpace X] (k l : C(X, S1)) (x : HH 2 X) :
    hmap 1 k (sl X 2 1 rfl (hmap 2 (gr l) x)) = sl S1 2 1 rfl (hmap 2 (k.prodMk l) x) := by
  rw [← sl_naturality, homGeoA_comp (k := k.prodMk l) (fun _ ↦ rfl)]

private theorem diag_zero (k : C(T2, S1)) (x : HH 2 T2) :
    hmap 1 k (sl T2 2 1 rfl (hmap 2 (gr k) x)) = 0 := by
  rw [homGeoA_sl_coord, homGeoA_factor 2 k ((ContinuousMap.id S1).prodMk (ContinuousMap.id S1))
    (k.prodMk k) (fun _ ↦ rfl) (HH_circle_high 2 le_rfl), map_zero]

/-- slant products of the fundamental class of the torus with the coordinates -/
private theorem sl_T2_11 (x : HH 2 T2) : hmap 1 p1 (sl T2 2 1 rfl (hmap 2 (gr p1) x)) = 0 :=
  diag_zero p1 x
private theorem sl_T2_22 (x : HH 2 T2) : hmap 1 p2 (sl T2 2 1 rfl (hmap 2 (gr p2) x)) = 0 :=
  diag_zero p2 x
private theorem sl_T2_12 : Bijective
    (fun x : HH 2 T2 ↦ hmap 1 p1 (sl T2 2 1 rfl (hmap 2 (gr p2) x))) := by
  simp only [homGeoA_sl_coord]
  exact homGeoA_sl_T2.comp (homGeoA_homeo 2 (Homeomorph.refl T2) _ fun _ ↦ rfl)
private theorem sl_T2_21 : Bijective
    (fun x : HH 2 T2 ↦ hmap 1 p2 (sl T2 2 1 rfl (hmap 2 (gr p1) x))) := by
  simp only [homGeoA_sl_coord]
  exact homGeoA_sl_T2.comp (homGeoA_homeo 2 (Homeomorph.prodComm S1 S1) _ fun _ ↦ rfl)

/-! ## Homology of the punctured torus. -/

/-- the punctured circle -/
private abbrev I : Type := {t : S1 // t ≠ 0}

private instance I_contr : ContractibleSpace I := by
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0
  have h : ContractibleSpace (Ioo (0 : ℝ) (0 + 1)) :=
    (convex_Ioo _ _).contractibleSpace ⟨1 / 2, by norm_num⟩
  exact (e.toHomeomorphSourceTarget.symm.contractibleSpace_iff).mpr h

private theorem val_open : IsOpenEmbedding (Subtype.val : I → S1) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal

/-- the cover of the punctured torus by two annuli -/
private def SF : Sq F (I × S1) (S1 × I) (I × I) where
  a := ⟨fun p ↦ ⟨(p.1, p.2), fun h ↦ p.1.2 (congrArg Prod.fst h)⟩, by fun_prop⟩
  b := ⟨fun p ↦ ⟨(p.1, p.2), fun h ↦ p.2.2 (congrArg Prod.snd h)⟩, by fun_prop⟩
  i := ⟨fun p ↦ (p.1, p.2), by fun_prop⟩
  j := ⟨fun p ↦ (p.1, p.2), by fun_prop⟩
  ha := .of_comp _ isOpenEmbedding_F (val_open.prodMap .id)
  hb := .of_comp _ isOpenEmbedding_F (.prodMap .id val_open)
  hi := .prodMap .id val_open
  hj := val_open.prodMap .id
  hij _ := rfl
  hc := by
    refine eq_univ_of_forall ?_
    rintro ⟨⟨s, t⟩, h⟩
    by_cases hs : s = 0
    · refine .inr ⟨(s, ⟨t, fun ht ↦ h ?_⟩), rfl⟩
      rw [hs, ht]; rfl
    · exact .inl ⟨(⟨s, hs⟩, t), rfl⟩
  hW := by
    rintro _ ⟨⟨p, rfl⟩, ⟨q, h⟩⟩
    have h2 : (q.2 : S1) = p.2 := congrArg (fun v : F ↦ (v : T2).2) h
    exact ⟨(p.1, ⟨p.2, h2 ▸ q.2.2⟩), rfl⟩

private theorem HH_F_high (n : ℤ) (hn : 2 ≤ n) : Subsingleton (HH n F) := by
  have := HH_circle_high n hn
  exact homGeoA_mv_zero SF n (n - 1) (by omega) (homGeoA_snd n S1 I).1.subsingleton
    (homGeoA_fst n S1 I).1.subsingleton (HH_contractible _ (by omega) _)

private theorem HH_F_one : Bijective (hmap 1 Fi) := by
  have hW : Subsingleton (HH 1 (I × I)) := HH_contractible 1 one_ne_zero _
  have hS := homGeoA_mv_sum SF 1 0 rfl (fun w ↦ by rw [Subsingleton.elim w 0, map_zero])
    (fun w ↦ by rw [Subsingleton.elim w 0, map_zero]) (hmap_zero_bijective _).1
  have hI : Subsingleton (HH 1 I) := HH_contractible 1 one_ne_zero _
  have ha1 (u : HH 1 (I × S1)) : hmap 1 p1 (hmap 1 Fi (hmap 1 SF.a u)) = 0 := by
    rw [← hmap_comp, ← hmap_comp]
    exact homGeoA_factor 1 (ContinuousMap.fst : C(I × S1, I)) ⟨Subtype.val, by fun_prop⟩ _
      (fun _ ↦ rfl) hI u
  have hb2 (u : HH 1 (S1 × I)) : hmap 1 p2 (hmap 1 Fi (hmap 1 SF.b u)) = 0 := by
    rw [← hmap_comp, ← hmap_comp]
    exact homGeoA_factor 1 (ContinuousMap.snd : C(S1 × I, I)) ⟨Subtype.val, by fun_prop⟩ _
      (fun _ ↦ rfl) hI u
  have ha2 (u : HH 1 (I × S1)) :
      hmap 1 p2 (hmap 1 Fi (hmap 1 SF.a u)) = hmap 1 ContinuousMap.snd u := by
    rw [← hmap_comp, homGeoA_comp]
    exact fun _ ↦ rfl
  have hb1 (u : HH 1 (S1 × I)) :
      hmap 1 p1 (hmap 1 Fi (hmap 1 SF.b u)) = hmap 1 ContinuousMap.fst u := by
    rw [← hmap_comp, homGeoA_comp]
    exact fun _ ↦ rfl
  have hs := homGeoA_snd 1 S1 I
  have hf := homGeoA_fst 1 S1 I
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨⟨u, v⟩, rfl⟩ := hS.2 x
    simp only [map_sub] at hx
    have e1 := congrArg (hmap 1 p1) hx
    have e2 := congrArg (hmap 1 p2) hx
    rw [map_sub, map_zero, ha1, hb1, zero_sub, neg_eq_zero] at e1
    rw [map_sub, map_zero, ha2, hb2, sub_zero] at e2
    simp only [hs.1 (e2.trans (map_zero _).symm), hf.1 (e1.trans (map_zero _).symm), map_zero,
      sub_zero]
  · intro y
    obtain ⟨u, hu⟩ := hs.2 (hmap 1 p2 y)
    obtain ⟨v, hv⟩ := hf.2 (-hmap 1 p1 y)
    refine ⟨hmap 1 SF.a u - hmap 1 SF.b v, HH_T2_one.1 (Prod.ext ?_ ?_)⟩
    · change hmap 1 p1 _ = hmap 1 p1 y
      rw [map_sub, map_sub, ha1, hb1, hv, zero_sub, neg_neg]
    · change hmap 1 p2 _ = hmap 1 p2 y
      rw [map_sub, map_sub, ha2, hb2, hu, sub_zero]

/-! ## Homology of the surface of genus two. -/

private theorem sec_open (X : Type) [TopologicalSpace X] (b : Bool) :
    IsOpenEmbedding (fun v : X ↦ (v, b)) := by
  refine .of_continuous_injective_isOpenMap (by fun_prop) (fun _ _ h ↦ congrArg Prod.fst h)
    fun U hU ↦ ?_
  have : (fun v : X ↦ (v, b)) '' U = U ×ˢ {b} := by
    ext ⟨v, c⟩
    exact ⟨by rintro ⟨w, hw, h⟩; cases h; exact ⟨hw, rfl⟩, fun h ↦ ⟨v, h.1, Prod.ext rfl h.2.symm⟩⟩
  rw [this]
  exact hU.prod (isOpen_discrete _)

private theorem half_open (b : Bool) : IsOpenEmbedding (fun v : F ↦ sg.inl (v, b)) :=
  sg.isOpenEmbedding_inl.comp (sec_open F b)

private def cpo : C(S1 × Rp, F) := ⟨po, isOpenEmbedding_po.continuous⟩

/-- the boundary circle of the punctured torus is null-homologous -/
private theorem cpo_zero (x : HH 1 (S1 × Rp)) : hmap 1 cpo x = 0 := by
  refine HH_F_one.1 ?_
  rw [map_zero, homGeoA_comp (k := Fi.comp cpo) (fun _ ↦ rfl)]
  have h : (Fi.comp cpo).Homotopic (ContinuousMap.const _ (dsc 0)) := by
    refine ⟨⟨⟨fun p ↦ dsc ((1 - (p.1 : ℝ) : ℝ) * (rr p.2.2 * ee p.2.1)), ?_⟩, ?_, ?_⟩⟩
    · have h1 : Continuous fun p : unitInterval × (S1 × Rp) ↦ rr p.2.2 :=
        dp1_continuous_rr.comp (continuous_snd.comp continuous_snd)
      have h2 : Continuous fun p : unitInterval × (S1 × Rp) ↦ ee p.2.1 :=
        continuous_ee.comp (continuous_fst.comp continuous_snd)
      exact continuous_dsc.comp (by fun_prop)
    · intro p; simp [Fi, cpo, po, pt]
    · intro p; simp
  rw [hmap_homotopic 1 h, hmap_const 1 one_ne_zero]

/-! ### the second half with the collar -/

private abbrev V : Type :=
  {x : Sg // x ∈ range (fun v : F ↦ sg.inl (v, false)) ∪ range sg.inr}

private theorem V_open : IsOpenEmbedding (Subtype.val : V → Sg) :=
  ((half_open false).isOpen_range.union
    sg.isOpenEmbedding_inr.isOpen_range).isOpenEmbedding_subtypeVal

private def aV : C(F, V) :=
  ⟨fun v ↦ ⟨sg.inl (v, false), .inl ⟨v, rfl⟩⟩, (half_open false).continuous.subtype_mk _⟩
private def bV : C(S1 × ℝ, V) :=
  ⟨fun p ↦ ⟨sg.inr p, .inr ⟨p, rfl⟩⟩, sg.continuous_inr.subtype_mk _⟩

private def kp (b : Bool) : C(S1 × Rp, S1 × ℝ) :=
  ⟨fun w ↦ sgj (w, b), isOpenEmbedding_sgj.continuous.comp (by fun_prop)⟩

private theorem kp_open (b : Bool) : IsOpenEmbedding (kp b) :=
  isOpenEmbedding_sgj.comp (sec_open (S1 × Rp) b)

private theorem kp_fst (b : Bool) (n : ℤ) (x : HH n (S1 × Rp)) :
    hmap n (ContinuousMap.fst : C(S1 × ℝ, S1)) (hmap n (kp b) x) = hmap n ContinuousMap.fst x :=
  homGeoA_comp (fun _ ↦ rfl) n x

private theorem kp_bij (b : Bool) (n : ℤ) : Bijective (hmap n (kp b)) := by
  have h : Bijective (hmap n (ContinuousMap.fst : C(S1 × ℝ, S1)) ∘ hmap n (kp b)) := by
    convert homGeoA_fst n S1 Rp using 1
    funext x; exact kp_fst b n x
  exact (Bijective.of_comp_iff' (homGeoA_fst n S1 ℝ) _).mp h

private theorem glue_eq (w : S1 × Rp) (b : Bool) : sg.inl (po w, b) = sg.inr (kp b w) :=
  sg.inl_i (w, b)

private theorem glue_inv {v : F} {b : Bool} {q : S1 × ℝ} (h : sg.inl (v, b) = sg.inr q) :
    ∃ w, po w = v ∧ kp b w = q := by
  obtain ⟨⟨w, c⟩, h1, h2⟩ := sg.inl_eq_inr.mp h
  obtain ⟨rfl, rfl⟩ : po w = v ∧ c = b := Prod.ext_iff.mp h1
  exact ⟨w, rfl, h2⟩

private def SV : Sq V F (S1 × ℝ) (S1 × Rp) where
  a := aV
  b := bV
  i := cpo
  j := kp false
  ha := .of_comp _ V_open (half_open false)
  hb := .of_comp _ V_open sg.isOpenEmbedding_inr
  hi := isOpenEmbedding_po
  hj := kp_open false
  hij w := Subtype.ext (glue_eq w false)
  hc := by
    refine eq_univ_of_forall ?_
    rintro ⟨_, ⟨v, rfl⟩ | ⟨q, rfl⟩⟩
    · exact .inl ⟨v, rfl⟩
    · exact .inr ⟨q, rfl⟩
  hW := by
    rintro _ ⟨⟨v, rfl⟩, ⟨q, h⟩⟩
    obtain ⟨w, rfl, -⟩ := glue_inv (congrArg Subtype.val h).symm
    exact ⟨w, rfl⟩

private theorem aV_bij (n : ℤ) : Bijective (hmap n aV) := SV.bijective_a (kp_bij false) n

/-! ### the surface -/

private def aS : C(F, Sg) := ⟨fun v ↦ sg.inl (v, true), (half_open true).continuous⟩
private def bS : C(V, Sg) := ⟨Subtype.val, continuous_subtype_val⟩

private def SS : Sq Sg F V (S1 × Rp) where
  a := aS
  b := bS
  i := cpo
  j := bV.comp (kp true)
  ha := half_open true
  hb := V_open
  hi := isOpenEmbedding_po
  hj := .of_comp _ V_open (sg.isOpenEmbedding_inr.comp (kp_open true))
  hij w := glue_eq w true
  hc := by
    refine eq_univ_of_forall fun x ↦ ?_
    rcases sg.cases x with ⟨⟨v, _ | _⟩, rfl⟩ | ⟨q, rfl⟩
    · exact .inr ⟨aV v, rfl⟩
    · exact .inl ⟨v, rfl⟩
    · exact .inr ⟨bV q, rfl⟩
  hW := by
    rintro _ ⟨⟨v, rfl⟩, ⟨⟨_, ⟨u, rfl⟩ | ⟨q, rfl⟩⟩, h⟩⟩
    · exact absurd (congrArg Prod.snd (sg.inl_injective h)) Bool.false_ne_true
    · obtain ⟨w, rfl, -⟩ := glue_inv (Eq.symm h)
      exact ⟨w, rfl⟩

private theorem SS_i (w : HH 1 (S1 × Rp)) : hmap 1 SS.i w = 0 := cpo_zero w

private theorem SS_j (w : HH 1 (S1 × Rp)) : hmap 1 SS.j w = 0 := by
  have h : hmap 1 (kp true) w = hmap 1 (kp false) w :=
    (homGeoA_fst 1 S1 ℝ).1 ((kp_fst true 1 w).trans (kp_fst false 1 w).symm)
  change hmap 1 (bV.comp (kp true)) w = 0
  have h2 : hmap 1 bV (hmap 1 (kp false) w) = hmap 1 (aV.comp cpo) w :=
    homGeoA_comp (fun w ↦ (SV.hij w).symm) 1 w
  rw [hmap_comp, h, h2, hmap_comp, cpo_zero, map_zero]

private theorem V_high (n : ℤ) (hn : 2 ≤ n) : Subsingleton (HH n V) :=
  have := HH_F_high n hn
  (aV_bij n).2.subsingleton

private theorem SS_bdy : Bijective (SS.bdy 2 1 rfl) :=
  homGeoA_mv_bdy SS 2 1 rfl (HH_F_high 2 le_rfl) (V_high 2 le_rfl) SS_i SS_j

private theorem HH_Sg_high (n : ℤ) (hn : 3 ≤ n) : Subsingleton (HH n Sg) := by
  have := HH_circle_high (n - 1) (by omega)
  exact homGeoA_mv_zero SS n (n - 1) (by omega) (HH_F_high n (by omega)) (V_high n (by omega))
    (homGeoA_fst (n - 1) S1 Rp).1.subsingleton

private theorem HH_Sg_one : Bijective (fun x : HH 1 Sg ↦ (hmap 1 cpin x, hmap 1 cpin' x)) := by
  have hS := homGeoA_mv_sum SS 1 0 rfl SS_i SS_j (hmap_zero_bijective _).1
  have h1 (u : HH 1 F) : hmap 1 cpin (hmap 1 SS.a u) = hmap 1 Fi u :=
    homGeoA_comp (fun _ ↦ rfl) 1 u
  have h2 (u : HH 1 F) : hmap 1 cpin' (hmap 1 SS.a u) = 0 := by
    rw [← hmap_comp]
    exact homGeoA_const 1 one_ne_zero _ 0 (fun _ ↦ rfl) u
  have h3 (u : HH 1 F) : hmap 1 cpin (hmap 1 SS.b (hmap 1 aV u)) = 0 := by
    rw [← hmap_comp, ← hmap_comp]
    exact homGeoA_const 1 one_ne_zero _ 0 (fun _ ↦ rfl) u
  have h4 (u : HH 1 F) : hmap 1 cpin' (hmap 1 SS.b (hmap 1 aV u)) = hmap 1 Fi u := by
    rw [← hmap_comp, homGeoA_comp]
    exact fun _ ↦ rfl
  constructor
  · intro x x' h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp h
    refine sub_eq_zero.mp ?_
    replace e1 : hmap 1 cpin (x - x') = 0 := by rw [map_sub]; exact sub_eq_zero.mpr e1
    replace e2 : hmap 1 cpin' (x - x') = 0 := by rw [map_sub]; exact sub_eq_zero.mpr e2
    obtain ⟨⟨u, v⟩, hy⟩ := hS.2 (x - x')
    obtain ⟨v, rfl⟩ := (aV_bij 1).2 v
    replace hy : hmap 1 SS.a u - hmap 1 SS.b (hmap 1 aV v) = x - x' := hy
    rw [← hy, map_sub, h1, h3, sub_zero] at e1
    rw [← hy, map_sub, h2, h4, zero_sub, neg_eq_zero] at e2
    rw [← hy, HH_F_one.1 (e1.trans (map_zero _).symm), HH_F_one.1 (e2.trans (map_zero _).symm)]
    simp only [map_zero, sub_zero]
  · rintro ⟨y, y'⟩
    obtain ⟨u, rfl⟩ := HH_F_one.2 y
    obtain ⟨v, rfl⟩ := HH_F_one.2 y'
    refine ⟨hmap 1 SS.a u + hmap 1 SS.b (hmap 1 aV v), Prod.ext ?_ ?_⟩
    · change hmap 1 cpin _ = _
      rw [map_add, h1, h3, add_zero]
    · change hmap 1 cpin' _ = _
      rw [map_add, h2, h4, zero_add]

/-! ### the fundamental class -/

/-- the small disc -/
private abbrev D : Type := {z : ℂ // ‖z‖ < 1 / 4}

private instance D_contr : ContractibleSpace D := by
  have h : Convex ℝ {z : ℂ | ‖z‖ < 1 / 4} := by
    rw [← ball_zero_eq]; exact convex_ball _ _
  exact h.contractibleSpace ⟨0, by simp⟩

private def dD : C(D, T2) := ⟨fun z ↦ dsc z, continuous_dsc.comp continuous_subtype_val⟩

private theorem dD_open : IsOpenEmbedding dD := by
  refine .of_continuous_injective_isOpenMap dD.continuous (fun z w h ↦ Subtype.ext ?_)
    (isOpenMap_dsc.comp (isOpen_lt continuous_norm continuous_const).isOpenMap_subtype_val)
  exact dsc_inj (by linarith [z.2]) (by linarith [w.2]) h

private def jD : C(S1 × Rp, D) :=
  ⟨fun w ↦ ⟨rr w.2 * ee w.1, by rw [norm_rr_ee w.2.2.le]; exact (rr_lt w.2.2.le).2⟩, by
    have h1 : Continuous fun w : S1 × Rp ↦ rr w.2 := dp1_continuous_rr.comp continuous_snd
    have h2 : Continuous fun w : S1 × Rp ↦ ee w.1 := continuous_ee.comp continuous_fst
    exact Continuous.subtype_mk (by fun_prop) _⟩

private def ST : Sq T2 F D (S1 × Rp) where
  a := Fi
  b := dD
  i := cpo
  j := jD
  ha := isOpenEmbedding_F
  hb := dD_open
  hi := isOpenEmbedding_po
  hj := .of_comp _ dD_open (isOpenEmbedding_F.comp isOpenEmbedding_po)
  hij _ := rfl
  hc := by
    refine eq_univ_of_forall fun v ↦ ?_
    by_cases h : v = 0
    · exact .inr ⟨⟨0, by norm_num⟩, dsc_zero.trans h.symm⟩
    · exact .inl ⟨⟨v, h⟩, rfl⟩
  hW := by
    rintro _ ⟨⟨v, rfl⟩, ⟨z, h⟩⟩
    have : v ∈ range po := by rw [range_po]; exact ⟨z, z.2, h⟩
    obtain ⟨w, rfl⟩ := this
    exact ⟨w, rfl⟩

private theorem ST_bdy : Bijective (ST.bdy 2 1 rfl) := by
  have : Subsingleton (HH 1 D) := HH_contractible 1 one_ne_zero _
  exact homGeoA_mv_bdy ST 2 1 rfl (HH_F_high 2 le_rfl) (HH_contractible 2 two_ne_zero _) cpo_zero
    fun _ ↦ Subsingleton.elim _ _

private theorem homGeoA_pt_zero (φ : S1) : pt φ 0 = 0 := by simp [pt, rr, dsc_zero]

private theorem pin_V (x : V) : pin x ∈ range dD := by
  obtain ⟨_, ⟨v, rfl⟩ | ⟨q, rfl⟩⟩ := x
  · exact ⟨⟨0, by norm_num⟩, dsc_zero⟩
  · have h := le_max_right q.2 0
    exact ⟨⟨rr (max q.2 0) * ee q.1, by rw [norm_rr_ee h]; exact (rr_lt h).2⟩, rfl⟩

private def fV : C(V, D) :=
  ⟨fun x ↦ dD_open.isEmbedding.toHomeomorph.symm ⟨pin x, pin_V x⟩, by
    refine (Homeomorph.continuous _).comp (Continuous.subtype_mk ?_ _)
    exact continuous_pin.comp continuous_subtype_val⟩

private theorem fV_spec (x : V) : pin x = dD (fV x) :=
  (congrArg Subtype.val (dD_open.isEmbedding.toHomeomorph.apply_symm_apply ⟨pin x, pin_V x⟩)).symm

private theorem HH_Sg_two : Bijective (hmap 2 cpin) := by
  have h (x : HH 2 Sg) : ST.bdy 2 1 rfl (hmap 2 cpin x) = SS.bdy 2 1 rfl x := by
    rw [SS.bdy_naturality ST cpin (ContinuousMap.id F) fV (ContinuousMap.id _) (fun _ ↦ rfl)
      (fun x ↦ fV_spec x) (fun _ ↦ rfl), hmap_id]
  refine (Bijective.of_comp_iff' ST_bdy _).mp ?_
  convert SS_bdy using 1
  exact funext h

/-! ### the two halves do not interact -/

private theorem pin_or (x : Sg) : pin x = 0 ∨ pin' x = 0 := by
  rcases sg.cases x with ⟨⟨v, _ | _⟩, rfl⟩ | ⟨q, rfl⟩
  · exact .inl rfl
  · exact .inr rfl
  · rcases le_total q.2 0 with h | h
    · left; change pt q.1 (max q.2 0) = 0
      rw [max_eq_right h, homGeoA_pt_zero]
    · right; change pt q.1 (max (-q.2) 0) = 0
      rw [max_eq_right (neg_nonpos.mpr h), homGeoA_pt_zero]

private theorem half_ne : ((1 / 2 : ℝ) : S1) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  have h2 : (2 * n : ℝ) = 1 := by
    have : (n : ℝ) = 1 / 2 := by simpa using hn
    linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- the two halves do not interact -/
private theorem sl_Sg_mixed (k l : C(T2, S1)) (hk : k = p1 ∨ k = p2) (hl : l = p1 ∨ l = p2)
    (x : HH 2 Sg) : hmap 1 (k.comp cpin') (sl Sg 2 1 rfl (hmap 2 (gr (l.comp cpin)) x)) = 0 := by
  have hk0 : k 0 = 0 := by rcases hk with rfl | rfl <;> rfl
  have hl0 : l 0 = 0 := by rcases hl with rfl | rfl <;> rfl
  let c : T2 := (((1 / 2 : ℝ) : S1), ((1 / 2 : ℝ) : S1))
  let q : C(Sg, T2) := (k.comp cpin').prodMk (l.comp cpin)
  have hq (y : Sg) : q y - c ≠ 0 := by
    intro h
    have h := sub_eq_zero.mp h
    rcases pin_or y with h0 | h0
    · refine half_ne (Eq.trans (congrArg Prod.snd h).symm ?_)
      change l (pin y) = 0
      rw [h0, hl0]
    · refine half_ne (Eq.trans (congrArg Prod.fst h).symm ?_)
      change k (pin' y) = 0
      rw [h0, hk0]
  let f : C(Sg, F) := ⟨fun y ↦ ⟨q y - c, hq y⟩, by fun_prop⟩
  let g : C(F, T2) := ⟨fun v ↦ v + c, by fun_prop⟩
  rw [homGeoA_sl_coord, homGeoA_factor 2 f g _ (fun y ↦ sub_add_cancel (q y) c)
    (HH_F_high 2 le_rfl), map_zero]

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Homology of a mapping torus, by a Mayer–Vietoris sequence with two arcs. -/
noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

private abbrev homgeob_IA : Type := Ioo (0 : ℝ) 1
private abbrev homgeob_IB : Type := Ioo (-(1 / 2) : ℝ) (1 / 2)
private abbrev homgeob_IW : Type := Ioo (0 : ℝ) (1 / 2)

private instance homgeob_cA : ContractibleSpace homgeob_IA :=
  (convex_Ioo _ _).contractibleSpace ⟨1 / 2, by norm_num, by norm_num⟩
private instance homgeob_cB : ContractibleSpace homgeob_IB :=
  (convex_Ioo _ _).contractibleSpace ⟨0, by norm_num, by norm_num⟩
private instance homgeob_cW : ContractibleSpace homgeob_IW :=
  (convex_Ioo _ _).contractibleSpace ⟨1 / 4, by norm_num, by norm_num⟩

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- second projection -/
private def homgeob_snd (I X : Type) [TopologicalSpace I] [TopologicalSpace X] : C(I × X, X) :=
  ⟨Prod.snd, continuous_snd⟩
/-- first projection -/
private def homgeob_fst (X I : Type) [TopologicalSpace I] [TopologicalSpace X] : C(X × I, X) :=
  ⟨Prod.fst, continuous_fst⟩

private theorem homgeob_snd_bij (I X : Type) [TopologicalSpace I] [TopologicalSpace X]
    [ContractibleSpace I] (n : ℤ) : Bijective (hmap n (homgeob_snd I X)) := by
  obtain ⟨y, hy⟩ := id_nullhomotopic I
  refine hmap_bijective n _ ⟨fun x ↦ (y, x), by fun_prop⟩ ?_ ?_
  · exact (hy.prodMap (.refl (ContinuousMap.id X))).symm
  · exact .refl _

private theorem homgeob_fst_bij (X I : Type) [TopologicalSpace I] [TopologicalSpace X]
    [ContractibleSpace I] (n : ℤ) : Bijective (hmap n (homgeob_fst X I)) := by
  obtain ⟨y, hy⟩ := id_nullhomotopic I
  refine hmap_bijective n _ ⟨fun x ↦ (x, y), by fun_prop⟩ ?_ ?_
  · exact (ContinuousMap.Homotopic.prodMap (.refl (ContinuousMap.id X)) hy).symm
  · exact .refl _

/-- `q` presents `Y` as the mapping torus of `h` -/
private structure homgeob_MT (h : X ≃ₜ X) (q : C(ℝ × X, Y)) : Prop where
  op : IsOpenMap q
  su : Surjective q
  eq : ∀ a b, q b = q a ↔ ∃ k : ℤ, b = ((k : ℝ) + a.1, (h ^ k) a.2)

/-- restriction to an arc -/
private def homgeob_ar (q : C(ℝ × X, Y)) (I : Set ℝ) : C(I × X, Y) :=
  ⟨fun p ↦ q (p.1, p.2), by fun_prop⟩

/-- the fibre at time zero -/
private def homgeob_f0 (q : C(ℝ × X, Y)) : C(X, Y) := ⟨fun x ↦ q (0, x), by fun_prop⟩

variable {h : X ≃ₜ X} {q : C(ℝ × X, Y)}

private theorem homgeob_ar_open (H : homgeob_MT h q) {c d : ℝ} (hd : d ≤ c + 1) :
    IsOpenEmbedding (homgeob_ar q (Ioo c d)) := by
  refine .of_continuous_injective_isOpenMap (homgeob_ar q _).continuous ?_ ?_
  · rintro ⟨⟨t, ht⟩, x⟩ ⟨⟨s, hs⟩, y⟩ e
    obtain ⟨k, hk⟩ := (H.eq (s, y) (t, x)).mp e
    obtain ⟨h1, h2⟩ := Prod.mk.inj hk
    dsimp only at h1 h2
    have a1 : (k : ℝ) < 1 := by linarith [ht.2, hs.1]
    have a2 : (-1 : ℝ) < k := by linarith [ht.1, hs.2]
    have a3 : k < 1 := by exact_mod_cast a1
    have a4 : -1 < k := by exact_mod_cast a2
    obtain rfl : k = 0 := by omega
    have h3 : t = s := by simpa using h1
    have h4 : x = y := by simpa using h2
    subst h3 h4; rfl
  · exact H.op.comp (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap .id).isOpenMap

/-- time shift of the overlap -/
private def homgeob_c (b : Bool) : ℝ := if b then 0 else 1 / 2

/-- the overlap of the two arcs -/
private abbrev homgeob_W (X : Type) [TopologicalSpace X] : Type := Σ _ : Bool, homgeob_IW × X

private def homgeob_i (X : Type) [TopologicalSpace X] : C(homgeob_W X, homgeob_IA × X) :=
  ⟨fun p ↦ (⟨p.2.1 + homgeob_c p.1, by
      obtain ⟨b, ⟨t, h1, h2⟩, x⟩ := p
      cases b <;> simp only [homgeob_c] <;> constructor <;> norm_num <;> linarith⟩, p.2.2),
    continuous_sigma fun b ↦ by dsimp only; fun_prop⟩

private def homgeob_j (h : X ≃ₜ X) : C(homgeob_W X, homgeob_IB × X) :=
  ⟨fun p ↦ (⟨p.2.1 - homgeob_c p.1, by
      obtain ⟨b, ⟨t, h1, h2⟩, x⟩ := p
      cases b <;> simp only [homgeob_c] <;> constructor <;> norm_num <;> linarith⟩,
        if p.1 then p.2.2 else h.symm p.2.2),
    continuous_sigma fun b ↦ by cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
      fun_prop⟩

private theorem homgeob_ai (H : homgeob_MT h q) :
    IsOpenEmbedding (homgeob_ar q (Ioo 0 1) ∘ homgeob_i X) := by
  refine .of_continuous_injective_isOpenMap (by fun_prop) ?_ (isOpenMap_sigma.mpr fun b ↦ ?_)
  · refine (homgeob_ar_open H (by norm_num)).injective.comp ?_
    rintro ⟨b, ⟨t, h1, h2⟩, x⟩ ⟨b', ⟨t', h1', h2'⟩, x'⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e3 : t + homgeob_c b = t' + homgeob_c b' := congrArg Subtype.val e1
    dsimp only at e2
    subst e2
    cases b <;> cases b' <;> simp only [homgeob_c, ite_true, Bool.false_eq_true, ite_false] at e3
    · obtain rfl : t = t' := by linarith
      rfl
    · linarith
    · linarith
    · obtain rfl : t = t' := by linarith
      rfl
  · have h1 : IsOpenMap fun t : homgeob_IW ↦ (t : ℝ) + homgeob_c b :=
      (Homeomorph.addRight (homgeob_c b)).isOpenMap.comp
        isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap
    exact H.op.comp (h1.prodMap IsOpenMap.id)

private theorem homgeob_hij (H : homgeob_MT h q) (w : homgeob_W X) :
    homgeob_ar q (Ioo 0 1) (homgeob_i X w) =
      homgeob_ar q (Ioo (-(1 / 2)) (1 / 2)) (homgeob_j h w) := by
  obtain ⟨b, ⟨t, h1, h2⟩, x⟩ := w
  refine (H.eq _ _).mpr ?_
  cases b
  · refine ⟨1, Prod.ext ?_ ?_⟩
    · simp [homgeob_i, homgeob_j, homgeob_c]; ring
    · simp [homgeob_i, homgeob_j]
  · refine ⟨0, Prod.ext ?_ ?_⟩
    · simp [homgeob_i, homgeob_j, homgeob_c]
    · simp [homgeob_i, homgeob_j]

/-- the cover of a mapping torus by two arcs -/
private def homgeob_S (H : homgeob_MT h q) :
    Sq Y (homgeob_IA × X) (homgeob_IB × X) (homgeob_W X) where
  a := homgeob_ar q _
  b := homgeob_ar q _
  i := homgeob_i X
  j := homgeob_j h
  ha := homgeob_ar_open H (by norm_num)
  hb := homgeob_ar_open H (by norm_num)
  hi := .of_comp _ (homgeob_ar_open H (by norm_num)) (homgeob_ai H)
  hj := by
    refine .of_comp _ (homgeob_ar_open H (c := -(1 / 2)) (d := 1 / 2) (by norm_num)) ?_
    have : homgeob_ar q (Ioo (-(1 / 2)) (1 / 2)) ∘ homgeob_j h =
      homgeob_ar q (Ioo 0 1) ∘ homgeob_i X := funext fun w ↦ (homgeob_hij H w).symm
    rw [this]; exact homgeob_ai H
  hij := homgeob_hij H
  hc := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨⟨t, x⟩, rfl⟩ := H.su y
    have e : q (Int.fract t, (h ^ (-⌊t⌋)) x) = q (t, x) :=
      (H.eq _ _).mpr ⟨-⌊t⌋, Prod.ext (by rw [Int.fract]; push_cast; ring) rfl⟩
    rcases (Int.fract_nonneg t).eq_or_lt with h0 | h0
    · refine Or.inr ⟨(⟨Int.fract t, ?_, ?_⟩, (h ^ (-⌊t⌋)) x), e⟩ <;> rw [← h0] <;> norm_num
    · exact Or.inl ⟨(⟨Int.fract t, h0, Int.fract_lt_one t⟩, (h ^ (-⌊t⌋)) x), e⟩
  hW := by
    rintro _ ⟨⟨⟨⟨t, ht⟩, x⟩, rfl⟩, ⟨⟨⟨s, hs⟩, y⟩, e⟩⟩
    obtain ⟨k, hk⟩ := (H.eq (s, y) (t, x)).mp e.symm
    obtain ⟨h1, h2⟩ := Prod.mk.inj hk
    dsimp only at h1 h2
    have a1 : (k : ℝ) < 2 := by linarith [ht.2, hs.1]
    have a2 : (-1 : ℝ) < k := by linarith [ht.1, hs.2]
    have a3 : k < 2 := by exact_mod_cast a1
    have a4 : -1 < k := by exact_mod_cast a2
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · have h3 : t = s := by simpa using h1
      refine ⟨⟨true, ⟨t, ht.1, h3 ▸ hs.2⟩, x⟩, ?_⟩
      simp [homgeob_i, homgeob_c, homgeob_ar]
    · have h3 : t = 1 + s := by simpa using h1
      refine ⟨⟨false, ⟨t - 1 / 2, by linarith [hs.1], by linarith [ht.2]⟩, x⟩, ?_⟩
      simp [homgeob_i, homgeob_c, homgeob_ar]

/-! ### the homology computation -/

/-- inclusion of a component of the overlap -/
private def homgeob_σ (X : Type) [TopologicalSpace X] (b : Bool) : C(homgeob_IW × X, homgeob_W X) :=
  ⟨fun p ↦ ⟨b, p⟩, continuous_sigmaMk (σ := fun _ : Bool ↦ homgeob_IW × X)⟩

private theorem homgeob_W_bij (X : Type) [TopologicalSpace X] (n : ℤ) :
    Bijective (fun c : Bool → HH n (homgeob_IW × X) ↦
      hmap n (homgeob_σ X true) (c true) + hmap n (homgeob_σ X false) (c false)) := by
  have := HH_sigma (fun _ : Bool ↦ homgeob_IW × X) n
  simp only [Fintype.sum_bool] at this
  exact this

private theorem homgeob_W_split (n : ℤ) (w : HH n (homgeob_W X)) : ∃ u v : HH n (homgeob_IW × X),
    w = hmap n (homgeob_σ X true) u + hmap n (homgeob_σ X false) v := by
  obtain ⟨c, rfl⟩ := (homgeob_W_bij X n).2 w
  exact ⟨c true, c false, rfl⟩

private theorem homgeob_i_σ (n : ℤ) (b : Bool) (u : HH n (homgeob_IW × X)) :
    hmap n (homgeob_snd _ X) (hmap n (homgeob_i X) (hmap n (homgeob_σ X b) u)) =
      hmap n (homgeob_snd _ X) u := by
  rw [← hmap_comp, ← hmap_comp]; rfl

private theorem homgeob_j_true (n : ℤ) (u : HH n (homgeob_IW × X)) :
    hmap n (homgeob_snd _ X) (hmap n (homgeob_j h) (hmap n (homgeob_σ X true) u)) =
      hmap n (homgeob_snd _ X) u := by
  rw [← hmap_comp, ← hmap_comp]; rfl

private theorem homgeob_j_false (n : ℤ) (u : HH n (homgeob_IW × X)) :
    hmap n (h : C(X, X)) (hmap n (homgeob_snd _ X)
      (hmap n (homgeob_j h) (hmap n (homgeob_σ X false) u))) = hmap n (homgeob_snd _ X) u := by
  rw [← hmap_comp, ← hmap_comp, ← hmap_comp]
  congr 2
  ext p
  exact h.apply_symm_apply p.2

/-- the boundary vanishes when the monodromy has no invariants -/
private theorem homgeob_bdy_zero (H : homgeob_MT h q) (m n : ℤ) (hmn : n + 1 = m)
    (hh : ∀ y : HH n X, hmap n (h : C(X, X)) y = y → y = 0) (x : HH m Y) :
    (homgeob_S H).bdy m n hmn x = 0 := by
  have h0 := ((homgeob_S H).exact₃ m n hmn _).mpr ⟨x, rfl⟩
  obtain ⟨u, v, e⟩ := homgeob_W_split n ((homgeob_S H).bdy m n hmn x)
  obtain ⟨h1, h2⟩ := Prod.mk.inj h0
  rw [e] at h1 h2 ⊢
  change hmap n (homgeob_i X) _ = 0 at h1
  change hmap n (homgeob_j h) _ = 0 at h2
  have h3 := congrArg (hmap n (homgeob_snd _ X)) h1
  have h4 := congrArg (fun z ↦ hmap n (h : C(X, X)) (hmap n (homgeob_snd _ X) z)) h2
  simp only [map_add, map_zero, homgeob_i_σ, homgeob_j_true, homgeob_j_false] at h3 h4
  have h5 : hmap n (homgeob_snd _ X) u = - hmap n (homgeob_snd _ X) v :=
    eq_neg_of_add_eq_zero_left h3
  rw [h5, map_neg, neg_add_eq_zero] at h4
  have h6 := hh _ h4
  rw [h6, neg_zero] at h5
  have inj := (homgeob_snd_bij homgeob_IW X n).1
  rw [inj (h5.trans (map_zero _).symm), inj (h6.trans (map_zero _).symm)]
  simp

private theorem homgeob_ar_f0 (n : ℤ) (I : Set ℝ) (x : HH n (I × X)) :
    hmap n (homgeob_ar q I) x = hmap n (homgeob_f0 q) (hmap n (homgeob_snd I X) x) := by
  rw [← hmap_comp]
  have e : ((homgeob_f0 q).comp (homgeob_snd I X)).Homotopic (homgeob_ar q I) := ⟨
    { toFun := fun p ↦ q ((p.1 : ℝ) * p.2.1, p.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p ↦ by simp [homgeob_f0, homgeob_snd]
      map_one_left := fun p ↦ by simp [homgeob_ar] }⟩
  rw [hmap_homotopic n e]

private theorem homgeob_f0_h (H : homgeob_MT h q) (n : ℤ) (x : HH n X) :
    hmap n (homgeob_f0 q) (hmap n (h : C(X, X)) x) = hmap n (homgeob_f0 q) x := by
  rw [← hmap_comp]
  have e : ((homgeob_f0 q).comp (h : C(X, X))).Homotopic (homgeob_f0 q) := ⟨
    { toFun := fun p ↦ q ((p.1 : ℝ), h p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p ↦ rfl
      map_one_left := fun p ↦ (H.eq _ _).mpr ⟨1, by simp⟩ }⟩
  rw [hmap_homotopic n e]

/-- the kernel of the boundary vanishes when the monodromy has no coinvariants -/
private theorem homgeob_ker_bdy (H : homgeob_MT h q) (m n : ℤ) (hmn : n + 1 = m)
    (hh : ∀ y : HH m X, ∃ z, hmap m (h : C(X, X)) z - z = y) (x : HH m Y)
    (hx : (homgeob_S H).bdy m n hmn x = 0) : x = 0 := by
  have f0 (y : HH m X) : hmap m (homgeob_f0 q) y = 0 := by
    obtain ⟨z, rfl⟩ := hh y
    rw [map_sub, homgeob_f0_h H, sub_self]
  obtain ⟨p, rfl⟩ := ((homgeob_S H).exact₂ m n hmn x).mp hx
  change hmap m (homgeob_ar q _) p.1 - hmap m (homgeob_ar q _) p.2 = 0
  rw [homgeob_ar_f0, homgeob_ar_f0, f0, f0, sub_zero]

/-- vanishing of the homology of a mapping torus -/
private theorem homgeob_MT_vanish (H : homgeob_MT h q) (m n : ℤ) (hmn : n + 1 = m)
    (h1 : ∀ y : HH n X, hmap n (h : C(X, X)) y = y → y = 0)
    (h2 : ∀ y : HH m X, ∃ z, hmap m (h : C(X, X)) z - z = y) : Subsingleton (HH m Y) :=
  subsingleton_of_forall_eq 0 fun x ↦
    homgeob_ker_bdy H m n hmn h2 x (homgeob_bdy_zero H m n hmn h1 x)

end

/-! ### the circle as a mapping torus -/

private def homgeob_qS : C(ℝ × Unit, S1) := ⟨fun p ↦ (p.1 : S1), by fun_prop⟩

private theorem homgeob_MT_S : homgeob_MT (Homeomorph.refl Unit) homgeob_qS where
  op := QuotientAddGroup.isOpenMap_coe.comp isOpenMap_fst
  su := fun y ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨(t, ()), rfl⟩
  eq := fun a b ↦ by
    constructor
    · intro e
      obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp e.symm
      refine ⟨k, Prod.ext ?_ (Subsingleton.elim _ _)⟩
      change k • (1 : ℝ) = -a.1 + b.1 at hk
      simp only [zsmul_eq_mul, mul_one] at hk
      change b.1 = k + a.1
      linarith
    · rintro ⟨k, rfl⟩
      have e : ((a.1 : ℝ) : S1) = ((k + a.1 : ℝ) : S1) :=
        QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩)
      exact e.symm

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {h : X ≃ₜ X} {q : C(ℝ × X, Y)}

/-- map of fibres to the point -/
private def homgeob_t (I X : Type) [TopologicalSpace I] [TopologicalSpace X] : C(I × X, I × Unit) :=
  ⟨fun p ↦ (p.1, ()), by fun_prop⟩
private def homgeob_tW (X : Type) [TopologicalSpace X] : C(homgeob_W X, homgeob_W Unit) :=
  ⟨fun p ↦ ⟨p.1, homgeob_t _ X p.2⟩, continuous_sigma fun _ ↦
    continuous_sigmaMk.comp (homgeob_t _ X).continuous⟩

private theorem homgeob_tW_inj [PathConnectedSpace X] (w : HH 0 (homgeob_W X))
    (hw : hmap 0 (homgeob_tW X) w = 0) : w = 0 := by
  obtain ⟨c, rfl⟩ := (homgeob_W_bij X 0).2 w
  have e (b : Bool) (u : HH 0 (homgeob_IW × X)) : hmap 0 (homgeob_tW X) (hmap 0 (homgeob_σ X b) u) =
      hmap 0 (homgeob_σ Unit b) (hmap 0 (homgeob_t _ X) u) := by
    rw [← hmap_comp, ← hmap_comp]; rfl
  simp only [map_add, e] at hw
  have h1 := (homgeob_W_bij Unit 0).1
    (a₁ := fun b ↦ hmap 0 (homgeob_t _ X) (c b)) (a₂ := 0) (by simpa using hw)
  have h2 (b : Bool) : c b = 0 :=
    (hmap_zero_bijective (homgeob_t homgeob_IW X)).1 ((congrFun h1 b).trans (map_zero _).symm)
  simp [h2]

/-- When `h_* - id` is surjective on `HH 1 X`, the mapping-torus projection is injective on
`HH 1`. -/
private theorem homgeob_MT_one [PathConnectedSpace X] (H : homgeob_MT h q) (π : C(Y, S1))
    (hπ : ∀ t x, π (q (t, x)) = (t : S1))
    (hh : ∀ y : HH 1 X, ∃ z, hmap 1 (h : C(X, X)) z - z = y) : Injective (hmap 1 π) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  refine homgeob_ker_bdy H 1 0 rfl hh x (homgeob_tW_inj _ ?_)
  rw [← (homgeob_S H).bdy_naturality (homgeob_S homgeob_MT_S) π (homgeob_t _ X) (homgeob_t _ X)
    (homgeob_tW X) (fun p ↦ hπ _ _) (fun p ↦ hπ _ _) (fun w ↦ rfl), hx, map_zero]

end

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! The blow-down of the end of `H` extends over `H`. -/
noncomputable section
open Set Topology Function Filter
namespace MathlibExt.Topology.AsphericalHomologySphere

/-- absolute value of the real part of a square root -/
private def homgeob_xr (w : ℂ) : ℝ := √((‖w‖ + w.re) / 2)

/-- the untwisting angle -/
private def homgeob_an (ε : Bool) (w : ℂ) : ℝ := if ε then Complex.arg w / (12 * Real.pi) else 0

/-- lift to the plane of the blow-down on the cusp -/
private def homgeob_g (ε : Bool) (p : S1 × Cs) : ℂ :=
  rr (homgeob_xr p.2) * ee (p.1 - ((homgeob_an ε p.2 : ℝ) : S1))

/-- the blow-down on the cusp -/
private def homgeob_fC (ε : Bool) (p : S1 × Cs) : T2 :=
  pt (p.1 - ((homgeob_an ε p.2 : ℝ) : S1)) (homgeob_xr p.2)

private theorem homgeob_xr_nonneg (w : ℂ) : 0 ≤ homgeob_xr w := Real.sqrt_nonneg _

private theorem homgeob_xr_le (w : ℂ) : homgeob_xr w ≤ √‖w‖ := by
  apply Real.sqrt_le_sqrt
  have := Complex.re_le_norm w
  linarith

private theorem homgeob_xr_sq (X h : ℝ) : homgeob_xr (zz X h ^ 2) = |X| := by
  have h1 : ‖zz X h ^ 2‖ = X ^ 2 + h ^ 2 := by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]; simp only [zz]; ring
  have h2 : (zz X h ^ 2).re = X ^ 2 - h ^ 2 := by
    rw [pow_two, Complex.mul_re]; simp only [zz]; ring
  rw [homgeob_xr, h1, h2, ← Real.sqrt_sq_eq_abs]
  congr 1; ring

private theorem homgeob_arg_sq {z : ℂ} (hz : 0 < z.re) : Complex.arg (z ^ 2) =
    2 * Complex.arg z := by
  have h0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [pow_two, (Complex.arg_mul_eq_add_arg_iff h0 h0).mpr ⟨by linarith, by linarith⟩]; ring

private theorem homgeob_an_pos (ε : Bool) {X : ℝ} (h : ℝ) (hX : 0 < X) :
    homgeob_an ε (zz X h ^ 2) = tw ε (zz X h) := by
  cases ε
  · simp [homgeob_an, tw]
  · simp only [homgeob_an, tw, ite_true]
    rw [homgeob_arg_sq (z := zz X h) hX]
    field_simp; ring

private theorem homgeob_an_neg (ε : Bool) {X h : ℝ} (hX : X < 0) (hh : 0 < h) :
    tw ε (zz X h) = homgeob_an ε (zz X h ^ 2) + if ε then 1 / 6 else 0 := by
  cases ε
  · simp [homgeob_an, tw]
  · simp only [homgeob_an, tw, ite_true]
    have h1 : (-zz X h) ^ 2 = zz X h ^ 2 := by ring
    have h2 : 0 < (-zz X h).re := by simpa [zz] using hX
    rw [← h1, homgeob_arg_sq h2, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simpa [zz] using hh)]
    have := Real.pi_ne_zero
    field_simp; ring

private theorem homgeob_fC_pos (ε : Bool) (φ : S1) {X : ℝ} (h : ℝ) (hX : 0 < X) (hw) :
    homgeob_fC ε (φ + (tw ε (zz X h) : ℝ), ⟨zz X h ^ 2, hw⟩) = pt φ X := by
  simp only [homgeob_fC, homgeob_xr_sq, homgeob_an_pos ε h hX, add_sub_cancel_right,
    abs_of_pos hX]

private theorem homgeob_fC_neg (ε : Bool) (φ : S1) {X h : ℝ} (hX : X < 0) (hh : 0 < h) (hw) :
    homgeob_fC ε (φ + (tw ε (zz X h) : ℝ), ⟨zz X h ^ 2, hw⟩) = Bh ε (pt φ (-X)) := by
  rw [Bh_pt]
  simp only [homgeob_fC, homgeob_xr_sq, homgeob_an_neg ε hX hh, abs_of_neg hX]
  congr 1
  rw [AddCircle.coe_add]; abel

private theorem homgeob_norm_g (ε : Bool) (p : S1 × Cs) : ‖homgeob_g ε p‖ = rr (homgeob_xr p.2) :=
  norm_rr_ee (homgeob_xr_nonneg _) _

private theorem homgeob_cont_rr : Continuous fun p : S1 × Cs ↦ rr (homgeob_xr p.2) := by
  unfold rr
  have h : Continuous fun p : S1 × Cs ↦ homgeob_xr p.2 := by unfold homgeob_xr; fun_prop
  refine h.div (by fun_prop) fun p ↦ ?_
  have := homgeob_xr_nonneg p.2
  positivity

private theorem homgeob_cont_g (ε : Bool) : Continuous (homgeob_g ε) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases hp : (p.2 : ℂ) ∈ Complex.slitPlane
  · have h1 : ContinuousAt (fun q : S1 × Cs ↦ homgeob_an ε q.2) p := by
      cases ε
      · simpa [homgeob_an] using continuousAt_const
      · simp only [homgeob_an, ite_true]
        exact ((Complex.continuousAt_arg hp).comp (f := fun q : S1 × Cs ↦ (q.2 : ℂ))
          (by fun_prop)).div_const _
    have h2 : ContinuousAt (fun q : S1 × Cs ↦ ((homgeob_an ε q.2 : ℝ) : S1)) p :=
      ((AddCircle.continuous_mk' (1 : ℝ)).continuousAt).comp h1
    exact (Complex.continuous_ofReal.comp homgeob_cont_rr).continuousAt.mul
      (continuous_ee.continuousAt.comp (continuous_fst.continuousAt.sub h2))
  · have h0 : homgeob_xr p.2 = 0 := by
      rw [Complex.mem_slitPlane_iff, not_or, not_not, not_lt] at hp
      have : ‖(p.2 : ℂ)‖ = -(p.2 : ℂ).re := by
        rw [← abs_of_nonpos hp.1]; exact (Complex.abs_re_eq_norm.mpr hp.2).symm
      rw [homgeob_xr, this]; simp
    have h1 : rr (homgeob_xr p.2) = 0 := by rw [h0]; simp [rr]
    have h2 : homgeob_g ε p = 0 := by simp [homgeob_g, h1]
    rw [ContinuousAt, h2]
    refine squeeze_zero_norm (fun q ↦ (homgeob_norm_g ε q).le) ?_
    simpa [h1] using homgeob_cont_rr.tendsto p

private theorem homgeob_cont_fC (ε : Bool) : Continuous (homgeob_fC ε) :=
  continuous_dsc.comp (homgeob_cont_g ε)

private theorem homgeob_small (ε : Bool) {U : Set T2} (hU : U ∈ 𝓝 (0 : T2)) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : S1 × Cs, ‖(p.2 : ℂ)‖ < r → homgeob_fC ε p ∈ U := by
  have h1 : dsc ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    continuous_dsc.continuousAt.preimage_mem_nhds (by rwa [dsc_zero])
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.mp h1
  refine ⟨δ ^ 2, by positivity, fun p hp ↦ h2 ?_⟩
  rw [mem_ball_zero_iff]
  change ‖homgeob_g ε p‖ < δ
  rw [homgeob_norm_g]
  have h3 := homgeob_xr_nonneg p.2
  have h4 := homgeob_xr_le p.2
  have h5 : √‖(p.2 : ℂ)‖ < δ := (Real.sqrt_lt' hδ).mpr hp
  have h6 : rr (homgeob_xr p.2) ≤ homgeob_xr p.2 := by
    rw [rr]; exact div_le_self h3 (by linarith)
  linarith

/-! ### discs in the punctured torus -/

/-- closed disc in the torus -/
private def homgeob_D (r : ℝ) : Set T2 := dsc '' Metric.closedBall 0 r

private theorem homgeob_D_closed (r : ℝ) : IsClosed (homgeob_D r) :=
  ((isCompact_closedBall _ _).image continuous_dsc).isClosed

private theorem homgeob_norm_exp (t : ℝ) (z : ℂ) :
    ‖Complex.exp (Real.pi * t / 3 * Complex.I) * z‖ = ‖z‖ := by
  have := Complex.norm_exp_ofReal_mul_I (Real.pi * t / 3)
  push_cast at this
  rw [norm_mul, this, one_mul]

private theorem homgeob_D_Ah (r : ℝ) (v : T2) : Ah v ∈ homgeob_D r ↔ v ∈ homgeob_D r := by
  have e (z : ℂ) : Ah (dsc z) = dsc (Complex.exp (Real.pi * (1 : ℝ) / 3 * Complex.I) * z) := by
    rw [Ah_dsc]; simp
  constructor
  · rintro ⟨z, hz, h⟩
    refine ⟨Complex.exp (Real.pi * (-1 : ℝ) / 3 * Complex.I) * z, ?_, Ah.injective ?_⟩
    · rw [mem_closedBall_zero_iff, homgeob_norm_exp]; simpa using hz
    · rw [e, ← h, ← mul_assoc, ← Complex.exp_add]
      congr 1
      have : (Real.pi * (1 : ℝ) / 3 * Complex.I + Real.pi * (-1 : ℝ) / 3 * Complex.I : ℂ) = 0 := by
        push_cast; ring
      rw [this]; simp
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, by rw [mem_closedBall_zero_iff, homgeob_norm_exp]; simpa using hz, (e z).symm⟩

private theorem homgeob_D_zpow (r : ℝ) (k : ℤ) (v : F) :
    ((AF ^ k) v).1 ∈ homgeob_D r ↔ v.1 ∈ homgeob_D r := by
  have h1 (v : F) : (AF v).1 ∈ homgeob_D r ↔ v.1 ∈ homgeob_D r := homgeob_D_Ah r v.1
  induction k using Int.induction_on generalizing v with
  | zero => simp
  | succ n ih => rw [zpow_add_one]; exact (ih (AF v)).trans (h1 v)
  | pred n ih =>
    rw [zpow_sub_one]
    refine (ih (AF⁻¹ v)).trans ((h1 _).symm.trans ?_)
    rw [show AF (AF⁻¹ v) = v from AF.apply_symm_apply v]

private theorem homgeob_cu_coe (t : ℝ) (w : Cs) : cu ((t : S1), w) = cu0 w t := rfl

private theorem homgeob_om_surj {y : ℂ} (h0 : y ≠ 0) (h : ‖y‖ < 1 / 4) : ∃ w : Cs, om w = y := by
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr h0
  have hs : 0 < (1 / (4 * ‖y‖) - 1) / ‖y‖ := by
    refine div_pos (sub_pos.mpr ?_) hy
    rw [lt_div_iff₀ (by positivity)]; linarith
  set s : ℝ := (1 / (4 * ‖y‖) - 1) / ‖y‖ with hsd
  have hw : ((s : ℂ) * y) ≠ 0 := mul_ne_zero (by exact_mod_cast hs.ne') h0
  refine ⟨⟨s * y, hw⟩, ?_⟩
  have hn : ‖(s : ℂ) * y‖ = s * ‖y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have h2 : 4 * (s * ‖y‖) * (1 + s * ‖y‖) = s := by
    have : s * ‖y‖ = 1 / (4 * ‖y‖) - 1 := by rw [hsd]; field_simp
    rw [this, hsd]; field_simp; ring
  have h3 : (4 * (s * ‖y‖ : ℝ) * (1 + (s * ‖y‖ : ℝ)) : ℂ) = s := by exact_mod_cast h2
  change (s : ℂ) * y / (4 * (‖(s : ℂ) * y‖ : ℝ) * (1 + (‖(s : ℂ) * y‖ : ℝ))) = y
  rw [hn, h3, mul_div_cancel_left₀ _ (by exact_mod_cast hs.ne')]

/-- the blow-down on the trefoil exterior -/
private def homgeob_fE (ε : Bool) : E → T2 := extend cu (homgeob_fC ε) 0

private theorem homgeob_fE_cu (ε : Bool) (p : S1 × Cs) : homgeob_fE ε (cu p) = homgeob_fC ε p :=
  isOpenEmbedding_cu.injective.extend_apply _ _ _

private theorem homgeob_not_mem {t : ℝ} {v : F}
    (h : Topology.MappingTorus.projection AF (t, v) ∉ range cu)
    {r : ℝ} (hr : r < 1 / 4) : v.1 ∉ homgeob_D r := by
  rintro ⟨z, hz, hv⟩
  rw [mem_closedBall_zero_iff] at hz
  have h0 : z ≠ 0 := by rintro rfl; exact v.2 (by rw [← hv, dsc_zero])
  have hn := homgeob_norm_exp (-t) z
  obtain ⟨w, hw⟩ := homgeob_om_surj (y := Complex.exp (Real.pi * (-t : ℝ) / 3 * Complex.I) * z)
    (mul_ne_zero (Complex.exp_ne_zero _) h0) (by rw [hn]; linarith)
  refine h ⟨((t : S1), w), ?_⟩
  rw [homgeob_cu_coe, cu0]
  congr 2
  apply Subtype.ext
  change dsc (_ * om w) = _
  rw [hw, ← hv, ← mul_assoc, ← Complex.exp_add]
  have : (Real.pi * t / 3 * Complex.I + Real.pi * (-t : ℝ) / 3 * Complex.I : ℂ) = 0 := by
    push_cast; ring
  rw [this]; simp

private theorem homgeob_mem_small {t : ℝ} {v : F} {p : S1 × Cs} {r : ℝ} (hr : 0 < r)
    (h : v.1 ∉ homgeob_D (1 / (4 * (1 + r))))
    (e : Topology.MappingTorus.projection AF (t, v) = cu p) : ‖(p.2 : ℂ)‖ < r := by
  obtain ⟨φ, w⟩ := p
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective φ
  change _ = cu0 w s at e
  obtain ⟨k, hk⟩ := ((Topology.MappingTorus.cyclic_cover AF).2 _ _).mp e
  have h2 : v = _ := congrArg Prod.snd hk
  rw [h2, homgeob_D_zpow] at h
  by_contra hc
  refine h ⟨_, ?_, rfl⟩
  rw [mem_closedBall_zero_iff, homgeob_norm_exp, dp1_norm_om]
  have : r ≤ ‖(w : ℂ)‖ := not_lt.mp hc
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem homgeob_cont_fE (ε : Bool) : Continuous (homgeob_fE ε) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ range cu
  · obtain ⟨p, rfl⟩ := hx
    refine (isOpenEmbedding_cu.continuousAt_iff).mp ?_
    have : homgeob_fE ε ∘ cu = homgeob_fC ε := funext fun p ↦ homgeob_fE_cu ε p
    rw [this]; exact (homgeob_cont_fC ε).continuousAt
  · have h0 : homgeob_fE ε x = 0 := extend_apply' _ _ _ hx
    rw [ContinuousAt, h0]
    intro U hU
    obtain ⟨r, hr, h1⟩ := homgeob_small ε hU
    have hr' : 1 / (4 * (1 + r)) < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    have hc := Topology.MappingTorus.cyclic_cover AF
    let V : Set (ℝ × F) := {p | p.2.1 ∉ homgeob_D (1 / (4 * (1 + r)))}
    have hV : IsOpen V := (homgeob_D_closed _).isOpen_compl.preimage
      (continuous_subtype_val.comp continuous_snd)
    have hV' := hc.1.isLocalHomeomorph.isOpenMap V hV
    refine mem_map.mpr (mem_of_superset (hV'.mem_nhds ?_) ?_)
    · obtain ⟨⟨t, v⟩, rfl⟩ := E_surjective x
      exact ⟨(t, v), homgeob_not_mem hx hr', rfl⟩
    · rintro _ ⟨⟨t, v⟩, hv, rfl⟩
      by_cases hy : Topology.MappingTorus.projection AF (t, v) ∈ range cu
      · obtain ⟨p, hp⟩ := hy
        change homgeob_fE ε _ ∈ U
        rw [← hp, homgeob_fE_cu]
        exact h1 p (homgeob_mem_small hr hv hp.symm)
      · change homgeob_fE ε _ ∈ U
        rw [show homgeob_fE ε _ = 0 from extend_apply' _ _ _ hy]
        exact mem_of_mem_nhds hU

/-! ### the map on `H` -/

/-- the blow-down on `K` -/
private def homgeob_fK (ε : Bool) : K ε → T2 :=
  (kg ε).desc (fun p ↦ (p.1 : T2)) (homgeob_fC ε)
    (fun w ↦ (homgeob_fC_pos ε w.1.1 w.2 w.1.2.2 _).symm)

private theorem homgeob_cont_fK (ε : Bool) : Continuous (homgeob_fK ε) :=
  (kg ε).continuous_desc _ _ _ (continuous_subtype_val.comp continuous_fst) (homgeob_cont_fC ε)

/-- the blow-down on `H` -/
private def homgeob_fH (ε : Bool) : C(H ε, T2) :=
  ⟨(hg ε).desc (homgeob_fK ε) (homgeob_fE ε) (fun w ↦ (homgeob_fE_cu ε w).symm),
    (hg ε).continuous_desc _ _ _ (homgeob_cont_fK ε) (homgeob_cont_fE ε)⟩

private theorem homgeob_Bh_zero (ε : Bool) : Bh ε 0 = 0 := by
  cases ε
  · rfl
  · exact Ah_zero

private theorem homgeob_ka0 (ε : Bool) (x : Sg) (h : J0) :
    homgeob_fK ε (ka0 ε h x) = pin x + Bh ε (pin' x) := by
  rcases sg.cases x with ⟨⟨v, b⟩, rfl⟩ | ⟨⟨φ, X⟩, rfl⟩
  · cases b
    · change (BF ε v).1 = 0 + Bh ε v.1
      rw [zero_add]; cases ε <;> rfl
    · change v.1 = v.1 + Bh ε 0
      rw [homgeob_Bh_zero, add_zero]
  · change homgeob_fC ε (φ + (tw ε (zz X h) : ℝ), ⟨zz X h ^ 2, _⟩) =
      pt φ (max X 0) + Bh ε (pt φ (max (-X) 0))
    rcases lt_trichotomy X 0 with hX | rfl | hX
    · rw [homgeob_fC_neg ε φ hX h.2, max_eq_right hX.le, max_eq_left (by linarith),
        homGeoA_pt_zero, zero_add]
    · rw [homgeob_fC, homgeob_xr_sq]
      simp [homGeoA_pt_zero, homgeob_Bh_zero]
    · rw [homgeob_fC_pos ε φ _ hX, max_eq_left hX.le, max_eq_right (by linarith),
        homGeoA_pt_zero, homgeob_Bh_zero, add_zero]

/-- the blow-down of the end extends over `H` -/
private theorem exists_beta (ε : Bool) : ∃ β : C(H ε, T2),
    (∀ p : F × J, β ((hg ε).inl ((kg ε).inl p)) = p.1) ∧
    ∀ (x : Sg) (h : J0), β (ka ε (x, h)) = pin x + Bh ε (pin' x) :=
  ⟨homgeob_fH ε, fun _ ↦ rfl, fun x h ↦ homgeob_ka0 ε x h⟩

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Homology of the pieces: the three-manifold `H`. -/
noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

/-! ### the trefoil exterior is a homology circle -/

private theorem homgeob_MT_E : homgeob_MT AF (Topology.MappingTorus.projection AF) where
  op := (Topology.MappingTorus.cyclic_cover AF).1.isLocalHomeomorph.isOpenMap
  su := E_surjective
  eq := (Topology.MappingTorus.cyclic_cover AF).2

/-- the order six map in coordinates -/
private theorem homgeob_AF_coord (x : HH 1 F) :
    hmap 1 p1 (hmap 1 Fi (hmap 1 (AF : C(F, F)) x)) = - hmap 1 p2 (hmap 1 Fi x) ∧
    hmap 1 p2 (hmap 1 Fi (hmap 1 (AF : C(F, F)) x)) =
      hmap 1 p1 (hmap 1 Fi x) + hmap 1 p2 (hmap 1 Fi x) := by
  simp only [← hmap_comp]
  rw [← hmap_neg_circle, ← hmap_add_circle]
  exact ⟨rfl, rfl⟩

private theorem homgeob_F_coord : Bijective fun x : HH 1 F ↦
    (hmap 1 p1 (hmap 1 Fi x), hmap 1 p2 (hmap 1 Fi x)) := HH_T2_one.comp HH_F_one

private theorem homgeob_AF_inv (y : HH 1 F) (hy : hmap 1 (AF : C(F, F)) y = y) : y = 0 := by
  obtain ⟨h1, h2⟩ := homgeob_AF_coord y
  rw [hy] at h1 h2
  have h3 : hmap 1 p1 (hmap 1 Fi y) = 0 := by simpa using h2
  have h4 : hmap 1 p2 (hmap 1 Fi y) = 0 := by rw [h3] at h1; exact neg_eq_zero.mp h1.symm
  exact homgeob_F_coord.1 (by simp [h3, h4])

private theorem homgeob_AF_coinv (y : HH 1 F) : ∃ z, hmap 1 (AF : C(F, F)) z - z = y := by
  obtain ⟨z, hz⟩ := homgeob_F_coord.2
    (hmap 1 p2 (hmap 1 Fi y), - hmap 1 p1 (hmap 1 Fi y) - hmap 1 p2 (hmap 1 Fi y))
  obtain ⟨h1, h2⟩ := Prod.mk.inj hz
  obtain ⟨h3, h4⟩ := homgeob_AF_coord z
  refine ⟨z, homgeob_F_coord.1 (Prod.ext ?_ ?_)⟩
  · simp only [map_sub, h3, h1, h2]; abel
  · simp only [map_sub, h4, h1, h2]; abel

private theorem homgeob_E_high (m : ℤ) (hm : 2 ≤ m) : Subsingleton (HH m E) := by
  refine homgeob_MT_vanish homgeob_MT_E m (m - 1) (by ring) ?_ ?_
  · rcases hm.eq_or_lt with rfl | hm
    · exact homgeob_AF_inv
    · have := HH_F_high (m - 1) (by omega)
      exact fun y _ ↦ Subsingleton.elim _ _
  · have := HH_F_high m hm
    exact fun y ↦ ⟨0, Subsingleton.elim _ _⟩

/-- the projection of the trefoil exterior to the circle -/
private abbrev homgeob_ph : C(E, S1) := Topology.MappingTorus.phase AF

private theorem homgeob_ph_cu (φ : S1) (w : Cs) : homgeob_ph (cu (φ, w)) = φ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective φ
  exact phase_projection s _

private theorem homgeob_ph_bij (n : ℤ) : Bijective (hmap n homgeob_ph) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have := HH_neg n hn E
    have := HH_neg n hn S1
    exact ⟨injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · exact hmap_zero_bijective _
  · rcases (show 1 ≤ n from hn).eq_or_lt with rfl | hn
    · refine ⟨homgeob_MT_one homgeob_MT_E homgeob_ph phase_projection homgeob_AF_coinv, fun y ↦ ?_⟩
      let s : C(S1, E) := ⟨fun φ ↦ cu (φ, ⟨1, one_ne_zero⟩),
        isOpenEmbedding_cu.continuous.comp (by fun_prop)⟩
      refine ⟨hmap 1 s y, ?_⟩
      have e : homgeob_ph.comp s = ContinuousMap.id S1 :=
        ContinuousMap.ext fun φ ↦ homgeob_ph_cu φ _
      rw [← hmap_comp, e, hmap_id]
    · have := homgeob_E_high n hn
      have := HH_circle_high n hn
      exact ⟨injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-! ### the cover of `H` by the tube and the trefoil exterior -/

/-- the tube in `H` -/
private def homgeob_tu (ε : Bool) : C(F × J, H ε) :=
  ⟨fun p ↦ (hg ε).inl ((kg ε).inl p), (hg ε).continuous_inl.comp (kg ε).continuous_inl⟩

private def homgeob_SH (ε : Bool) : Sq (H ε) (F × J) E ((S1 × Rp) × J) where
  a := homgeob_tu ε
  b := ⟨(hg ε).inr, (hg ε).continuous_inr⟩
  i := ⟨ksi, isOpenEmbedding_ksi.continuous⟩
  j := ⟨cu ∘ ksj ε, isOpenEmbedding_cu.continuous.comp (isOpenEmbedding_ksj ε).continuous⟩
  ha := (hg ε).isOpenEmbedding_inl.comp (kg ε).isOpenEmbedding_inl
  hb := (hg ε).isOpenEmbedding_inr
  hi := isOpenEmbedding_ksi
  hj := isOpenEmbedding_cu.comp (isOpenEmbedding_ksj ε)
  hij w := (congrArg (hg ε).inl ((kg ε).inl_i w)).trans ((hg ε).inl_i (ksj ε w))
  hc := by
    refine eq_univ_of_forall fun x ↦ ?_
    rcases (hg ε).cases x with ⟨k, rfl⟩ | ⟨e, rfl⟩
    · rcases (kg ε).cases k with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨cu p, ((hg ε).inl_i p).symm⟩
    · exact Or.inr ⟨e, rfl⟩
  hW := by
    rintro _ ⟨⟨p, rfl⟩, e, he⟩
    obtain ⟨w, h1, -⟩ := (hg ε).inl_eq_inr.mp he.symm
    obtain ⟨w', h2, -⟩ := (kg ε).inl_eq_inr.mp h1.symm
    exact ⟨w', congrArg (homgeob_tu ε) h2⟩

private instance homgeob_cJ : ContractibleSpace J := inferInstanceAs (ContractibleSpace ℝ)
private instance homgeob_cRp : ContractibleSpace Rp :=
  (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.mpr one_pos⟩

private theorem homgeob_tw_cont (ε : Bool) :
    Continuous fun w : (S1 × Rp) × J ↦ tw ε (zz w.1.2 w.2) := by
  cases ε
  · simpa [tw] using continuous_const
  · simp only [tw, ite_true]
    refine Continuous.div_const (continuous_iff_continuousAt.mpr fun w ↦ ?_) _
    have hz : Continuous fun w : (S1 × Rp) × J ↦ zz w.1.2 w.2 := by
      have : (fun w : (S1 × Rp) × J ↦ zz w.1.2 w.2) =
          fun w ↦ (((w.1.2 : ℝ) : ℂ) + ((w.2 : ℝ) : ℂ) * Complex.I) := by
        funext w; apply Complex.ext <;> simp [zz]
      rw [this]; fun_prop
    exact (Complex.continuousAt_arg (Or.inl w.1.2.2)).comp (f := fun w : (S1 × Rp) × J ↦
      zz w.1.2 w.2) hz.continuousAt

private theorem homgeob_j_bij (ε : Bool) (n : ℤ) : Bijective (hmap n (homgeob_SH ε).j) := by
  have e : ((homgeob_fst S1 Rp).comp (homgeob_fst (S1 × Rp) J)).Homotopic
      (homgeob_ph.comp (homgeob_SH ε).j) := ⟨
    { toFun := fun p ↦ p.2.1.1 + (((p.1 : ℝ) * tw ε (zz p.2.1.2 p.2.2) : ℝ) : S1)
      continuous_toFun := by
        have := homgeob_tw_cont ε
        exact Continuous.add (by fun_prop) ((AddCircle.continuous_mk' (1 : ℝ)).comp
          ((continuous_subtype_val.comp continuous_fst).mul (this.comp continuous_snd)))
      map_zero_left := fun p ↦ by simp [homgeob_fst]
      map_one_left := fun p ↦ by
        rw [show (homgeob_ph.comp (homgeob_SH ε).j) p = _ from homgeob_ph_cu _ _]
        simp }⟩
  have h1 : Bijective (hmap n (homgeob_ph.comp (homgeob_SH ε).j)) := by
    rw [← hmap_homotopic n e]
    have : ⇑(hmap n ((homgeob_fst S1 Rp).comp (homgeob_fst (S1 × Rp) J))) =
      hmap n (homgeob_fst S1 Rp) ∘ hmap n (homgeob_fst (S1 × Rp) J) :=
      funext fun x ↦ hmap_comp n _ _ x
    rw [this]
    exact (homgeob_fst_bij S1 Rp n).comp (homgeob_fst_bij (S1 × Rp) J n)
  have h2 : ⇑(hmap n (homgeob_ph.comp (homgeob_SH ε).j)) =
      hmap n homgeob_ph ∘ hmap n (homgeob_SH ε).j := funext fun x ↦ hmap_comp n _ _ x
  rw [h2] at h1
  exact (Bijective.of_comp_iff' (homgeob_ph_bij n) _).mp h1

/-- the tube carries the homology of `H` -/
private theorem homgeob_tu_bij (ε : Bool) (n : ℤ) : Bijective (hmap n (homgeob_tu ε)) :=
  (homgeob_SH ε).bijective_a (homgeob_j_bij ε) n

private theorem HH_H_one (ε : Bool) (β : C(H ε, T2))
    (hβ : ∀ p : F × J, β ((hg ε).inl ((kg ε).inl p)) = p.1) : Bijective (hmap 1 β) := by
  have e : β.comp (homgeob_tu ε) = Fi.comp (homgeob_fst F J) := ContinuousMap.ext hβ
  have h : hmap 1 β ∘ hmap 1 (homgeob_tu ε) = hmap 1 Fi ∘ hmap 1 (homgeob_fst F J) := by
    funext x
    simp only [comp_apply]
    rw [← hmap_comp, ← hmap_comp, e]
  refine (Bijective.of_comp_iff _ (homgeob_tu_bij ε 1)).mp ?_
  rw [h]
  exact HH_F_one.comp (homgeob_fst_bij F J 1)

private theorem HH_H_high (ε : Bool) (n : ℤ) (hn : 2 ≤ n) : Subsingleton (HH n (H ε)) := by
  have := HH_F_high n hn
  have := (homgeob_fst_bij F J n).1.subsingleton
  exact (homgeob_tu_bij ε n).2.subsingleton

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Homology of `M`: coordinate formulas for the Mayer–Vietoris maps. -/
noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

/-! ### angles -/

/-- a map to the punctured plane gives a map to the circle -/
private def angC {X : Type} [TopologicalSpace X] (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) : C(X, S1) :=
  ⟨fun x ↦ argC (f x), continuous_iff_continuousAt.mpr fun x ↦
    (ang_cont (hf x)).comp f.continuous.continuousAt⟩

private theorem angC_homotopic {X : Type} [TopologicalSpace X] (f g : C(X, ℂ))
    (h : ∀ x, ∀ t : unitInterval, (1 - (t : ℝ) : ℂ) * f x + (t : ℝ) * g x ≠ 0)
    (hf : ∀ x, f x ≠ 0) (hg : ∀ x, g x ≠ 0) : (angC f hf).Homotopic (angC g hg) := by
  refine ⟨⟨⟨fun p ↦ argC ((1 - (p.1 : ℝ) : ℂ) * f p.2 + (p.1 : ℝ) * g p.2), ?_⟩, ?_, ?_⟩⟩
  · refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    have hc : Continuous fun p : unitInterval × X ↦
        ((1 - (p.1 : ℝ) : ℂ) * f p.2 + (p.1 : ℝ) * g p.2) := by fun_prop
    exact ContinuousAt.comp (f := fun p : unitInterval × X ↦
        ((1 - (p.1 : ℝ) : ℂ) * f p.2 + (p.1 : ℝ) * g p.2)) (x := p)
      (ang_cont (h p.2 p.1)) hc.continuousAt
  · intro x; simp [angC]
  · intro x; simp [angC]

/-! ### the square -/

private def one0 : J0 := ⟨1, one_pos⟩

private def sM : Sq M (Sg × P) VM WM where
  a := ⟨mg.inl, mg.continuous_inl⟩
  b := ⟨mg.inr, mg.continuous_inr⟩
  i := ⟨mi, isOpenEmbedding_mi.continuous⟩
  j := ⟨mj, isOpenEmbedding_mj.continuous⟩
  ha := mg.isOpenEmbedding_inl
  hb := mg.isOpenEmbedding_inr
  hi := isOpenEmbedding_mi
  hj := isOpenEmbedding_mj
  hij := mg.inl_i
  hc := mg.range_union
  hW := mg.range_inter.subset

private def slc : C(Sg × S1, (Sg × J0) × S1) := ⟨fun p ↦ ((p.1, one0), p.2), by fun_prop⟩
private def incV (j : Fin 3) : C(H (eps j) × S1, VM) :=
  ⟨fun x ↦ (⟨j, x⟩ : VM), continuous_sigmaMk (σ := fun j : Fin 3 ↦ H (eps j) × S1)⟩
private def incW (j : Fin 3) : C((Sg × J0) × S1, WM) :=
  ⟨fun x ↦ (⟨j, x⟩ : WM), continuous_sigmaMk (σ := fun _ : Fin 3 ↦ (Sg × J0) × S1)⟩
/-- the surface at height one in `H` -/
private def kh (ε : Bool) : C(Sg, H ε) :=
  ⟨fun x ↦ ka ε (x, one0), (isOpenEmbedding_ka ε).continuous.comp (by fun_prop)⟩

private theorem slc_bijective (n : ℤ) : Bijective (hmap n slc) := by
  let g : C((Sg × J0) × S1, Sg × S1) := ⟨fun p ↦ (p.1.1, p.2), by fun_prop⟩
  refine hmap_bijective n slc g ?_ ?_
  · have : g.comp slc = ContinuousMap.id _ := rfl
    rw [this]
  · refine ⟨⟨⟨fun p ↦ ((p.2.1.1, ⟨(1 - (p.1 : ℝ)) * 1 + p.1 * (p.2.1.2 : ℝ), ?_⟩), p.2.2), ?_⟩,
      ?_, ?_⟩⟩
    · have h1 := p.1.2.1; have h2 := p.1.2.2; have h3 := p.2.1.2.2
      rcases eq_or_lt_of_le h1 with h | h
      · rw [← h]; norm_num
      · nlinarith [mul_pos h h3]
    · fun_prop
    · rintro ⟨⟨x, h⟩, θ⟩
      refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl
      simp [slc, one0]
    · rintro ⟨⟨x, h⟩, θ⟩
      refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl
      simp

/-- the overlap in coordinates -/
private def wW (n : ℤ) (c : Fin 3 → HH n (Sg × S1)) : HH n WM :=
  ∑ j, hmap n (incW j) (hmap n slc (c j))

private theorem wW_bijective (n : ℤ) : Bijective (wW n) := by
  have h : Bijective fun c : Fin 3 → HH n ((Sg × J0) × S1) ↦ ∑ j, hmap n (incW j) (c j) :=
    HH_sigma (fun _ : Fin 3 ↦ (Sg × J0) × S1) n
  have h2 : Bijective (fun c : Fin 3 → HH n (Sg × S1) ↦ fun j ↦ hmap n slc (c j)) :=
    ⟨fun a b e ↦ funext fun j ↦ (slc_bijective n).1 (congrFun e j),
      fun y ↦ ⟨fun j ↦ ((slc_bijective n).2 (y j)).choose,
        funext fun j ↦ ((slc_bijective n).2 (y j)).choose_spec⟩⟩
  exact h.comp h2

private def taC (j : Fin 3) : C(Sg, S1) := ⟨ta j, continuous_ta j⟩

private def Ej (j : Fin 3) : C(Sg × S1, Sg × P) :=
  ⟨fun p ↦ (p.1, cc j (p.2 + ta j p.1, one0)), by
    have := continuous_ta j; have := continuous_cc j; fun_prop⟩

private theorem i_wW (n : ℤ) (c : Fin 3 → HH n (Sg × S1)) :
    hmap n sM.i (wW n c) = ∑ j, hmap n (Ej j) (c j) := by
  rw [wW, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hmap_comp, ← hmap_comp]; rfl

private theorem j_wW (n : ℤ) (c : Fin 3 → HH n (Sg × S1)) :
    hmap n sM.j (wW n c) = ∑ j, hmap n (incV j) (hmap n (xS (kh (eps j))) (c j)) := by
  rw [wW, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hmap_comp, ← hmap_comp, ← hmap_comp]; rfl

/-- winding numbers of the ends -/
private def nn (l : Fin 2) (j : Fin 3) : ℤ := if j = 2 ∨ (j : ℕ) = l then 1 else 0

private theorem add_ne {a b : ℂ} (h : ‖b‖ < ‖a‖) : a + b ≠ 0 := by
  intro e
  have : a = -b := eq_neg_of_add_eq_zero_left e
  rw [this, norm_neg] at h; exact lt_irrefl _ h

private theorem wi_apply (l : Fin 2) (z : P) : wi l z = argC ((z : ℂ) - ![1, -1] l) := rfl

private theorem norm_combo (t : unitInterval) (θ : S1) :
    ‖(1 - (t : ℝ) : ℂ) * ((1 / 2 : ℝ) * ee θ) + (t : ℝ) * ((1 / 2 : ℝ) * ee 0)‖ ≤ 1 / 2 := by
  have h1 := t.2.1; have h2 := t.2.2
  refine (norm_add_le _ _).trans ?_
  have e : (1 - (t : ℝ) : ℂ) = ((1 - (t : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_mul, norm_mul, norm_mul, norm_mul, norm_ee, norm_ee, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- far from the puncture the angle is null-homotopic -/
private theorem far (c : ℂ) (hc : ‖c‖ = 2) (f : C(S1, S1))
    (hf : ∀ θ, f θ = argC (c + (1 / 2 : ℝ) * ee θ)) :
    f.Homotopic (ContinuousMap.const S1 (f 0)) := by
  have hn (θ : S1) : c + (1 / 2 : ℝ) * ee θ ≠ 0 := by
    refine add_ne ?_
    rw [norm_mul, norm_ee, hc, Complex.norm_real]; norm_num
  let F1 : C(S1, ℂ) := ⟨fun θ ↦ c + (1 / 2 : ℝ) * ee θ, by have := continuous_ee; fun_prop⟩
  let F2 : C(S1, ℂ) := ContinuousMap.const S1 (c + (1 / 2 : ℝ) * ee 0)
  have h := angC_homotopic F1 F2 (fun θ t ↦ by
    have e : (1 - (t : ℝ) : ℂ) * F1 θ + (t : ℝ) * F2 θ =
        c + ((1 - (t : ℝ) : ℂ) * ((1 / 2 : ℝ) * ee θ) + (t : ℝ) * ((1 / 2 : ℝ) * ee 0)) := by
      simp only [F1, F2, ContinuousMap.coe_mk, ContinuousMap.const_apply]; ring
    rw [e]; refine add_ne (lt_of_le_of_lt (norm_combo t θ) ?_); rw [hc]; norm_num) hn (fun _ ↦ hn 0)
  have e1 : f = angC F1 hn := ContinuousMap.ext hf
  have e2 : ContinuousMap.const S1 (f 0) = angC F2 (fun _ ↦ hn 0) :=
    ContinuousMap.ext fun θ ↦ hf 0
  rw [e2]; exact e1 ▸ h

/-- On the circle of radius `6` with unit-norm offset `‖c‖ = 1`, `argC (6 * ee θ + c)` is
homotopic to the identity on `S1`. -/
private theorem outer (c : ℂ) (hc : ‖c‖ = 1) (f : C(S1, S1))
    (hf : ∀ θ, f θ = argC ((6 : ℝ) * ee θ + c)) : f.Homotopic (ContinuousMap.id S1) := by
  have h6 (θ : S1) : ‖((6 : ℝ) * ee θ : ℂ)‖ = 6 := by
    rw [norm_mul, norm_ee, Complex.norm_real]; norm_num
  have hn (θ : S1) : ((6 : ℝ) * ee θ : ℂ) + c ≠ 0 := add_ne (by rw [h6, hc]; norm_num)
  have hn' (θ : S1) : ((6 : ℝ) * ee θ : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, h6]; norm_num
  let F1 : C(S1, ℂ) := ⟨fun θ ↦ (6 : ℝ) * ee θ + c, by have := continuous_ee; fun_prop⟩
  let F2 : C(S1, ℂ) := ⟨fun θ ↦ (6 : ℝ) * ee θ, by have := continuous_ee; fun_prop⟩
  have h := angC_homotopic F1 F2 (fun θ t ↦ by
    have e : (1 - (t : ℝ) : ℂ) * F1 θ + (t : ℝ) * F2 θ =
        (6 : ℝ) * ee θ + ((1 - (t : ℝ) : ℝ) : ℂ) * c := by
      simp only [F1, F2, ContinuousMap.coe_mk]; push_cast; ring
    have h1 := t.2.1; have h2 := t.2.2
    rw [e]; refine add_ne ?_
    rw [h6, norm_mul, hc, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith) hn hn'
  have e1 : f = angC F1 hn := ContinuousMap.ext hf
  have e2 : ContinuousMap.id S1 = angC F2 hn' :=
    ContinuousMap.ext fun θ ↦ (ang_ee (by norm_num) θ).symm
  rw [e2]; exact e1 ▸ h

/-- the end `j` seen by the winding map `l` -/
private def wc (l : Fin 2) (j : Fin 3) : C(S1, S1) :=
  (wi l).comp ⟨fun θ ↦ cc j (θ, one0), (continuous_cc j).comp (by fun_prop)⟩

private theorem wi_cc (l : Fin 2) (j : Fin 3) :
    (wc l j).Homotopic
      (if nn l j = 1 then ContinuousMap.id S1 else ContinuousMap.const S1 (wc l j 0)) := by
  have half : ((one0 : ℝ) / (1 + (one0 : ℝ))) = 1 / 2 := by norm_num [one0]
  have six : (3 * (1 + (one0 : ℝ)) / (one0 : ℝ)) = 6 := by norm_num [one0]
  have near (l : Fin 2) (j : Fin 3) (h : ∀ θ, wc l j θ = argC ((1 / 2 : ℝ) * ee θ)) :
      (wc l j).Homotopic (ContinuousMap.id S1) := by
    have : wc l j = ContinuousMap.id S1 :=
      ContinuousMap.ext fun θ ↦ (h θ).trans (ang_ee (by norm_num) θ)
    rw [this]
  fin_cases l <;> fin_cases j
  · rw [ite_eq_left (by decide)]
    refine near _ _ fun θ ↦ ?_
    change argC (1 + (((one0 : ℝ) / (1 + (one0 : ℝ)) : ℝ) : ℂ) * ee θ - 1) = _
    rw [half]; congr 1; ring
  · rw [ite_eq_right (by decide)]
    refine far (-2) (by simp) _ fun θ ↦ ?_
    change argC (-1 + (((one0 : ℝ) / (1 + (one0 : ℝ)) : ℝ) : ℂ) * ee θ - 1) = _
    rw [half]; congr 1; ring
  · rw [ite_eq_left (by decide)]
    refine outer (-1) (by simp) _ fun θ ↦ ?_
    change argC (((3 * (1 + (one0 : ℝ)) / (one0 : ℝ) : ℝ) : ℂ) * ee θ - 1) = _
    rw [six]; congr 1
  · rw [ite_eq_right (by decide)]
    refine far 2 (by simp) _ fun θ ↦ ?_
    change argC (1 + (((one0 : ℝ) / (1 + (one0 : ℝ)) : ℝ) : ℂ) * ee θ - (-1)) = _
    rw [half]; congr 1; ring
  · rw [ite_eq_left (by decide)]
    refine near _ _ fun θ ↦ ?_
    change argC (-1 + (((one0 : ℝ) / (1 + (one0 : ℝ)) : ℝ) : ℂ) * ee θ - (-1)) = _
    rw [half]; congr 1; ring
  · rw [ite_eq_left (by decide)]
    refine outer 1 (by simp) _ fun θ ↦ ?_
    change argC (((3 * (1 + (one0 : ℝ)) / (one0 : ℝ) : ℝ) : ℂ) * ee θ - (-1)) = _
    rw [six, sub_neg_eq_add]

/-! ### coordinates of the maps -/

private theorem prP_Ej (m : ℤ) (j : Fin 3) (x : HH m (Sg × S1)) :
    hmap m (prP Sg) (hmap m (Ej j) x) = hmap m (prX Sg) x := by
  rw [← hmap_comp]; rfl

private theorem sl_xP_Ej (l : Fin 2) (j : Fin 3) (m n : ℤ) (h : n + 1 = m) (x : HH m (Sg × S1)) :
    sl Sg m n h (hmap m (xP Sg l) (hmap m (Ej j) x)) =
      nn l j • sl Sg m n h (hmap m (shear (taC j)) x) := by
  rw [← hmap_comp]
  have e : (xP Sg l).comp (Ej j) =
      ((ContinuousMap.id Sg).prodMap (wc l j)).comp (shear (taC j)) := rfl
  have hh := (ContinuousMap.Homotopic.refl (ContinuousMap.id Sg)).prodMap (wi_cc l j)
  rw [e, hmap_homotopic m (hh.comp (.refl (shear (taC j))))]
  by_cases hn : nn l j = 1
  · rw [ite_eq_left hn, hn, one_smul]
    congr 2
  · have h0 : nn l j = 0 := by
      revert hn; unfold nn; split_ifs <;> simp
    rw [ite_eq_right hn, h0, zero_smul]
    have : ((ContinuousMap.id Sg).prodMap (ContinuousMap.const S1 (wc l j 0))).comp
        (shear (taC j)) = (gr (ContinuousMap.const Sg (wc l j 0))).comp (prX Sg) := rfl
    rw [this, hmap_comp, sl_const]

private theorem prX_xS (ε : Bool) (m : ℤ) (x : HH m (Sg × S1)) :
    hmap m (prX (H ε)) (hmap m (xS (kh ε)) x) = hmap m (kh ε) (hmap m (prX Sg) x) := by
  rw [← hmap_comp, ← hmap_comp]; rfl

/-- the linear system of the Mayer–Vietoris map in degree `m` -/
private structure Sys (m n : ℤ) (h : n + 1 = m) (x : Fin 3 → HH m (Sg × S1)) (a : HH m Sg)
    (b : Fin 2 → HH n Sg) (c : ∀ j, HH m (H (eps j))) (d : ∀ j, HH n (H (eps j))) : Prop where
  ha : ∑ j, hmap m (prX Sg) (x j) = a
  hb : ∀ l, ∑ j, nn l j • sl Sg m n h (hmap m (shear (taC j)) (x j)) = b l
  hc : ∀ j, hmap m (kh (eps j)) (hmap m (prX Sg) (x j)) = c j
  hd : ∀ j, hmap n (kh (eps j)) (sl Sg m n h (x j)) = d j

private theorem pair_surj (m n : ℤ) (h : n + 1 = m) (hs : ∀ a b c d, ∃ x, Sys m n h x a b c d) :
    Surjective (fun w : HH m WM ↦ (hmap m sM.i w, hmap m sM.j w)) := by
  rintro ⟨u, v⟩
  obtain ⟨v', hv⟩ := (HH_sigma (fun j : Fin 3 ↦ H (eps j) × S1) m).2 v
  obtain ⟨x, hx⟩ := hs (hmap m (prP Sg) u) (fun l ↦ sl Sg m n h (hmap m (xP Sg l) u))
    (fun j ↦ hmap m (prX _) (v' j)) (fun j ↦ sl _ m n h (v' j))
  refine ⟨wW m x, Prod.ext ?_ ?_⟩
  · change hmap m sM.i (wW m x) = u
    rw [i_wW]
    apply (pants_bijective Sg m n h).1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change hmap m (prP Sg) _ = hmap m (prP Sg) u
      rw [map_sum, ← hx.ha]; exact Finset.sum_congr rfl fun j _ ↦ prP_Ej m j _
    · change sl Sg m n h (hmap m (xP Sg 0) _) = sl Sg m n h (hmap m (xP Sg 0) u)
      rw [map_sum, map_sum, ← hx.hb 0]; exact Finset.sum_congr rfl fun j _ ↦ sl_xP_Ej 0 j m n h _
    · change sl Sg m n h (hmap m (xP Sg 1) _) = sl Sg m n h (hmap m (xP Sg 1) u)
      rw [map_sum, map_sum, ← hx.hb 1]; exact Finset.sum_congr rfl fun j _ ↦ sl_xP_Ej 1 j m n h _
  · change hmap m sM.j (wW m x) = v
    rw [j_wW, ← hv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change hmap m (incV j) _ = hmap m (incV j) _
    congr 1
    apply (sl_bijective _ m n h).1
    refine Prod.ext ?_ ?_
    · change hmap m (prX _) _ = _; rw [prX_xS, hx.hc]
    · change sl _ m n h _ = _; rw [sl_naturality, hx.hd]

private theorem pair_inj (m n : ℤ) (h : n + 1 = m) (hs : ∀ x, Sys m n h x 0 0 0 0 → x = 0) :
    Injective (fun w : HH m WM ↦ (hmap m sM.i w, hmap m sM.j w)) := by
  have key : ∀ w : HH m WM, hmap m sM.i w = 0 → hmap m sM.j w = 0 → w = 0 := by
    intro w h1 h2
    obtain ⟨x, rfl⟩ := (wW_bijective m).2 w
    rw [i_wW] at h1; rw [j_wW] at h2
    have h3 : (fun j ↦ hmap m (xS (kh (eps j))) (x j)) = 0 := by
      apply (HH_sigma (fun j : Fin 3 ↦ H (eps j) × S1) m).1
      refine Eq.trans h2 ?_
      simp
    have : x = 0 := by
      refine hs x ⟨?_, fun l ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · have := congrArg (hmap m (prP Sg)) h1
        rw [map_sum, map_zero] at this
        rw [← this]; exact Finset.sum_congr rfl fun j _ ↦ (prP_Ej m j _).symm
      · have := congrArg (fun z ↦ sl Sg m n h (hmap m (xP Sg l) z)) h1
        simp only [map_sum, map_zero] at this
        refine Eq.trans ?_ this; exact Finset.sum_congr rfl fun j _ ↦ (sl_xP_Ej l j m n h _).symm
      · rw [← prX_xS, congrFun h3 j]; exact map_zero _
      · rw [← sl_naturality, congrFun h3 j]; exact map_zero _
    rw [this]; simp [wW]
  intro w w' e
  rw [← sub_eq_zero]
  refine key _ ?_ ?_
  · rw [map_sub, sub_eq_zero]; exact congrArg Prod.fst e
  · rw [map_sub, sub_eq_zero]; exact congrArg Prod.snd e

/-- the kernel of the Mayer–Vietoris map in terms of the linear system -/
private theorem ker_iff (m n : ℤ) (h : n + 1 = m) (x : Fin 3 → HH m (Sg × S1)) :
    (hmap m sM.i (wW m x) = 0 ∧ hmap m sM.j (wW m x) = 0) ↔ Sys m n h x 0 0 0 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [i_wW] at h1; rw [j_wW] at h2
    have h3 : (fun j ↦ hmap m (xS (kh (eps j))) (x j)) = 0 := by
      apply (HH_sigma (fun j : Fin 3 ↦ H (eps j) × S1) m).1
      refine Eq.trans h2 ?_
      simp
    refine ⟨?_, fun l ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have := congrArg (hmap m (prP Sg)) h1
      rw [map_sum, map_zero] at this
      rw [← this]; exact Finset.sum_congr rfl fun j _ ↦ (prP_Ej m j _).symm
    · have := congrArg (fun z ↦ sl Sg m n h (hmap m (xP Sg l) z)) h1
      simp only [map_sum, map_zero] at this
      refine Eq.trans ?_ this; exact Finset.sum_congr rfl fun j _ ↦ (sl_xP_Ej l j m n h _).symm
    · rw [← prX_xS, congrFun h3 j]; exact map_zero _
    · rw [← sl_naturality, congrFun h3 j]; exact map_zero _
  · intro hx
    constructor
    · rw [i_wW]
      apply (pants_bijective Sg m n h).1
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change hmap m (prP Sg) _ = hmap m (prP Sg) 0
        rw [map_sum, map_zero, ← hx.ha]; exact Finset.sum_congr rfl fun j _ ↦ prP_Ej m j _
      · change sl Sg m n h (hmap m (xP Sg 0) _) = sl Sg m n h (hmap m (xP Sg 0) 0)
        rw [map_sum, map_sum, map_zero, map_zero]
        exact (Finset.sum_congr rfl fun j _ ↦ sl_xP_Ej 0 j m n h _).trans (hx.hb 0)
      · change sl Sg m n h (hmap m (xP Sg 1) _) = sl Sg m n h (hmap m (xP Sg 1) 0)
        rw [map_sum, map_sum, map_zero, map_zero]
        exact (Finset.sum_congr rfl fun j _ ↦ sl_xP_Ej 1 j m n h _).trans (hx.hb 1)
    · rw [j_wW]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have : hmap m (xS (kh (eps j))) (x j) = 0 := by
        apply (sl_bijective _ m n h).1
        refine Prod.ext ?_ ?_
        · change hmap m (prX _) _ = hmap m (prX _) 0; rw [prX_xS, hx.hc, map_zero]; rfl
        · change sl _ m n h _ = sl _ m n h 0; rw [sl_naturality, hx.hd, map_zero]; rfl
      rw [this, map_zero]

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Homology of `M`: solving the linear systems. -/
noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

/-- an identification of `H₁` of the circle with the integers -/
private def eC : HH 1 S1 ≃ₗ[ℤ] ℤ := HH_circle_one.some

/-- integer coordinates of a class in `H₁` -/
private def lam {X : Type} [TopologicalSpace X] (f : C(X, S1)) : HH 1 X →ₗ[ℤ] ℤ :=
  eC.toLinearMap.comp (hmap 1 f)

private theorem lam_comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(Y, S1))
    (g : C(X, Y))
    (x : HH 1 X) : lam f (hmap 1 g x) = lam (f.comp g) x := by
  simp only [lam, LinearMap.comp_apply]; rw [hmap_comp]

private theorem lam_add {X : Type} [TopologicalSpace X] (f g : C(X, S1)) (x : HH 1 X) :
    lam (f + g) x = lam f x + lam g x := by
  simp only [lam, LinearMap.comp_apply]; rw [hmap_add_circle, map_add]

private theorem lam_neg {X : Type} [TopologicalSpace X] (f : C(X, S1)) (x : HH 1 X) :
    lam (-f) x = - lam f x := by
  simp only [lam, LinearMap.comp_apply]; rw [hmap_neg_circle, map_neg]

/-- coordinates on the torus -/
private theorem T2_coord : Bijective (fun x : HH 1 T2 ↦ (lam p1 x, lam p2 x)) := by
  have h : Bijective (Prod.map eC eC) := eC.bijective.prodMap eC.bijective
  exact h.comp HH_T2_one

/-- coordinates on the surface -/
private def co (x : HH 1 Sg) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((lam p1 (hmap 1 cpin x), lam p2 (hmap 1 cpin x)),
    (lam p1 (hmap 1 cpin' x), lam p2 (hmap 1 cpin' x)))

private theorem co_bijective : Bijective co := (T2_coord.prodMap T2_coord).comp HH_Sg_one

private theorem co_add (x y : HH 1 Sg) : co (x + y) = co x + co y := by simp [co]
private theorem co_zero : co 0 = 0 := by simp [co]

/-- the map into `H` in coordinates -/
private def Hco (ε : Bool) (v : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ :=
  if ε then (v.1.1 - v.2.2, v.1.2 + v.2.1 + v.2.2) else (v.1.1 + v.2.1, v.1.2 + v.2.2)

private theorem exists_Hco (ε : Bool) : ∃ q : HH 1 (H ε) → ℤ × ℤ, Bijective q ∧ q 0 = 0 ∧
    ∀ x : HH 1 Sg, q (hmap 1 (kh ε) x) = Hco ε (co x) := by
  obtain ⟨β, h1, h2⟩ := exists_beta ε
  refine ⟨fun y ↦ (lam p1 (hmap 1 β y), lam p2 (hmap 1 β y)),
    T2_coord.comp (HH_H_one ε β h1), by simp, fun x ↦ ?_⟩
  have e1 : (p1.comp β).comp (kh ε) = p1.comp cpin + p1.comp ((cB ε).comp cpin') :=
    ContinuousMap.ext fun x ↦ congrArg Prod.fst (h2 x one0)
  have e2 : (p2.comp β).comp (kh ε) = p2.comp cpin + p2.comp ((cB ε).comp cpin') :=
    ContinuousMap.ext fun x ↦ congrArg Prod.snd (h2 x one0)
  have g1 : lam p1 (hmap 1 β (hmap 1 (kh ε) x)) =
      lam (p1.comp cpin) x + lam (p1.comp ((cB ε).comp cpin')) x := by
    rw [lam_comp, lam_comp, e1, lam_add]
  have g2 : lam p2 (hmap 1 β (hmap 1 (kh ε) x)) =
      lam (p2.comp cpin) x + lam (p2.comp ((cB ε).comp cpin')) x := by
    rw [lam_comp, lam_comp, e2, lam_add]
  change (_, _) = _
  rw [g1, g2]
  cases ε
  · have a1 : p1.comp ((cB false).comp cpin') = p1.comp cpin' := rfl
    have a2 : p2.comp ((cB false).comp cpin') = p2.comp cpin' := rfl
    rw [a1, a2]; simp only [Hco, co, lam_comp]; simp
  · have a1 : p1.comp ((cB true).comp cpin') = -(p2.comp cpin') := rfl
    have a2 : p2.comp ((cB true).comp cpin') = p1.comp cpin' + p2.comp cpin' := rfl
    rw [a1, a2, lam_neg, lam_add]; simp only [Hco, co, lam_comp]
    simp [sub_eq_add_neg, add_assoc]

/-- the correction term of the shear -/
private def Dt (m n : ℤ) (h : n + 1 = m) (j : Fin 3) (s : HH m Sg) : HH n Sg :=
  sl Sg m n h (hmap m (gr (taC j)) s)

private theorem sys_shear (m n : ℤ) (h : n + 1 = m) (hm : m ≤ 2) (j : Fin 3) (x : HH m (Sg × S1)) :
    sl Sg m n h (hmap m (shear (taC j)) x) =
      sl Sg m n h x + Dt m n h j (hmap m (prX Sg) x) := sl_shear _ m n h hm x

/-- the system in terms of the two components of `H_m (Σ × S¹)` -/
private theorem sys_iff (m n : ℤ) (h : n + 1 = m) (hm : m ≤ 2) (a b c d) :
    (∃ x, Sys m n h x a b c d) ↔ ∃ (s : Fin 3 → HH m Sg) (t : Fin 3 → HH n Sg),
      ∑ j, s j = a ∧ (∀ l, ∑ j, nn l j • (t j + Dt m n h j (s j)) = b l) ∧
      (∀ j, hmap m (kh (eps j)) (s j) = c j) ∧ ∀ j, hmap n (kh (eps j)) (t j) = d j := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j ↦ hmap m (prX Sg) (x j), fun j ↦ sl Sg m n h (x j), hx.ha, fun l ↦ ?_, hx.hc,
      hx.hd⟩
    rw [← hx.hb l]; exact Finset.sum_congr rfl fun j _ ↦ by rw [sys_shear m n h hm]
  · rintro ⟨s, t, h1, h2, h3, h4⟩
    choose x hx using fun j ↦ (sl_bijective Sg m n h).2 (s j, t j)
    have e1 (j) : hmap m (prX Sg) (x j) = s j := congrArg Prod.fst (hx j)
    have e2 (j) : sl Sg m n h (x j) = t j := congrArg Prod.snd (hx j)
    refine ⟨x, ⟨?_, fun l ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩⟩
    · rw [← h1]; exact Finset.sum_congr rfl fun j _ ↦ e1 j
    · rw [← h2 l]; exact Finset.sum_congr rfl fun j _ ↦ by rw [sys_shear m n h hm, e1, e2]
    · rw [e1, h3]
    · rw [e2, h4]

private theorem sys_zero (m n : ℤ) (h : n + 1 = m) (hm : m ≤ 2)
    (H : ∀ (s : Fin 3 → HH m Sg) (t : Fin 3 → HH n Sg), ∑ j, s j = 0 →
      (∀ l, ∑ j, nn l j • (t j + Dt m n h j (s j)) = 0) →
      (∀ j, hmap m (kh (eps j)) (s j) = 0) → (∀ j, hmap n (kh (eps j)) (t j) = 0) →
      s = 0 ∧ t = 0) (x) (hx : Sys m n h x 0 0 0 0) : x = 0 := by
  obtain ⟨h1, h2⟩ := H (fun j ↦ hmap m (prX Sg) (x j)) (fun j ↦ sl Sg m n h (x j)) hx.ha
    (fun l ↦ by
      refine Eq.trans ?_ (hx.hb l)
      exact Finset.sum_congr rfl fun j _ ↦ by rw [sys_shear m n h hm]) hx.hc hx.hd
  funext j
  apply (sl_bijective Sg m n h).1
  refine Prod.ext ?_ ?_
  · exact (congrFun h1 j).trans (map_zero _).symm
  · exact (congrFun h2 j).trans (map_zero _).symm

/-! ### the correction terms -/

/-- degree one: the correction term is the winding of the twist function -/
private theorem exists_Dt_one : ∃ z : HH 0 Sg ≃ₗ[ℤ] ℤ, ∀ (j : Fin 3) (s : HH 1 Sg),
    z (Dt 1 0 rfl j s) = lam (taC j) s := by
  let c : C(Sg, Unit) := ⟨fun _ ↦ (), continuous_const⟩
  let q : C(Unit × S1, S1) := ⟨Prod.snd, continuous_snd⟩
  let r : C(S1, Unit × S1) := ⟨fun θ ↦ ((), θ), by fun_prop⟩
  have b1 : Bijective (hmap 0 c) := hmap_zero_bijective c
  have : Subsingleton (HH 1 Unit) := HH_contractible 1 one_ne_zero Unit
  have b2 : Bijective (sl Unit 1 0 rfl) := by
    have h := sl_bijective Unit 1 0 rfl
    refine ⟨fun x y e ↦ h.1 (Prod.ext (Subsingleton.elim _ _) e), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := h.2 (0, y); exact ⟨x, congrArg Prod.snd hx⟩
  have b3 : Bijective (hmap 1 q) := hmap_bijective 1 q r (by exact .refl _) (by exact .refl _)
  let e1 := LinearEquiv.ofBijective _ b1
  let e2 := LinearEquiv.ofBijective _ b2
  let e3 := LinearEquiv.ofBijective _ b3
  refine ⟨((e1.trans e2.symm).trans e3).trans eC, fun j s ↦ ?_⟩
  change eC (e3 (e2.symm (e1 (Dt 1 0 rfl j s)))) = eC (hmap 1 (taC j) s)
  congr 1
  have h1 : e1 (Dt 1 0 rfl j s) = e2 (hmap 1 ((xS c).comp (gr (taC j))) s) := by
    change hmap 0 c (sl Sg 1 0 rfl _) = sl Unit 1 0 rfl _
    rw [← sl_naturality, hmap_comp]
  rw [h1, LinearEquiv.symm_apply_apply]
  change hmap 1 q _ = _
  rw [← hmap_comp]; rfl

/-- degree two: the correction term in coordinates -/
private theorem exists_Dt_two : ∃ (z : HH 2 Sg ≃ₗ[ℤ] ℤ) (σ σ' : ℤ), (σ = 1 ∨ σ = -1) ∧
    (σ' = 1 ∨ σ' = -1) ∧ ∀ s : HH 2 Sg, co (Dt 2 1 rfl 0 s) = ((0, σ * z s), 0) ∧
      Dt 2 1 rfl 1 s = 0 ∧ co (Dt 2 1 rfl 2 s) = ((σ' * z s, 0), 0) := by
  have unit (f g : HH 2 Sg ≃ₗ[ℤ] ℤ) : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ s, g s = σ * f s := by
    refine ⟨g (f.symm 1), ?_, fun s ↦ ?_⟩
    · have h : f (g.symm 1) * g (f.symm 1) = 1 := by
        have e : g.symm 1 = f (g.symm 1) • f.symm 1 := by
          apply f.injective; rw [map_zsmul]; simp
        have := congrArg g e
        rw [map_zsmul] at this; simpa using this.symm
      exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right _ h)
    · have e : s = f s • f.symm 1 := by apply f.injective; rw [map_zsmul]; simp
      conv_lhs => rw [e, map_zsmul]
      simp [mul_comm]
  let P0 : HH 2 Sg ≃ₗ[ℤ] HH 2 T2 := LinearEquiv.ofBijective _ HH_Sg_two
  let U21 : HH 2 T2 ≃ₗ[ℤ] HH 1 S1 := LinearEquiv.ofBijective
    ((hmap 1 p2).comp ((sl T2 2 1 rfl).comp (hmap 2 (gr p1)))) sl_T2_21
  let U12 : HH 2 T2 ≃ₗ[ℤ] HH 1 S1 := LinearEquiv.ofBijective
    ((hmap 1 p1).comp ((sl T2 2 1 rfl).comp (hmap 2 (gr p2)))) sl_T2_12
  let z := (P0.trans U21).trans eC
  let z' := (P0.trans U12).trans eC
  obtain ⟨σ', hσ', e'⟩ := unit z z'
  refine ⟨z, 1, σ', Or.inl rfl, hσ', fun s ↦ ?_⟩
  -- naturality under `pin`
  have nat (l : C(T2, S1)) (j : Fin 3) (hj : taC j = l.comp cpin) :
      hmap 1 cpin (Dt 2 1 rfl j s) = sl T2 2 1 rfl (hmap 2 (gr l) (hmap 2 cpin s)) := by
    rw [Dt, ← sl_naturality, ← hmap_comp, ← hmap_comp, hj]; rfl
  have mix (k l : C(T2, S1)) (hk : k = p1 ∨ k = p2) (hl : l = p1 ∨ l = p2) (j : Fin 3)
      (hj : taC j = l.comp cpin) : lam k (hmap 1 cpin' (Dt 2 1 rfl j s)) = 0 := by
    rw [lam_comp, Dt, hj]; change eC (hmap 1 _ _) = 0
    rw [sl_Sg_mixed k l hk hl, map_zero]
  have t0 : taC 0 = p1.comp cpin := rfl
  have t2 : taC 2 = p2.comp cpin := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change lam p1 (hmap 1 cpin (Dt 2 1 rfl 0 s)) = 0
      rw [nat p1 0 t0]; change eC (hmap 1 p1 _) = 0; rw [sl_T2_11, map_zero]
    · change lam p2 (hmap 1 cpin (Dt 2 1 rfl 0 s)) = 1 * z s
      rw [nat p1 0 t0, one_mul]; rfl
    · exact mix p1 p1 (Or.inl rfl) (Or.inl rfl) 0 t0
    · exact mix p2 p1 (Or.inr rfl) (Or.inl rfl) 0 t0
  · have : taC 1 = ContinuousMap.const Sg 0 := rfl
    rw [Dt, this, sl_const]
  · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change lam p1 (hmap 1 cpin (Dt 2 1 rfl 2 s)) = σ' * z s
      rw [nat p2 2 t2, ← e']; rfl
    · change lam p2 (hmap 1 cpin (Dt 2 1 rfl 2 s)) = 0
      rw [nat p2 2 t2]; change eC (hmap 1 p2 _) = 0; rw [sl_T2_22, map_zero]
    · exact mix p1 p2 (Or.inl rfl) (Or.inr rfl) 2 t2
    · exact mix p2 p2 (Or.inr rfl) (Or.inr rfl) 2 t2

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Homology of `M`: conclusion. -/
noncomputable section
open Set Topology Function
namespace MathlibExt.Topology.AsphericalHomologySphere

private theorem sum3 {G : Type*} [AddCommGroup G] (f : Fin 3 → G) : ∑ j, f j = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private theorem nn_sum0 {G : Type*} [AddCommGroup G] (f : Fin 3 → G) :
    ∑ j, nn 0 j • f j = f 0 + f 2 := by
  rw [Fin.sum_univ_three]
  have h0 : nn 0 0 = 1 := by decide
  have h1 : nn 0 1 = 0 := by decide
  have h2 : nn 0 2 = 1 := by decide
  rw [h0, h1, h2]; simp

private theorem nn_sum1 {G : Type*} [AddCommGroup G] (f : Fin 3 → G) :
    ∑ j, nn 1 j • f j = f 1 + f 2 := by
  rw [Fin.sum_univ_three]
  have h0 : nn 1 0 = 0 := by decide
  have h1 : nn 1 1 = 1 := by decide
  have h2 : nn 1 2 = 1 := by decide
  rw [h0, h1, h2]; simp

private theorem forall2 {p : Fin 2 → Prop} : (∀ l, p l) ↔ p 0 ∧ p 1 := Fin.forall_fin_two
private theorem forall3 {p : Fin 3 → Prop} : (∀ l, p l) ↔ p 0 ∧ p 1 ∧ p 2 := by
  constructor
  · exact fun h ↦ ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ l; fin_cases l <;> assumption

/-! ### degree one -/

/-- the integer system in degree one -/
private theorem int_one_surj (a1 a2 a3 a4 b0 b1 c0 c0' c1 c1' c2 c2' t0 t1 t2 : ℤ) :
    ∃ p0 q0 p0' q0' p1 q1 p1' q1' p2 q2 p2' q2' : ℤ,
      p0 + p1 + p2 = a1 ∧ q0 + q1 + q2 = a2 ∧ p0' + p1' + p2' = a3 ∧ q0' + q1' + q2' = a4 ∧
      (t0 + p0) + (t2 + q2) = b0 ∧ t1 + (t2 + q2) = b1 ∧
      p0 + p0' = c0 ∧ q0 + q0' = c0' ∧ p1 - q1' = c1 ∧ q1 + p1' + q1' = c1' ∧
      p2 + p2' = c2 ∧ q2 + q2' = c2' := by
  let q2 := b1 - t1 - t2
  let p0 := b0 - t0 - t2 - q2
  let p0' := c0 - p0
  let q2' := c2' - q2
  let q1 := c1' + c1 - a3 - a1 + c0 + c2
  let q0 := a2 - q1 - q2
  let q0' := c0' - q0
  let q1' := a4 - q0' - q2'
  let p1 := q1' + c1
  let p2 := a1 - p0 - p1
  let p2' := c2 - p2
  let p1' := a3 - p0' - p2'
  refine ⟨p0, q0, p0', q0', p1, q1, p1', q1', p2, q2, p2', q2', ?_⟩
  simp only [p0, q0, p0', q0', p1, q1, p1', q1', p2, q2, p2', q2']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private theorem int_one_inj (u0 u1 u2 : (ℤ × ℤ) × (ℤ × ℤ)) (h1 : u0 + u1 + u2 = 0)
    (h2 : u0.1.1 + u2.1.2 = 0) (h3 : u2.1.2 = 0) (h4 : Hco false u0 = 0)
    (h5 : Hco true u1 = 0) (h6 : Hco false u2 = 0) : u0 = 0 ∧ u1 = 0 ∧ u2 = 0 := by
  obtain ⟨⟨p0, q0⟩, ⟨p0', q0'⟩⟩ := u0
  obtain ⟨⟨p1, q1⟩, ⟨p1', q1'⟩⟩ := u1
  obtain ⟨⟨p2, q2⟩, ⟨p2', q2'⟩⟩ := u2
  simp only [Hco, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    ite_true, Bool.false_eq_true, ite_false] at *
  omega

private theorem deg_one_surj : Surjective (fun w : HH 1 WM ↦ (hmap 1 sM.i w, hmap 1 sM.j w)) := by
  refine pair_surj 1 0 rfl fun a b c d ↦ (sys_iff 1 0 rfl (by norm_num) a b c d).mpr ?_
  obtain ⟨z, hz⟩ := exists_Dt_one
  choose t ht using fun j ↦ (hmap_zero_bijective (kh (eps j))).2 (d j)
  choose q hq using exists_Hco
  obtain ⟨p0, q0, p0', q0', p1, q1, p1', q1', p2, q2, p2', q2', e1, e2, e3, e4, e5, e6, e7, e8, e9,
    e10, e11, e12⟩ := int_one_surj (co a).1.1 (co a).1.2 (co a).2.1 (co a).2.2 (z (b 0)) (z (b 1))
      (q _ (c 0)).1 (q _ (c 0)).2 (q _ (c 1)).1 (q _ (c 1)).2 (q _ (c 2)).1 (q _ (c 2)).2
      (z (t 0)) (z (t 1)) (z (t 2))
  obtain ⟨s0, h0⟩ := co_bijective.2 ((p0, q0), (p0', q0'))
  obtain ⟨s1, h1⟩ := co_bijective.2 ((p1, q1), (p1', q1'))
  obtain ⟨s2, h2⟩ := co_bijective.2 ((p2, q2), (p2', q2'))
  have l0 : lam (taC 0) s0 = p0 := (lam_comp AsphericalHomologySphere.p1 cpin s0).symm.trans
    (congrArg (fun v ↦ v.1.1) h0)
  have l1 : lam (taC 1) s1 = 0 := by
    have : taC 1 = ContinuousMap.const Sg 0 := rfl
    rw [this]; change eC (hmap 1 _ _) = 0; rw [hmap_const 1 one_ne_zero, map_zero]
  have l2 : lam (taC 2) s2 = q2 := (lam_comp AsphericalHomologySphere.p2 cpin s2).symm.trans
    (congrArg (fun v ↦ v.1.2) h2)
  refine ⟨![s0, s1, s2], t, ?_, ?_, ?_, ht⟩
  · apply co_bijective.1
    rw [sum3]; change co (s0 + s1 + s2) = co a
    rw [co_add, co_add, h0, h1, h2]
    exact Prod.ext (Prod.ext e1 e2) (Prod.ext e3 e4)
  · rw [forall2]
    constructor
    · apply z.injective
      rw [nn_sum0 (fun j ↦ t j + Dt 1 0 rfl j (![s0, s1, s2] j))]
      simp only [map_add, hz]
      change z (t 0) + lam (taC 0) s0 + (z (t 2) + lam (taC 2) s2) = z (b 0)
      rw [l0, l2]; exact e5
    · apply z.injective
      rw [nn_sum1 (fun j ↦ t j + Dt 1 0 rfl j (![s0, s1, s2] j))]
      simp only [map_add, hz]
      change z (t 1) + lam (taC 1) s1 + (z (t 2) + lam (taC 2) s2) = z (b 1)
      rw [l1, l2, add_zero]; exact e6
  · rw [forall3]
    refine ⟨?_, ?_, ?_⟩
    · apply (hq (eps 0)).1.1; refine ((hq (eps 0)).2.2 s0).trans ?_
      rw [h0]; exact Prod.ext e7 e8
    · apply (hq (eps 1)).1.1; refine ((hq (eps 1)).2.2 s1).trans ?_
      rw [h1]; exact Prod.ext e9 e10
    · apply (hq (eps 2)).1.1; refine ((hq (eps 2)).2.2 s2).trans ?_
      rw [h2]; exact Prod.ext e11 e12

private theorem deg_one_inj : Injective (fun w : HH 1 WM ↦ (hmap 1 sM.i w, hmap 1 sM.j w)) := by
  refine pair_inj 1 0 rfl (sys_zero 1 0 rfl (by norm_num) fun s t h1 h2 h3 h4 ↦ ?_)
  obtain ⟨z, hz⟩ := exists_Dt_one
  choose q hq using exists_Hco
  have ht : t = 0 := funext fun j ↦ (hmap_zero_bijective (kh (eps j))).1 (by rw [h4 j]; simp)
  subst ht
  refine ⟨?_, rfl⟩
  have k0 := congrArg co h1
  rw [sum3, co_add, co_add, co_zero] at k0
  have l0 : lam (taC 0) (s 0) = (co (s 0)).1.1 := (lam_comp p1 cpin (s 0)).symm
  have l1 : lam (taC 1) (s 1) = 0 := by
    have : taC 1 = ContinuousMap.const Sg 0 := rfl
    rw [this]; change eC (hmap 1 _ _) = 0; rw [hmap_const 1 one_ne_zero, map_zero]
  have l2 : lam (taC 2) (s 2) = (co (s 2)).1.2 := (lam_comp p2 cpin (s 2)).symm
  have m0 := congrArg z (h2 0)
  have m1 := congrArg z (h2 1)
  rw [nn_sum0 (fun j ↦ (0 : Fin 3 → HH 0 Sg) j + Dt 1 0 rfl j (s j))] at m0
  rw [nn_sum1 (fun j ↦ (0 : Fin 3 → HH 0 Sg) j + Dt 1 0 rfl j (s j))] at m1
  simp only [Pi.zero_apply, zero_add, map_add, hz, map_zero, l0, l1, l2] at m0 m1
  have n (j : Fin 3) : Hco (eps j) (co (s j)) = 0 := by
    rw [← (hq (eps j)).2.2, h3 j]; exact (hq (eps j)).2.1
  have n0 := n 0; have n1 := n 1; have n2 := n 2
  have ee0 : eps 0 = false := by decide
  have ee1 : eps 1 = true := by decide
  have ee2 : eps 2 = false := by decide
  rw [ee0] at n0; rw [ee1] at n1; rw [ee2] at n2
  have fin (j : Fin 3) (h : co (s j) = 0) : s j = 0 := co_bijective.1 (h.trans co_zero.symm)
  obtain ⟨r0, r1, r2⟩ := int_one_inj _ _ _ k0 m0 m1 n0 n1 n2
  funext j
  fin_cases j
  · exact fin 0 r0
  · exact fin 1 r1
  · exact fin 2 r2

/-! ### degree two -/

/-- the integer system in degree two -/
private theorem int_two_surj (σ σ' : ℤ) (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (a : ℤ) (b0 b1 : (ℤ × ℤ) × (ℤ × ℤ)) (c0 c1 c2 : ℤ × ℤ) :
    ∃ (m0 m1 m2 : ℤ) (u0 u1 u2 : (ℤ × ℤ) × (ℤ × ℤ)), m0 + m1 + m2 = a ∧
      (u0 + ((0, σ * m0), 0)) + (u2 + ((σ' * m2, 0), 0)) = b0 ∧
      u1 + (u2 + ((σ' * m2, 0), 0)) = b1 ∧
      Hco false u0 = c0 ∧ Hco true u1 = c1 ∧ Hco false u2 = c2 := by
  obtain ⟨⟨b01, b02⟩, ⟨b03, b04⟩⟩ := b0
  obtain ⟨⟨b11, b12⟩, ⟨b13, b14⟩⟩ := b1
  obtain ⟨c0x, c0y⟩ := c0
  obtain ⟨c1x, c1y⟩ := c1
  obtain ⟨c2x, c2y⟩ := c2
  let m2 := σ' * (b01 - (c0x + c2x - b03))
  let m0 := σ * (b02 - (c0y + c2y - b04))
  have hm2 : σ' * m2 = b01 - (c0x + c2x - b03) := by
    rcases hσ' with rfl | rfl <;> simp only [m2] <;> ring
  have hm0 : σ * m0 = b02 - (c0y + c2y - b04) := by
    rcases hσ with rfl | rfl <;> simp only [m0] <;> ring
  let A := b11 - σ' * m2
  let p2 := c1y - b12 - b13 + c2x - b14 + c2y
  let q2 := A - b14 + c2y - c1x - p2
  refine ⟨m0, a - m0 - m2, m2,
    ((c0x + c2x - b03 - p2, c0y + c2y - b04 - q2),
      (c0x - (c0x + c2x - b03 - p2), c0y - (c0y + c2y - b04 - q2))),
    ((A - p2, b12 - q2), (b13 - c2x + p2, b14 - c2y + q2)),
    ((p2, q2), (c2x - p2, c2y - q2)), by ring, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [Hco, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, hm0, hm2,
    ite_true, A, p2, q2, Bool.false_eq_true, ite_false] <;>
  (repeat' apply And.intro) <;> ring

private theorem int_two_inj (σ σ' : ℤ) (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (m0 m1 m2 : ℤ) (u0 u1 u2 : (ℤ × ℤ) × (ℤ × ℤ)) (h1 : m0 + m1 + m2 = 0)
    (h2 : (u0 + ((0, σ * m0), 0)) + (u2 + ((σ' * m2, 0), 0)) = 0)
    (h3 : u1 + (u2 + ((σ' * m2, 0), 0)) = 0)
    (h4 : Hco false u0 = 0) (h5 : Hco true u1 = 0) (h6 : Hco false u2 = 0) :
    (m0 = 0 ∧ m1 = 0 ∧ m2 = 0) ∧ u0 = 0 ∧ u1 = 0 ∧ u2 = 0 := by
  obtain ⟨⟨p0, q0⟩, ⟨p0', q0'⟩⟩ := u0
  obtain ⟨⟨p1, q1⟩, ⟨p1', q1'⟩⟩ := u1
  obtain ⟨⟨p2, q2⟩, ⟨p2', q2'⟩⟩ := u2
  simp only [Hco, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    ite_true, Bool.false_eq_true, ite_false] at *
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> omega

private theorem deg_two_surj : Surjective (fun w : HH 2 WM ↦ (hmap 2 sM.i w, hmap 2 sM.j w)) := by
  refine pair_surj 2 1 rfl fun a b c d ↦ (sys_iff 2 1 rfl (by norm_num) a b c d).mpr ?_
  obtain ⟨z, σ, σ', hσ, hσ', hz⟩ := exists_Dt_two
  choose q hq using exists_Hco
  obtain ⟨m0, m1, m2, u0, u1, u2, e1, e2, e3, e4, e5, e6⟩ := int_two_surj σ σ' hσ hσ' (z a)
    (co (b 0)) (co (b 1)) (q _ (d 0)) (q _ (d 1)) (q _ (d 2))
  obtain ⟨t0, h0⟩ := co_bijective.2 u0
  obtain ⟨t1, h1⟩ := co_bijective.2 u1
  obtain ⟨t2, h2⟩ := co_bijective.2 u2
  refine ⟨![z.symm m0, z.symm m1, z.symm m2], ![t0, t1, t2], ?_, ?_, ?_, ?_⟩
  · apply z.injective
    rw [sum3]; change z (z.symm m0 + z.symm m1 + z.symm m2) = z a
    rw [map_add, map_add]; simpa using e1
  · rw [forall2]
    constructor
    · apply co_bijective.1
      rw [nn_sum0 (fun j ↦ (![t0, t1, t2] j) + Dt 2 1 rfl j (![z.symm m0, z.symm m1, z.symm m2] j))]
      change co (t0 + Dt 2 1 rfl 0 (z.symm m0) + (t2 + Dt 2 1 rfl 2 (z.symm m2))) = co (b 0)
      rw [co_add, co_add, co_add, (hz _).1, (hz _).2.2, h0, h2]; simpa using e2
    · apply co_bijective.1
      rw [nn_sum1 (fun j ↦ (![t0, t1, t2] j) + Dt 2 1 rfl j (![z.symm m0, z.symm m1, z.symm m2] j))]
      change co (t1 + Dt 2 1 rfl 1 (z.symm m1) + (t2 + Dt 2 1 rfl 2 (z.symm m2))) = co (b 1)
      rw [co_add, co_add, co_add, (hz _).2.1, (hz _).2.2, h1, h2, co_zero, add_zero]
      simpa using e3
  · intro j
    have := HH_H_high (eps j) 2 le_rfl
    exact Subsingleton.elim _ _
  · rw [forall3]
    refine ⟨?_, ?_, ?_⟩
    · apply (hq (eps 0)).1.1; refine ((hq (eps 0)).2.2 t0).trans ?_
      rw [h0]; exact e4
    · apply (hq (eps 1)).1.1; refine ((hq (eps 1)).2.2 t1).trans ?_
      rw [h1]; exact e5
    · apply (hq (eps 2)).1.1; refine ((hq (eps 2)).2.2 t2).trans ?_
      rw [h2]; exact e6

private theorem deg_two_inj : Injective (fun w : HH 2 WM ↦ (hmap 2 sM.i w, hmap 2 sM.j w)) := by
  refine pair_inj 2 1 rfl (sys_zero 2 1 rfl (by norm_num) fun s t h1 h2 h3 h4 ↦ ?_)
  obtain ⟨z, σ, σ', hσ, hσ', hz⟩ := exists_Dt_two
  choose q hq using exists_Hco
  have k0 := congrArg z h1
  rw [sum3, map_add, map_add, map_zero] at k0
  have m0 := congrArg co (h2 0)
  have m1 := congrArg co (h2 1)
  rw [nn_sum0 (fun j ↦ t j + Dt 2 1 rfl j (s j)), co_add, co_add, co_add, (hz _).1,
    (hz _).2.2] at m0
  rw [nn_sum1 (fun j ↦ t j + Dt 2 1 rfl j (s j)), co_add, co_add, co_add, (hz _).2.1, (hz _).2.2,
    co_zero, add_zero] at m1
  have n (j : Fin 3) : Hco (eps j) (co (t j)) = 0 := by
    rw [← (hq (eps j)).2.2, h4 j]; exact (hq (eps j)).2.1
  obtain ⟨⟨r0, r1, r2⟩, v0, v1, v2⟩ := int_two_inj σ σ' hσ hσ' _ _ _ _ _ _ k0
    (m0.trans co_zero) m1 (n 0) (n 1) (n 2)
  have fin (j : Fin 3) (h : co (t j) = 0) : t j = 0 := co_bijective.1 (h.trans co_zero.symm)
  have fin' (j : Fin 3) (h : z (s j) = 0) : s j = 0 := z.injective (h.trans (map_zero _).symm)
  constructor
  · funext j
    fin_cases j
    · exact fin' 0 r0
    · exact fin' 1 r1
    · exact fin' 2 r2
  · funext j
    fin_cases j
    · exact fin 0 v0
    · exact fin 1 v1
    · exact fin 2 v2

/-! ### degree three -/

private theorem Sg3 : Subsingleton (HH 3 Sg) := HH_Sg_high 3 le_rfl

/-- the shear acts on `H₃ (Σ × S¹) ≅ H₂ Σ` by an automorphism -/
private theorem shear_unit (j : Fin 3) : ∃ e : HH 3 (Sg × S1) ≃ₗ[ℤ] HH 2 Sg,
    ∀ x, e x = sl Sg 3 2 rfl (hmap 3 (shear (taC j)) x) := by
  have := Sg3
  have b : Bijective (sl Sg 3 2 rfl) := by
    have h := sl_bijective Sg 3 2 rfl
    refine ⟨fun x y e ↦ h.1 (Prod.ext (Subsingleton.elim _ _) e), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := h.2 (0, y); exact ⟨x, congrArg Prod.snd hx⟩
  have b' : Bijective (hmap 3 (shear (taC j))) := by
    refine hmap_bijective 3 _ (shear (-(taC j))) ?_ ?_
    · have : (shear (-(taC j))).comp (shear (taC j)) = ContinuousMap.id _ :=
        ContinuousMap.ext fun p ↦ Prod.ext rfl (by simp [shear])
      rw [this]
    · have : (shear (taC j)).comp (shear (-(taC j))) = ContinuousMap.id _ :=
        ContinuousMap.ext fun p ↦ Prod.ext rfl (by simp [shear])
      rw [this]
  exact ⟨LinearEquiv.ofBijective ((sl Sg 3 2 rfl).comp (hmap 3 (shear (taC j)))) (b.comp b'),
    fun x ↦ rfl⟩

private theorem deg_three_surj : Surjective (fun w : HH 3 WM ↦ (hmap 3 sM.i w, hmap 3 sM.j w)) := by
  refine pair_surj 3 2 rfl fun a b c d ↦ ?_
  choose e he using shear_unit
  have := Sg3
  have h2 := fun ε ↦ HH_H_high ε 2 le_rfl
  have h3 := fun ε ↦ HH_H_high ε 3 (by norm_num)
  refine ⟨![(e 0).symm (b 0), (e 1).symm (b 1), 0], Subsingleton.elim _ _, ?_,
    fun j ↦ Subsingleton.elim _ _, fun j ↦ Subsingleton.elim _ _⟩
  rw [forall2]
  constructor
  · rw [nn_sum0 (fun j ↦ sl Sg 3 2 rfl (hmap 3 (shear (taC j)) _))]
    rw [← he, ← he]; change e 0 ((e 0).symm (b 0)) + e 2 0 = b 0; simp
  · rw [nn_sum1 (fun j ↦ sl Sg 3 2 rfl (hmap 3 (shear (taC j)) _))]
    rw [← he, ← he]; change e 1 ((e 1).symm (b 1)) + e 2 0 = b 1; simp

/-- the kernel in degree three is one copy of the integers -/
private theorem deg_three_ker : ∃ f : ℤ →ₗ[ℤ] HH 3 WM, Injective f ∧
    ∀ w, (hmap 3 sM.i w = 0 ∧ hmap 3 sM.j w = 0) ↔ w ∈ LinearMap.range f := by
  choose e he using shear_unit
  have := Sg3
  have h2 := fun ε ↦ HH_H_high ε 2 le_rfl
  have h3 := fun ε ↦ HH_H_high ε 3 (by norm_num)
  obtain ⟨z, -⟩ := exists_Dt_two
  let g (k : ℤ) : Fin 3 → HH 3 (Sg × S1) :=
    ![(e 0).symm (-(z.symm k)), (e 1).symm (-(z.symm k)), (e 2).symm (z.symm k)]
  have gadd (k l : ℤ) : g (k + l) = g k + g l := by
    funext j
    fin_cases j
    · change (e 0).symm _ = (e 0).symm _ + (e 0).symm _
      rw [← map_add, map_add z.symm, neg_add]
    · change (e 1).symm _ = (e 1).symm _ + (e 1).symm _
      rw [← map_add, map_add z.symm, neg_add]
    · change (e 2).symm _ = (e 2).symm _ + (e 2).symm _
      rw [← map_add, map_add z.symm]
  have wadd (x y : Fin 3 → HH 3 (Sg × S1)) : wW 3 (x + y) = wW 3 x + wW 3 y := by
    simp [wW, Finset.sum_add_distrib]
  let f0 : ℤ →+ HH 3 WM := AddMonoidHom.mk' (fun k ↦ wW 3 (g k)) fun k l ↦ by
    change wW 3 (g (k + l)) = _; rw [gadd, wadd]
  let f1 : ℤ →ₗ[ℤ] HH 3 WM := ⟨⟨f0, f0.map_add⟩, fun r k ↦
    (map_zsmul f0 r k).trans (int_smul_eq_zsmul _ r _).symm⟩
  refine ⟨f1, ?_, fun w ↦ ?_⟩
  · intro k l h
    have h1 : g k = g l := (wW_bijective 3).1 h
    have h2 : (e 2).symm (z.symm k) = (e 2).symm (z.symm l) := congrFun h1 2
    exact z.symm.injective ((e 2).symm.injective h2)
  obtain ⟨x, rfl⟩ := (wW_bijective 3).2 w
  rw [ker_iff 3 2 rfl]
  have hb (x : Fin 3 → HH 3 (Sg × S1)) : Sys 3 2 rfl x 0 0 0 0 ↔
      e 0 (x 0) + e 2 (x 2) = 0 ∧ e 1 (x 1) + e 2 (x 2) = 0 := by
    constructor
    · intro hx
      have h0 := hx.hb 0; have h1 := hx.hb 1
      rw [nn_sum0 (fun j ↦ sl Sg 3 2 rfl (hmap 3 (shear (taC j)) _)), ← he, ← he] at h0
      rw [nn_sum1 (fun j ↦ sl Sg 3 2 rfl (hmap 3 (shear (taC j)) _)), ← he, ← he] at h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      refine ⟨Subsingleton.elim _ _, ?_, fun j ↦ Subsingleton.elim _ _,
        fun j ↦ Subsingleton.elim _ _⟩
      rw [forall2, nn_sum0 (fun j ↦ sl Sg 3 2 rfl (hmap 3 (shear (taC j)) _)),
        nn_sum1 (fun j ↦ sl Sg 3 2 rfl (hmap 3 (shear (taC j)) _)), ← he, ← he, ← he]
      exact ⟨h0, h1⟩
  rw [hb]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨z (e 2 (x 2)), ?_⟩
    change wW 3 (g _) = wW 3 x
    congr 1; funext j
    fin_cases j
    · change (e 0).symm (-(z.symm (z _))) = x 0
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
      exact (eq_neg_of_add_eq_zero_left h0).symm
    · change (e 1).symm (-(z.symm (z _))) = x 1
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
      exact (eq_neg_of_add_eq_zero_left h1).symm
    · change (e 2).symm (z.symm (z _)) = x 2
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  · rintro ⟨k, hk⟩
    obtain rfl : g k = x := (wW_bijective 3).1 hk
    change e 0 ((e 0).symm _) + e 2 ((e 2).symm _) = 0 ∧ e 1 ((e 1).symm _) + e 2 ((e 2).symm _) = 0
    simp

/-! ### conclusion -/

private theorem deg_zero_inj : Injective (fun w : HH 0 WM ↦ (hmap 0 sM.i w, hmap 0 sM.j w)) := by
  intro w w' h
  obtain ⟨x, rfl⟩ := (wW_bijective 0).2 w
  obtain ⟨y, rfl⟩ := (wW_bijective 0).2 w'
  have h2 : hmap 0 sM.j (wW 0 x) = hmap 0 sM.j (wW 0 y) := congrArg Prod.snd h
  rw [j_wW, j_wW] at h2
  have h3 := (HH_sigma (fun j : Fin 3 ↦ H (eps j) × S1) 0).1 h2
  have : PathConnectedSpace S1 := inferInstance
  congr 1; funext j
  exact (hmap_zero_bijective (xS (kh (eps j)))).1 (congrFun h3 j)

private theorem high_W (m : ℤ) (hm : 4 ≤ m) : Subsingleton (HH m WM) := by
  have h1 := HH_Sg_high m (by omega)
  have h2 := HH_Sg_high (m - 1) (by omega)
  have h3 : Subsingleton (HH m (Sg × S1)) := (sl_bijective Sg m (m - 1) (by omega)).1.subsingleton
  exact (wW_bijective m).2.subsingleton

private theorem high_U (m : ℤ) (hm : 4 ≤ m) : Subsingleton (HH m (Sg × P)) := by
  have h1 := HH_Sg_high m (by omega)
  have h2 := HH_Sg_high (m - 1) (by omega)
  exact (pants_bijective Sg m (m - 1) (by omega)).1.subsingleton

private theorem high_V (m : ℤ) (hm : 4 ≤ m) : Subsingleton (HH m VM) := by
  have h (j : Fin 3) : Subsingleton (HH m (H (eps j) × S1)) := by
    have h1 := HH_H_high (eps j) m (by omega)
    have h2 := HH_H_high (eps j) (m - 1) (by omega)
    exact (sl_bijective (H (eps j)) m (m - 1) (by omega)).1.subsingleton
  exact (HH_sigma (fun j : Fin 3 ↦ H (eps j) × S1) m).2.subsingleton

/-- vanishing from surjectivity in degree `m` and injectivity in degree `m-1` -/
private theorem mv_vanish (m n : ℤ) (h : n + 1 = m)
    (hs : Surjective (fun w : HH m WM ↦ (hmap m sM.i w, hmap m sM.j w)))
    (hi : Injective (fun w : HH n WM ↦ (hmap n sM.i w, hmap n sM.j w))) :
    Subsingleton (HH m M) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have h1 : sM.bdy m n h x = 0 := by
    apply hi
    exact ((sM.exact₃ m n h _).mpr ⟨x, rfl⟩).trans
      (Prod.ext (map_zero _).symm (map_zero _).symm)
  obtain ⟨p, rfl⟩ := (sM.exact₂ m n h x).mp h1
  exact (sM.exact₁ m p).mpr (hs p)

private theorem HH_M_zero (n : ℤ) (h0 : n ≠ 0) (h4 : n ≠ 4) : Subsingleton (HH n M) := by
  rcases lt_or_ge n 0 with h | h
  · exact HH_neg n h M
  rcases lt_or_ge n 5 with h' | h'
  · have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact mv_vanish 1 0 rfl deg_one_surj deg_zero_inj
    · exact mv_vanish 2 1 rfl deg_two_surj deg_one_inj
    · exact mv_vanish 3 2 rfl deg_three_surj deg_two_inj
  · have h1 := high_U n (by omega)
    have h2 := high_V n (by omega)
    have h3 := high_W (n - 1) (by omega)
    exact mv_vanish n (n - 1) (by omega) (fun p ↦ ⟨0, Subsingleton.elim _ _⟩)
      (fun a b _ ↦ Subsingleton.elim _ _)

private theorem HH_M_four : Nonempty (HH 4 M ≃ₗ[ℤ] ℤ) := by
  obtain ⟨f, hf, hr⟩ := deg_three_ker
  have h1 := high_U 4 le_rfl
  have h2 := high_V 4 le_rfl
  have hi : Injective (sM.bdy 4 3 rfl) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨p, rfl⟩ := (sM.exact₂ 4 3 rfl x).mp hx
    rw [Subsingleton.elim p 0]; simp
  have hk : LinearMap.range (sM.bdy 4 3 rfl) = LinearMap.range f := by
    ext w
    rw [← hr]
    have := sM.exact₃ 4 3 rfl w
    rw [LinearMap.mem_range]
    refine Iff.trans (Iff.symm this) ?_
    exact Prod.ext_iff
  exact ⟨((LinearEquiv.ofInjective _ hi).trans (LinearEquiv.ofEq _ _ hk)).trans
    (LinearEquiv.ofInjective f hf).symm⟩

end MathlibExt.Topology.AsphericalHomologySphere

end

/-! Homology of the round four-sphere. -/
noncomputable section
open CategoryTheory AlgebraicTopology Topology Set Function
open scoped MonoidalCategory
namespace MathlibExt.Topology.AsphericalHomologySphere

/-- the round four-sphere -/
private abbrev S4 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

private def s4Homeo : S4 ≃ₜ ↥(TopCat.of Unit ⊗ TopCat.sphere.{0} 4) :=
  (Homeomorph.ulift.symm : S4 ≃ₜ ↥(TopCat.sphere.{0} 4)).trans
    (Homeomorph.punitProd ↥(TopCat.sphere.{0} 4)).symm

private def s4Iso (n : ℤ) : HH n S4 ≅ (HH n Unit ⊞ HH (n - ((4 : ℕ) : ℤ)) Unit : ModuleCat.{0} ℤ) :=
  (Th.H n).mapIso (TopCat.isoOfHomeo (X := TopCat.of S4) s4Homeo) ≪≫
    (SphereProduct.splitting Th 4 n).app (TopCat.of Unit)

private theorem isZero_unit (n : ℤ) (h : n ≠ 0) : Limits.IsZero (HH n Unit) := by
  have := HH_contractible n h Unit
  exact ModuleCat.isZero_of_subsingleton _

private theorem HH_S4_zero (n : ℤ) (h0 : n ≠ 0) (h4 : n ≠ 4) :
    Subsingleton (HH n (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) := by
  refine ModuleCat.subsingleton_of_isZero (Limits.IsZero.of_iso ?_ (s4Iso n))
  exact (Limits.biprod_isZero_iff _ _).mpr ⟨isZero_unit n h0, isZero_unit _ (by push_cast; omega)⟩

private theorem HH_S4_four : Nonempty
    (HH 4 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ≃ₗ[ℤ] ℤ) := by
  have e : (HH 4 Unit ⊞ HH (4 - ((4 : ℕ) : ℤ)) Unit : ModuleCat.{0} ℤ) ≅ HH 0 Unit :=
    (Limits.isoZeroBiprod (isZero_unit 4 (by norm_num))).symm
  exact ⟨(s4Iso 4 ≪≫ e).toLinearEquiv.trans (HH_zero_iso Unit).some⟩

end MathlibExt.Topology.AsphericalHomologySphere

end

@[expose] public section

namespace MathlibExt.Topology.AsphericalHomologySphereWanted
namespace Topology

open CategoryTheory AlgebraicTopology
open Metric (sphere)

set_option linter.dupNamespace false in
/-- **Closed topological 4-manifold.** A closed topological 4-manifold is a nonempty, compact,
connected, Hausdorff, second-countable topological space $M$ together with an atlas of charts
covering $M$, each a homeomorphism from an open subset of $M$ onto an open subset of
$\mathbb{R}^4$ (charts are modelled on all of $\mathbb{R}^4$, not on a half-space, so $M$ has no
boundary).

No smoothness or compatibility between charts is required, so this is a topological, not
necessarily smooth, manifold. -/
structure Closed4Manifold where
  /-- The underlying point set. -/
  carrier : Type
  [topology : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin 4)) carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  /-- The carrier is nonempty: a closed manifold has points. -/
  [nonempty : Nonempty carrier]

attribute [instance] Closed4Manifold.topology Closed4Manifold.t2
  Closed4Manifold.secondCountable Closed4Manifold.charted Closed4Manifold.compact
  Closed4Manifold.connected Closed4Manifold.nonempty

set_option linter.dupNamespace false in
/-- **Integral singular homology as a $\mathbb{Z}$-module.** For a natural number $k$ and a
topological space $X$, $H_k(X; \mathbb{Z})$ is the $k$-th singular homology of $X$ with
coefficients in $\mathbb{Z}$, viewed as a $\mathbb{Z}$-module. -/
noncomputable def intHomology (k : ℕ) (X : TopCat) : ModuleCat ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj X

set_option linter.dupNamespace false in
/-- **Aspherical closed 4-manifold.** A closed topological 4-manifold $M$ is aspherical if for
every $k \ge 2$ and every point $x \in M$ the homotopy group $\pi_k(M, x)$ is trivial. -/
def Closed4Manifold.IsAspherical (M : Closed4Manifold) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ x : M.carrier, Subsingleton (HomotopyGroup (Fin k) M.carrier x)

set_option linter.dupNamespace false in
/-- **Integer homology 4-sphere.** A closed topological 4-manifold $M$ is an integer homology
4-sphere if for every $k \ge 0$ the integral singular homology $H_k(M; \mathbb{Z})$ is isomorphic,
as a $\mathbb{Z}$-module, to $H_k(S^4; \mathbb{Z})$, where $S^4$ is the unit sphere in
$\mathbb{R}^5$. -/
def Closed4Manifold.IsIntegerHomologySphere (M : Closed4Manifold) : Prop :=
  ∀ k : ℕ, Nonempty (intHomology k (TopCat.of M.carrier) ≅
    intHomology k (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)))

open AsphericalHomologySphere

/-- `intHomology` agrees with the integer-graded homology groups `HH` used in the proof. -/
private theorem toInt (k : ℕ) (X : Type) [TopologicalSpace X] :
    Nonempty (intHomology k (TopCat.of X) ≅ HH (k : ℤ) X) :=
  ⟨((singularHomologyNatToIntIso (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) k).app (TopCat.of X)).symm⟩

private theorem pathConnected_S4 :
    PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

set_option linter.dupNamespace false in
/-- **Existence of an aspherical integer homology 4-sphere.** There is a closed connected
topological 4-manifold $M$ that is aspherical, meaning that for every $k \ge 2$ and every point
$x \in M$ the homotopy group $\pi_k(M, x)$ is trivial, and that is an integer homology 4-sphere,
meaning that for every $k \ge 0$ the integral singular homology $H_k(M; \mathbb{Z})$ is isomorphic
to $H_k(S^4; \mathbb{Z})$, where $S^4$ is the unit sphere in $\mathbb{R}^5$.

Source: J. G. Ratcliffe and S. T. Tschantz, *Some examples of aspherical 4-manifolds that are
homology 4-spheres*, arXiv:math/0312436 (2003), solving [Kir97, Problem 4.17]. Earlier, F. Luo
constructed an aspherical rational homology 4-sphere (1988). Via leanprover/lean-eval@38361be,
problem `aspherical_integer_homology_four_sphere`. -/
theorem aspherical_integer_homology_four_sphere :
    ∃ M : Closed4Manifold, M.IsAspherical ∧ M.IsIntegerHomologySphere := by
  obtain ⟨hch⟩ := mfd_M
  have hl := mfd_M.locPath
  have hs := mfd_M.semi
  have : ConnectedSpace AsphericalHomologySphere.M := inferInstance
  refine ⟨⟨AsphericalHomologySphere.M⟩,
    fun k hk x ↦ asph_M.subsingleton_homotopyGroup k hk x, fun k ↦ ?_⟩
  have key : Nonempty (HH (k : ℤ) AsphericalHomologySphere.M ≃ₗ[ℤ]
      HH (k : ℤ) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) := by
    have := pathConnected_S4
    rcases eq_or_ne (k : ℤ) 0 with h | h
    · rw [h]
      exact ⟨(HH_zero_iso AsphericalHomologySphere.M).some.trans (HH_zero_iso _).some.symm⟩
    rcases eq_or_ne (k : ℤ) 4 with h' | h'
    · rw [h']
      exact ⟨HH_M_four.some.trans HH_S4_four.some.symm⟩
    have := HH_M_zero k h h'
    have := HH_S4_zero k h h'
    exact ⟨LinearEquiv.ofBijective 0
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩
  obtain ⟨e⟩ := key
  obtain ⟨a⟩ := toInt k AsphericalHomologySphere.M
  obtain ⟨b⟩ := toInt k (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
  exact ⟨a ≪≫ e.toModuleIso ≪≫ b.symm⟩

end Topology

end MathlibExt.Topology.AsphericalHomologySphereWanted
