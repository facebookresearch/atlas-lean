/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Star
public import Mathlib.Topology.Homotopy.HomotopyGroup


/-!
# Maps of homotopy groups and trivial homotopy groups

This file makes the homotopy groups `HomotopyGroup N X x` of Mathlib functorial and shows that
those of star-convex sets vanish.

* `GenLoop.mapOfEq` and `HomotopyGroup.mapOfEq`: postcomposition with a continuous map
  `f : C(X, Y)` sending `x` to `y`, from `Ω^ N X x` to `Ω^ N Y y` and from `HomotopyGroup N X x`
  to `HomotopyGroup N Y y`, with `HomotopyGroup.mapOfEq_id` and `HomotopyGroup.mapOfEq_comp`.
  When `N` is nonempty, `HomotopyGroup.mapOfEqMonoidHom` is the corresponding group homomorphism.
  The names follow `FundamentalGroup.mapOfEq`, which also takes the equation `f x = y`.
* `Homeomorph.homotopyGroupEquiv` and `Homeomorph.homotopyGroupMulEquiv`: a homeomorphism
  `e : X ≃ₜ Y` induces a bijection, and for nonempty `N` a group isomorphism,
  `HomotopyGroup N X x ≃ HomotopyGroup N Y (e x)`. In particular, triviality of homotopy groups is
  invariant under homeomorphisms (`Homeomorph.subsingleton_homotopyGroup_iff`).
* `StarConvex.subsingleton_homotopyGroup`: every homotopy group of a set `s` in a real topological
  vector space, based at a point `x` about which `s` is star-convex, is trivial, by the homotopy
  `(t, u) ↦ t • x + (1 - t) • p u`. Consequently, all homotopy groups of convex sets
  (`Convex.subsingleton_homotopyGroup`) and of real topological vector spaces, in particular of
  real normed spaces (`subsingleton_homotopyGroup_of_module`), are trivial.
* All homotopy groups of a subsingleton space are trivial.

That all homotopy groups of an arbitrary contractible space vanish is not proved here.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1 (homotopy groups
  and the maps induced by continuous maps).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open scoped Topology Topology.Homotopy unitInterval

noncomputable section

variable {N X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

namespace GenLoop

/-- The generalized loop `f ∘ p` at `y`, for a generalized loop `p` at `x` and a continuous map
`f` with `f x = y`. -/
def mapOfEq (f : C(X, Y)) (h : f x = y) (p : Ω^ N X x) : Ω^ N Y y :=
  ⟨f.comp p, fun t ht ↦ by simp [GenLoop.boundary p t ht, h]⟩

@[simp]
theorem mapOfEq_apply (f : C(X, Y)) (h : f x = y) (p : Ω^ N X x) (t : I^N) :
    mapOfEq f h p t = f (p t) :=
  rfl

/-- Composing with a continuous map preserves homotopy relative to the boundary of the cube. -/
theorem Homotopic.mapOfEq {p q : Ω^ N X x} (hpq : Homotopic p q) (f : C(X, Y)) (h : f x = y) :
    Homotopic (GenLoop.mapOfEq f h p) (GenLoop.mapOfEq f h q) :=
  Nonempty.map (fun H ↦ ContinuousMap.HomotopyRel.compContinuousMap H f) hpq

/-- Composing with a continuous map commutes with concatenation along the `i`th coordinate. -/
theorem mapOfEq_transAt [DecidableEq N] (f : C(X, Y)) (h : f x = y) (i : N) (p q : Ω^ N X x) :
    mapOfEq f h (transAt i p q) = transAt i (mapOfEq f h p) (mapOfEq f h q) := by
  ext t
  simp only [mapOfEq_apply, transAt, coe_copy]
  split_ifs <;> rfl

end GenLoop

namespace HomotopyGroup

open GenLoop

/-- The map of homotopy groups `HomotopyGroup N X x → HomotopyGroup N Y y` induced by a continuous
map `f : X → Y` with `f x = y`. -/
def mapOfEq (f : C(X, Y)) (h : f x = y) : HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.map (GenLoop.mapOfEq f h) fun _ _ hpq ↦ hpq.mapOfEq f h

@[simp]
theorem mapOfEq_mk (f : C(X, Y)) (h : f x = y) (p : Ω^ N X x) :
    mapOfEq f h (⟦p⟧ : HomotopyGroup N X x) = ⟦GenLoop.mapOfEq f h p⟧ :=
  rfl

@[simp]
theorem mapOfEq_id : mapOfEq (N := N) (ContinuousMap.id X) (x := x) rfl = id := by
  ext q
  induction q using Quotient.inductionOn
  rfl

theorem mapOfEq_comp (g : C(Y, Z)) (f : C(X, Y)) (hg : g y = z) (hf : f x = y) :
    mapOfEq (N := N) (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) =
      mapOfEq g hg ∘ mapOfEq f hf := by
  ext q
  induction q using Quotient.inductionOn
  rfl

variable [DecidableEq N] [Nonempty N]

/-- The group homomorphism `HomotopyGroup N X x →* HomotopyGroup N Y y` induced by a continuous
map `f : X → Y` with `f x = y`, for nonempty `N`. -/
def mapOfEqMonoidHom (f : C(X, Y)) (h : f x = y) :
    HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := mapOfEq f h
  map_one' := by
    rw [one_def, one_def, mapOfEq_mk]
    exact congrArg _ (GenLoop.ext _ _ fun _ ↦ by simp [GenLoop.const_apply, h])
  map_mul' p q := by
    induction p using Quotient.inductionOn with | h p => ?_
    induction q using Quotient.inductionOn with | h q => ?_
    let i := Classical.arbitrary N
    have hX : (show HomotopyGroup N X x from ⟦p⟧) * (show HomotopyGroup N X x from ⟦q⟧) =
        ⟦transAt i q p⟧ := mul_spec
    have hY : (show HomotopyGroup N Y y from ⟦GenLoop.mapOfEq f h p⟧) *
        (show HomotopyGroup N Y y from ⟦GenLoop.mapOfEq f h q⟧) =
        ⟦transAt i (GenLoop.mapOfEq f h q) (GenLoop.mapOfEq f h p)⟧ := mul_spec
    rw [hX, mapOfEq_mk, mapOfEq_mk, mapOfEq_mk, hY, mapOfEq_transAt]

@[simp]
theorem coe_mapOfEqMonoidHom (f : C(X, Y)) (h : f x = y) :
    ⇑(mapOfEqMonoidHom (N := N) f h) = mapOfEq f h :=
  rfl

end HomotopyGroup

namespace Homeomorph

open HomotopyGroup

/-- A homeomorphism `e : X ≃ₜ Y` induces a bijection between the homotopy groups
`HomotopyGroup N X x` and `HomotopyGroup N Y (e x)`. -/
def homotopyGroupEquiv (e : X ≃ₜ Y) (N : Type*) (x : X) :
    HomotopyGroup N X x ≃ HomotopyGroup N Y (e x) where
  toFun := mapOfEq e.toContinuousMap rfl
  invFun := mapOfEq e.symm.toContinuousMap (e.symm_apply_apply x)
  left_inv q := by
    induction q using Quotient.inductionOn with | h p => ?_
    exact congrArg _ (GenLoop.ext _ _ fun t ↦ e.symm_apply_apply (p t))
  right_inv q := by
    induction q using Quotient.inductionOn with | h p => ?_
    exact congrArg _ (GenLoop.ext _ _ fun t ↦ e.apply_symm_apply (p t))

@[simp]
theorem coe_homotopyGroupEquiv (e : X ≃ₜ Y) (N : Type*) (x : X) :
    ⇑(e.homotopyGroupEquiv N x) = mapOfEq e.toContinuousMap rfl :=
  rfl

/-- A homeomorphism `e : X ≃ₜ Y` induces a group isomorphism between the homotopy groups
`HomotopyGroup N X x` and `HomotopyGroup N Y (e x)` for nonempty `N`. -/
def homotopyGroupMulEquiv (e : X ≃ₜ Y) (N : Type*) [DecidableEq N] [Nonempty N] (x : X) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y (e x) where
  __ := e.homotopyGroupEquiv N x
  map_mul' := (mapOfEqMonoidHom (N := N) e.toContinuousMap rfl).map_mul

@[simp]
theorem coe_homotopyGroupMulEquiv (e : X ≃ₜ Y) (N : Type*) [DecidableEq N] [Nonempty N]
    (x : X) : ⇑(e.homotopyGroupMulEquiv N x) = mapOfEq e.toContinuousMap rfl :=
  rfl

/-- The homotopy group `HomotopyGroup N X x` is trivial if and only if `HomotopyGroup N Y (e x)` is
trivial, for a homeomorphism `e : X ≃ₜ Y`. -/
theorem subsingleton_homotopyGroup_iff (e : X ≃ₜ Y) (N : Type*) (x : X) :
    Subsingleton (HomotopyGroup N X x) ↔ Subsingleton (HomotopyGroup N Y (e x)) :=
  (e.homotopyGroupEquiv N x).subsingleton_congr

end Homeomorph

/-! ### Trivial homotopy groups -/

/-- All homotopy groups of a subsingleton space are trivial. -/
instance HomotopyGroup.instSubsingleton [Subsingleton X] :
    Subsingleton (HomotopyGroup N X x) :=
  ⟨fun p q ↦ by
    induction p using Quotient.inductionOn with | h p => ?_
    induction q using Quotient.inductionOn with | h q => ?_
    exact congrArg _ (GenLoop.ext _ _ fun _ ↦ Subsingleton.elim _ _)⟩

section StarConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {s : Set E} {a : E}

/-- Let `s` be a set in a real topological vector space which is star-convex about a point `a` of
`s`. Every homotopy group of `s` based at `a` is trivial. For a generalized loop `p` at `a`, the map
`(t, u) ↦ t • a + (1 - t) • p u` takes values in `s`, equals `a` whenever `u` lies on the boundary
of the cube, and joins `p` (at `t = 0`) to the constant loop (at `t = 1`). -/
theorem StarConvex.subsingleton_homotopyGroup (hs : StarConvex ℝ a s) (ha : a ∈ s) :
    Subsingleton (HomotopyGroup N s ⟨a, ha⟩) := by
  have key (p : Ω^ N s ⟨a, ha⟩) : GenLoop.Homotopic p GenLoop.const := by
    refine ⟨⟨⟨⟨fun z ↦ ⟨z.1.1 • a + (1 - z.1.1) • (p z.2 : E), ?_⟩, ?_⟩, fun t ↦ ?_,
      fun t ↦ ?_⟩, fun t y hy ↦ ?_⟩⟩
    · exact hs (p z.2).2 z.1.2.1 (sub_nonneg.2 z.1.2.2) (add_sub_cancel _ _)
    · fun_prop
    · ext
      simp
    · ext
      simp [GenLoop.const_apply]
    · ext
      simp [GenLoop.boundary p y hy, ← add_smul]
  exact ⟨fun p q ↦ by
    induction p using Quotient.inductionOn with | h p => ?_
    induction q using Quotient.inductionOn with | h q => ?_
    exact Quotient.sound ((key p).trans (key q).symm)⟩

/-- Every homotopy group of a convex set in a real topological vector space is trivial. -/
theorem Convex.subsingleton_homotopyGroup (hs : Convex ℝ s) (x : s) :
    Subsingleton (HomotopyGroup N s x) :=
  (hs.starConvex x.2).subsingleton_homotopyGroup x.2

variable (E) in
/-- Every homotopy group of a real topological vector space, for instance of a real normed space, is
trivial. -/
theorem subsingleton_homotopyGroup_of_module (a : E) : Subsingleton (HomotopyGroup N E a) :=
  have := convex_univ.subsingleton_homotopyGroup (N := N) (⟨a, Set.mem_univ a⟩ : Set.univ)
  ((Homeomorph.Set.univ E).subsingleton_homotopyGroup_iff N _).1 this

end StarConvex
