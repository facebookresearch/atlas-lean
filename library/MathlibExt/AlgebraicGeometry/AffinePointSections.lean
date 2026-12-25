/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.StackVectorBundles
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import MathlibExt.AlgebraicGeometry.FiberedInGroupoids

/-!
# Extending sections from affine stack points

Use all arrows from affine points into a point of a relative stack. Arrows in the total
category are cartesian, so a commuting triangle of tests on the underlying schemes
lifts uniquely.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AlgebraicGeometry.StackVectorBundles

open CategoryTheory CategoryTheory.Limits Opposite
open StackCycleGeometry StackFibreModels StackAffineModules

variable {S : Scheme.{0}} {X : Stack S}

@[expose] public section

/-- For a finitely presented cartesian module on a stack over a small scheme, sections
at a point are families of module elements compatible with restriction along all triangles
of affine tests. -/
@[ext]
structure Sections (M : FPModule X) (t : Total X) where
  val : ∀ (a : AffinePoint X), (a.obj ⟶ t) → M.presheaf.obj (op a)
  natural : ∀ {a b : AffinePoint X} (k : a ⟶ b) (f : b.obj ⟶ t),
    M.presheaf.restrictₛₗ k.op (val b f) = val a (k.hom ≫ f)

namespace Sections

variable {M : FPModule X} {t u v : Total X}

/-- Restrict a section of an `FPModule` on a stack over a small scheme along a total arrow. -/
def res (f : u ⟶ t) (s : Sections M t) : Sections M u where
  val a g := s.val a (g ≫ f)
  natural k g := by rw [s.natural, Category.assoc]

@[simp] theorem res_id (s : Sections M t) : res (𝟙 t) s = s := by
  ext a f
  exact congrArg (s.val a) (Category.comp_id f)

theorem res_comp (f : v ⟶ u) (g : u ⟶ t) (s : Sections M t) :
    res (f ≫ g) s = res f (res g s) := by
  ext a h
  exact congrArg (s.val a) (Category.assoc h f g).symm

/-- For an `FPModule` on a stack over a small scheme and any affine point, evaluation at
the identity identifies sections with the elements of the original module at that point. -/
def eval (M : FPModule X) (a : AffinePoint X) :
    Sections M a.obj ≃ M.presheaf.obj (op a) where
  toFun s := s.val a (𝟙 _)
  invFun m := {
    val b f := M.presheaf.restrictₛₗ (ObjectProperty.homMk (X := b) (Y := a) f).op m
    natural := by
      intro b c k f
      let l : c ⟶ a := ObjectProperty.homMk f
      exact (M.presheaf.map_comp_apply l.op k.op m).symm }
  left_inv s := by
    ext b f
    have h := s.natural (ObjectProperty.homMk (X := b) (Y := a) f) (𝟙 a.obj)
    rwa [Category.comp_id] at h
  right_inv m := by
    change M.presheaf.map (𝟙 (op a)) m = m
    rw [M.presheaf.map_id]
    rfl

theorem eval_res {a b : AffinePoint X} (k : a ⟶ b) (s : Sections M b.obj) :
    eval M a (res k.hom s) = M.presheaf.restrictₛₗ k.op (eval M b s) := by
  change s.val a (𝟙 _ ≫ k.hom) = M.presheaf.restrictₛₗ k.op (s.val b (𝟙 _))
  rw [s.natural, Category.id_comp, Category.comp_id]

/-- Lift a map of small schemes to a test of the given stack point by
`Pseudofunctor.CoGrothendieck.domainCartesianLift` on the induced slice map. -/
abbrev test (t : Total X) {V : Scheme.{0}} (k : V ⟶ t.base.left) : Total X :=
  Pseudofunctor.CoGrothendieck.domainCartesianLift (F := X.toPseudofunctor)
    (R := Over.mk (k ≫ t.base.hom)) (S := t.base) t.fiber (Over.homMk k rfl)

/-- For a map of small schemes, the arrow to the stack point from the induced test is
`Pseudofunctor.CoGrothendieck.cartesianLift` on the induced slice map. -/
abbrev arrow (t : Total X) {V : Scheme.{0}} (k : V ⟶ t.base.left) : test t k ⟶ t :=
  Pseudofunctor.CoGrothendieck.cartesianLift (F := X.toPseudofunctor)
    (R := Over.mk (k ≫ t.base.hom)) (S := t.base) t.fiber (Over.homMk k rfl)

open Pseudofunctor.CoGrothendieck in
/-- On a stack over a small scheme, a commuting triangle of schemes over the target of
two total arrows lifts uniquely. This is the groupoid-fibre case of
`FiberedInGroupoids.characterization` for the total projection. -/
theorem factor (f : u ⟶ t) (g : v ⟶ t) (k : u.base.left ⟶ v.base.left)
    (w : k ≫ g.base.left = f.base.left) :
    ∃! h : u ⟶ v, h.base.left = k ∧ h ≫ g = f := by
  let P := Pseudofunctor.CoGrothendieck.forget X.toPseudofunctor
  have hgr (T : Over S) : IsGroupoid (P.Fiber T) := by
    let F := Functor.Fiber.inducedFunctor (comp_const X.toPseudofunctor T)
    let G := F.asEquivalence.inverse
    refine ⟨fun {a b} h => ?_⟩
    have : IsIso (G.map h) := X.isGroupoid T |>.all_isIso _
    exact isIso_of_reflects_iso h G
  have ht := WantedExt.AlgebraicGeometry.FiberedInGroupoids.characterization _ _ P
  have hP : P.IsFibered ∧ ∀ T : Over S, IsGroupoid (P.Fiber T) := ⟨inferInstance, hgr⟩
  have h := (ht.out 3 1).mp hP
  let l : u.base ⟶ v.base := Over.homMk k (by
    rw [← Over.w g.base, ← Category.assoc, w, Over.w])
  obtain ⟨m, ⟨hm, e⟩, uniq⟩ := h.2 t u v f g l (Over.OverMorphism.ext w)
  exact ⟨m, ⟨congrArg Over.Hom.left hm, e⟩, fun n hn =>
    uniq n ⟨Over.OverMorphism.ext hn.1, hn.2⟩⟩

end Sections

end

end AlgebraicGeometry.StackVectorBundles
