/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Evaluation
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Limits of mixed complexes

A limit cone of underlying chain complexes carries the unique mixed
operator that makes every projection a morphism of mixed complexes.
The square-zero and anticommutation identities follow after projecting
to the components of the original diagram. The universal property of
the underlying cone then gives the universal property in mixed complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe v u w j

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {J : Type j} [Category.{w} J] [HasLimitsOfShape J C]
variable {F : J ⥤ MixedComplex C}

variable (c : Cone (F ⋙ underlyingFunctor C)) (hc : IsLimit c)

/-- Postcompose the degree-n projections of a cone by the mixed operators
of the diagram to obtain a cone over its degree-(n+1) evaluation. -/
def mixedOperatorCone (n : ℕ) :
    Cone ((F ⋙ underlyingFunctor C) ⋙ HomologicalComplex.eval C (ComplexShape.down ℕ) (n + 1)) :=
  (Cone.postcompose (Functor.whiskerLeft F (operatorTransformation (C := C) n))).obj
    ((HomologicalComplex.eval C (ComplexShape.down ℕ) n).mapCone c)

/-- The mixed operator on the underlying limit object. -/
def limitOperator (n : ℕ) : c.pt.X n ⟶ c.pt.X (n + 1) :=
  (isLimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) (n + 1)) hc).lift
    (mixedOperatorCone c n)

/-- The projection rule for the mixed operator on a limit object. -/
@[reassoc]
theorem limitOperator_π (n : ℕ) (i : J) :
    limitOperator c hc n ≫ (c.π.app i).f (n + 1) =
      (c.π.app i).f n ≫ (F.obj i).B n := by
  have h := (isLimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) (n + 1)) hc).fac
    (mixedOperatorCone c n) i
  change limitOperator c hc n ≫ (c.π.app i).f (n + 1) =
    (c.π.app i).f n ≫ (F.obj i).B n at h
  exact h

/-- Equip the point of an underlying limit cone with the induced mixed operator. -/
def limitMixedComplex : MixedComplex C where
  underlying := c.pt
  B := limitOperator c hc
  B_sq n := by
    apply (isLimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) (n + 2)) hc).hom_ext
    intro i
    change (limitOperator c hc n ≫ limitOperator c hc (n + 1)) ≫ (c.π.app i).f (n + 2) =
      0 ≫ (c.π.app i).f (n + 2)
    simp only [Category.assoc, limitOperator_π, limitOperator_π_assoc, B_comp_B,
      comp_zero, zero_comp]
  B_b_zero := by
    apply (isLimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) 0) hc).hom_ext
    intro i
    change (limitOperator c hc 0 ≫ c.pt.d 1 0) ≫ (c.π.app i).f 0 = 0 ≫ (c.π.app i).f 0
    let g : c.pt ⟶ (F.obj i).underlying := c.π.app i
    have hcomm : c.pt.d 1 0 ≫ (c.π.app i).f 0 =
        (c.π.app i).f 1 ≫ (F.obj i).underlying.d 1 0 := by
      change c.pt.d 1 0 ≫ g.f 0 = g.f 1 ≫ (F.obj i).underlying.d 1 0
      exact (HomologicalComplex.Hom.comm g 1 0).symm
    calc
      _ = limitOperator c hc 0 ≫ (c.π.app i).f 1 ≫ (F.obj i).underlying.d 1 0 := by
        rw [Category.assoc, hcomm]
      _ = (c.π.app i).f 0 ≫ (F.obj i).B 0 ≫ (F.obj i).underlying.d 1 0 :=
        limitOperator_π_assoc c hc 0 i ((F.obj i).underlying.d 1 0)
      _ = _ := by rw [B_zero_comp_d, comp_zero, zero_comp]
  anticomm n := by
    apply (isLimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) (n + 1)) hc).hom_ext
    intro i
    change
      (limitOperator c hc (n + 1) ≫ c.pt.d (n + 2) (n + 1) +
        c.pt.d (n + 1) n ≫ limitOperator c hc n) ≫ (c.π.app i).f (n + 1) =
      0 ≫ (c.π.app i).f (n + 1)
    let g : c.pt ⟶ (F.obj i).underlying := c.π.app i
    have hcomm :
        c.pt.d (n + 2) (n + 1) ≫ (c.π.app i).f (n + 1) =
          (c.π.app i).f (n + 2) ≫ (F.obj i).underlying.d (n + 2) (n + 1) := by
      change c.pt.d (n + 2) (n + 1) ≫ g.f (n + 1) =
        g.f (n + 2) ≫ (F.obj i).underlying.d (n + 2) (n + 1)
      exact (HomologicalComplex.Hom.comm g (n + 2) (n + 1)).symm
    have hcommB :
        c.pt.d (n + 1) n ≫ (c.π.app i).f n ≫ (F.obj i).B n =
          (c.π.app i).f (n + 1) ≫ (F.obj i).underlying.d (n + 1) n ≫ (F.obj i).B n := by
      change c.pt.d (n + 1) n ≫ g.f n ≫ (F.obj i).B n =
        g.f (n + 1) ≫ (F.obj i).underlying.d (n + 1) n ≫ (F.obj i).B n
      exact (HomologicalComplex.Hom.comm_assoc g (n + 1) n ((F.obj i).B n)).symm
    have hB :
        (limitOperator c hc (n + 1) ≫ c.pt.d (n + 2) (n + 1)) ≫ (c.π.app i).f (n + 1) =
          (c.π.app i).f (n + 1) ≫ (F.obj i).B (n + 1) ≫ (F.obj i).underlying.d (n + 2) (n + 1) := by
      rw [Category.assoc, hcomm]
      exact limitOperator_π_assoc c hc (n + 1) i ((F.obj i).underlying.d (n + 2) (n + 1))
    have hd :
        (c.pt.d (n + 1) n ≫ limitOperator c hc n) ≫ (c.π.app i).f (n + 1) =
          (c.π.app i).f (n + 1) ≫ (F.obj i).underlying.d (n + 1) n ≫ (F.obj i).B n := by
      rw [Category.assoc, limitOperator_π, hcommB]
    rw [add_comp, hB, hd, ← comp_add, B_comp_d_add_d_comp_B, comp_zero, zero_comp]

/-- Lift a limit cone of underlying chain complexes to a cone of mixed complexes. -/
def liftedLimitCone : Cone F where
  pt := limitMixedComplex c hc
  π :=
    { app := fun i =>
        { underlying := c.π.app i
          comm_B' := fun n => (limitOperator_π c hc n i).symm }
      naturality := by
        intro i i' f
        apply hom_ext
        change (𝟙 c.pt) ≫ c.π.app i' = c.π.app i ≫ (F.map f).underlying
        have h := c.w f
        change c.π.app i ≫ (F.map f).underlying = c.π.app i' at h
        exact (Category.id_comp _).trans h.symm }

/-- The underlying cone of the lifted mixed-complex cone recovers the given chain cone. -/
@[simp]
theorem underlyingFunctor_mapCone_liftedLimitCone :
    (underlyingFunctor C).mapCone (liftedLimitCone c hc) = c := by
  cases c
  rfl

/-- The mixed lift of a cone into the constructed limit cone. -/
def liftLimitCone (s : Cone F) : s.pt ⟶ (liftedLimitCone c hc).pt := by
  change s.pt ⟶ limitMixedComplex c hc
  let g : s.pt.underlying ⟶ c.pt := hc.lift ((underlyingFunctor C).mapCone s)
  have hπ (n : ℕ) (i : J) :
      g.f n ≫ (c.π.app i).f n = (s.π.app i).underlying.f n := by
    have h := hc.fac ((underlyingFunctor C).mapCone s) i
    change g ≫ c.π.app i = (s.π.app i).underlying at h
    exact (HomologicalComplex.comp_f g (c.π.app i) n).symm.trans
      (congrArg (fun f : s.pt.underlying ⟶ (F.obj i).underlying => f.f n) h)
  refine { underlying := g
           comm_B' := ?_ }
  intro n
  apply (isLimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) (n + 1)) hc).hom_ext
  intro i
  change
    (g.f n ≫ limitOperator c hc n) ≫ (c.π.app i).f (n + 1) =
      (s.pt.B n ≫ g.f (n + 1)) ≫ (c.π.app i).f (n + 1)
  calc
    _ = (g.f n ≫ (c.π.app i).f n) ≫ (F.obj i).B n := by
      rw [Category.assoc, limitOperator_π, ← Category.assoc]
    _ = (s.π.app i).underlying.f n ≫ (F.obj i).B n := by rw [hπ]
    _ = s.pt.B n ≫ (s.π.app i).underlying.f (n + 1) := (s.π.app i).comm_B n
    _ = _ := by rw [Category.assoc, hπ]

/-- The lifted cone is a limit cone in mixed complexes. -/
def liftedLimitConeIsLimit : IsLimit (liftedLimitCone c hc) where
  lift s := liftLimitCone c hc s
  fac s i := by
    apply hom_ext
    change hc.lift ((underlyingFunctor C).mapCone s) ≫ c.π.app i = (s.π.app i).underlying
    have h := hc.fac ((underlyingFunctor C).mapCone s) i
    change hc.lift ((underlyingFunctor C).mapCone s) ≫ c.π.app i = (s.π.app i).underlying at h
    exact h
  uniq s f hf := by
    apply hom_ext
    change f.underlying = hc.lift ((underlyingFunctor C).mapCone s)
    let g : ((underlyingFunctor C).mapCone s).pt ⟶ c.pt := f.underlying
    apply hc.uniq ((underlyingFunctor C).mapCone s) g
    intro i
    have h := congrArg (fun k : s.pt ⟶ F.obj i => k.underlying) (hf i)
    change f.underlying ≫ c.π.app i = (s.π.app i).underlying at h ⊢
    exact h

/-- Mixed complexes have limits of any shape for which the coefficient category has limits. -/
instance (F : J ⥤ MixedComplex C) : HasLimit F :=
  HasLimit.mk
    ⟨liftedLimitCone (limit.cone (F ⋙ underlyingFunctor C)) (limit.isLimit _),
      liftedLimitConeIsLimit _ _⟩

/-- Mixed complexes have limits of shape `J` if the coefficient category does. -/
instance : HasLimitsOfShape J (MixedComplex C) := ⟨inferInstance⟩

/-- Forgetting the mixed operator preserves these limits. -/
instance (F : J ⥤ MixedComplex C) : PreservesLimit F (underlyingFunctor C) := by
  let c := limit.cone (F ⋙ underlyingFunctor C)
  let h := limit.isLimit (F ⋙ underlyingFunctor C)
  apply preservesLimit_of_preserves_limit_cone (liftedLimitConeIsLimit c h)
  rw [underlyingFunctor_mapCone_liftedLimitCone]
  exact h

/-- Forgetting the mixed operator preserves limits of shape `J`. -/
instance : PreservesLimitsOfShape J (underlyingFunctor C) := ⟨inferInstance⟩

end MixedComplex

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteLimits C]

/-- Mixed complexes have finite limits if the coefficient category does. -/
instance : HasFiniteLimits (MixedComplex C) := ⟨fun _ _ => inferInstance⟩

/-- Forgetting the mixed operator preserves finite limits. -/
instance : PreservesFiniteLimits (underlyingFunctor C) := ⟨fun _ _ _ => inferInstance⟩

end MixedComplex

end
