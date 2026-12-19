/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Category.ModuleCat.UniverseScalarRestriction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Closed tensor functors after scalar-ring lifting

Let `R : Type u` be a commutative ring. Restriction along `R ≃+* ULift.{v} R` is an
equivalence between the module categories with coefficient universe `max u v`.

For a ground-scalar module `M`, the functor `M ⊗[R] -` is naturally isomorphic to inverse
scalar restriction, followed by tensoring with the lifted module over `ULift.{v} R`, followed
by scalar restriction back to `R`. Transporting the tensor–Hom adjunction along this
comparison makes the ground-scalar tensor category monoidal closed. In particular each left
tensor functor is a left adjoint and preserves colimits, by
`CategoryTheory.Adjunction.leftAdjoint_preservesColimits`.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ModuleCat.UniverseScalarRestriction

variable (R : Type u) [CommRing R]


/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. The scalar ring equivalence
induces the module equivalence $\operatorname{Mod}^{w}_{R'}\simeq\mathcal M_R$ with forward functor
$F$. -/
def moduleEquivalence : (ModuleCat.{max u v} (LiftedRing.{u, v} R)) ≌ (Modules.{u, v} R) :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv (scalarEquiv.{u, v} R)

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. Write $G:\mathcal
M_R\to\operatorname{Mod}^{w}_{R'}$ for its inverse equivalence. The functor $G$ equips an
$R$-module with the $R'$-action obtained through $x\mapsto\operatorname{down}(x)$. -/
def toLifted : (Modules.{u, v} R) ⥤ (ModuleCat.{max u v} (LiftedRing.{u, v} R)) :=
  (moduleEquivalence.{u, v} R).inverse


/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. Write $G:\mathcal
M_R\to\operatorname{Mod}^{w}_{R'}$ for its inverse equivalence. For $M\in\mathcal M_R$, the counit
is the natural module isomorphism $\varepsilon_M:F(G(M))\cong M$. -/
def originalModuleIso (M : (Modules.{u, v} R)) :
    (toOriginal.{u, v} R).obj ((toLifted.{u, v} R).obj M) ≅ M :=
  (moduleEquivalence.{u, v} R).counitIso.app M

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. Write $G:\mathcal
M_R\to\operatorname{Mod}^{w}_{R'}$ for its inverse equivalence. For $M,N\in\mathcal M_R$ and an
$R$-linear map $f:M\to N$, the inverse counits satisfy $\varepsilon_N^{-1}\circ
f=F(G(f))\circ\varepsilon_M^{-1}$. -/
@[reassoc]
theorem originalModuleIso_inv_naturality {M N : (Modules.{u, v} R)} (f : M ⟶ N) :
    f ≫ (originalModuleIso.{u, v} R N).inv =
      (originalModuleIso.{u, v} R M).inv ≫ (toOriginal.{u, v} R).map ((toLifted.{u, v} R).map f) :=
  (moduleEquivalence.{u, v} R).counitIso.inv.naturality f

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. Write $G:\mathcal
M_R\to\operatorname{Mod}^{w}_{R'}$ for its inverse equivalence. For $M\in\mathcal M_R$, the left
tensor functor $M\otimes_R-$ is naturally isomorphic to the functor $X\mapsto
F(G(M)\otimes_{R'}G(X))$ on $\mathcal M_R$. -/
def tensorLeftComparison (M : (Modules.{u, v} R)) :
    tensorLeft M ≅
      (toLifted.{u, v} R) ⋙ tensorLeft ((toLifted.{u, v} R).obj M) ⋙ (toOriginal.{u, v} R) :=
  NatIso.ofComponents (fun N =>
    ((originalModuleIso.{u, v} R M).symm ⊗ᵢ (originalModuleIso.{u, v} R N).symm) ≪≫
      tensorIso.{u, v} R ((toLifted.{u, v} R).obj M) ((toLifted.{u, v} R).obj N)) (by
        intro N N' f
        have ht : (𝟙 M ⊗ₘ f) ≫
            ((originalModuleIso.{u, v} R M).inv ⊗ₘ (originalModuleIso.{u, v} R N').inv) =
            ((originalModuleIso.{u, v} R M).inv ⊗ₘ (originalModuleIso.{u, v} R N).inv) ≫
              (𝟙 ((toOriginal.{u, v} R).obj ((toLifted.{u, v} R).obj M)) ⊗ₘ
                (toOriginal.{u, v} R).map
                ((toLifted.{u, v} R).map f)) := by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
          simp only [Category.id_comp, Category.comp_id, originalModuleIso_inv_naturality]
        change ((𝟙 M ⊗ₘ f) ≫
            ((originalModuleIso.{u, v} R M).inv ⊗ₘ (originalModuleIso.{u, v} R N').inv)) ≫
            (tensorIso.{u, v} R ((toLifted.{u, v} R).obj M) ((toLifted.{u, v} R).obj N')).hom =
          ((originalModuleIso.{u, v} R M).inv ⊗ₘ (originalModuleIso.{u, v} R N).inv) ≫
            (tensorIso.{u, v} R ((toLifted.{u, v} R).obj M) ((toLifted.{u, v} R).obj N)).hom ≫
              (toOriginal.{u, v} R).map (𝟙 ((toLifted.{u, v} R).obj M) ⊗ₘ (toLifted.{u, v} R).map f)
        have hn := tensorIso_naturality.{u, v} R
          (𝟙 ((toLifted.{u, v} R).obj M)) ((toLifted.{u, v} R).map f)
        have hi := congrArg (fun z => z ⊗ₘ (toOriginal.{u, v} R).map ((toLifted.{u, v} R).map f))
          ((toOriginal.{u, v} R).map_id ((toLifted.{u, v} R).obj M))
        have hn' := (congrArg (fun z => z ≫
          (tensorIso.{u, v} R ((toLifted.{u, v} R).obj M) ((toLifted.{u, v} R).obj N')).hom)
            hi).symm.trans hn
        exact (congrArg (fun z => z ≫
          (tensorIso.{u, v} R ((toLifted.{u, v} R).obj M) ((toLifted.{u, v} R).obj N')).hom)
            ht).trans ((Category.assoc _ _ _).trans
              (congrArg (fun z =>
                ((originalModuleIso.{u, v} R M).inv ⊗ₘ (originalModuleIso.{u, v} R N).inv) ≫ z)
                  hn')))


/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. Write $G:\mathcal
M_R\to\operatorname{Mod}^{w}_{R'}$ for its inverse equivalence. For $M\in\mathcal M_R$, the native
tensor–Hom adjunction over $R'$ and the left-tensor comparison give a right adjoint to
$M\otimes_R-$ in $\mathcal M_R$. -/
@[instance_reducible]
def closed (M : (Modules.{u, v} R)) : Closed M := by
  let J := (toLifted.{u, v} R) ⋙ tensorLeft ((toLifted.{u, v} R).obj M) ⋙ (toOriginal.{u, v} R)
  letI : (toLifted.{u, v} R).IsEquivalence :=
    (moduleEquivalence.{u, v} R).symm.isEquivalence_functor
  letI : J.IsLeftAdjoint := inferInstance
  exact
    { rightAdj := J.rightAdjoint
      adj := (Adjunction.ofIsLeftAdjoint J).ofNatIsoLeft (tensorLeftComparison.{u, v} R M).symm }

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. Write $G:\mathcal
M_R\to\operatorname{Mod}^{w}_{R'}$ for its inverse equivalence. The monoidal category $\mathcal
M_R$, with balanced tensor over $R$ and lifted regular unit $R'$, is closed: every left tensor
functor has a right adjoint. -/
instance monoidalClosed : MonoidalClosed (Modules.{u, v} R) where
  closed M := closed.{u, v} R M

end ModuleCat.UniverseScalarRestriction
