/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Category.ModuleCat.RingEquivTensorUniverse
public import MathlibExt.Algebra.Category.ModuleCat.Monoidal.Universe
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Monoidal restriction from a lifted scalar ring

Let `R : Type u` be a commutative ring and set `R' = ULift.{v} R : Type (max u v)`. The ring
equivalence `r ↦ up(r)` induces restriction from `R'`-modules to `R`-modules, both with
coefficient carrier universe `max u v`.

Equip the `R`-module category with the universe tensor structure whose unit is `ULift.{v} R`.
The unit comparison retains the lifted scalar value, and the tensor comparison sends `m ⊗[R]
n` to `m ⊗[R'] n`. Together they make scalar restriction strong monoidal. The tensor
comparison also commutes with the symmetric interchange of the two factors. Scalar restriction
is an additive equivalence and preserves homology.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace ModuleCat.UniverseScalarRestriction

variable (R : Type u) [CommRing R]

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. The lifted scalar ring
is $R'$, with its ring operations induced from $R$ and carrier universe $w$. -/
abbrev LiftedRing : Type (max u v) := ULift.{v} R

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. The type $\mathcal M_R$
consists of $R$-modules whose coefficient carriers lie in universe $w$. -/
def Modules := ModuleCat.{max u v} R


/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. The category $\mathcal
M_R$ has morphisms $\operatorname{Hom}_R(M,N)$ for objects $M,N\in\mathcal M_R$, with ordinary
linear-map composition. -/
instance category : Category (Modules.{u, v} R) :=
  inferInstanceAs (Category (ModuleCat.{max u v} R))
/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Each object
$M\in\mathcal M_R$ is coerced to its coefficient carrier in universe $w$. -/
instance coeSort : CoeSort (Modules.{u, v} R) (Type (max u v)) :=
  ⟨fun M => (show ModuleCat.{max u v} R from M).carrier⟩
/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Each object
$M\in\mathcal M_R$ carries the additive commutative group of its underlying $R$-module. -/
instance addCommGroup (M : Modules.{u, v} R) : AddCommGroup M :=
  (show ModuleCat.{max u v} R from M).isAddCommGroup
/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Each coefficient
carrier $M\in\mathcal M_R$ has its original $R$-module action. -/
instance module (M : Modules.{u, v} R) : Module R M :=
  (show ModuleCat.{max u v} R from M).isModule
/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. The concrete category
structure identifies a morphism between $M,N\in\mathcal M_R$ with its $R$-linear map on coefficient
carriers. -/
instance concreteCategory : ConcreteCategory (Modules.{u, v} R) (fun M N => M →ₗ[R] N) :=
  inferInstanceAs (ConcreteCategory (ModuleCat.{max u v} R) (fun M N => M →ₗ[R] N))
/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Pointwise addition on
morphisms makes $\mathcal M_R$ preadditive; composition is additive in both variables. -/
instance preadditive : Preadditive (Modules.{u, v} R) :=
  inferInstanceAs (Preadditive (ModuleCat.{max u v} R))
/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. The category $\mathcal
M_R$ has the abelian structure of $R$-modules, including its native kernels and cokernels. -/
instance abelian : Abelian (Modules.{u, v} R) := inferInstanceAs (Abelian (ModuleCat.{max u v} R))
/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Each morphism space in
$\mathcal M_R$ is an $R$-module and composition is $R$-linear in both variables. -/
instance linear : Linear R (Modules.{u, v} R) :=
  inferInstanceAs (Linear R (ModuleCat.{max u v} R))
/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. For $M,N\in\mathcal
M_R$, the tensor object is $M\otimes_RN$, and the tensor unit is the lifted regular $R$-module
$R'$. -/
instance tensorStructure : MonoidalCategoryStruct (Modules.{u, v} R) :=
  ModuleCat.UniverseTensor.tensorStructure.{u, v} (R := R)
/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Balanced tensor over
$R$, the lifted regular unit $R'$, and `TensorProduct.assoc` give the monoidal structure on
$\mathcal M_R$. For $M\in\mathcal M_R$, the unitors combine `ULift.moduleEquiv` with
`TensorProduct.lid` and `TensorProduct.rid`: for $a\in R'$ and $m\in M$, they send
$a\otimes m$ and $m\otimes a$ to $\operatorname{down}(a)\cdot m$. -/
instance monoidalCategory : MonoidalCategory (Modules.{u, v} R) :=
  ModuleCat.UniverseTensor.monoidalCategory.{u, v} (R := R)
/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. The monoidal structure
on $\mathcal M_R$, with balanced tensor over $R$ and unit $R'$, is additive in each tensor
variable. -/
instance monoidalPreadditive : MonoidalPreadditive (Modules.{u, v} R) :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{u, v} (R := R)
/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. The monoidal structure
on $\mathcal M_R$, with balanced tensor over $R$ and unit $R'$, is $R$-linear in each tensor
variable. -/
instance monoidalLinear : MonoidalLinear R (Modules.{u, v} R) :=
  ModuleCat.UniverseTensor.monoidalLinear.{u, v} (R := R)
/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. The monoidal category
$\mathcal M_R$ is symmetric: for $m\in M$, $n\in N$ and $M,N\in\mathcal M_R$, the braiding sends
$m\otimes n$ to $n\otimes m$. -/
instance symmetricCategory : SymmetricCategory (Modules.{u, v} R) :=
  ModuleCat.UniverseTensor.symmetricCategory.{u, v} (R := R)

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. The ring equivalence
$R\cong R'$ sends $r\in R$ to $\operatorname{up}(r)$, with inverse $x\mapsto\operatorname{down}(x)$
for $x\in R'$. -/
def scalarEquiv : R ≃+* (LiftedRing.{u, v} R) :=
  (ULift.ringEquiv : (LiftedRing.{u, v} R) ≃+* R).symm

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. For
$M\in\operatorname{Mod}^{w}_{R'}$, $F(M)$ has action $r\cdot m=\operatorname{up}(r)\cdot m$ for
$r\in R$, $m\in M$, with the same coefficient carrier and map values. -/
def toOriginal : ModuleCat.{max u v} (LiftedRing.{u, v} R) ⥤ (Modules.{u, v} R) :=
  ModuleCat.restrictScalars (scalarEquiv.{u, v} R).toRingHom

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. The functor $F$ preserves
addition of module morphisms. -/
instance toOriginal_additive : (toOriginal.{u, v} R).Additive where
  map_add := by intros; rfl

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. The functor $F$ is an equivalence
of the two module categories in the common coefficient universe $w$. -/
instance toOriginal_isEquivalence : (toOriginal.{u, v} R).IsEquivalence := by
  unfold toOriginal
  exact ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (scalarEquiv.{u, v} R)

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. The additive equivalence $F$
preserves homology of short complexes of $R'$-modules. -/
instance toOriginal_preservesHomology : (toOriginal.{u, v} R).PreservesHomology := by
  change (ModuleCat.restrictScalars.{max u v}
    (scalarEquiv.{u, v} R).toRingHom).PreservesHomology
  infer_instance


/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. The unit comparison is $\mathbf
1_{\mathcal M_R}\cong F(\mathbf 1_{\operatorname{Mod}^{w}_{R'}})$; its forward and inverse maps fix
each lifted scalar in $R'$. -/
def unitIso : 𝟙_ (Modules.{u, v} R) ≅
    (toOriginal.{u, v} R).obj (𝟙_ (ModuleCat.{max u v} (LiftedRing.{u, v} R))) := by
  let X : Modules.{u, v} R := 𝟙_ (Modules.{u, v} R)
  let Y : Modules.{u, v} R :=
    (toOriginal.{u, v} R).obj (𝟙_ (ModuleCat.{max u v} (LiftedRing.{u, v} R)))
  let e : X ≃ₗ[R] Y :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by cases x; rfl }
  exact e.toModuleIso

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. For $x\in R'$, the forward
unit-comparison map has value $x$. -/
@[simp]
theorem unitIso_hom_value (x : ULift.{v} R) : (unitIso.{u, v} R).hom x = x := rfl

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. For $x\in R'$, the inverse
unit-comparison map has value $x$. -/
@[simp]
theorem unitIso_inv_value (x : ULift.{v} R) : (unitIso.{u, v} R).inv x = x := rfl

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. For $R'$-modules $M,N$ of carrier
universe $w$, the balanced-tensor comparison is $\theta_{M,N}:F(M)\otimes_RF(N)\cong
F(M\otimes_{R'}N)$. -/
def tensorIso (M N : ModuleCat.{max u v} (LiftedRing.{u, v} R)) : (toOriginal.{u, v} R).obj M ⊗
  (toOriginal.{u, v} R).obj N ≅ (toOriginal.{u, v} R).obj (M ⊗ N) :=
  ModuleCat.RingEquivUniverse.tensorIso.{u,max u v,0} (scalarEquiv.{u, v} R) M N

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. For $R'$-modules $M,N$ of carrier
universe $w$ and coefficients $m\in M$, $n\in N$, the forward tensor comparison sends $m\otimes_R
n$ to $m\otimes_{R'}n$.
This is `ModuleCat.RingEquivUniverse.tensorIso_hom_tmul` applied to `scalarEquiv R`. -/
@[simp]
theorem tensorIso_hom_tmul (M N : ModuleCat.{max u v} (LiftedRing.{u, v} R))
    (m : (toOriginal.{u, v} R).obj M) (n : (toOriginal.{u, v} R).obj N) :
    (tensorIso.{u, v} R M N).hom (m ⊗ₜ[R] n) = m ⊗ₜ[(LiftedRing.{u, v} R)] n :=
  ModuleCat.RingEquivUniverse.tensorIso_hom_tmul (scalarEquiv.{u, v} R) M N m n

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. For $R'$-modules $M,N$ of carrier
universe $w$ and coefficients $m\in M$, $n\in N$, the inverse tensor comparison sends
$m\otimes_{R'}n$ to $m\otimes_R n$ in $F(M)\otimes_RF(N)$.
This is `ModuleCat.RingEquivUniverse.tensorIso_inv_tmul` applied to `scalarEquiv R`. -/
@[simp]
theorem tensorIso_inv_tmul (M N : ModuleCat.{max u v} (LiftedRing.{u, v} R)) (m : M) (n : N) :
    (tensorIso.{u, v} R M N).inv (m ⊗ₜ[(LiftedRing.{u, v} R)] n) =
      (show (toOriginal.{u, v} R).obj M from m) ⊗ₜ[R]
        (show (toOriginal.{u, v} R).obj N from n) :=
  ModuleCat.RingEquivUniverse.tensorIso_inv_tmul (scalarEquiv.{u, v} R) M N m n

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. For morphisms $f:M\to M'$ and
$g:N\to N'$ of $R'$-modules of carrier universe $w$, the tensor comparisons satisfy
$\theta_{M',N'}\circ(F(f)\otimes F(g))=F(f\otimes g)\circ\theta_{M,N}$.
This is `ModuleCat.RingEquivUniverse.tensorIso_naturality` applied to `scalarEquiv R`. -/
@[reassoc]
theorem tensorIso_naturality {M N M' N' : ModuleCat.{max u v} (LiftedRing.{u, v} R)}
    (f : M ⟶ M') (g : N ⟶ N') :
    ((toOriginal.{u, v} R).map f ⊗ₘ (toOriginal.{u, v} R).map g) ≫ (tensorIso.{u, v} R M' N').hom =
      (tensorIso.{u, v} R M N).hom ≫ (toOriginal.{u, v} R).map (f ⊗ₘ g) :=
  ModuleCat.RingEquivUniverse.tensorIso_naturality (scalarEquiv.{u, v} R) f g

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. The unit comparison and
balanced-tensor comparisons equip $F$ with a strong monoidal structure between the specified module
tensor categories. -/
@[instance_reducible]
def monoidal : (toOriginal.{u, v} R).Monoidal :=
  (show (toOriginal.{u, v} R).CoreMonoidal from
    { εIso := unitIso.{u, v} R
      μIso := tensorIso.{u, v} R
      μIso_hom_natural_left := fun f M => by
        have ht := congrArg (fun z => (toOriginal.{u, v} R).map f ⊗ₘ z)
          ((toOriginal.{u, v} R).map_id M)
        have hw := ht.trans (tensorHom_id ((toOriginal.{u, v} R).map f)
          ((toOriginal.{u, v} R).obj M))
        exact (congrArg (fun z => z ≫ (tensorIso.{u, v} R _ M).hom) hw).symm.trans
          (tensorIso_naturality.{u, v} R f (𝟙 M))
      μIso_hom_natural_right := fun M f => by
        have ht := congrArg (fun z => z ⊗ₘ (toOriginal.{u, v} R).map f)
          ((toOriginal.{u, v} R).map_id M)
        have hw := ht.trans (id_tensorHom ((toOriginal.{u, v} R).obj M)
          ((toOriginal.{u, v} R).map f))
        exact (congrArg (fun z => z ≫ (tensorIso.{u, v} R M _).hom) hw).symm.trans
          (tensorIso_naturality.{u, v} R (𝟙 M) f)
      associativity := fun M N P => by
        apply ModuleCat.hom_ext
        apply TensorProduct.ext_threefold
        intro m n p
        rfl
      left_unitality := fun M => by
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro r m
        cases r
        rfl
      right_unitality := fun M => by
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro m r
        cases r
        rfl }).toMonoidal

/-- Let $R$ be a commutative ring of carrier universe $u$ and $v$ any universe. Set $w=\max(u,v)$,
$R'=\operatorname{ULift}_v(R)$ and $\mathcal M_R=\operatorname{Mod}^{w}_R$. Let
$F:\operatorname{Mod}^{w}_{R'}\to\mathcal M_R$ be restriction along $r\mapsto\operatorname{up}(r)$.
Equip $\mathcal M_R$ with balanced tensor over $R$ and unit $R'$. For $R'$-modules $M,N$ of carrier
universe $w$, let $\theta$ be the tensor comparison and $\beta$ the symmetric braidings. They
satisfy $F(\beta_{M,N})\circ\theta_{M,N}=\theta_{N,M}\circ\beta_{F(M),F(N)}$. -/
@[reassoc]
theorem tensorIso_braiding (M N : ModuleCat.{max u v} (LiftedRing.{u, v} R)) :
    (tensorIso.{u, v} R M N).hom ≫ (toOriginal.{u, v} R).map (β_ M N).hom =
      (β_ ((toOriginal.{u, v} R).obj M) ((toOriginal.{u, v} R).obj N)).hom ≫
        (tensorIso.{u, v} R N M).hom := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m n
  rfl

end ModuleCat.UniverseScalarRestriction
