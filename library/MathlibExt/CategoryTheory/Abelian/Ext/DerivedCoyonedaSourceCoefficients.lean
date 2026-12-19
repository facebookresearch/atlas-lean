/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyonedaModelIndependence

/-!
# Source-object coefficients in the existing all-degree derived-Coyoneda chart

A morphism $f:T_1\to T_2$ induces the original precomposition
$\operatorname{Hom}(T_2,-)\to\operatorname{Hom}(T_1,-)$.
The canonical all-degree derived-Coyoneda comparison preserves this coefficient:
$R^n(f^*);\kappa_{T_1}=\kappa_{T_2};\operatorname{Ext}^n(f,-)$.

The proof retains one actual injective resolution of the target object.
Its cocycles and incoming boundaries are precomposed by $f$, and the native
Ext constructor has exactly that precomposition law. The existing model
reader independence then identifies the result with the canonical comparison.
No naturality square or comparison map is supplied as an outcome premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.DerivedCoyoneda

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasInjectiveResolutions C] [HasExt.{v} C]
  {T₁ T₂ X : C} (f : T₁ ⟶ T₂) (I : InjectiveResolution X) (n : ℕ)

/-- **The original source coefficient precomposes actual resolution cocycles.**
Fix an abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$. Fix $T_1,T_2,X:C$,
$n:\mathbb N$, $I:\mathrm{InjectiveResolution}\ X$ and $f:T_1\to T_2$. Here
$Z_T^n=\ker(\operatorname{Hom}(T,I^n)\to\operatorname{Hom}(T,I^{n+1}))$. The result is the
additive map $f^*:Z_{T_2}^n\to Z_{T_1}^n$.

For $c:T_2\to I^n$ with $c;d_I=0$, the new cocycle is $f;c:T_1\to I^n$.

Source: derived here. -/
def sourceCocycleMap : cocyclesObj T₂ I n ⟶ cocyclesObj T₁ I n :=
  AddCommGrpCat.ofHom
    { toFun := fun c => ⟨f ≫ c.val, by
        change (f ≫ c.val) ≫ I.cocomplex.d n (n + 1) = 0
        rw [Category.assoc, c.property, comp_zero]⟩
      map_zero' := by ext; exact comp_zero
      map_add' := fun a b => by ext; exact Preadditive.comp_add _ _ _ }

private abbrev sourceComplexMap :=
  (NatTrans.mapHomologicalComplex (preadditiveCoyoneda.map f.op) (ComplexShape.up ℕ)).app
    I.cocomplex

private abbrev sourceShortComplexMap :=
  (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{v} (ComplexShape.up ℕ) n).map
    (sourceComplexMap f I)

/-- **The cocycle source coefficient retains the original term inclusion.**
Fix an abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$. Fix $T_1,T_2,X:C$,
$n:\mathbb N$, $I:\mathrm{InjectiveResolution}\ X$ and $f:T_1\to T_2$. Let
$j_T:Z_T^n\to\operatorname{Hom}(T,I^n)$ be the cocycle inclusion and $f_n^*$ the middle-term
precomposition. The result is $f^*;j_{T_1}=j_{T_2};f_n^*$.

Precomposing a cocycle and then including it gives the original source map
on the middle Hom-complex term.

Here $Z_T^n=\ker(\operatorname{Hom}(T,I^n)\to\operatorname{Hom}(T,I^{n+1}))$, and $f^*$ sends a
cocycle $c$ to $f;c$.

Source: derived here. -/
lemma sourceCocycleMap_inclusion :
    sourceCocycleMap f I n ≫ cocycleInclusion T₁ I n =
      cocycleInclusion T₂ I n ≫ (sourceShortComplexMap f I n).τ₂ := by
  ext c
  rfl

/-- **The original incoming boundary precomposition is the same cocycle map.**
Fix an abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$. Fix $T_1,T_2,X:C$,
$n:\mathbb N$, $I:\mathrm{InjectiveResolution}\ X$ and $f:T_1\to T_2$. The incoming Hom-complex
term is $\operatorname{Hom}(T,I^{\mathrm{prev}(n)})$, with its short-complex index; write $b_T$
for its map to $Z_T^n$ and $f_{\mathrm{prev}}^*$ for precomposition. Then
$b_{T_2};f^*=f_{\mathrm{prev}}^*;b_{T_1}$.

Both sides send an incoming term $b:T_2\to I^{\mathrm{prev}(n)}$ to
$f;b;d_I$ in the actual degree-$n$ cocycles.

Here $Z_T^n=\ker(\operatorname{Hom}(T,I^n)\to\operatorname{Hom}(T,I^{n+1}))$, and $f^*$ sends a
cocycle $c$ to $f;c$.

Source: derived here. -/
lemma sourceCocycleMap_incoming :
    cyclesLiftMap T₂ I n ≫ sourceCocycleMap f I n =
      (sourceShortComplexMap f I n).τ₁ ≫ cyclesLiftMap T₁ I n := by
  apply (cancel_mono (cocycleInclusion T₁ I n)).1
  calc
    _ = ((mappedCocomplex T₂ I).sc n).f ≫ (sourceShortComplexMap f I n).τ₂ := by
      rw [Category.assoc, sourceCocycleMap_inclusion, ← Category.assoc]
      change (cyclesLiftMap T₂ I n ≫ cocycleInclusion T₂ I n) ≫ _ = _
      rw [(cocycleIsKernel T₂ I n).fac
        (KernelFork.ofι _ ((mappedCocomplex T₂ I).sc n).zero) WalkingParallelPair.zero]
    _ = (sourceShortComplexMap f I n).τ₁ ≫ ((mappedCocomplex T₁ I).sc n).f :=
      (sourceShortComplexMap f I n).comm₁₂.symm
    _ = _ := by
      rw [Category.assoc]
      change _ = _ ≫ (cyclesLiftMap T₁ I n ≫ cocycleInclusion T₁ I n)
      rw [(cocycleIsKernel T₁ I n).fac
        (KernelFork.ofι _ ((mappedCocomplex T₁ I).sc n).zero) WalkingParallelPair.zero]

/-- **The native Ext cocycle constructor preserves the source coefficient.**
Fix an abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$. Fix $T_1,T_2,X:C$,
$n:\mathbb N$, $I:\mathrm{InjectiveResolution}\ X$ and $f:T_1\to T_2$. Let
$\pi_T:Z_T^n\to\operatorname{Ext}^n(T,X)$ be the cocycle reader and $\operatorname{Ext}^n(f,X)$
the precomposition map. The result is $\pi_{T_2};\operatorname{Ext}^n(f,X)=f^*;\pi_{T_1}$.

$\operatorname{Ext.mk}(c)$ precomposed by $\operatorname{Ext.mk}_0(f)$
equals $\operatorname{Ext.mk}(f;c)$ for the same actual resolution $I$.

Here $Z_T^n=\ker(\operatorname{Hom}(T,I^n)\to\operatorname{Hom}(T,I^{n+1}))$.

Source: derived here. -/
lemma sourceCocycleMap_ext :
    cocycleToExt T₂ I n ≫ ((Abelian.extFunctor n).map f.op).app X =
      sourceCocycleMap f I n ≫ cocycleToExt T₁ I n := by
  ext c
  change (Abelian.Ext.mk₀ f).comp (I.extMk c.val (n + 1) rfl c.property) (zero_add n) = _
  exact I.mk₀_comp_extMk c.val (n + 1) rfl c.property f

private def sourceHomologyMapData : ShortComplex.LeftHomologyMapData
    (sourceShortComplexMap f I n) (homologyDataExt T₂ I n) (homologyDataExt T₁ I n) where
  φK := sourceCocycleMap f I n
  φH := ((Abelian.extFunctor n).map f.op).app X
  commi := sourceCocycleMap_inclusion f I n
  commf' := sourceCocycleMap_incoming f I n
  commπ := sourceCocycleMap_ext f I n

/-- **The actual all-degree model reader preserves source-object coefficients.**
Fix an abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$. Fix $T_1,T_2,X:C$,
$n:\mathbb N$, $I:\mathrm{InjectiveResolution}\ X$ and $f:T_1\to T_2$. Write
$\Phi_{T,I}:R^n\operatorname{Hom}(T,-)(X)\simeq_+\operatorname{Ext}^n(T,X)$ for the reader and
$f^*$ for Hom precomposition. Let $a\in R^n\operatorname{Hom}(T_2,-)(X)$.

$\Phi_{T_1,I}(R^n(f^*)a)=\operatorname{Ext}^n(f,X)(\Phi_{T_2,I}(a))$.
The two readers use the same supplied resolution $I$.

Source: derived here. -/
lemma rightDerivedCoyonedaObjAddEquiv_source
    (a : ((preadditiveCoyoneda.obj (Opposite.op T₂)).rightDerived n).obj X) :
    rightDerivedCoyonedaObjAddEquiv T₁ I n
        ((NatTrans.rightDerived (preadditiveCoyoneda.map f.op) n).app X a) =
      (((Abelian.extFunctor n).map f.op).app X)
        (rightDerivedCoyonedaObjAddEquiv T₂ I n a) := by
  let F₁ := preadditiveCoyoneda.obj (Opposite.op T₁)
  let F₂ := preadditiveCoyoneda.obj (Opposite.op T₂)
  let e₁ := I.isoRightDerivedObj F₁ n ≪≫ (homologyDataExt T₁ I n).homologyIso
  let e₂ := I.isoRightDerivedObj F₂ n ≪≫ (homologyDataExt T₂ I n).homologyIso
  have hm := (sourceHomologyMapData f I n).homologyMap_comm
  change homologyMap (sourceComplexMap f I) n ≫
      (homologyDataExt T₁ I n).homologyIso.hom =
    (homologyDataExt T₂ I n).homologyIso.hom ≫ ((Abelian.extFunctor n).map f.op).app X at hm
  have h : (NatTrans.rightDerived (preadditiveCoyoneda.map f.op) n).app X ≫ e₁.hom =
      e₂.hom ≫ ((Abelian.extFunctor n).map f.op).app X := by
    rw [InjectiveResolution.rightDerived_app_eq (preadditiveCoyoneda.map f.op) I n]
    change (I.isoRightDerivedObj F₂ n).hom ≫ homologyMap (sourceComplexMap f I) n ≫
        (I.isoRightDerivedObj F₁ n).inv ≫
        ((I.isoRightDerivedObj F₁ n).hom ≫ (homologyDataExt T₁ I n).homologyIso.hom) =
      ((I.isoRightDerivedObj F₂ n).hom ≫ (homologyDataExt T₂ I n).homologyIso.hom) ≫ _
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using congrArg
      (fun k => (I.isoRightDerivedObj F₂ n).hom ≫ k) hm
  exact congrArg (fun k => k a) h

end CategoryTheory.DerivedCoyoneda

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasInjectiveResolutions C] [HasExt.{v} C]

/-- **The existing canonical all-degree chart is source-coefficient-natural.**
Fix an abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$. Fix $T_1,T_2,X:C$,
$n:\mathbb N$ and $f:T_1\to T_2$. Write $f^*$ for Hom precomposition, $\kappa_T^n$ for the
natural comparison and $\operatorname{Ext}^n(f,-)$ for Ext precomposition; the equation is
evaluated at $X$.

For $f:T_1\to T_2$, it preserves the native precomposition coefficient
$R^n(f^*);\kappa_{T_1}=\kappa_{T_2};\operatorname{Ext}^n(f,-)$.

Source: derived here. -/
@[reassoc]
lemma rightDerivedCoyonedaIsoExtFunctorObj_source {T₁ T₂ : C}
    (f : T₁ ⟶ T₂) (n : ℕ) (X : C) :
    (NatTrans.rightDerived (preadditiveCoyoneda.map f.op) n).app X ≫
        ((rightDerivedCoyonedaIsoExtFunctorObj T₁ n).app X).hom =
      ((rightDerivedCoyonedaIsoExtFunctorObj T₂ n).app X).hom ≫
        ((extFunctor n).map f.op).app X := by
  ext a
  exact DerivedCoyoneda.rightDerivedCoyonedaObjAddEquiv_source f (injectiveResolution X) n a

end CategoryTheory.Abelian
