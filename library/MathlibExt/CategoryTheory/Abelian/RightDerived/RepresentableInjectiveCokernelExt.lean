/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveEmbeddingComparison
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits

/-!
# The original representable injective-cokernel chart computes native Ext one

Fix $T$ in an abelian category with native injective resolutions, enough
injectives, derived categories and small native Ext groups in the hom universe.
Let $H_T=\operatorname{Hom}(T,-)$ be the native additive-group representable.
For an actual short exact $0\to X\to I\to Y\to0$ with injective $I$,
both $R^1H_T(X)$ and native $\operatorname{Ext}^1(T,X)$ are earned cokernels
of the same original map $\operatorname{Hom}(T,I)\to\operatorname{Hom}(T,Y)$.

The first chart is the exported original right-derived comparison. The second
is obtained from native Ext exactness and the vanishing of positive Ext into
the actual injective middle object. Their composite has the specified original
connecting-boundary normalization proved below. The final degree-one names
reuse the canonical all-degree derived-Coyoneda comparison. Neither construction
has a supplied model or comparison-isomorphism premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{v} C] [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory AddCommGrpCat.{v}]

/-- **The native additive representable.** $H_T(X)=\operatorname{Hom}(T,X)$,
with postcomposition as its original object-map action.

Source: derived here. -/
abbrev originalRepresentable (T : C) : C ⥤ AddCommGrpCat.{v} :=
  preadditiveCoyoneda.obj (Opposite.op T)

/-- **The actual Ext connecting map from original Hom.** For short exact $S$,
$d_S:\operatorname{Hom}(T,S_3)\to\operatorname{Ext}^1(T,S_1)$ sends
$f$ to $\operatorname{Ext.mk}_0(f);[S]$.

Source: derived here. -/
def representableExtOneConnecting (T : C) (S : ShortComplex C) (hS : S.ShortExact) :
    (originalRepresentable T).obj S.X₃ ⟶ AddCommGrpCat.of (Ext.{v} T S.X₁ 1) :=
  AddCommGrpCat.ofHom ((hS.extClass.postcomp T (show 0 + 1 = 1 from rfl)).comp
    Ext.addEquiv₀.symm.toAddMonoidHom)

/-- **The original connecting readout is native Ext composition.**
$d_S(f)=\operatorname{Ext.mk}_0(f);[S]$.

Source: derived here. -/
lemma representableExtOneConnecting_apply (T : C) (S : ShortComplex C)
    (hS : S.ShortExact) (f : T ⟶ S.X₃) :
    representableExtOneConnecting T S hS f = (Ext.mk₀ f).comp hS.extClass (zero_add 1) := rfl

/-- **The original Hom projection is killed by the native Ext connecting map.**
$H_T(S.g);d_S=0$ follows from the native short exact Ext class relation.

Source: derived here. -/
lemma representableExtOneConnecting_zero (T : C) (S : ShortComplex C)
    (hS : S.ShortExact) :
    (originalRepresentable T).map S.g ≫ representableExtOneConnecting T S hS = 0 := by
  ext f
  change (Ext.mk₀ (f ≫ S.g)).comp hS.extClass (zero_add 1) = 0
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    hS.comp_extClass, Ext.comp_zero]

/-- **The original Hom/Ext connecting segment is an actual short complex.**
Its maps are $H_T(S.g)$ and $d_S$, with the original zero composite.

Source: derived here. -/
def representableExtOneShortComplex (T : C) (S : ShortComplex C) (hS : S.ShortExact) :
    ShortComplex AddCommGrpCat.{v} :=
  ShortComplex.mk _ _ (representableExtOneConnecting_zero T S hS)

/-- **Native Ext exactness retains the same original Hom segment.**
$H_T(S_2)\to H_T(S_3)\to\operatorname{Ext}^1(T,S_1)$ is exact.

Source: derived here. -/
lemma representableExtOneShortComplex_exact (T : C) (S : ShortComplex C)
    (hS : S.ShortExact) : (representableExtOneShortComplex T S hS).Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro f hf
  change (Ext.mk₀ f).comp hS.extClass (zero_add 1) = 0 at hf
  obtain ⟨e, he⟩ := Ext.covariant_sequence_exact₃ T hS (Ext.mk₀ f) (n₁ := 1) rfl hf
  refine ⟨Ext.addEquiv₀ e, ?_⟩
  change (Ext.addEquiv₀ e) ≫ S.g = f
  apply (Ext.mk₀_bijective _ _).1
  rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
  exact he

/-- **The actual injective middle makes the native Ext connecting map epic.**
With injective $S_2$, every $\operatorname{Ext}^1(T,S_1)$ class is the
connecting image of an original $T\to S_3$ map.

Source: derived here. -/
lemma representableExtOneConnecting_epi (T : C) (S : ShortComplex C)
    (hS : S.ShortExact) [Injective S.X₂] : Epi (representableExtOneConnecting T S hS) := by
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro e
  have hz : e.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨f, hf⟩ := Ext.covariant_sequence_exact₁ T hS e hz (n₀ := 0) rfl
  refine ⟨Ext.addEquiv₀ f, ?_⟩
  rw [representableExtOneConnecting_apply, Ext.mk₀_addEquiv₀_apply]
  exact hf

/-- **The original Hom projection descends to native Ext one.**
$q_S:\operatorname{coker}H_T(S.g)\to\operatorname{Ext}^1(T,S_1)$ is the
native cokernel descent of $d_S$.

Source: derived here. -/
def representableExtOneCokernelComparison (T : C) (S : ShortComplex C)
    (hS : S.ShortExact) :
    cokernel ((originalRepresentable T).map S.g) ⟶ AddCommGrpCat.of (Ext.{v} T S.X₁ 1) :=
  cokernel.desc _ (representableExtOneConnecting T S hS)
    (representableExtOneConnecting_zero T S hS)

/-- **The original cokernel comparison retains the native Ext boundary.**
$\pi;q_S=d_S$.

Source: derived here. -/
@[reassoc (attr := simp)]
lemma representableExtOneCokernelComparison_projection
    (T : C) (S : ShortComplex C) (hS : S.ShortExact) :
    cokernel.π ((originalRepresentable T).map S.g) ≫
        representableExtOneCokernelComparison T S hS =
      representableExtOneConnecting T S hS := cokernel.π_desc _ _ _

/-- **The native Ext chart is earned for an actual injective middle.**
$q_S$ is mono by exactness and epi by native Ext vanishing into $S_2$.

Source: derived here. -/
lemma representableExtOneCokernelComparison_isIso (T : C) (S : ShortComplex C)
    (hS : S.ShortExact) [Injective S.X₂] :
    IsIso (representableExtOneCokernelComparison T S hS) := by
  letI : Mono (representableExtOneCokernelComparison T S hS) :=
    (representableExtOneShortComplex_exact T S hS).mono_cokernelDesc
  letI := representableExtOneConnecting_epi T S hS
  letI : Epi (representableExtOneCokernelComparison T S hS) := by
    dsimp only [representableExtOneCokernelComparison]
    infer_instance
  exact isIso_of_mono_of_epi _

/-- **The same original mapped Hom cokernel computes native Ext one.**
For injective $S_2$, $\operatorname{coker}H_T(S.g)\cong\operatorname{Ext}^1(T,S_1)$.

Source: derived here. -/
def representableExtOneCokernelIso (T : C) (S : ShortComplex C)
    (hS : S.ShortExact) [Injective S.X₂] :
    cokernel ((originalRepresentable T).map S.g) ≅ AddCommGrpCat.of (Ext.{v} T S.X₁ 1) := by
  letI := representableExtOneCokernelComparison_isIso T S hS
  exact asIso (representableExtOneCokernelComparison T S hS)

/-- **The original short-exact boundary has its specified two-chart comparison.**
For injective $S_2$, the composite of the two earned cokernel charts gives
$R^1H_T(S_1)\cong\operatorname{Ext}^1(T,S_1)$ with the original
connecting-boundary normalization below.

Source: derived here. -/
def rightDerivedOneRepresentableBoundaryIso (T : C) (S : ShortComplex C)
    (hS : S.ShortExact) [Injective S.X₂] :
    ((originalRepresentable T).rightDerived 1).obj S.X₁ ≅
      AddCommGrpCat.of (Ext.{v} T S.X₁ 1) :=
  ((originalRepresentable T).nativeInjectiveCokernelIso S hS).symm ≪≫
    representableExtOneCokernelIso T S hS

/-- **The original two-chart comparison computes the specified Ext boundary.**
For injective $S_2$, one has
$\delta_{H_T};\kappa_{S,\partial}=d_S$, where $d_S(f)=\operatorname{Ext.mk}_0(f);[S]$.
This law concerns the original short-exact boundary chart.

Source: derived here. -/
@[reassoc]
lemma rightDerivedOneRepresentableBoundaryIso_connecting
    (T : C) (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] :
    (originalRepresentable T).nativeRightDerivedZeroConnecting S hS ≫
        (rightDerivedOneRepresentableBoundaryIso T S hS).hom =
      representableExtOneConnecting T S hS := by
  rw [rightDerivedOneRepresentableBoundaryIso, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc,
    (originalRepresentable T).nativeInjectiveCokernelIso_connecting_inv S hS]
  change cokernel.π ((originalRepresentable T).map S.g) ≫
    representableExtOneCokernelComparison T S hS = representableExtOneConnecting T S hS
  exact representableExtOneCokernelComparison_projection T S hS

/-- **The degree-one name reuses the canonical all-degree Coyoneda comparison.**
For the given $T,S$, this is the canonical natural isomorphism
$R^1H_T(S_1)\cong\operatorname{Ext}^1(T,S_1)$ evaluated at $S_1$.
The sequence arguments retain the existing caller interface.

Source: derived here. -/
def rightDerivedOneRepresentableExtIso (T : C) (S : ShortComplex C)
    (hS : S.ShortExact) [Injective S.X₂] :
    ((originalRepresentable T).rightDerived 1).obj S.X₁ ≅
      AddCommGrpCat.of (Ext.{v} T S.X₁ 1) :=
  (Abelian.rightDerivedCoyonedaIsoExtFunctorObj T 1).app S.X₁

/-- **The original object caller uses the canonical degree-one comparison.**
$R^1H_T(X)\cong\operatorname{Ext}^1(T,X)$ is the existing canonical
all-degree natural isomorphism evaluated at degree one and $X$.

Source: derived here. -/
def rightDerivedOneRepresentableExtIsoChosen (T X : C) :
    ((originalRepresentable T).rightDerived 1).obj X ≅
      AddCommGrpCat.of (Ext.{v} T X 1) :=
  (Abelian.rightDerivedCoyonedaIsoExtFunctorObj T 1).app X

end CategoryTheory
