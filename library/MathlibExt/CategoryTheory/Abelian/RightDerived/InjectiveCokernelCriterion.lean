/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeConnectingLeftExact

/-!
# An actual injective cokernel presentation detects the first right-derived object

Let $F:C\to D$ be additive and preserve finite limits between the given abelian
categories, with the native resolution and derived-category structures. For an
actual short exact $0\to X\to I\to Y\to0$ with injective middle object, the
canonical original degree-zero connecting map $F(Y)\to R^1F(X)$ is epic: its next
target $R^1F(I)$ is a zero object. Native right-derived exactness says this map
vanishes exactly when the original $F(I)\to F(Y)$ is epic. Therefore
$R^1F(X)=0$ exactly when that actual mapped projection is epic.

The same equivalence applies to the original cokernel sequence of any actual
mono $i:X\to I$ with injective $I$. No vanishing premise, substitute resolution
factory or expected model comparison is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- **The actual injective-middle projection detects $R^1F(X)$.** For native
abelian categories $C,D$, additive left-exact $F:C\to D$, and an actual short
exact $S=(0\to X\to I\xrightarrow{p}Y\to0)$ with injective $I$, one has
$\operatorname{IsZero}(R^1F(X))\ \Longleftrightarrow\ \operatorname{Epi}(F(p))$.
The canonical original connecting map is epic independently of either side.

Source: derived here. -/
lemma nativeRightDerivedOne_isZero_iff_epi_map_of_injectiveMiddle
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] :
    IsZero ((F.rightDerived 1).obj S.X₁) ↔ Epi (F.map S.g) := by
  let δ := F.nativeRightDerivedZeroConnecting S hS
  have hz : IsZero ((F.rightDerived 1).obj S.X₂) :=
    F.isZero_rightDerived_obj_injective_succ 0 S.X₂
  let T := F.nativeRightDerivedZeroConnectingLeftShortComplex S hS
  have hT : T.Exact := F.nativeRightDerivedZeroConnecting_left_exact S hS
  have hTg : T.g = 0 := hz.eq_of_tgt _ _
  haveI : Epi δ := (T.exact_iff_epi hTg).1 hT
  constructor
  · intro hX
    have hδ : δ = 0 := hX.eq_of_tgt _ _
    exact (F.epi_map_iff_nativeRightDerivedZeroConnecting_eq_zero S hS).2 hδ
  · intro hmap
    have hδ : δ = 0 :=
      (F.epi_map_iff_nativeRightDerivedZeroConnecting_eq_zero S hS).1 hmap
    exact IsZero.of_epi_eq_zero δ hδ

/-- **An actual mono into an injective object gives the cokernel criterion.**
For the same native abelian setup and an actual $i:X\to I$ with $i$ mono and
$I$ injective, write $\pi_i:I\to\operatorname{coker}(i)$ for the original native
cokernel projection. Then
$\operatorname{IsZero}(R^1F(X))\ \Longleftrightarrow\ \operatorname{Epi}(F(\pi_i))$.
The proof uses the original native short exact cokernel sequence of $i$.

Source: derived here. -/
lemma nativeRightDerivedOne_isZero_iff_epi_map_cokernel
    {X I : C} (i : X ⟶ I) [Mono i] [Injective I] :
    IsZero ((F.rightDerived 1).obj X) ↔ Epi (F.map (cokernel.π i)) := by
  let S := ShortComplex.cokernelSequence i
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact i
      mono_f := inferInstance
      epi_g := inferInstance }
  exact F.nativeRightDerivedOne_isZero_iff_epi_map_of_injectiveMiddle S hS

end CategoryTheory.Functor
