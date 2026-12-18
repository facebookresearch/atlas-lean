/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveCokernelCoefficients

/-!
# Original short-exact diagrams and injective-cokernel comparisons

For a morphism $f:S\to T$ of actual short exact sequences, the original
mapped square on $S.g,T.g$ induces a cokernel map $Q_F(f)$. Native
connecting naturality gives $Q_F(f);\kappa_T=\kappa_S;R^1F(f_1)$.
Thus for injective middle objects the ordinary derived map is computed by
the same two earned original cokernel charts.

The construction preserves identity, composition and arbitrary coefficient
transformations. It depends on the original sequence morphism, not a chosen
model comparison supplied as an outcome.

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

/-- **An original sequence morphism gives a mapped cokernel morphism.**
$Q_F(f):\operatorname{coker}F(S.g)\to\operatorname{coker}F(T.g)$
comes from the actual second and third components of $f:S\to T$.

Source: derived here. -/
def nativeInjectiveCokernelMap {S T : ShortComplex C} (f : S ⟶ T) :
    cokernel (F.map S.g) ⟶ cokernel (F.map T.g) :=
  cokernel.map _ _ (F.map f.τ₂) (F.map f.τ₃) (by
    rw [← F.map_comp, ← F.map_comp]
    exact F.congr_map f.comm₂₃.symm)

/-- **The mapped sequence cokernel map preserves the original projection.**
$\pi_S;Q_F(f)=F(f_3);\pi_T$.

Source: derived here. -/
@[reassoc (attr := simp)]
lemma nativeInjectiveCokernelMap_projection {S T : ShortComplex C} (f : S ⟶ T) :
    cokernel.π (F.map S.g) ≫ F.nativeInjectiveCokernelMap f =
      F.map f.τ₃ ≫ cokernel.π (F.map T.g) :=
  cokernel.π_desc _ _ _

/-- **The original sequence identity induces the quotient identity.**
$Q_F(\mathrm{id}_S)=\mathrm{id}$.

Source: derived here. -/
@[simp]
lemma nativeInjectiveCokernelMap_id (S : ShortComplex C) :
    F.nativeInjectiveCokernelMap (𝟙 S) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (F.map S.g))).1
  simp only [nativeInjectiveCokernelMap_projection, ShortComplex.id_τ₃,
    F.map_id, Category.id_comp, Category.comp_id]

/-- **Composing original diagrams composes their quotient maps.**
$Q_F(f;g)=Q_F(f);Q_F(g)$.

Source: derived here. -/
@[reassoc]
lemma nativeInjectiveCokernelMap_comp {S T U : ShortComplex C}
    (f : S ⟶ T) (g : T ⟶ U) :
    F.nativeInjectiveCokernelMap (f ≫ g) =
      F.nativeInjectiveCokernelMap f ≫ F.nativeInjectiveCokernelMap g := by
  apply (cancel_epi (cokernel.π (F.map S.g))).1
  simp only [nativeInjectiveCokernelMap_projection,
    nativeInjectiveCokernelMap_projection_assoc, ShortComplex.comp_τ₃,
    F.map_comp, Category.assoc]

/-- **The original injective-cokernel comparison preserves actual diagrams.**
$Q_F(f);\kappa_T=\kappa_S;R^1F(f_1)$ for actual short exact $S,T$.

Source: derived here. -/
@[reassoc]
lemma nativeInjectiveCokernelComparison_naturality {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) :
    F.nativeInjectiveCokernelMap f ≫ F.nativeInjectiveCokernelComparison T hT =
      F.nativeInjectiveCokernelComparison S hS ≫ (F.rightDerived 1).map f.τ₁ := by
  apply (cancel_epi (cokernel.π (F.map S.g))).1
  calc
    _ = F.map f.τ₃ ≫ F.nativeRightDerivedZeroConnecting T hT := by
      rw [← Category.assoc, F.nativeInjectiveCokernelMap_projection,
        Category.assoc, F.nativeInjectiveCokernelComparison_projection]
    _ = F.nativeRightDerivedZeroConnecting S hS ≫ (F.rightDerived 1).map f.τ₁ :=
      F.nativeRightDerivedZeroConnecting_naturality hS hT f
    _ = _ := by rw [← Category.assoc, F.nativeInjectiveCokernelComparison_projection]

/-- **The actual derived object map is computed in the original cokernels.**
For injective $S_2,T_2$,
$R^1F(f_1)=\kappa_S^{-1};Q_F(f);\kappa_T$.

Source: derived here. -/
lemma rightDerivedOne_map_eq_nativeCokernel {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) [Injective S.X₂] [Injective T.X₂]
    (f : S ⟶ T) :
    (F.rightDerived 1).map f.τ₁ = (F.nativeInjectiveCokernelIso S hS).inv ≫
      F.nativeInjectiveCokernelMap f ≫ (F.nativeInjectiveCokernelIso T hT).hom := by
  apply (cancel_epi (F.nativeInjectiveCokernelIso S hS).hom).1
  calc
    _ = F.nativeInjectiveCokernelMap f ≫ (F.nativeInjectiveCokernelIso T hT).hom := by
      simpa only [nativeInjectiveCokernelIso_hom] using
        (F.nativeInjectiveCokernelComparison_naturality hS hT f).symm
    _ = _ := by simp only [← Category.assoc, Iso.hom_inv_id_assoc]

/-- **Coefficients and original diagrams commute on their actual cokernels.**
For $\alpha:F\to G$ and $f:S\to T$, one has
$Q_F(f);Q(\alpha)_T=Q(\alpha)_S;Q_G(f)$.

Source: derived here. -/
@[reassoc]
lemma nativeInjectiveCokernelMap_coefficient {G : C ⥤ D}
    [G.Additive] [PreservesFiniteLimits G] (α : F ⟶ G)
    {S T : ShortComplex C} (f : S ⟶ T) :
    F.nativeInjectiveCokernelMap f ≫ nativeInjectiveCokernelCoefficient α T =
      nativeInjectiveCokernelCoefficient α S ≫ G.nativeInjectiveCokernelMap f := by
  apply (cancel_epi (cokernel.π (F.map S.g))).1
  calc
    _ = (F.map f.τ₃ ≫ α.app T.X₃) ≫ cokernel.π (G.map T.g) := by
      rw [← Category.assoc, F.nativeInjectiveCokernelMap_projection,
        Category.assoc, nativeInjectiveCokernelCoefficient_projection, ← Category.assoc]
    _ = (α.app S.X₃ ≫ G.map f.τ₃) ≫ cokernel.π (G.map T.g) := by
      rw [α.naturality]
    _ = _ := by
      rw [← Category.assoc, nativeInjectiveCokernelCoefficient_projection,
        Category.assoc, G.nativeInjectiveCokernelMap_projection, Category.assoc]

end CategoryTheory.Functor
