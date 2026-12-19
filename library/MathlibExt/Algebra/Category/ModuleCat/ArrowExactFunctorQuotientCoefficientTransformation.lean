/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorRangeCoefficientTransformation
public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorQuotientComparison

/-!
# Arbitrary coefficient transformations and literal kernel quotients

Native first-isomorphism chart naturality transports the actual range
transformation equation to the literal kernel quotients. The coefficient
transformation may be noninvertible; its native mapArrowFunctor square
retains the original source and target components.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u u' v w
variable {R : Type u} {S : Type u'} [Ring R] [Ring S]
  (F G : ModuleCat.{v} S ⥤ ModuleCat.{w} R)
  [∀ {X Y Z : ModuleCat.{v} S} (f : X ⟶ Z) (g : Y ⟶ Z), PreservesLimit (cospan f g) F]
  [∀ {X Y Z : ModuleCat.{v} S} (f : X ⟶ Y) (g : X ⟶ Z), PreservesColimit (span f g) F]
  [∀ {X Y Z : ModuleCat.{v} S} (f : X ⟶ Z) (g : Y ⟶ Z), PreservesLimit (cospan f g) G]
  [∀ {X Y Z : ModuleCat.{v} S} (f : X ⟶ Y) (g : X ⟶ Z), PreservesColimit (span f g) G]
  (θ : F ⟶ G)

/-- **Literal quotient comparisons intertwine arbitrary coefficient transformations.**
For rings $S,R$, actual finite-image-preserving $F,G$ above, and arbitrary
$\theta:F\to G$, the quotient map of its native arrow square followed by the
comparison for $G$ equals the comparison for $F$ followed by $\theta$ on the
original quotient. No component of $\theta$ is assumed invertible, monic or epic.

Fix rings $S,R$ and $F,G:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit, with arbitrary $\theta:F\to G$. For $f:M\to_S N$, put
$A_S(f)=\operatorname{range}f$, $Q_S(f)=M/\ker f$, and let $c_f:Q_S(f)\simeq A_S(f)$ be the chart.

Source: derived here.
-/
theorem actualArrowKernelQuotientExactFunctorIso_coefficient_transformation
    (f : Arrow (ModuleCat.{v} S)) :
    (actualArrowKernelQuotientFunctor R).map (actualArrowCoefficientSquare F G θ f) ≫
        ((actualArrowKernelQuotientExactFunctorIso G).app f).hom =
      ((actualArrowKernelQuotientExactFunctorIso F).app f).hom ≫
        θ.app ((actualArrowKernelQuotientFunctor S).obj f) := by
  let a := actualArrowCoefficientSquare F G θ f
  let c := ((actualArrowKernelQuotientRangeIso S).app f).hom
  let c₀ := ((actualArrowKernelQuotientRangeIso R).app (F.mapArrow.obj f)).hom
  let c₁ := ((actualArrowKernelQuotientRangeIso R).app (G.mapArrow.obj f)).hom
  let q₀ := ((actualArrowKernelQuotientExactFunctorIso F).app f).hom
  let q₁ := ((actualArrowKernelQuotientExactFunctorIso G).app f).hom
  let r₀ := ((actualArrowRangeExactFunctorIso F).app f).hom
  let r₁ := ((actualArrowRangeExactFunctorIso G).app f).hom
  let m := (actualArrowKernelQuotientFunctor R).map a
  let n := (actualArrowRangeFunctor R).map a
  let b := θ.app ((actualArrowKernelQuotientFunctor S).obj f)
  let d := θ.app ((actualArrowRangeFunctor S).obj f)
  have h₀ : q₀ ≫ F.map c = c₀ ≫ r₀ := actualArrowKernelQuotientExactFunctorIso_hom_chart F f
  have h₁ : q₁ ≫ G.map c = c₁ ≫ r₁ := actualArrowKernelQuotientExactFunctorIso_hom_chart G f
  have hn : m ≫ c₁ = c₀ ≫ n := (actualArrowKernelQuotientRangeIso R).hom.naturality a
  have hr : n ≫ r₁ = r₀ ≫ d := actualArrowRangeExactFunctorIso_coefficient_transformation F G θ f
  have he : F.map c ≫ d = b ≫ G.map c := θ.naturality c
  apply (cancel_mono (G.map c)).1
  change (m ≫ q₁) ≫ G.map c = (q₀ ≫ b) ≫ G.map c
  calc
    (m ≫ q₁) ≫ G.map c = m ≫ (c₁ ≫ r₁) := by rw [Category.assoc, h₁]
    _ = (m ≫ c₁) ≫ r₁ := (Category.assoc _ _ _).symm
    _ = (c₀ ≫ n) ≫ r₁ := by rw [hn]
    _ = c₀ ≫ (n ≫ r₁) := Category.assoc _ _ _
    _ = c₀ ≫ (r₀ ≫ d) := congrArg (fun t => c₀ ≫ t) hr
    _ = (c₀ ≫ r₀) ≫ d := (Category.assoc _ _ _).symm
    _ = (q₀ ≫ F.map c) ≫ d := by rw [h₀]
    _ = q₀ ≫ (F.map c ≫ d) := Category.assoc _ _ _
    _ = q₀ ≫ (b ≫ G.map c) := congrArg (fun t => q₀ ≫ t) he
    _ = (q₀ ≫ b) ≫ G.map c := (Category.assoc _ _ _).symm

end ModuleCat
