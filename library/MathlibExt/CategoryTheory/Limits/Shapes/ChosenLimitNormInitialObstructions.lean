/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ChosenLimitNormIndexTransformations
public import MathlibExt.CategoryTheory.Abelian.NormCompositionSharpOuterRows

/-!
# Obstruction and sharp exactness under actual initial restrictions

The positive norm-composition boundary commutes with the actual index
coefficient. When both restrictions are initial, the induced kernel and
cokernel coefficients are invertible. Vanishing of the actual boundary,
and hence short exactness of either outer row, is then equivalent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor

universe uJ vJ uK vK uC vC

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J] {K : Type uK} [Category.{vK} K]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  (A : J ⥤ C) {E₁ E₂ : K ⥤ J}
  [HasLimit A] [HasLimit (E₁ ⋙ A)] [HasLimit (E₂ ⋙ A)]
  (θ : A ⟶ A) (σ : E₁ ⟶ E₂) (d k l : ℕ)

/-- **The positive norm boundary retains the actual index coefficient.**
Let \(J,K\) be categories, \(C\) abelian, \(A:J\to C\),
\(E_1,E_2:K\to J\), \(\theta:A\to A\), \(\sigma:E_1\to E_2\), and
\(d,k,l\in\mathbb N\), with the two restricted limits existing. Set
\(a_i=N_d^k(\lim(E_i\theta))\), \(b_i=N_{dk}^l(\lim(E_i\theta))\),
\(p=\lim(\sigma A)\), and \(\delta_i=\iota_{b_i};\pi_{a_i}\). Then
\[\ker(p) ;\delta_2=\delta_1;\operatorname{coker}(p).\]
The two coefficient maps use the proved norm squares. This is the original
positive boundary naturality, with no assumed connecting square.

Source: derived here.
-/
theorem chosenLimitIndex_boundary_naturality :
    kernel.map (normMap (limMap (whiskerLeft E₁ θ)) (d * k) l)
        (normMap (limMap (whiskerLeft E₂ θ)) (d * k) l)
        (limMap (whiskerRight σ A)) (limMap (whiskerRight σ A))
        (actualLimit_index_norm_square A θ σ (d * k) l) ≫
      normCompositeBoundary (normMap (limMap (whiskerLeft E₂ θ)) d k)
        (normMap (limMap (whiskerLeft E₂ θ)) (d * k) l) =
    normCompositeBoundary (normMap (limMap (whiskerLeft E₁ θ)) d k)
        (normMap (limMap (whiskerLeft E₁ θ)) (d * k) l) ≫
      cokernel.map (normMap (limMap (whiskerLeft E₁ θ)) d k)
        (normMap (limMap (whiskerLeft E₂ θ)) d k)
        (limMap (whiskerRight σ A)) (limMap (whiskerRight σ A))
        (actualLimit_index_norm_square A θ σ d k) :=
  normCompositeBoundary_naturality _ _ _ _ _ _ _ _ _

/-- **Two initial restrictions have equivalent zero norm obstructions.**
Let \(E_1,E_2:K\to J\) be initial, \(C\) abelian, \(A:J\to C\),
\(\theta:A\to A\), \(\sigma:E_1\to E_2\), and \(d,k,l\in\mathbb N\),
with the displayed limits existing. For the two actual finite norm pairs,
\[\delta_{E_1}=0\quad\Longleftrightarrow\quad\delta_{E_2}=0.\]
Both native coefficients in the proved positive boundary square are
isomorphisms. Cancelling them earns the equivalence; neither zero
obstruction nor an output isomorphism is assumed as input.

Source: derived here.
-/
theorem chosenLimitIndex_boundary_zero_iff [E₁.Initial] [E₂.Initial] :
    normCompositeBoundary (normMap (limMap (whiskerLeft E₁ θ)) d k)
        (normMap (limMap (whiskerLeft E₁ θ)) (d * k) l) = 0 ↔
      normCompositeBoundary (normMap (limMap (whiskerLeft E₂ θ)) d k)
        (normMap (limMap (whiskerLeft E₂ θ)) (d * k) l) = 0 := by
  letI := actualLimit_index_transformation_isIso A σ
  let κ := kernel.map (normMap (limMap (whiskerLeft E₁ θ)) (d * k) l)
    (normMap (limMap (whiskerLeft E₂ θ)) (d * k) l)
    (limMap (whiskerRight σ A)) (limMap (whiskerRight σ A))
    (actualLimit_index_norm_square A θ σ (d * k) l)
  let Q := cokernel.map (normMap (limMap (whiskerLeft E₁ θ)) d k)
    (normMap (limMap (whiskerLeft E₂ θ)) d k)
    (limMap (whiskerRight σ A)) (limMap (whiskerRight σ A))
    (actualLimit_index_norm_square A θ σ d k)
  haveI : IsIso κ := by dsimp [κ]; infer_instance
  haveI : IsIso Q := by dsimp [Q]; infer_instance
  have h := chosenLimitIndex_boundary_naturality A θ σ d k l
  change κ ≫ _ = _ ≫ Q at h
  constructor
  · intro hz
    apply (cancel_epi κ).1
    simpa only [hz, Limits.zero_comp, Limits.comp_zero] using h
  · intro hz
    apply (cancel_mono Q).1
    simpa only [hz, Limits.zero_comp, Limits.comp_zero] using h.symm

/-- **Initial restrictions preserve sharp short exactness of the norm kernel row.**
Let \(E_1,E_2:K\to J\) be initial, \(C\) abelian, \(A:J\to C\),
\(\theta:A\to A\), \(\sigma:E_1\to E_2\), and \(d,k,l\in\mathbb N\).
With \(a_i=N_d^k(\lim(E_i\theta))\), \(b_i=N_{dk}^l(\lim(E_i\theta))\),
and the displayed limits existing,
\[[\ker a_1\to\ker(a_1b_1)\to\ker b_1]\text{ is short exact}
\Longleftrightarrow
[\ker a_2\to\ker(a_2b_2)\to\ker b_2]\text{ is short exact}.\]
The existing sharp boundary criterion and proved zero-obstruction
equivalence apply to the actual rows, without exact limit-functor premises.

Source: derived here.
-/
theorem chosenLimitIndex_kernelRow_shortExact_iff [E₁.Initial] [E₂.Initial] :
    (normCompositeKernelRow (normMap (limMap (whiskerLeft E₁ θ)) d k)
      (normMap (limMap (whiskerLeft E₁ θ)) (d * k) l)).ShortExact ↔
    (normCompositeKernelRow (normMap (limMap (whiskerLeft E₂ θ)) d k)
      (normMap (limMap (whiskerLeft E₂ θ)) (d * k) l)).ShortExact := by
  rw [normCompositeKernelRow_shortExact_iff, normCompositeKernelRow_shortExact_iff]
  exact chosenLimitIndex_boundary_zero_iff A θ σ d k l

/-- **Initial restrictions preserve sharp short exactness of the norm quotient row.**
Let \(E_1,E_2:K\to J\) be initial, \(C\) abelian, \(A:J\to C\),
\(\theta:A\to A\), \(\sigma:E_1\to E_2\), and \(d,k,l\in\mathbb N\).
For \(a_i=N_d^k(\lim(E_i\theta))\), \(b_i=N_{dk}^l(\lim(E_i\theta))\),
assuming the displayed limits exist,
\[[\operatorname{coker}a_1\to\operatorname{coker}(a_1b_1)
\to\operatorname{coker}b_1]\text{ is short exact}
\Longleftrightarrow
[\operatorname{coker}a_2\to\operatorname{coker}(a_2b_2)
\to\operatorname{coker}b_2]\text{ is short exact}.\]
The native positive boundary remains the exact obstruction on each side;
no assumed quotient model or coefficient exactness is needed.

Source: derived here.
-/
theorem chosenLimitIndex_cokernelRow_shortExact_iff [E₁.Initial] [E₂.Initial] :
    (normCompositeCokernelRow (normMap (limMap (whiskerLeft E₁ θ)) d k)
      (normMap (limMap (whiskerLeft E₁ θ)) (d * k) l)).ShortExact ↔
    (normCompositeCokernelRow (normMap (limMap (whiskerLeft E₂ θ)) d k)
      (normMap (limMap (whiskerLeft E₂ θ)) (d * k) l)).ShortExact := by
  rw [normCompositeCokernelRow_shortExact_iff, normCompositeCokernelRow_shortExact_iff]
  exact chosenLimitIndex_boundary_zero_iff A θ σ d k l

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
