/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Limits.Shapes.NormInitialReindexingModSixControls
public import MathlibExt.CategoryTheory.Limits.Shapes.NormPostFunctorCoefficientCubes

/-!
# Nonzero primitive coefficients for the actual chosen-limit finite norms

The twofold norm of the identity diagram endomorphism equals the actual
scalar-two chosen-limit coefficient. The previously proved coherent
coefficient-three point is therefore a genuine nonzero norm primitive.
Its native initial reindexing retains both nonzeroness and the norm-zero
equation, with no supplied model of either chosen limit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Limits.PeriodicGeneral.NormRefinement
open MathlibExtTest.NormCompositionModSixAndIntegerControls
open MathlibExtTest.NormInitialReindexingModSixControls

namespace MathlibExtTest.ActualFunctorCoefficientNormModSixControls

/-- **The actual twofold identity norm is the scalar-two diagram coefficient.**
Let \(R=\mathbb Z/6\), \(M=R\), \(A\) the constant diagram over
\(\mathrm{Discrete}(\mathrm{Fin}\,2)\), and \(d\in\mathbb N\).
For the actual chosen limit,
\[N_d^2(\lim(1_A))=\lim(a),\qquad a_i=2\,1_M.\]
The native projection square and finite norm naturality identify the
two original endomorphisms. No expected limit or scalar comparison is assumed.

Source: derived here.
-/
theorem identityDiagram_twofold_norm (d : ℕ) :
    normMap (limMap (𝟙 diagram)) d 2 = limMap doubleDiagram := by
  apply limit.hom_ext
  intro i
  have h : limMap (𝟙 diagram) ≫ limit.π diagram i =
      limit.π diagram i ≫ 𝟙 M := by
    exact limMap_π (𝟙 diagram) i
  calc
    normMap (limMap (𝟙 diagram)) d 2 ≫ limit.π diagram i =
        limit.π diagram i ≫ normMap (𝟙 M) d 2 :=
      normMap_naturality (limMap (𝟙 diagram)) (𝟙 M) (limit.π diagram i) h d 2
    _ = limit.π diagram i ≫ double := by rw [double_is_identity_norm]
    _ = limMap doubleDiagram ≫ limit.π diagram i := (limMap_π doubleDiagram i).symm

/-- **The coefficient-three point is a nonzero primitive for the actual finite norm.**
For the original two-object diagram over \(R=\mathbb Z/6\), let
\(v:M\to\lim A\) be its actual coherent coefficient-three point.
For every \(d\in\mathbb N\),
\[v\ne0,\qquad v;N_d^2(\lim(1_A))=0.\]
The equality with the original scalar-two chosen-limit coefficient and
the proved killed-point equation earn the norm primitive.

Source: derived here.
-/
theorem coherentThree_twofold_norm (d : ℕ) :
    coherentThree ≠ 0 ∧ coherentThree ≫ normMap (limMap (𝟙 diagram)) d 2 = 0 := by
  refine ⟨coherentThree_nonzero, ?_⟩
  rw [identityDiagram_twofold_norm]
  exact coherentThree_double_zero

/-- **The actual twofold identity norm on the chosen limit is not monic.**
For \(A\) the original two-object constant \(R=\mathbb Z/6\) diagram and
\(d\in\mathbb N\), the native endomorphism \(N_d^2(\lim(1_A))\) is not monic.
The actual coherent coefficient-three point is nonzero and killed.
The native norm equality retains the previously proved categorical obstruction.

Source: derived here.
-/
theorem identityDiagram_twofold_norm_not_mono (d : ℕ) :
    ¬ Mono (normMap (limMap (𝟙 diagram)) d 2) := by
  rw [identityDiagram_twofold_norm]
  exact doubleDiagram_limit_not_mono

/-- **The actual coefficient-three point is killed by the fourfold norm.**
For the two-object constant \(R=\mathbb Z/6\) diagram and \(d\in\mathbb N\),
\[v;N_d^4(\lim(1_A))=0.\]
The native factorization \(N_d^4=N_d^2;N_{2d}^2\) preserves the already
proved twofold primitive. No vanishing norm or endpoint model is assumed.

Source: derived here.
-/
theorem coherentThree_fourfold_norm (d : ℕ) :
    coherentThree ≫ normMap (limMap (𝟙 diagram)) d 4 = 0 := by
  rw [normMap_comp (limMap (𝟙 diagram)) d 2 2, ← Category.assoc]
  rw [(coherentThree_twofold_norm d).2, Limits.zero_comp]

/-- **Initial relabeling retains the nonzero actual twofold norm primitive.**
Let \(E\) be the swap equivalence of the two discrete objects,
\(A\) the constant \(\mathbb Z/6\)-module diagram, and \(d\in\mathbb N\).
For \(w=v;\operatorname{pre}_{A,E}\),
\[w\ne0,\qquad w;N_d^2(\lim(E1_A))=0.\]
The actual pre norm square transports the primitive and native initiality
retains its nonzeroness. Neither chosen limit is identified with a supplied
product or expected norm model.

Source: derived here.
-/
theorem reindexedThree_twofold_norm (d : ℕ) :
    coherentThree ≫ limit.pre diagram swapIndex ≠ 0 ∧
      (coherentThree ≫ limit.pre diagram swapIndex) ≫
        normMap (limMap (whiskerLeft swapIndex (𝟙 diagram))) d 2 = 0 := by
  refine ⟨reindexedThree_nonzero, ?_⟩
  calc
    (coherentThree ≫ limit.pre diagram swapIndex) ≫
        normMap (limMap (whiskerLeft swapIndex (𝟙 diagram))) d 2 =
      coherentThree ≫ (normMap (limMap (𝟙 diagram)) d 2 ≫
        limit.pre diagram swapIndex) := by
      rw [Category.assoc, ← chosenLimitPre_norm_square swapIndex diagram (𝟙 diagram) d 2]
    _ = (coherentThree ≫ normMap (limMap (𝟙 diagram)) d 2) ≫
        limit.pre diagram swapIndex := by rw [Category.assoc]
    _ = 0 := by rw [(coherentThree_twofold_norm d).2, Limits.zero_comp]

end MathlibExtTest.ActualFunctorCoefficientNormModSixControls
