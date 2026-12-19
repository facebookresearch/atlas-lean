/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionNaturality
public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictnessCoefficients

/-!
# Coefficient actions on the exact composition sequence

A common ring acts on M, N and P by R-linear endomorphisms commuting with
f and g and preserving F, G and H. These data induce ring actions on the
composition contribution and residual. The two obstruction actions reuse
the filtered strictness construction. Every map of the four-term sequence
commutes with these actions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uB uM uN uP

namespace LinearMap

variable {R : Type uR} [Ring R] {B : Type uB} [Ring B]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)
  (θM : B →+* Module.End R M) (θN : B →+* Module.End R N)
  (θP : B →+* Module.End R P)
  (hθf : ∀ b, f.comp (θM b) = (θN b).comp f)
  (hθg : ∀ b, g.comp (θN b) = (θP b).comp g)
  (hF : ∀ b, F ≤ F.comap (θM b))
  (hG : ∀ b, G ≤ G.comap (θN b))
  (hH : ∀ b, H ≤ H.comap (θP b))

/-- A coefficient element acts by a commuting triple on the filtered arrows. -/
def compositionCoefficientSquare (b : B) :
    FilteredCompositionSquare f g F G H f g F G H where
  source := θM b
  middle := θN b
  target := θP b
  comm_first := hθf b
  comm_second := hθg b
  map_source := hF b
  map_middle := hG b
  map_target := hH b

/-- The same coefficient data commute with g ∘ f. -/
theorem compositionCoefficient_comm (b : B) :
    (g.comp f).comp (θM b) = (θP b).comp (g.comp f) :=
  (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b).compositeSquare.comm

/-- Coefficient multiplication is composition in the order of the endomorphism ring. -/
theorem compositionCoefficientSquare_mul (a b : B) :
    f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH (a * b) =
      (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b).comp
        (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH a) := by
  apply FilteredCompositionSquare.ext
  · exact θM.map_mul a b
  · exact θN.map_mul a b
  · exact θP.map_mul a b

/-- Structural coefficient squares give a ring action on the composition residual. -/
def compositionResidualRepresentation :
    B →+* Module.End R (f.CompositionResidual g F G H) where
  toFun b :=
    (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b).residualMap
  map_zero' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ :=
      ((G.comap f ⊔ (F ⊔ (g.comp f).ker)).comap
        (H.comap (g.comp f)).subtype).mkQ_surjective x
    rw [FilteredCompositionSquare.residualMap_mk]
    have he :
        (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH 0).
          compositeSquare.preimageMap y = 0 := by
      apply Subtype.ext
      change θM 0 (y : M) = 0
      rw [θM.map_zero]
      all_goals rfl
    rw [he]
    all_goals rfl
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ :=
      ((G.comap f ⊔ (F ⊔ (g.comp f).ker)).comap
        (H.comap (g.comp f)).subtype).mkQ_surjective x
    rw [FilteredCompositionSquare.residualMap_mk]
    congr 1
    apply Subtype.ext
    change θM 1 (y : M) = (y : M)
    rw [θM.map_one]
    all_goals rfl
  map_add' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ :=
      ((G.comap f ⊔ (F ⊔ (g.comp f).ker)).comap
        (H.comap (g.comp f)).subtype).mkQ_surjective x
    rw [LinearMap.add_apply, FilteredCompositionSquare.residualMap_mk,
      FilteredCompositionSquare.residualMap_mk, FilteredCompositionSquare.residualMap_mk]
    have he :
        (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH (a + b)).
          compositeSquare.preimageMap y =
        (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH a).
          compositeSquare.preimageMap y +
        (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b).
          compositeSquare.preimageMap y := by
      apply Subtype.ext
      change θM (a + b) (y : M) = θM a (y : M) + θM b (y : M)
      rw [θM.map_add]
      all_goals rfl
    rw [he]
    all_goals rfl
  map_mul' a b := by
    change _ = _
    rw [f.compositionCoefficientSquare_mul g F G H θM θN θP hθf hθg hF hG hH]
    exact FilteredCompositionSquare.residualMap_comp _ _

/-- Structural coefficient squares give a ring action on the kernel contribution. -/
def compositionContributionRepresentation :
    B →+* Module.End R (f.CompositionKernelContribution g F G) where
  toFun b :=
    (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b).contributionMap
  map_zero' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ :=
      (((F ⊔ f.ker).comap (G.comap f).subtype).comap
        ((F ⊔ (g.comp f).ker).comap (G.comap f).subtype).subtype).mkQ_surjective x
    rw [FilteredCompositionSquare.contributionMap_mk]
    have he :
        (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH 0).
          contributionPreimageMap y = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      change θM 0 ((y : G.comap f) : M) = 0
      rw [θM.map_zero]
      all_goals rfl
    rw [he]
    all_goals rfl
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ :=
      (((F ⊔ f.ker).comap (G.comap f).subtype).comap
        ((F ⊔ (g.comp f).ker).comap (G.comap f).subtype).subtype).mkQ_surjective x
    rw [FilteredCompositionSquare.contributionMap_mk]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    change θM 1 ((y : G.comap f) : M) = ((y : G.comap f) : M)
    rw [θM.map_one]
    all_goals rfl
  map_add' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ :=
      (((F ⊔ f.ker).comap (G.comap f).subtype).comap
        ((F ⊔ (g.comp f).ker).comap (G.comap f).subtype).subtype).mkQ_surjective x
    rw [LinearMap.add_apply, FilteredCompositionSquare.contributionMap_mk,
      FilteredCompositionSquare.contributionMap_mk,
      FilteredCompositionSquare.contributionMap_mk]
    have he :
        (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH (a + b)).
          contributionPreimageMap y =
        (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH a).
          contributionPreimageMap y +
        (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b).
          contributionPreimageMap y := by
      apply Subtype.ext
      apply Subtype.ext
      change θM (a + b) ((y : G.comap f) : M) =
        θM a ((y : G.comap f) : M) + θM b ((y : G.comap f) : M)
      rw [θM.map_add]
      all_goals rfl
    rw [he]
    all_goals rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ :=
      (((F ⊔ f.ker).comap (G.comap f).subtype).comap
        ((F ⊔ (g.comp f).ker).comap (G.comap f).subtype).subtype).mkQ_surjective x
    change _ =
      (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH a).
        contributionMap
        ((f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b).
          contributionMap (Submodule.Quotient.mk y))
    rw [FilteredCompositionSquare.contributionMap_mk,
      FilteredCompositionSquare.contributionMap_mk,
      FilteredCompositionSquare.contributionMap_mk]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    change θM (a * b) ((y : G.comap f) : M) =
      θM a (θM b ((y : G.comap f) : M))
    rw [θM.map_mul]
    all_goals rfl

variable (hsource : F ≤ G.comap f) (htarget : G ≤ H.comap g)

/-- The composition comparison commutes with the two existing obstruction coefficient actions. -/
theorem compositionComparison_coefficient (b : B) :
    ((g.comp f).obstructionCoefficientRepresentation F H θM θP
      (f.compositionCoefficient_comm g F G H θM θN θP hθf hθg hF hG hH) hF hH b).comp
        (f.compositionObstructionMap g F G H htarget) =
      (f.compositionObstructionMap g F G H htarget).comp
        (f.obstructionCoefficientRepresentation F G θM θN hθf hF hG b) :=
  FilteredCompositionSquare.obstructionMap_comparison
    (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b)
    htarget htarget

/-- The residual projection commutes with the composite and residual coefficient actions. -/
theorem compositionResidualProjection_coefficient (b : B) :
    (f.compositionResidualRepresentation g F G H θM θN θP hθf hθg hF hG hH b).comp
      (f.compositionResidualProjection g F G H) =
    (f.compositionResidualProjection g F G H).comp
      ((g.comp f).obstructionCoefficientRepresentation F H θM θP
        (f.compositionCoefficient_comm g F G H θM θN θP hθf hθg hF hG hH) hF hH b) :=
  FilteredCompositionSquare.residualMap_projection
    (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b)

/-- The contribution injection commutes with its coefficient action and that on O(f). -/
theorem compositionContribution_coefficient (b : B) :
    (f.obstructionCoefficientRepresentation F G θM θN hθf hF hG b).comp
        (f.compositionImageRow g F G).f.hom =
      (f.compositionImageRow g F G).f.hom.comp
        (f.compositionContributionRepresentation g F G H θM θN θP hθf hθg hF hG hH b) :=
  FilteredCompositionSquare.contributionMap_inclusion
    (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b)

end LinearMap
