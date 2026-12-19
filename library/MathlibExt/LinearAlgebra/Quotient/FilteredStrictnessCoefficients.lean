/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictnessNaturality

/-!
# Coefficient actions on strictness obstructions

Let a ring `B` act through `R`-linear endomorphisms of `M` and `N`,
preserving `F,G` and intertwining `f`. These structural squares induce
a ring representation on the strictness obstruction. Noncommutative
coefficient rings and noninvertible coefficient maps are allowed.
Intertwining squares induce intertwining obstruction maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uB uM uN uM' uN'

namespace LinearMap

variable {R : Type uR} [Ring R] {B : Type uB} [Ring B]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N) (F : Submodule R M) (G : Submodule R N)
  (θM : B →+* Module.End R M) (θN : B →+* Module.End R N)
  (hθ : ∀ b, f.comp (θM b) = (θN b).comp f)
  (hF : ∀ b, F ≤ F.comap (θM b))
  (hG : ∀ b, G ≤ G.comap (θN b))

/-- A coefficient element defines a commuting endomorphism square
of the filtered linear map.
-/
def coefficientStrictnessSquare (b : B) : StrictnessSquare f F G f F G where
  source := θM b
  target := θN b
  comm := hθ b
  map_source := hF b
  map_target := hG b

private theorem coefficientStrictnessSquare_zero :
    f.coefficientStrictnessSquare F G θM θN hθ hF hG 0 =
      StrictnessSquare.zero f F G f F G := by
  apply StrictnessSquare.ext
  · exact θM.map_zero
  · exact θN.map_zero

private theorem coefficientStrictnessSquare_one :
    f.coefficientStrictnessSquare F G θM θN hθ hF hG 1 =
      StrictnessSquare.identity f F G := by
  apply StrictnessSquare.ext
  · exact θM.map_one
  · exact θN.map_one

private theorem coefficientStrictnessSquare_add (a b : B) :
    f.coefficientStrictnessSquare F G θM θN hθ hF hG (a + b) =
      (f.coefficientStrictnessSquare F G θM θN hθ hF hG a).add
        (f.coefficientStrictnessSquare F G θM θN hθ hF hG b) := by
  apply StrictnessSquare.ext
  · exact θM.map_add a b
  · exact θN.map_add a b

private theorem coefficientStrictnessSquare_mul (a b : B) :
    f.coefficientStrictnessSquare F G θM θN hθ hF hG (a * b) =
      (f.coefficientStrictnessSquare F G θM θN hθ hF hG b).comp
        (f.coefficientStrictnessSquare F G θM θN hθ hF hG a) := by
  apply StrictnessSquare.ext
  · change θM (a * b) = θM a * θM b
    exact θM.map_mul a b
  · change θN (a * b) = θN a * θN b
    exact θN.map_mul a b

/-- Structural coefficient squares give a ring representation on
`f⁻¹(G)/(F + ker f)`. Multiplication retains the endomorphism order.
-/
def obstructionCoefficientRepresentation :
    B →+* Module.End R (f.StrictnessObstruction F G) where
  toFun b := (f.coefficientStrictnessSquare F G θM θN hθ hF hG b).obstructionMap
  map_zero' := by
    rw [f.coefficientStrictnessSquare_zero F G θM θN hθ hF hG]
    exact StrictnessSquare.obstructionMap_zero
  map_one' := by
    rw [f.coefficientStrictnessSquare_one F G θM θN hθ hF hG]
    exact StrictnessSquare.obstructionMap_identity
  map_add' a b := by
    rw [f.coefficientStrictnessSquare_add F G θM θN hθ hF hG a b]
    exact (f.coefficientStrictnessSquare F G θM θN hθ hF hG a).obstructionMap_add
      (f.coefficientStrictnessSquare F G θM θN hθ hF hG b)
  map_mul' a b := by
    rw [f.coefficientStrictnessSquare_mul F G θM θN hθ hF hG a b]
    exact (f.coefficientStrictnessSquare F G θM θN hθ hF hG b).obstructionMap_comp
      (f.coefficientStrictnessSquare F G θM θN hθ hF hG a)

/-- The coefficient representation reads a represented obstruction
class through the coefficient's source endomorphism.
-/
theorem obstructionCoefficientRepresentation_mk (b : B) (x : G.comap f) :
    f.obstructionCoefficientRepresentation F G θM θN hθ hF hG b
        (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ((f.coefficientStrictnessSquare F G θM θN hθ hF hG b).preimageMap x) := rfl

/-- A zero coefficient acts as the zero obstruction map. This is a
consequence of the ring representation, not a new vanishing premise.
-/
theorem obstructionCoefficientRepresentation_zero :
    f.obstructionCoefficientRepresentation F G θM θN hθ hF hG 0 = 0 :=
  (f.obstructionCoefficientRepresentation F G θM θN hθ hF hG).map_zero

section Naturality

variable {M' : Type uM'} [AddCommGroup M'] [Module R M']
  {N' : Type uN'} [AddCommGroup N'] [Module R N']
  (f' : M' →ₗ[R] N') (F' : Submodule R M') (G' : Submodule R N')
  (θM' : B →+* Module.End R M') (θN' : B →+* Module.End R N')
  (hθ' : ∀ b, f'.comp (θM' b) = (θN' b).comp f')
  (hF' : ∀ b, F' ≤ F'.comap (θM' b))
  (hG' : ∀ b, G' ≤ G'.comap (θN' b))
  (S : StrictnessSquare f F G f' F' G')
  (hSM : ∀ b, S.source.comp (θM b) = (θM' b).comp S.source)
  (hSN : ∀ b, S.target.comp (θN b) = (θN' b).comp S.target)

private theorem coefficient_square_intertwining (b : B) :
    (f.coefficientStrictnessSquare F G θM θN hθ hF hG b).comp S =
      S.comp (f'.coefficientStrictnessSquare F' G' θM' θN' hθ' hF' hG' b) := by
  apply StrictnessSquare.ext
  · exact hSM b
  · exact hSN b

/-- A square intertwining the two source and target coefficient
actions also intertwines their derived obstruction representations.
-/
theorem obstructionCoefficientRepresentation_naturality (b : B) :
    S.obstructionMap.comp
        (f.obstructionCoefficientRepresentation F G θM θN hθ hF hG b) =
      (f'.obstructionCoefficientRepresentation F' G' θM' θN' hθ' hF' hG' b).comp
        S.obstructionMap := by
  change S.obstructionMap.comp
      (f.coefficientStrictnessSquare F G θM θN hθ hF hG b).obstructionMap =
    (f'.coefficientStrictnessSquare F' G' θM' θN' hθ' hF' hG' b).obstructionMap.comp
      S.obstructionMap
  rw [← StrictnessSquare.obstructionMap_comp, ← StrictnessSquare.obstructionMap_comp]
  rw [coefficient_square_intertwining f F G θM θN hθ hF hG
    f' F' G' θM' θN' hθ' hF' hG' S hSM hSN b]

end Naturality

end LinearMap
