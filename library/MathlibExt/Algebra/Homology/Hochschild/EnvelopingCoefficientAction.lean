/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.TensorActionNaturality
public import Mathlib.Algebra.Algebra.Tower
public import MathlibExt.Algebra.Homology.Hochschild.ActionHomologyZero

/-!
# Enveloping actions from commuting external coefficient bimodules

An external S-bimodule structure on the original coefficient module determines its
native k-enveloping representation. When each S action commutes with each Hochschild
algebra action, this gives an S-enveloping action on Hochschild homology in every degree.
The hypothesis is retained: a general action of the Hochschild algebra's own enveloping
ring need not descend. No new bimodule category or Hochschild complex is introduced.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w s

namespace ModuleCat.Algebra.Hochschild

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {S : Type s} [Ring S] [Algebra k S]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module S M] [Module Sᵐᵒᵖ M] [SMulCommClass S Sᵐᵒᵖ M]
  [SMulCommClass S k M] [SMulCommClass Sᵐᵒᵖ k M]
  [IsScalarTower k S M] [IsScalarTower k Sᵐᵒᵖ M]

/-- The two native scalar representations commute by the original bimodule law. -/
theorem envelopingCoefficientRepresentations_commute (s : S) (t : Sᵐᵒᵖ) :
    Commute (Algebra.lsmul k k M s) (Algebra.lsmul k k M t) := by
  apply LinearMap.ext
  intro m
  change s • (t • m) = t • (s • m)
  exact smul_comm s t m

/-- The native enveloping representation of the original external coefficient bimodule. -/
def envelopingCoefficientRepresentation : S ⊗[k] Sᵐᵒᵖ →ₐ[k] Module.End k M :=
  tensorCoefficientRepresentation (Algebra.lsmul k k M : S →ₐ[k] Module.End k M)
    (Algebra.lsmul k k M : Sᵐᵒᵖ →ₐ[k] Module.End k M)
    envelopingCoefficientRepresentations_commute

/-- A pure enveloping tensor acts by the actual left and right coefficient actions. -/
@[simp]
theorem envelopingCoefficientRepresentation_tmul (s : S) (t : Sᵐᵒᵖ) (m : M) :
    envelopingCoefficientRepresentation (s ⊗ₜ[k] t) m = s • (t • m) :=
  tensorCoefficientRepresentation_tmul_apply _ _ _ s t m

variable [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M]
  [SMulCommClass Sᵐᵒᵖ A M] [SMulCommClass Sᵐᵒᵖ Aᵐᵒᵖ M]

/-- Every original left coefficient scalar commutes with the left Hochschild action. -/
theorem coefficientLeftRepresentation_left (s : S) (a : A) (m : M) :
    Algebra.lsmul k k M s (a • m) = a • Algebra.lsmul k k M s m :=
  smul_comm s a m

/-- Every original left coefficient scalar commutes with the right Hochschild action. -/
theorem coefficientLeftRepresentation_right (s : S) (a : A) (m : M) :
    Algebra.lsmul k k M s (MulOpposite.op a • m) =
      MulOpposite.op a • Algebra.lsmul k k M s m :=
  smul_comm s (MulOpposite.op a) m

/-- Every original right coefficient scalar commutes with the left Hochschild action. -/
theorem coefficientRightRepresentation_left (s : Sᵐᵒᵖ) (a : A) (m : M) :
    Algebra.lsmul k k M s (a • m) = a • Algebra.lsmul k k M s m :=
  smul_comm s a m

/-- Every original right coefficient scalar commutes with the right Hochschild action. -/
theorem coefficientRightRepresentation_right (s : Sᵐᵒᵖ) (a : A) (m : M) :
    Algebra.lsmul k k M s (MulOpposite.op a • m) =
      MulOpposite.op a • Algebra.lsmul k k M s m :=
  smul_comm s (MulOpposite.op a) m

/-- The existing Hochschild homology has its computed left external coefficient action. -/
abbrev leftCoefficientHomologyModule (n : ℕ) : Module S (homology k A M n).carrier :=
  coefficientHomologyModule (Algebra.lsmul k k M : S →ₐ[k] Module.End k M).toRingHom
    coefficientLeftRepresentation_left coefficientLeftRepresentation_right n

/-- The existing Hochschild homology has its computed right external coefficient action. -/
abbrev rightCoefficientHomologyModule (n : ℕ) : Module Sᵐᵒᵖ (homology k A M n).carrier :=
  coefficientHomologyModule (Algebra.lsmul k k M : Sᵐᵒᵖ →ₐ[k] Module.End k M).toRingHom
    coefficientRightRepresentation_left coefficientRightRepresentation_right n

/-- The computed native enveloping action on the original Hochschild homology carrier. -/
abbrev envelopingCoefficientHomologyModule (n : ℕ) :
    Module (S ⊗[k] Sᵐᵒᵖ) (homology k A M n).carrier :=
  tensorCoefficientHomologyModule
    (Algebra.lsmul k k M : S →ₐ[k] Module.End k M)
    (Algebra.lsmul k k M : Sᵐᵒᵖ →ₐ[k] Module.End k M)
    envelopingCoefficientRepresentations_commute
    coefficientLeftRepresentation_left coefficientLeftRepresentation_right
    coefficientRightRepresentation_left coefficientRightRepresentation_right n

/-- Every pure enveloping scalar retains the original ordered coefficient formula on homology. -/
theorem envelopingCoefficientHomology_tmul (n : ℕ) (s : S) (t : Sᵐᵒᵖ)
    (x : homology k A M n) :
    letI := leftCoefficientHomologyModule (k := k) (A := A) (M := M) (S := S) n
    letI := rightCoefficientHomologyModule (k := k) (A := A) (M := M) (S := S) n
    letI := envelopingCoefficientHomologyModule (k := k) (A := A) (M := M) (S := S) n
    (s ⊗ₜ[k] t) • x = s • (t • x) :=
  tensorCoefficientHomology_tmul _ _ _ _ _ _ _ n s t x

/-- The computed left and right coefficient actions commute on every homology degree. -/
theorem coefficientHomology_bimodule_commute (n : ℕ) (s : S) (t : Sᵐᵒᵖ)
    (x : homology k A M n) :
    letI := leftCoefficientHomologyModule (k := k) (A := A) (M := M) (S := S) n
    letI := rightCoefficientHomologyModule (k := k) (A := A) (M := M) (S := S) n
    s • (t • x) = t • (s • x) :=
  tensorCoefficientHomology_commute
    (Algebra.lsmul k k M : S →ₐ[k] Module.End k M)
    (Algebra.lsmul k k M : Sᵐᵒᵖ →ₐ[k] Module.End k M)
    (envelopingCoefficientRepresentations_commute (k := k) (M := M) (S := S))
    coefficientLeftRepresentation_left coefficientLeftRepresentation_right
    coefficientRightRepresentation_left coefficientRightRepresentation_right n s t x


/-- The enveloping action on an original degree-zero class is the original coefficient action. -/
theorem envelopingCoefficientHomology_zeroClassMap (s : S) (t : Sᵐᵒᵖ) (m : M) :
    letI := leftCoefficientHomologyModule (k := k) (A := A) (M := M) (S := S) 0
    letI := rightCoefficientHomologyModule (k := k) (A := A) (M := M) (S := S) 0
    letI := envelopingCoefficientHomologyModule (k := k) (A := A) (M := M) (S := S) 0
    (s ⊗ₜ[k] t) • zeroClassMap k A M m = zeroClassMap k A M (s • (t • m)) := by
  letI := leftCoefficientHomologyModule (k := k) (A := A) (M := M) (S := S) 0
  letI := rightCoefficientHomologyModule (k := k) (A := A) (M := M) (S := S) 0
  letI := envelopingCoefficientHomologyModule (k := k) (A := A) (M := M) (S := S) 0
  rw [envelopingCoefficientHomology_tmul, coefficientHomologyModule_zeroClassMap,
    coefficientHomologyModule_zeroClassMap]
  have hsmul : Algebra.lsmul k k M s (Algebra.lsmul k k M t m) = s • (t • m) :=
    Eq.trans (Algebra.lsmul_apply k k M s (Algebra.lsmul k k M t m))
      (congrArg (fun y : M => s • y) (Algebra.lsmul_apply k k M t m))
  exact congrArg (fun y : M => zeroClassMap k A M y) hsmul

end ModuleCat.Algebra.Hochschild
