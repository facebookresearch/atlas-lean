/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionNaturality

/-!
# Integer refinement squares of scalar snake sequences

Integers n,m,a,b with a·m=n·b give a square between scalar n and scalar m on an
original short exact row: the upper map is a·1 and the lower map is b·1. Native
kernel and cokernel maps extend this square to the two scalar snake inputs.
Their boundary square retains these different multipliers. Composing refinement
squares multiplies their upper and lower integers in the original order.

The two divisibility maps are different: n-torsion includes into (k·n)-torsion,
while (k·n)-torsion maps back by k. On quotients, the first route multiplies by k
and the second forgets the larger scalar relation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.ScalarTorsion

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  (R : ShortComplex C) (hR : R.ShortExact)

/-- Composition of scalar row endomorphisms has the integer product. -/
theorem scalarHom_comp (a b : ℤ) :
    scalarHom R a ≫ scalarHom R b = scalarHom R (a * b) := by
  apply ShortComplex.Hom.ext <;>
    simp [scalarHom, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]

/-- Scalar1 on the original row is its identity. -/
@[simp]
theorem scalarHom_one : scalarHom R 1 = 𝟙 R := by
  apply ShortComplex.Hom.ext <;> simp [scalarHom]

/-- The integer relation is exactly the commuting square of original row maps. -/
theorem scalar_refinement_square (n m a b : ℤ) (h : a * m = n * b) :
    scalarHom R n ≫ scalarHom R b = scalarHom R a ≫ scalarHom R m := by
  rw [scalarHom_comp, scalarHom_comp, h]

/-- A scalar refinement induces the native map of torsion rows. -/
def scalarRefinementKernel (n m a b : ℤ) (h : a * m = n * b) :
    torsionRow R n ⟶ torsionRow R m :=
  kernel.map (scalarHom R n) (scalarHom R m)
    (scalarHom R a) (scalarHom R b) (scalar_refinement_square R n m a b h)

/-- The same scalar refinement induces the native map of mod-scalar rows. -/
def scalarRefinementCokernel (n m a b : ℤ) (h : a * m = n * b) :
    quotientRow R n ⟶ quotientRow R m :=
  cokernel.map (scalarHom R n) (scalarHom R m)
    (scalarHom R a) (scalarHom R b) (scalar_refinement_square R n m a b h)

/-- The torsion refinement retains its upper scalar multiplier a. -/
@[reassoc]
theorem scalarRefinementKernel_ι (n m a b : ℤ) (h : a * m = n * b) :
    scalarRefinementKernel R n m a b h ≫ kernel.ι (scalarHom R m) =
      kernel.ι (scalarHom R n) ≫ scalarHom R a :=
  kernel.lift_ι _ _ _

/-- The quotient refinement retains its lower scalar multiplier b. -/
@[reassoc]
theorem scalarRefinementCokernel_π (n m a b : ℤ) (h : a * m = n * b) :
    cokernel.π (scalarHom R n) ≫ scalarRefinementCokernel R n m a b h =
      scalarHom R b ≫ cokernel.π (scalarHom R m) :=
  cokernel.π_desc _ _ _

/-- The refinement square extends to the two native scalar snake inputs. -/
def scalarRefinementSnake (n m a b : ℤ) (h : a * m = n * b) :
    snakeInput R hR n ⟶ snakeInput R hR m where
  f₀ := scalarRefinementKernel R n m a b h
  f₁ := scalarHom R a
  f₂ := scalarHom R b
  f₃ := scalarRefinementCokernel R n m a b h
  comm₀₁ := scalarRefinementKernel_ι R n m a b h
  comm₁₂ := (scalar_refinement_square R n m a b h).symm
  comm₂₃ := (scalarRefinementCokernel_π R n m a b h).symm

/-- The connecting boundary respects the two different refinement multipliers. -/
@[reassoc]
theorem boundary_refinement (n m a b : ℤ) (h : a * m = n * b) :
    (scalarRefinementKernel R n m a b h).τ₃ ≫ boundary R hR m =
      boundary R hR n ≫ (scalarRefinementCokernel R n m a b h).τ₁ :=
  (ShortComplex.SnakeInput.naturality_δ (scalarRefinementSnake R hR n m a b h)).symm

/-- The scalar relation is closed under composition of two refinement squares. -/
theorem scalar_refinement_relation_comp (n m l a b c d : ℤ)
    (h₁ : a * m = n * b) (h₂ : c * l = m * d) :
    (a * c) * l = n * (b * d) := by
  calc
    (a * c) * l = a * (c * l) := mul_assoc _ _ _
    _ = a * (m * d) := by rw [h₂]
    _ = (a * m) * d := (mul_assoc _ _ _).symm
    _ = (n * b) * d := by rw [h₁]
    _ = n * (b * d) := mul_assoc _ _ _

/-- The torsion refinements compose with the upper integer product. -/
theorem scalarRefinementKernel_comp (n m l a b c d : ℤ)
    (h₁ : a * m = n * b) (h₂ : c * l = m * d) :
    scalarRefinementKernel R n m a b h₁ ≫ scalarRefinementKernel R m l c d h₂ =
      scalarRefinementKernel R n l (a * c) (b * d)
        (scalar_refinement_relation_comp n m l a b c d h₁ h₂) := by
  apply (cancel_mono (kernel.ι (scalarHom R l))).1
  rw [Category.assoc, scalarRefinementKernel_ι, ← Category.assoc,
    scalarRefinementKernel_ι, Category.assoc, scalarHom_comp, scalarRefinementKernel_ι]

/-- The quotient refinements compose with the lower integer product. -/
theorem scalarRefinementCokernel_comp (n m l a b c d : ℤ)
    (h₁ : a * m = n * b) (h₂ : c * l = m * d) :
    scalarRefinementCokernel R n m a b h₁ ≫ scalarRefinementCokernel R m l c d h₂ =
      scalarRefinementCokernel R n l (a * c) (b * d)
        (scalar_refinement_relation_comp n m l a b c d h₁ h₂) := by
  apply (cancel_epi (cokernel.π (scalarHom R n))).1
  rw [← Category.assoc, scalarRefinementCokernel_π, Category.assoc,
    scalarRefinementCokernel_π, ← Category.assoc, scalarHom_comp,
    scalarRefinementCokernel_π]

/-- The smaller annihilator row includes into the row for a scalar multiple. -/
def torsionToMultiple (n k : ℤ) : torsionRow R n ⟶ torsionRow R (k * n) :=
  scalarRefinementKernel R n (k * n) 1 k (by simp [mul_comm])

/-- Multiplication by k sends (k·n)-torsion back to n-torsion. -/
def torsionFromMultiple (n k : ℤ) : torsionRow R (k * n) ⟶ torsionRow R n :=
  scalarRefinementKernel R (k * n) n k 1 (by simp)

/-- Multiplication by k sends the n-quotient to the (k·n)-quotient. -/
def quotientToMultiple (n k : ℤ) : quotientRow R n ⟶ quotientRow R (k * n) :=
  scalarRefinementCokernel R n (k * n) 1 k (by simp [mul_comm])

/-- Forgetting the larger scalar relation sends the (k·n)-quotient to the n-quotient. -/
def quotientFromMultiple (n k : ℤ) : quotientRow R (k * n) ⟶ quotientRow R n :=
  scalarRefinementCokernel R (k * n) n k 1 (by simp)

/-- The smaller torsion row has the same actual inclusion into the original row. -/
@[reassoc]
theorem torsionToMultiple_ι (n k : ℤ) :
    torsionToMultiple R n k ≫ kernel.ι (scalarHom R (k * n)) =
      kernel.ι (scalarHom R n) := by
  rw [torsionToMultiple, scalarRefinementKernel_ι, scalarHom_one, Category.comp_id]

/-- The quotient forgetting map has the same actual projection from the original row. -/
@[reassoc]
theorem quotientFromMultiple_π (n k : ℤ) :
    cokernel.π (scalarHom R (k * n)) ≫ quotientFromMultiple R n k =
      cokernel.π (scalarHom R n) := by
  rw [quotientFromMultiple, scalarRefinementCokernel_π, scalarHom_one, Category.id_comp]

/-- Refinement from n to k·n transports the boundary through the multiplying quotient map. -/
@[reassoc]
theorem boundary_to_multiple (n k : ℤ) :
    (torsionToMultiple R n k).τ₃ ≫ boundary R hR (k * n) =
      boundary R hR n ≫ (quotientToMultiple R n k).τ₁ :=
  boundary_refinement R hR n (k * n) 1 k _

/-- Refinement back from k·n transports the boundary through the forgetting quotient map. -/
@[reassoc]
theorem boundary_from_multiple (n k : ℤ) :
    (torsionFromMultiple R n k).τ₃ ≫ boundary R hR n =
      boundary R hR (k * n) ≫ (quotientFromMultiple R n k).τ₁ :=
  boundary_refinement R hR (k * n) n k 1 _

end CategoryTheory.ShortComplex.ScalarTorsion
