/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra.Quotient

import all MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra.Remainder

/-!
# Smooth Taylor evaluation in an augmented algebra

For an augmented commutative real algebra with nilpotent augmentation ideal, every tuple is
realized as the coordinate values of a unique unital algebra map from smooth real functions.
The construction expands at the tuple of augmentations and evaluates the finite Taylor
polynomial on the differences from those scalars.
-/

public section

open MvPolynomial

noncomputable section

namespace ContDiffTaylor

variable {n : ℕ} {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S" => smoothFunctions E

private theorem varIdeal_pow_le_ker_aeval (k : ℕ) (I : Ideal A) (d : Fin n → A)
    (hd : ∀ i, d i ∈ I) (hI : I ^ (k + 1) = ⊥) :
    idealOfVars (Fin n) ℝ ^ (k + 1) ≤ RingHom.ker (aeval d).toRingHom := by
  have h : (idealOfVars (Fin n) ℝ).map (aeval d).toRingHom ≤ I := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change aeval d (X i) ∈ I
    simpa only [aeval_X] using hd i
  apply (Ideal.map_eq_bot_iff_le_ker (aeval d).toRingHom).mp
  rw [Ideal.map_pow]
  exact le_bot_iff.mp ((Ideal.pow_right_mono h _).trans hI.le)

private def evalAtNilpotents (k : ℕ) (I : Ideal A) (d : Fin n → A)
    (hd : ∀ i, d i ∈ I) (hI : I ^ (k + 1) = ⊥) : TaylorQuotient n k →ₐ[ℝ] A :=
  Ideal.Quotient.liftₐ _ (aeval d) (fun _ hp ↦ varIdeal_pow_le_ker_aeval k I d hd hI hp)

private theorem evalAtNilpotents_mk (k : ℕ) (I : Ideal A) (d : Fin n → A)
    (hd : ∀ i, d i ∈ I) (hI : I ^ (k + 1) = ⊥) (p : MvPolynomial (Fin n) ℝ) :
    evalAtNilpotents k I d hd hI (Ideal.Quotient.mk _ p) = aeval d p := rfl

private theorem sub_scalar_mem_ker (ε : A →ₐ[ℝ] ℝ) (a : A) :
    a - algebraMap ℝ A (ε a) ∈ RingHom.ker ε.toRingHom := by
  change ε (a - algebraMap ℝ A (ε a)) = 0
  simp

/-- Given a commutative real algebra with augmentation `ε` whose augmentation ideal has
vanishing `(k+1)`st power, the unital real algebra homomorphism evaluating smooth functions
at `coords` is the order-`k` Taylor map at the tuple of augmentations followed by polynomial
evaluation on the differences from those scalar coordinates. -/
def evaluateAugmented (ε : A →ₐ[ℝ] ℝ) (k : ℕ) (coords : Fin n → A)
    (hε : RingHom.ker ε.toRingHom ^ (k + 1) = ⊥) : S →ₐ[ℝ] A :=
  (evalAtNilpotents k (RingHom.ker ε.toRingHom)
    (fun i ↦ coords i - algebraMap ℝ A (ε (coords i)))
    (fun i ↦ sub_scalar_mem_ker ε (coords i)) hε).comp
    (taylorAlgHom (WithLp.toLp 2 fun i ↦ ε (coords i)) k)

/-- Evaluation on a smooth function is evaluation of its finite Taylor polynomial at the
nilpotent differences `coords i - ε (coords i)`, with base point `ε ∘ coords`. -/
theorem evaluateAugmented_apply (ε : A →ₐ[ℝ] ℝ) (k : ℕ) (coords : Fin n → A)
    (hε : RingHom.ker ε.toRingHom ^ (k + 1) = ⊥) (f : S) :
    evaluateAugmented ε k coords hε f =
      aeval (fun i ↦ coords i - algebraMap ℝ A (ε (coords i)))
        (polynomial k f (WithLp.toLp 2 fun i ↦ ε (coords i))) := by
  unfold evaluateAugmented
  rw [AlgHom.comp_apply, taylorAlgHom_apply, evalAtNilpotents_mk]

private theorem increment_eq_sub (x : E) (i : Fin n) :
    increment x i = increment (0 : E) i - algebraMap ℝ S (x i) := by
  apply Subtype.ext
  funext y
  change (y - x) i = (y - 0) i - x i
  simp [PiLp.sub_apply]

/-- The Taylor evaluation homomorphism takes the `i`th ordinary coordinate function to the
prescribed value `coords i`. -/
@[simp] theorem evaluateAugmented_coordinate (ε : A →ₐ[ℝ] ℝ) (k : ℕ) (coords : Fin n → A)
    (hε : RingHom.ker ε.toRingHom ^ (k + 1) = ⊥) (i : Fin n) :
    evaluateAugmented ε k coords hε (increment (0 : E) i) = coords i := by
  let x : E := WithLp.toLp 2 fun j ↦ ε (coords j)
  have h : evaluateAugmented ε k coords hε (increment x i) =
      coords i - algebraMap ℝ A (ε (coords i)) := by
    unfold evaluateAugmented
    rw [AlgHom.comp_apply, taylorAlgHom_increment, evalAtNilpotents_mk, aeval_X]
  rw [increment_eq_sub, map_sub, AlgHom.commutes] at h
  change _ - algebraMap ℝ A (ε (coords i)) = _ at h
  exact sub_left_injective h

/-- Every real algebra homomorphism on smooth functions with the prescribed coordinate
values equals the finite Taylor evaluation homomorphism. Only the specified power of the
augmentation ideal is required to vanish. -/
theorem evaluateAugmented_unique (ε : A →ₐ[ℝ] ℝ) (k : ℕ) (coords : Fin n → A)
    (hε : RingHom.ker ε.toRingHom ^ (k + 1) = ⊥) (φ : S →ₐ[ℝ] A)
    (hφ : ∀ i, φ (increment (0 : E) i) = coords i) :
    φ = evaluateAugmented ε k coords hε := by
  let x : E := WithLp.toLp 2 fun i ↦ ε (coords i)
  have hd (i : Fin n) : φ (increment x i) = coords i - algebraMap ℝ A (ε (coords i)) := by
    rw [increment_eq_sub, map_sub, AlgHom.commutes, hφ]
  have h : (coordinateIdeal x).map φ.toRingHom ≤ RingHom.ker ε.toRingHom := by
    rw [Ideal.map_le_iff_le_comap, coordinateIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change φ (increment x i) ∈ RingHom.ker ε.toRingHom
    rw [hd]
    exact sub_scalar_mem_ker ε (coords i)
  have hpow : coordinateIdeal x ^ (k + 1) ≤ RingHom.ker φ.toRingHom := by
    apply (Ideal.map_eq_bot_iff_le_ker φ.toRingHom).mp
    rw [Ideal.map_pow]
    exact le_bot_iff.mp ((Ideal.pow_right_mono h _).trans hε.le)
  apply AlgHom.ext
  intro f
  rw [apply_eq_aeval_polynomial x k φ hpow, evaluateAugmented_apply]
  rw [show (fun i ↦ φ (increment x i)) = _ from funext hd]

/-- Coordinate values give a bijective classification of unital real algebra homomorphisms
from globally smooth scalar functions to an augmented commutative real algebra whose
augmentation ideal has vanishing `(k+1)`st power. The inverse is finite Taylor evaluation. -/
def coordinateEquiv (ε : A →ₐ[ℝ] ℝ) (k : ℕ)
    (hε : RingHom.ker ε.toRingHom ^ (k + 1) = ⊥) : (S →ₐ[ℝ] A) ≃ (Fin n → A) where
  toFun φ i := φ (increment (0 : E) i)
  invFun coords := evaluateAugmented ε k coords hε
  left_inv φ := (evaluateAugmented_unique ε k _ hε φ (by intro i; rfl)).symm
  right_inv coords := funext (evaluateAugmented_coordinate ε k coords hε)

/-- The inverse coordinate equivalence is the finite Taylor evaluation homomorphism. -/
@[simp] theorem coordinateEquiv_symm_apply (ε : A →ₐ[ℝ] ℝ) (k : ℕ)
    (hε : RingHom.ker ε.toRingHom ^ (k + 1) = ⊥) (coords : Fin n → A) :
    (coordinateEquiv ε k hε).symm coords = evaluateAugmented ε k coords hε := by rfl

/-- Taylor evaluation at a fixed tuple is independent of the chosen finite bound for the
vanishing of powers of the augmentation ideal. -/
theorem evaluateAugmented_eq_of_orders (ε : A →ₐ[ℝ] ℝ) {k l : ℕ} (coords : Fin n → A)
    (hk : RingHom.ker ε.toRingHom ^ (k + 1) = ⊥) (hl : RingHom.ker ε.toRingHom ^ (l + 1) = ⊥) :
    evaluateAugmented ε k coords hk = evaluateAugmented ε l coords hl :=
  evaluateAugmented_unique ε l coords hl _ (evaluateAugmented_coordinate ε k coords hk)

/-- A real algebra homomorphism between augmented commutative real algebras with nilpotent
augmentation ideals takes Taylor evaluation to Taylor evaluation on the mapped tuple. The
two algebras may use different nilpotence bounds. -/
theorem comp_evaluateAugmented (ε : A →ₐ[ℝ] ℝ) (ε' : B →ₐ[ℝ] ℝ) {k l : ℕ}
    (coords : Fin n → A) (hk : RingHom.ker ε.toRingHom ^ (k + 1) = ⊥)
    (hl : RingHom.ker ε'.toRingHom ^ (l + 1) = ⊥) (g : A →ₐ[ℝ] B) :
    g.comp (evaluateAugmented ε k coords hk) =
      evaluateAugmented ε' l (fun i ↦ g (coords i)) hl := by
  apply evaluateAugmented_unique
  intro i
  simp

end ContDiffTaylor
