/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.InformationTheory.Hamming
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.GroupTheory.Coset.Basic

/-!
# Sampling points by random affine restrictions

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Proposition 13.1.4, pp. 273–274.
-/

public section

namespace MathlibExt.InformationTheory.AffineRestrictionSampling

open Finset Matrix PMF
open scoped ENNReal

private theorem map_uniform_affine_surjection {G V : Type*} [AddCommGroup G] [AddCommGroup V]
    [Fintype G] [Fintype V] (L : G →+ V) (hL : Function.Surjective L) (x : V) :
    (uniformFintype G).map (fun g ↦ L g + x) = uniformFintype V := by
  classical
  let A (g : G) := L g + x
  have fiber (v : V) : Fintype.card {g // A g = v} = Fintype.card L.ker := by
    let e : {g // A g = v} ≃ (L ⁻¹' {v - x}) :=
      Equiv.subtypeEquivProp (funext fun _ ↦ propext eq_sub_iff_add_eq.symm)
    exact Fintype.card_congr (e.trans (AddMonoidHom.fiberEquivKerOfSurjective hL _))
  have total : Fintype.card G = Fintype.card V * Fintype.card L.ker := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv A), Fintype.card_sigma]
    simp [fiber]
  ext v
  change (PMF.map A _) v = _
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformFintype_apply, uniformFintype_apply]
  change (Fintype.card {g // A g = v} : ℝ≥0∞) / Fintype.card G = _
  rw [fiber, total, Nat.cast_mul]
  simpa using ENNReal.mul_div_mul_right 1 (Fintype.card V : ℝ≥0∞)
    (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := L.ker))) (ENNReal.natCast_ne_top _)

variable {K : Type*} [Field K] [Fintype K] {m n : ℕ}

/-- **Uniform evaluation of a random affine map.** Let $K$ be a finite field and $m,n$ be
nonnegative integers. Choose an $n\times m$ matrix $M$ over $K$ and a vector $b\in K^n$
independently and uniformly. For every fixed $z\in K^m$, including $z=0$, the random vector
$Mz+b$ is uniform on $K^n$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Proposition 13.1.4(1), pp. 273–274. -/
theorem map_uniform_affine (z : Fin m → K) :
    (uniformFintype (Matrix (Fin n) (Fin m) K × (Fin n → K))).map (fun p ↦ p.1 *ᵥ z + p.2) =
      uniformFintype (Fin n → K) := by
  let L : Matrix (Fin n) (Fin m) K × (Fin n → K) →+ (Fin n → K) :=
    { toFun := fun p ↦ p.1 *ᵥ z + p.2
      map_zero' := by simp
      map_add' := fun p q ↦ by simp [add_mulVec]; abel }
  have hL : Function.Surjective L := fun y ↦ ⟨(0, y), by simp [L]⟩
  simpa [L] using map_uniform_affine_surjection L hL 0

/-- **Uniform evaluation away from a fixed anchor.** With $A(0)=x$ prescribed, choose $M$
uniformly among all matrices. At any $z\ne0$, $A(z)=Mz+x$ is uniform on the whole target.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Proposition 13.1.4, pp. 273–274 (fixed-origin sampling). -/
private theorem map_uniform_anchored {z : Fin m → K} (hz : z ≠ 0) (x : Fin n → K) :
    (uniformFintype (Matrix (Fin n) (Fin m) K)).map (fun M ↦ M *ᵥ z + x) =
      uniformFintype (Fin n → K) := by
  classical
  let L : Matrix (Fin n) (Fin m) K →+ (Fin n → K) :=
    { toFun := fun M ↦ M *ᵥ z, map_zero' := zero_mulVec _, map_add' := fun M N ↦ add_mulVec M N z }
  apply map_uniform_affine_surjection L _ x
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  change z i ≠ 0 at hi
  intro y
  refine ⟨vecMulVec y (Pi.single i (z i)⁻¹), ?_⟩
  simp [L, vecMulVec_mulVec, single_dotProduct, hi]

private theorem disagreement_of_map_uniform {S V B : Type*} [Fintype V] [Nonempty V]
    [DecidableEq B] (p : PMF S) (A : S → V) (h : p.map A = uniformFintype V) (f g : V → B) :
    p.toOuterMeasure {s | f (A s) ≠ g (A s)} = (hammingDist f g : ℝ≥0∞) / Fintype.card V := by
  classical
  change p.toOuterMeasure (A ⁻¹' {v | f v ≠ g v}) = _
  rw [← PMF.toOuterMeasure_map_apply, h, PMF.toOuterMeasure_uniformFintype_apply]
  simp [Fintype.card_subtype, hammingDist]

/-- **Sampling away from a prescribed origin.** Choose a matrix $M$ uniformly over the finite
field and prescribe $A(0)=x$. At each nonzero input $z$, the output $Mz+x$ has the uniform
law. The probability that two field-valued functions disagree there is their relative
Hamming distance on the target space.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Proposition 13.1.4(2), pp. 273–274. -/
theorem anchored_sampling [DecidableEq K] {z : Fin m → K} (hz : z ≠ 0) (x : Fin n → K) :
    (uniformFintype (Matrix (Fin n) (Fin m) K)).map (fun M ↦ M *ᵥ z + x) =
        uniformFintype (Fin n → K) ∧
      ∀ f g : (Fin n → K) → K, (uniformFintype (Matrix (Fin n) (Fin m) K)).toOuterMeasure
        {M | f (M *ᵥ z + x) ≠ g (M *ᵥ z + x)} =
          (hammingDist f g : ℝ≥0∞) / Fintype.card (Fin n → K) := by
  have hu := map_uniform_anchored hz x
  exact ⟨hu, fun f g ↦ disagreement_of_map_uniform _ _ hu f g⟩

end MathlibExt.InformationTheory.AffineRestrictionSampling
