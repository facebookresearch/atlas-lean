/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Quaternion
public import MathlibExt.AlgebraicTopology.ProjectiveSpace.CellAttachment
import Mathlib.Tactic.FinCases

/-! # The quaternionic span of a complex line

Use right quaternionic lines, hence left modules over the opposite ring. Writing a quaternion
as $z+jw$ makes right multiplication by a complex scalar complex-linear on the pair $(z,w)$.
-/

public noncomputable section

open Function Set Metric Topology
open scoped LinearAlgebra.Projectivization Quaternion

namespace Projectivization.QuaternionicSpan


/-- **Complex coordinates for right scalar multiplication on quaternions.**
The map $(z,w)\mapsto z+jw$ is a homeomorphism from $\mathbb C^2$ to $\mathbb H$.
Its real coordinates in the order
$1,i,j,k$ are the real and imaginary parts of $z$, the real part of $w$, and the negative
of the imaginary part of $w$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.2, Exercise 35, printed p. 392. These right-scalar coordinates are derived here. -/
@[expose] def quaternion : (Fin 2 → ℂ) ≃ₜ ℍ where
  toFun z := ⟨(z 0).re, (z 0).im, (z 1).re, -(z 1).im⟩
  invFun q := ![⟨q.re, q.imI⟩, ⟨q.imJ, -q.imK⟩]
  left_inv z := by ext j; fin_cases j <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun := by
    apply Quaternion.linearIsometryEquivTuple.toHomeomorph.isInducing.continuous_iff.mpr
    apply (PiLp.continuous_toLp ..).comp
    apply continuous_pi; intro k; fin_cases k <;> first
      | exact Complex.continuous_re.comp (continuous_apply _)
      | exact Complex.continuous_im.comp (continuous_apply _)
      | exact (Complex.continuous_im.comp (continuous_apply _)).neg
  continuous_invFun := continuous_pi fun k => by
    fin_cases k
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (Quaternion.continuous_re.prodMk Quaternion.continuous_imI)
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (Quaternion.continuous_imJ.prodMk Quaternion.continuous_imK.neg)

lemma normSq_quaternion (a : Fin 2 → ℂ) :
    Quaternion.normSq (quaternion a) = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 := by
  simp [quaternion, Quaternion.normSq_def', Complex.sq_norm, Complex.normSq_apply]; ring

@[simp] lemma quaternion_zero : quaternion 0 = 0 := by ext <;> simp [quaternion]
@[simp] lemma quaternion_ne_zero {v : Fin 2 → ℂ} : quaternion v ≠ 0 ↔ v ≠ 0 :=
  quaternion_zero ▸ not_congr quaternion.injective.eq_iff

lemma quaternion_smul (c : ℂ) (v : Fin 2 → ℂ) : quaternion (c • v) = quaternion v * (c : ℍ) := by
  ext <;> simp [quaternion, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring

variable {ι : Type}

/- Pair the complex coordinates within each quaternionic coordinate. -/
@[expose] def block (v : EuclideanSpace ℂ (ι × Fin 2)) (i : ι) : ℍ := quaternion (fun a => v (i, a))

/- Unpack quaternionic coordinates into their complex Euclidean vector. -/
@[expose] def unblock (v : ι → ℍ) : EuclideanSpace ℂ (ι × Fin 2) :=
  WithLp.toLp 2 (fun ia => quaternion.symm (v ia.1) ia.2)

@[simp] lemma block_unblock (v : ι → ℍ) (i : ι) : block (unblock v) i = v i :=
  quaternion.apply_symm_apply _
@[simp] lemma unblock_block (v : EuclideanSpace ℂ (ι × Fin 2)) : unblock (block v) = v := by
  ext ⟨i,a⟩; exact congrFun (quaternion.symm_apply_apply (fun j => v (i,j))) a
@[simp] lemma block_zero (i : ι) : block (0 : EuclideanSpace ℂ (ι × Fin 2)) i = 0 := quaternion_zero
@[simp] lemma block_smul (c : ℂ) (v : EuclideanSpace ℂ (ι × Fin 2)) (i : ι) :
    block (c • v) i = block v i * (c : ℍ) :=
  quaternion_smul c _
lemma block_ne_zero {v : EuclideanSpace ℂ (ι × Fin 2)} (h : v ≠ 0) : block v ≠ 0 := by
  intro e; apply h
  rw [← unblock_block v, e,
    ← show block (0 : EuclideanSpace ℂ (ι × Fin 2)) = 0 from funext block_zero, unblock_block]
lemma unblock_ne_zero {v : ι → ℍ} (h : v ≠ 0) : unblock v ≠ 0 := by
  intro e; apply h; funext i; rw [← block_unblock v i, e, block_zero]; rfl
@[fun_prop] lemma continuous_block (i : ι) :
    Continuous (fun v : EuclideanSpace ℂ (ι × Fin 2) => block v i) :=
  quaternion.continuous.comp (continuous_pi fun a => PiLp.continuous_apply 2 _ (i,a))
@[fun_prop] lemma continuous_unblock : Continuous (unblock (ι := ι)) :=
  (PiLp.continuous_toLp ..).comp (continuous_pi fun ia =>
    (continuous_apply ia.2).comp (quaternion.symm.continuous.comp (continuous_apply ia.1)))

private def intoOpposite : ℂ →+* ℍᵐᵒᵖ := Quaternion.ofComplex.toRingHom.toOpposite
  (fun x y => (Commute.all x y).map Quaternion.ofComplex.toRingHom)

private def blockMap : EuclideanSpace ℂ (ι × Fin 2) →ₛₗ[intoOpposite] (ι → ℍ) where
  toFun := block
  map_add' v w := by funext i; apply Quaternion.ext <;> first | rfl | exact neg_add ..
  map_smul' c v := funext (block_smul c v)

/-- **The right quaternionic span depends continuously on the complex line.**
Group the complex coordinates in pairs $z_i+jw_i=q_i$. The complex line of a nonzero
vector is sent to the right quaternionic line of $(q_i)_i$. A change of complex
representative multiplies all the paired coordinates on the right by the same nonzero
complex scalar, embedded in the quaternions.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§4.2, Exercise 35, printed p. 392. The right-line formula is derived here. -/
def projection : C(ℙ ℂ (EuclideanSpace ℂ (ι × Fin 2)), ℙ ℍᵐᵒᵖ (ι → ℍ)) :=
  let hi : Injective (blockMap (ι := ι)) := fun x y h => by
    simpa only [unblock_block] using congrArg unblock (show block x = block y from h)
  ⟨map blockMap hi, continuous_map hi (continuous_pi continuous_block)⟩

@[simp] lemma projection_mk (v : EuclideanSpace ℂ (ι × Fin 2)) (hv : v ≠ 0) :
    projection (mk ℂ v hv) = mk ℍᵐᵒᵖ (block v) (block_ne_zero hv) := by rfl

end Projectivization.QuaternionicSpan
