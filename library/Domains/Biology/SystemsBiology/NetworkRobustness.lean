/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Quadratic certificates for a stochastic gene regulatory network

The joint certificate has a block matrix form linear in the storage matrix and
attenuation level. It implies the strict drift criterion for genetic robustness.
-/

public section

namespace GeneRegulatoryNetwork.Robustness

open Matrix

variable {n m L : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (D : Fin L → Matrix (Fin n) (Fin n) ℝ)
  (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)

/-- **Quadratic drift matrix of a fluctuating gene network.** For a real linearization $A$,
fluctuation matrices $D_l$ and weight $P$, all of size $n$ by $n$, the matrix is
$PA + A^{\mathsf T}P + \sum_{l=1}^L D_l^{\mathsf T} P D_l$.

Source: [B.-S. Chen and Y.-P. Lin, *On the interplay between the evolvability and network
robustness in an evolutionary biological network: a systems biology approach*
(Eqs. 4–7 and Proposition 1) (not read; unverified)][chenLin2011evolvability]. -/
noncomputable def lyapunovDrift : Matrix (Fin n) (Fin n) ℝ :=
  P * A + Aᵀ * P + ∑ l, (D l)ᵀ * P * D l

/-- **Drift without genetic fluctuations.** For any number $L$ of zero fluctuation matrices,
the drift matrix for the real linearization $A$ and weight $P$ is $PA + A^{\mathsf T} P$. -/
@[simp] theorem lyapunovDrift_zero (L : ℕ) :
    lyapunovDrift A (fun _ : Fin L => 0) P = P * A + Aᵀ * P := by
  simp [lyapunovDrift]

/-- **Joint certificate for genetic robustness and stimulus attenuation.** For a real
linearization $A$, fluctuations $D_l$, stimulus matrix $B$ and quadratic weight $P$,
the level $ρ$ is positive, $P$ is symmetric positive definite, and the drift matrix
$Q$ satisfies $Q + I + ρ^{-1}(PB)(PB)^{\mathsf T} \preceq 0$.

Source: [B.-S. Chen and Y.-P. Lin, *On the interplay between the evolvability and network
robustness in an evolutionary biological network: a systems biology approach*
(Eqs. 20–21 and Proposition 3) (not read; unverified)][chenLin2011evolvability]. -/
def IsJointCertificate (ρ : ℝ) : Prop :=
  0 < ρ ∧ P.PosDef ∧
    (-(lyapunovDrift A D P + 1) - ρ⁻¹ • (P * B * (P * B)ᴴ)).PosSemidef

/-- **Block matrix criterion for a gene network certificate.** Write $Q$ for the quadratic
drift of the real linearization $A$ with fluctuations $D_l$ and weight $P$. For stimulus
matrix $B$, the joint certificate at $ρ$ is equivalent to $ρ>0$, $P$ symmetric positive
definite and the following positive semidefinite block matrix:

$$\begin{pmatrix} -Q-I & PB \\ (PB)^{\mathsf T} & ρ I \end{pmatrix}.$$

Source: [B.-S. Chen and Y.-P. Lin, *On the interplay between the evolvability and network
robustness in an evolutionary biological network: a systems biology approach*
(Eqs. 20–21 and Proposition 3) (not read; unverified)][chenLin2011evolvability]. -/
theorem isJointCertificate_iff_block (ρ : ℝ) :
    IsJointCertificate A D B P ρ ↔ 0 < ρ ∧ P.PosDef ∧
      (fromBlocks (-(lyapunovDrift A D P + 1)) (P * B) (P * B)ᴴ
        (ρ • (1 : Matrix (Fin m) (Fin m) ℝ))).PosSemidef := by
  unfold IsJointCertificate
  refine and_congr_right fun hρ => and_congr_right fun _ => ?_
  have hI : (ρ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := PosDef.one.smul hρ
  let _ := hI.isUnit.invertible
  have hinv : (ρ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ = ρ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.one_mul, smul_inv_smul₀ hρ.ne']
  rw [PosDef.fromBlocks₂₂ _ _ hI, hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- **Strict drift under a joint certificate.** For a real linearization $A$, fluctuations
$D_l$ and stimulus matrix $B$, every joint certificate with weight $P$ and positive level
$ρ$ makes the quadratic drift matrix negative definite. -/
theorem IsJointCertificate.strictDrift {A : Matrix (Fin n) (Fin n) ℝ}
    {D : Fin L → Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (h : IsJointCertificate A D B P ρ) :
    (-lyapunovDrift A D P).PosDef := by
  have hQ := h.2.2.add ((posSemidef_self_mul_conjTranspose (P * B)).smul
    (inv_nonneg.mpr h.1.le))
  rw [sub_add_cancel, neg_add, ← sub_eq_add_neg] at hQ
  simpa only [sub_add_cancel] using PosDef.posSemidef_add hQ PosDef.one

end GeneRegulatoryNetwork.Robustness
