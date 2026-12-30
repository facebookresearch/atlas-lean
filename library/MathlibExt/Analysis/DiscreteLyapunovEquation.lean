/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# The discrete Lyapunov equation

For a stable matrix `A`, the matrices `(A ^ k)ᵀ * P * A ^ k` tend to zero.
This makes the Lyapunov operator injective, hence bijective. The same limit in the
positive semidefinite order gives positivity of the solution. Conversely, a definite
certificate strictly decreases its Hermitian form on every complex eigenvector.
-/

@[expose] public section

namespace MathlibExt.Analysis.DiscreteLyapunovEquationWanted

open Matrix Filter
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.Elementwise
open MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem solvable_of_powers_tendsto_zero (A : Matrix n n ℝ)
    (hA : Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0)) (Q : Matrix n n ℝ) :
    (∃! P : Matrix n n ℝ, Aᵀ * P * A - P = Q) ∧
      ((-Q).PosDef → ∀ P : Matrix n n ℝ, Aᵀ * P * A - P = Q → P.PosDef) := by
  let T (P : Matrix n n ℝ) (k : ℕ) := (A ^ k)ᵀ * P * A ^ k
  have hlim (P) : Tendsto (T P) atTop (𝓝 0) := by
    have hc : Continuous (fun X : Matrix n n ℝ => Xᵀ * P * X) :=
      (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id
    simpa [Function.comp_def, T] using (hc.tendsto 0).comp hA
  have hstep (P k) : T P (k + 1) = T (Aᵀ * P * A) k := by
    simp only [T, pow_succ' A, transpose_mul, Matrix.mul_assoc]
  let L : Module.End ℝ (Matrix n n ℝ) := LinearMap.mulLeftRight ℝ (Aᵀ, A) - LinearMap.id
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro P hP
    have hfix : Aᵀ * P * A = P := sub_eq_zero.mp hP
    have hconst (k : ℕ) : T P k = P := by
      induction k with
      | zero => simp [T]
      | succ k ih => rw [hstep, hfix, ih]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k => (hconst k).symm) (hlim P)
  refine ⟨Function.Bijective.existsUnique ⟨hinj, L.surjective_of_injective hinj⟩ Q, ?_⟩
  intro hQ P heq
  have hd : (P - Aᵀ * P * A).PosDef := by simpa [← heq] using hQ
  have hle : Aᵀ * P * A ≤ P := le_iff.mpr hd.posSemidef
  have hmono : Antitone (T P) := antitone_nat_of_succ_le fun k => by
    rw [hstep]
    simpa only [T, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      star_left_conjugate_le_conjugate hle (A ^ k)
  have hP : 0 ≤ P := le_of_tendsto (hlim P) (.of_forall fun k => by
    simpa [T] using hmono (Nat.zero_le k))
  have hAPA := hP.posSemidef.conjTranspose_mul_mul_same A
  simpa using hd.add_posSemidef (by simpa using hAPA : (Aᵀ * P * A).PosSemidef)

private theorem eigenvalue_norm_lt_one_of_certificate (A P : Matrix n n ℝ)
    (hP : P.PosSemidef) (hD : (-(Aᵀ * P * A - P)).PosDef) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map (RCLike.map ℝ ℂ))) μ) : ‖μ‖ < 1 := by
  let f : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have htrans (X : Matrix n n ℝ) : f Xᵀ = (f X)ᴴ := by ext i j; simp [f]
  have hpos {X : Matrix n n ℝ} (hX : X.PosDef) : (f X).PosDef := by
    obtain ⟨B, hB, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
      hX.isStrictlyPositive
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, map_mul, htrans]
    exact PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit (hB.map f))
  have hpsd {X : Matrix n n ℝ} (hX : X.PosSemidef) : (f X).PosSemidef := by
    obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, map_mul, htrans]
    exact posSemidef_conjTranspose_mul_self _
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have heig : f A *ᵥ v = μ • v := by
    have hmap : A.map (RCLike.map ℝ ℂ) = f A := by ext i j; simp [f]
    rw [← hmap]
    exact hv.apply_eq_smul
  have hdec : (f P - (f A)ᴴ * f P * f A).PosDef := by
    simpa only [neg_sub, map_sub, map_mul, htrans] using hpos hD
  let z := star v ⬝ᵥ f P *ᵥ v
  have hz : 0 ≤ z.re := (hpsd hP).re_dotProduct_nonneg v
  have heval : star v ⬝ᵥ ((f A)ᴴ * f P * f A) *ᵥ v = (‖μ‖ ^ 2 : ℝ) * z := by
    calc _ = star (f A *ᵥ v) ⬝ᵥ f P *ᵥ (f A *ᵥ v) := by
              simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]
         _ = _ := by
              rw [heig, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
                smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_mul']
              simp [z]
  have hlt := hdec.re_dotProduct_pos hv.2
  change 0 < (star v ⬝ᵥ (f P - (f A)ᴴ * f P * f A) *ᵥ v).re at hlt
  rw [sub_mulVec, dotProduct_sub, heval] at hlt
  change 0 < (z - ((‖μ‖ ^ 2 : ℝ) : ℂ) * z).re at hlt
  have hsq : ‖μ‖ ^ 2 < 1 := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hlt
    by_contra hge
    push Not at hge
    nlinarith [mul_le_mul_of_nonneg_right hge hz]
  nlinarith [norm_nonneg μ]

/-- **Discrete Lyapunov equation for convergent matrices.** For a real square matrix
indexed by a finite type, the following are equivalent: every complex eigenvalue has
modulus less than one; for every real matrix `Q`, the equation `Aᵀ * P * A - P = Q`
has exactly one real matrix solution, which is positive definite when `Q` is negative
definite; and there exists a positive-definite `P` for which `Aᵀ * P * A - P` is
negative definite. Over `ℝ`, `Matrix.PosDef` includes symmetry; negative definiteness
of a matrix is expressed by positive definiteness of its negation.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer, 1998, §5.7, Lemma/Exercise 5.7.19, parts 1–3, p. 231. -/
public theorem discrete_lyapunov_equation {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    let convergent := ∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (A.map (RCLike.map ℝ ℂ))) μ → ‖μ‖ < 1
    let uniquelySolvable := ∀ Q : Matrix n n ℝ,
      (∃! P : Matrix n n ℝ, Aᵀ * P * A - P = Q) ∧
        ((-Q).PosDef → ∀ P : Matrix n n ℝ, Aᵀ * P * A - P = Q → P.PosDef)
    let certificate := ∃ P : Matrix n n ℝ,
      P.PosDef ∧ (-(Aᵀ * P * A - P)).PosDef
    (convergent ↔ uniquelySolvable) ∧ (uniquelySolvable ↔ certificate) := by
  intro convergent uniquelySolvable certificate
  have solve : convergent → uniquelySolvable := by
    intro h
    obtain ⟨C, r, _, hr, hr', hb⟩ := (exponential_stability_linear_difference_equations A
      (normSeminorm ℝ (Matrix n n ℝ)) (fun B hB => norm_eq_zero.mp hB)).1.mp h
    apply solvable_of_powers_tendsto_zero
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) hb
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul C
  have cert : uniquelySolvable → certificate := by
    intro h
    obtain ⟨hu, hp⟩ := h (-1)
    obtain ⟨P, he⟩ := hu.exists
    have hI : (-(-1 : Matrix n n ℝ)).PosDef := by simpa using (PosDef.one (n := n) (R := ℝ))
    exact ⟨P, hp hI P he, he ▸ hI⟩
  have stable : certificate → convergent := fun ⟨P, hp, hd⟩ _ =>
    eigenvalue_norm_lt_one_of_certificate A P hp.posSemidef hd
  exact ⟨⟨solve, stable ∘ cert⟩, ⟨cert, solve ∘ stable⟩⟩

end MathlibExt.Analysis.DiscreteLyapunovEquationWanted
