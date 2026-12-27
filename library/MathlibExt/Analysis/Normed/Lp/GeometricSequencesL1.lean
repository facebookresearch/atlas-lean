/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Linear independence of geometric sequences in `ℓ¹(ℕ, ℂ)`

For any complex ratio `z` with `‖z‖ < 1`, the geometric sequence `(z ^ n)_{n ∈ ℕ}` lies in
the separable complex Banach space `ℓ¹(ℕ, ℂ)`. By a finite Vandermonde determinant argument,
any injective family of such ratios yields linearly independent vectors in `ℓ¹(ℕ, ℂ)`.
Taking real ratios `r ∈ (0, 1)` produces an uncountable linearly independent family.

Source: Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS
Graduate Studies in Mathematics 157 (2014), Problem 0.11, p. 20 (the geometric-sequence
construction, with the finite Vandermonde test as its hint); see (0.21), p. 14, for the complex
sequence space, and the separability example on p. 18.
https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=32
-/

@[expose] public section

namespace MathlibExt.Analysis.Normed.Lp

/-- Every complex geometric sequence `(z ^ n)_{n ∈ ℕ}` with `‖z‖ < 1`
lies in `ℓ¹(ℕ, ℂ)`. -/
theorem memℓp_geometric {z : ℂ} (hz : ‖z‖ < 1) :
    Memℓp (fun n : ℕ => z ^ n) 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simpa only [ENNReal.toReal_one, Real.rpow_one, norm_pow] using
    summable_geometric_of_lt_one (norm_nonneg z) hz

/-- The geometric sequence `(z ^ n)_{n ∈ ℕ}` viewed as an element of `ℓ¹(ℕ, ℂ)`. -/
noncomputable def geometricSeqL1 (z : ℂ) (hz : ‖z‖ < 1) : ↥(lp (fun _ : ℕ => ℂ) 1) :=
  ⟨fun n => z ^ n, memℓp_geometric hz⟩

@[simp]
theorem geometricSeqL1_apply (z : ℂ) (hz : ‖z‖ < 1) (n : ℕ) :
    geometricSeqL1 z hz n = z ^ n := rfl

/-- Geometric sequences in `ℓ¹(ℕ, ℂ)` indexed by an injective family of ratios in the open
unit disk are linearly independent over `ℂ`. -/
theorem linearIndependent_geometricSeqL1 {ι : Type*} (z : ι → ℂ)
    (hinj : Function.Injective z) (hz : ∀ i, ‖z i‖ < 1) :
    LinearIndependent ℂ (fun i => geometricSeqL1 (z i) (hz i)) := by
  refine linearIndependent_iff'.mpr fun s c hc r hr => ?_
  let e : Fin s.card ≃ s := s.equivFin.symm
  let x : Fin s.card → ℂ := fun i => z (e i).val
  have hx_inj : Function.Injective x := fun i j h =>
    e.injective (Subtype.ext (hinj h))
  let M : Matrix (Fin s.card) (Fin s.card) ℂ := (Matrix.vandermonde x).transpose
  have hM : M.mulVec (fun i => c (e i).val) = 0 := by
    funext k
    have hk := congrArg (fun u : lp (fun _ : ℕ => ℂ) 1 => u k.val) hc
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply, geometricSeqL1_apply] at hk
    have hsum : ∑ i : Fin s.card, c (e i).val * x i ^ k.val =
        ∑ a ∈ s, c a * z a ^ k.val := by
      have h1 : ∑ i : Fin s.card, c (e i).val * z (e i).val ^ k.val =
          ∑ a : s, c a.val * z a.val ^ k.val :=
        Fintype.sum_equiv e
          (fun i => c (e i).val * z (e i).val ^ k.val)
          (fun a : s => c a.val * z a.val ^ k.val)
          (fun _ => rfl)
      exact h1.trans (Finset.sum_coe_sort s (fun a => c a * z a ^ k.val))
    have hrow : M.mulVec (fun i => c (e i).val) k =
        ∑ i : Fin s.card, c (e i).val * x i ^ k.val := by
      simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hrow, hsum, hk, Pi.zero_apply]
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => (Finset.mem_Ioi.mp hj).ne' (hx_inj h)
  have hzero : (fun i => c (e i).val) = 0 := by
    have hmul := congrArg M⁻¹.mulVec hM
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hmul
  simpa using congrFun hzero (e.symm ⟨r, hr⟩)

/-- The open real unit interval `(0, 1)` is uncountable. -/
theorem uncountable_Ioo_zero_one : Uncountable ↥(Set.Ioo (0 : ℝ) 1) := by
  rw [← not_countable_iff, Set.countable_coe_iff, ← Cardinal.le_aleph0_iff_set_countable,
    Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)]
  exact not_le_of_gt Cardinal.aleph0_lt_continuum

end MathlibExt.Analysis.Normed.Lp

namespace WantedExt.Analysis.GeometricSequencesL1Wanted

/-- **Uncountably many linearly independent geometric sequences in $\ell^1$.** In the separable
complex Banach space $\ell^1(\mathbb{N})$, the geometric sequences $v_r = (1, r, r^2, \ldots)$,
for real $0 < r < 1$, form an uncountable family that is linearly independent over $\mathbb{C}$.
The claim concerns finite linear relations only, not norm convergence of infinite series of
these vectors.

Source: Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS
Graduate Studies in Mathematics 157 (2014), Problem 0.11, p. 20 (the geometric-sequence
construction, with the finite Vandermonde test as its hint); see (0.21), p. 14, for the complex
sequence space, and the separability example on p. 18.
https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=32 -/
theorem geometric_sequences_linearIndependent :
    ∃ v : ↥(Set.Ioo (0 : ℝ) 1) → ↥(lp (fun _ : ℕ => ℂ) 1),
      (∀ r n, v r n = ((r.val ^ n : ℝ) : ℂ)) ∧
        LinearIndependent ℂ v ∧ Uncountable ↥(Set.Ioo (0 : ℝ) 1) := by
  let z : ↥(Set.Ioo (0 : ℝ) 1) → ℂ := fun r => (r.val : ℂ)
  have hz_inj : Function.Injective z := fun r₁ r₂ h =>
    Subtype.ext (Complex.ofReal_injective h)
  have hz_lt : ∀ r, ‖z r‖ < 1 := fun r => by
    simp only [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.2.1]
    exact r.2.2
  refine ⟨fun r => MathlibExt.Analysis.Normed.Lp.geometricSeqL1 (z r) (hz_lt r),
    fun r n => ?_,
    MathlibExt.Analysis.Normed.Lp.linearIndependent_geometricSeqL1 z hz_inj hz_lt,
    MathlibExt.Analysis.Normed.Lp.uncountable_Ioo_zero_one⟩
  simp [z]

end WantedExt.Analysis.GeometricSequencesL1Wanted
