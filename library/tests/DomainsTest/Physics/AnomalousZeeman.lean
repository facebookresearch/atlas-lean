/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.AnomalousZeeman
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import PhyslibExt.Chemistry.AngularMomentumRotorHydrogen
import PhyslibExt.Quantum.FiniteState

/-! # Anomalous Zeeman splitting: pure spin, coupled doublets and boundary cases -/

noncomputable section

namespace DomainsTest.Physics.AnomalousZeeman

open Domains.Physics.AnomalousZeeman
open Domains.Chemistry.MolecularDynamics (magneticNumber)
open MathlibExt.Analysis.InnerProductSpace.CauchyInterlacing (compression)
open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen
open Module.End Asymptotics Topology

private abbrev Spin := EuclideanSpace ℂ (Fin 2)

private def toSpin := Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

private def spin (i : Fin 3) : Module.End ℂ Spin :=
  toSpin (((1 : ℂ) / 2) • PauliMatrix.pauliMatrix (Sum.inr i))

private lemma spin_angular : IsAngularMomentum 1 spin where
  symmetric i := by
    apply (Matrix.isSymmetric_toLin_iff (EuclideanSpace.basisFun (Fin 2) ℂ)).mpr
    exact Matrix.IsHermitian.smul (PauliMatrix.pauliMatrix_selfAdjoint (Sum.inr i))
      (by simp [IsSelfAdjoint])
  cyclic i := by
    have transport {X Y Z : Matrix (Fin 2) (Fin 2) ℂ}
        (h : ⁅X, Y⁆ = (Complex.I * ((1 : ℝ) : ℂ)) • Z) :
        ⁅toSpin X, toSpin Y⁆ = (Complex.I * ((1 : ℝ) : ℂ)) • toSpin Z := by
      simpa only [Ring.lie_def, map_sub, map_mul, map_smul] using congrArg toSpin h
    obtain ⟨xy, yz, zx⟩ := spinHalf_commutators 1
    fin_cases i
    · exact transport xy
    · exact transport yz
    · exact transport zx

private lemma spin_square : operatorDot spin spin = (3 / 4 : ℂ) • (1 : Module.End ℂ Spin) := by
  change toSpin (spinHalfJx 1) * toSpin (spinHalfJx 1) +
    toSpin (spinHalfJy 1) * toSpin (spinHalfJy 1) +
    toSpin (spinHalfJz 1) * toSpin (spinHalfJz 1) = _
  simpa only [pow_two, map_add, map_mul, map_smul, map_one, Complex.ofReal_one, mul_one]
    using congrArg toSpin (spinHalf_casimir 1)

-- Pauli matrices put spin up first; `magneticNumber` uses the opposite order.
private def kets : OrthonormalBasis (Fin 2) ℂ (⊤ : Submodule ℂ Spin) :=
  ((EuclideanSpace.basisFun (Fin 2) ℂ).reindex Fin.revPerm).map
    (LinearIsometryEquiv.ofTop Spin (⊤ : Submodule ℂ Spin) rfl).symm

private lemma doublet : IsMultiplet 1 0 spin 0 1 1 ⊤ kets where
  orbital := ⟨fun _ => by simp, fun _ => by simp [Ring.lie_def]⟩
  spin := spin_angular
  commute := fun _ _ => Commute.zero_left _
  allowed := by decide
  space := by
    rw [zero_add, spin_square]
    ext v
    norm_num [Submodule.mem_inf, mem_eigenspace_iff, casimirValue, operatorDot]
  magnetic k := by
    rw [zero_add, kets, OrthonormalBasis.map_apply, OrthonormalBasis.reindex_apply]
    let e := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    change Matrix.toLinAlgEquiv e (spinHalfJz 1) (e (Fin.revPerm.symm k)) =
      ((1 * magneticNumber 1 k : ℝ) : ℂ) • e (Fin.revPerm.symm k)
    rw [Matrix.toLinAlgEquiv_self, Fin.sum_univ_two]
    fin_cases k <;> norm_num [spinHalfJz, PauliMatrix.pauliMatrix, magneticNumber, Fin.rev]

-- The full eigenspace of H₀ = 0 is this doublet, and the two first-order energies at
-- unit magneton have opposite nonzero slopes.
example (B : ℝ) :
    compression (interaction 1 1 B 0 spin) ⊤ (kets 0) = -(B : ℂ) • kets 0 ∧
    compression (interaction 1 1 B 0 spin) ⊤ (kets 1) = (B : ℂ) • kets 1 := by
  have h := (weakFieldAnomalousZeeman doublet zero_lt_one zero_lt_one (by decide)).2.2.1 B
  rw [h.2.2.1 0, h.2.2.1 1]
  norm_num [landeFactor, magneticNumber]

example : ∃ (energy : Fin 2 → ℝ → ℝ), ∀ i, energy i 0 = 0 ∧
    (fun B => energy i B - B * (2 * magneticNumber 1 i)) =O[nhds 0] (fun B => B ^ 2) := by
  have hz : eigenspace (0 : Module.End ℂ Spin) ((0 : ℝ) : ℂ) = ⊤ := by simp
  obtain ⟨energy, _, _, _, _, _, _, he, _⟩ :=
    (weakFieldAnomalousZeeman doublet zero_lt_one zero_lt_one (by decide)).2.2.2.2.2.2
      0 0 (by simp) hz
  exact ⟨energy, fun i => by norm_num [landeFactor] at he; simpa using he i⟩

example : landeFactor 3 0 3 = 1 := by norm_num [landeFactor]
example : landeFactor 0 (1 / 2) (1 / 2) = 2 := by norm_num [landeFactor]
example : landeFactor 1 (1 / 2) (1 / 2) = 2 / 3 := by norm_num [landeFactor]
example : landeFactor 1 (1 / 2) (3 / 2) = 4 / 3 := by norm_num [landeFactor]
example : landeFactor 2 (3 / 2) (1 / 2) = 0 := by norm_num [landeFactor]
example : landeFactor 4 3 1 = -1 / 2 := by norm_num [landeFactor]

/-! ## The coupled `l = 1`, `s = 1/2`, `j = 1/2` doublet

In the product basis `|1,↑⟩, |1,↓⟩, |0,↑⟩, |0,↓⟩, |-1,↑⟩, |-1,↓⟩`, take `H₀ = L · S`.
The two states at energy `-1` involve both spin orientations. There is a distinct level at
`1/2`, so the simultaneous gap estimate has a nonempty set of gaps to control.
-/
namespace Coupled

open Matrix
open scoped Kronecker

private abbrev Pair := Fin 3 × Fin 2
private abbrev Space := EuclideanSpace ℂ Pair
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev act := Matrix.toLinAlgEquiv (EuclideanSpace.basisFun Pair ℂ).toBasis

private def left : Mat 3 →ₐ[ℂ] Module.End ℂ Space :=
  act.toAlgHom.comp (AlgHom.ofLinearMap
    (LinearMap.flip (Matrix.kroneckerBilinear (R := ℂ)) (1 : Mat 2))
    (show (1 : Mat 3) ⊗ₖ (1 : Mat 2) = 1 from one_kronecker_one)
    (fun A B => by
      change (A * B) ⊗ₖ (1 : Mat 2) = A ⊗ₖ (1 : Mat 2) * B ⊗ₖ (1 : Mat 2)
      rw [← mul_kronecker_mul, one_mul]))

private def right : Mat 2 →ₐ[ℂ] Module.End ℂ Space :=
  act.toAlgHom.comp (AlgHom.ofLinearMap
    (Matrix.kroneckerBilinear (R := ℂ) (1 : Mat 3)) one_kronecker_one
    (fun A B => by
      change (1 : Mat 3) ⊗ₖ (A * B) = (1 : Mat 3) ⊗ₖ A * (1 : Mat 3) ⊗ₖ B
      rw [← mul_kronecker_mul, one_mul]))

private def x := ![lOneLx 1, lOneLy 1, lOneLz 1]
private def y := ![spinHalfJx 1, spinHalfJy 1, spinHalfJz 1]
private def L (i : Fin 3) := left (x i)
private def S (i : Fin 3) := right (y i)

private lemma transport {n : ℕ} (f : Mat n →ₐ[ℂ] Module.End ℂ Space) {A B C : Mat n}
    (h : ⁅A, B⁆ = (Complex.I * ((1 : ℝ) : ℂ)) • C) :
    ⁅f A, f B⁆ = (Complex.I * ((1 : ℝ) : ℂ)) • f C := by
  simpa only [Ring.lie_def, map_mul, map_sub, map_smul] using congrArg f h

private lemma angularL : IsAngularMomentum 1 L where
  symmetric i := by
    have hx : (x i).IsHermitian := by
      unfold IsHermitian
      fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
        simp [x, lOneLx, lOneLy, lOneLz]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Quantum.FiniteState.isHermitian_kronecker hx (isHermitian_one (n := Fin 2)))
  cyclic i := by
    obtain ⟨xy, yz, zx⟩ := lOne_commutators 1
    fin_cases i
    · exact transport left xy
    · exact transport left yz
    · exact transport left zx

private lemma angularS : IsAngularMomentum 1 S where
  symmetric i := by
    have hy : (y i).IsHermitian := by
      have hp := Matrix.IsHermitian.smul (PauliMatrix.pauliMatrix_selfAdjoint (Sum.inr i))
        (show IsSelfAdjoint ((1 : ℂ) / 2) by simp [IsSelfAdjoint])
      fin_cases i <;> exact hp
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Quantum.FiniteState.isHermitian_kronecker (isHermitian_one (n := Fin 3)) hy)
  cyclic i := by
    obtain ⟨xy, yz, zx⟩ := spinHalf_commutators 1
    fin_cases i
    · exact transport right xy
    · exact transport right yz
    · exact transport right zx

private lemma comm (i j : Fin 3) : Commute (L i) (S j) := by
  change act (x i ⊗ₖ (1 : Mat 2)) * act ((1 : Mat 3) ⊗ₖ y j) =
    act ((1 : Mat 3) ⊗ₖ y j) * act (x i ⊗ₖ (1 : Mat 2))
  simp only [← map_mul, ← mul_kronecker_mul, one_mul, mul_one]

private def D := operatorDot L S
private def E := eigenspace D (-1)

private lemma space : E = eigenspace (operatorDot L L) (casimirValue 1 1 : ℂ) ⊓
    eigenspace (operatorDot S S) (casimirValue 1 (1 / 2) : ℂ) ⊓
    eigenspace (operatorDot (L + S) (L + S)) (casimirValue 1 (1 / 2) : ℂ) := by
  have hl : operatorDot L L = (2 : ℂ) • (1 : Module.End ℂ Space) := by
    simpa only [pow_two, map_add, map_mul, map_smul, map_one, Complex.ofReal_one, mul_one]
      using! congrArg left (lOne_casimir 1)
  have hs : operatorDot S S = (3 / 4 : ℂ) • (1 : Module.End ℂ Space) := by
    simpa only [pow_two, map_add, map_mul, map_smul, map_one, Complex.ofReal_one, mul_one]
      using! congrArg right (spinHalf_casimir 1)
  have hj : operatorDot (L + S) (L + S) = operatorDot L L + operatorDot S S + (2 : ℂ) • D := by
    have hc (i : Fin 3) := (comm i i).eq
    simp only [D, operatorDot, Pi.add_apply, add_mul, mul_add, hc]
    module
  rw [hj, hl, hs]
  ext v
  simp only [E, Submodule.mem_inf, mem_eigenspace_iff, LinearMap.add_apply,
    LinearMap.smul_apply, one_apply_eq_self]
  norm_num [casimirValue]
  constructor
  · intro hv
    rw [hv]
    module
  · intro hv
    apply smul_right_injective Space (two_ne_zero (α := ℂ))
    calc (2 : ℂ) • D v = (2 : ℂ) • v + (3 / 4 : ℂ) • v + (2 : ℂ) • D v -
          ((2 : ℂ) • v + (3 / 4 : ℂ) • v) := by abel
      _ = _ := by rw [hv]; module

private def r : ℂ := Real.sqrt 2
private def t : ℂ := Real.sqrt 3

private lemma rsq : r ^ 2 = 2 := by norm_num [r, ← Complex.ofReal_pow]
private lemma rn : r ≠ 0 := by simp [r]
private lemma tn : t ≠ 0 := by simp [t]

private lemma calcD (v : Space) (i : Fin 3) (j : Fin 2) : (D v) (i, j) =
    ![![v (0, 0) / 2, -v (0, 1) / 2 + v (1, 0) / r],
      ![v (0, 1) / r, v (2, 0) / r],
      ![-v (2, 0) / 2 + v (1, 1) / r, v (2, 1) / 2]] i j := by
  have h : D = act (x 0 ⊗ₖ y 0 + x 1 ⊗ₖ y 1 + x 2 ⊗ₖ y 2) := by
    have he (k : Fin 3) : L k * S k = act (x k ⊗ₖ y k) := by
      change act (x k ⊗ₖ (1 : Mat 2)) * act ((1 : Mat 3) ⊗ₖ y k) = _
      rw [← map_mul, ← mul_kronecker_mul, mul_one, one_mul]
    rw [D, operatorDot, he, he, he, map_add, map_add]
  rw [h]
  change ((x 0 ⊗ₖ y 0 + x 1 ⊗ₖ y 1 + x 2 ⊗ₖ y 2) *ᵥ (fun k => v k)) (i, j) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      x, y, lOneLx, lOneLy, lOneLz, spinHalfJx, spinHalfJy, spinHalfJz, PauliMatrix.pauliMatrix,
      r, Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

-- Solve the two identical two-by-two blocks of the spin–orbit Hamiltonian.
private lemma mem (v : Space) : v ∈ E ↔ v (0, 0) = 0 ∧ v (2, 1) = 0 ∧
    v (0, 1) = -r * v (1, 0) ∧ v (2, 0) = -r * v (1, 1) := by
  rw [E, mem_eigenspace_iff]
  constructor
  · intro h
    have he (i j) := (calcD v i j).symm.trans (congrArg (fun w : Space => w (i, j)) h)
    have a := he 0 0
    have b := he 2 1
    have c := he 1 0
    have d := he 1 1
    norm_num at a b c d
    exact ⟨by linear_combination 2 / 3 * a, by linear_combination 2 / 3 * b,
      by rw [(div_eq_iff rn).mp c]; ring, by rw [(div_eq_iff rn).mp d]; ring⟩
  · rintro ⟨a, b, c, d⟩
    ext ⟨i, j⟩
    rw [calcD]
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d] <;>
      field_simp [rn] <;> ring_nf <;> rw [rsq] <;> ring

private def v (k : Fin 2) : Space := WithLp.toLp 2 (fun p =>
  if k = 0 then ![![0, 0], ![0, 1 / t], ![-r / t, 0]] p.1 p.2
  else ![![0, -r / t], ![1 / t, 0], ![0, 0]] p.1 p.2)

private def u (k : Fin 2) : E := ⟨v k, by
  rw [mem]
  fin_cases k <;> norm_num [v] <;> ring⟩

private lemma orth : Orthonormal ℂ u := by
  rw [orthonormal_iff_ite]
  intro i j
  change inner ℂ (v i) (v j) = _
  rw [PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, v,
      RCLike.inner_apply] <;> field_simp [tn] <;>
    norm_num [r, t, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow]

private lemma span : ⊤ ≤ Submodule.span ℂ (Set.range u) := by
  intro w _
  obtain ⟨a, b, c, d⟩ := (mem w).mp w.2
  have eq : w = (w.val (1, 1) * t) • u 0 + (w.val (1, 0) * t) • u 1 := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [a, b, c, d, u, v] <;> field_simp [tn]
  rw [eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

private def basis := OrthonormalBasis.mk orth span

private lemma coupled : IsMultiplet 1 L S 1 1 1 E basis where
  orbital := angularL
  spin := angularS
  commute := comm
  allowed := by decide
  space := by simpa using space
  magnetic k := by
    rw [basis, OrthonormalBasis.coe_mk]
    ext ⟨i, j⟩
    change ((x 2 ⊗ₖ (1 : Mat 2)) *ᵥ (fun p => v k p)) (i, j) +
      (((1 : Mat 3) ⊗ₖ y 2) *ᵥ (fun p => v k p)) (i, j) =
      ((1 * magneticNumber 1 k : ℝ) : ℂ) * v k (i, j)
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
        x, y, lOneLz, spinHalfJz, PauliMatrix.pauliMatrix, Matrix.one_apply, magneticNumber, v] <;>
      ring

private lemma hD : D.IsSymmetric := by
  have h (i) := (angularL.symmetric i).mul_of_commute (angularS.symmetric i) (comm i i)
  exact ((h 0).add (h 1)).add (h 2)

-- The extremal ket belongs to a different level separated from the doublet by 3/2.
private lemma other_level : D.HasEigenvalue ((1 / 2 : ℝ) : ℂ) := by
  let w := EuclideanSpace.basisFun Pair ℂ (0, 0)
  apply hasEigenvalue_of_hasEigenvector (x := w)
  refine ⟨mem_eigenspace_iff.mpr ?_, (EuclideanSpace.basisFun Pair ℂ).toBasis.ne_zero _⟩
  ext ⟨i, j⟩
  rw [calcD]
  fin_cases i <;> fin_cases j <;> norm_num [w, EuclideanSpace.basisFun_apply]

example (B : ℝ) : compression (interaction 1 1 B L S) E (basis 1) =
    ((B / 3 : ℝ) : ℂ) • basis 1 := by
  have h := (weakFieldAnomalousZeeman coupled zero_lt_one zero_lt_one (by decide)).2.2.1 B
  rw [h.2.2.1 1]
  norm_num [magneticNumber, landeFactor]
  congr 1
  ring

example (r : ℝ) (hr : 0 < r) :
    ∃ energy : Fin 2 → ℝ → ℝ, ∀ᶠ B in 𝓝 (0 : ℝ), |B| < r * (3 / 2) ∧
      ∀ k, (D + interaction 1 1 B L S).HasEigenvalue (energy k B : ℂ) ∧
        |energy k B + 1 - 2 / 3 * magneticNumber 1 k * B| ≤ r * |B| := by
  have hE : eigenspace D ((-1 : ℝ) : ℂ) = E := by simp [E]
  obtain ⟨energy, ψ, _, _, _, _, hpair, _, weak⟩ :=
    (weakFieldAnomalousZeeman coupled zero_lt_one zero_lt_one (by decide)).2.2.2.2.2.2 D (-1) hD hE
  refine ⟨energy, ?_⟩
  filter_upwards [weak r hr] with B hb
  constructor
  · have hgap := hb.2.1 (1 / 2) other_level (by norm_num)
    norm_num at hgap
    exact hgap
  · intro k
    obtain ⟨ho, hp⟩ := hpair B hb.1
    refine ⟨hasEigenvalue_of_hasEigenvector (x := ψ k B)
      ⟨mem_eigenspace_iff.mpr (hp k), ho.ne_zero k⟩, ?_⟩
    have herr := hb.2.2 k
    norm_num [landeFactor] at herr
    exact herr

end Coupled

end DomainsTest.Physics.AnomalousZeeman
