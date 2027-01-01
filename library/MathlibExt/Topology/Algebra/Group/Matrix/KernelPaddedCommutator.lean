/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.Whitehead
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Padded commutators in coefficient kernels

Let I be a finite index type, R a topological ring with a continuous real-module
scalar action, S a semiring and σ:R→+*S a ring homomorphism. For g,h in the
coefficient kernel K_I⊆GL(I,R), the padded commutator diag(ghg⁻¹h⁻¹,I)
belongs to the identity component of the doubled kernel K_(I⊕I).

For q∈K_I, a three-factor upper/lower block word W_q(t) uses the scalar
matrix ((t•1_R)I) to scale q and q⁻¹. The normalized word W_q(t)W_1(t)⁻¹
stays in the doubled kernel and connects 1 to diag(q,q⁻¹). Multiplying
these curves for g,h,g⁻¹h⁻¹ gives the stated commutator endpoint.
The coefficient ring may be noncommutative; empty index types are included.
-/

@[expose] public section

open Matrix Topology

namespace Matrix.GeneralLinearGroup
namespace KernelPaddedCommutator

universe uI uR uS

variable {I : Type uI} [Fintype I] [DecidableEq I]

private def scalarMatrixPath
    {R : Type uR} [Ring R] [Module ℝ R]
    (t : unitInterval) : Matrix I I R :=
  Matrix.scalar I ((t : ℝ) • (1 : R))

private theorem scalarMatrixPath_zero
    {R : Type uR} [Ring R] [Module ℝ R] :
    scalarMatrixPath (I := I) (R := R) 0 = 0 := by
  ext i j
  simp [scalarMatrixPath, Matrix.scalar_apply]

private theorem scalarMatrixPath_one
    {R : Type uR} [Ring R] [Module ℝ R] :
    scalarMatrixPath (I := I) (R := R) 1 = 1 := by
  ext i j
  simp [scalarMatrixPath, Matrix.scalar_apply]

private theorem continuous_scalarMatrixPath
    {R : Type uR} [Ring R] [TopologicalSpace R]
    [Module ℝ R] [ContinuousSMul ℝ R] :
    Continuous (scalarMatrixPath (I := I) (R := R)) := by
  refine continuous_matrix fun i j => ?_
  simp only [scalarMatrixPath, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> fun_prop

private def scaledMatrixPath
    {R : Type uR} [Ring R] [Module ℝ R]
    (q : GL I R) (t : unitInterval) : Matrix I I R :=
  scalarMatrixPath (I := I) t * (q : Matrix I I R)

private theorem continuous_scaledMatrixPath
    {R : Type uR} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [Module ℝ R] [ContinuousSMul ℝ R]
    (q : GL I R) : Continuous (scaledMatrixPath q) := by
  exact (continuous_scalarMatrixPath (I := I) (R := R)).matrix_mul
    continuous_const

private theorem scaledMatrixPath_zero
    {R : Type uR} [Ring R] [Module ℝ R] (q : GL I R) :
    scaledMatrixPath q 0 = 0 := by
  simp [scaledMatrixPath, scalarMatrixPath_zero]

private theorem scaledMatrixPath_one
    {R : Type uR} [Ring R] [Module ℝ R] (q : GL I R) :
    scaledMatrixPath q 1 = (q : Matrix I I R) := by
  simp [scaledMatrixPath, scalarMatrixPath_one]

private def whiteheadTriple
    {R : Type uR} [Ring R] [Module ℝ R]
    (q : GL I R) (t : unitInterval) : GL (I ⊕ I) R :=
  BlockElementary.upperUnit (scaledMatrixPath q t) *
    (BlockElementary.lowerUnit (scaledMatrixPath q⁻¹ t))⁻¹ *
    BlockElementary.upperUnit (scaledMatrixPath q t)

private theorem continuous_whiteheadTriple
    {R : Type uR} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [Module ℝ R] [ContinuousSMul ℝ R]
    (q : GL I R) : Continuous (whiteheadTriple q) := by
  have hq := continuous_scaledMatrixPath q
  have hi := continuous_scaledMatrixPath q⁻¹
  have hu : Continuous fun t => BlockElementary.upperUnit (scaledMatrixPath q t) :=
    Units.continuous_iff.mpr
      ⟨continuous_const.matrix_fromBlocks hq continuous_const continuous_const,
       continuous_const.matrix_fromBlocks hq.neg continuous_const continuous_const⟩
  have hl : Continuous fun t => BlockElementary.lowerUnit (scaledMatrixPath q⁻¹ t) :=
    Units.continuous_iff.mpr
      ⟨continuous_const.matrix_fromBlocks continuous_const hi continuous_const,
       continuous_const.matrix_fromBlocks continuous_const hi.neg continuous_const⟩
  exact (hu.mul hl.inv).mul hu

private theorem whiteheadTriple_zero
    {R : Type uR} [Ring R] [Module ℝ R] (q : GL I R) :
    whiteheadTriple q 0 = 1 := by
  simp [whiteheadTriple, scaledMatrixPath_zero,
    BlockElementary.upperUnit_zero, BlockElementary.lowerUnit_zero]

private def whiteheadKernelPath
    {R : Type uR} [Ring R] [Module ℝ R]
    (q : GL I R) (t : unitInterval) : GL (I ⊕ I) R :=
  whiteheadTriple q t * (whiteheadTriple (1 : GL I R) t)⁻¹

private theorem continuous_whiteheadKernelPath
    {R : Type uR} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [Module ℝ R] [ContinuousSMul ℝ R]
    (q : GL I R) : Continuous (whiteheadKernelPath q) := by
  exact (continuous_whiteheadTriple q).mul
    (continuous_inv.comp (continuous_whiteheadTriple (1 : GL I R)))

private theorem whiteheadKernelPath_zero
    {R : Type uR} [Ring R] [Module ℝ R] (q : GL I R) :
    whiteheadKernelPath q 0 = 1 := by
  simp [whiteheadKernelPath, whiteheadTriple_zero]

private theorem whiteheadKernelPath_one
    {R : Type uR} [Ring R] [Module ℝ R] (q : GL I R) :
    whiteheadKernelPath q 1 = diagUnit q := by
  simpa only [whiteheadKernelPath, whiteheadTriple, scaledMatrixPath_one, inv_one,
    Units.val_one, _root_.mul_inv_rev, BlockElementary.upperUnit_inv,
    BlockElementary.lowerUnit_inv, neg_neg, mul_assoc] using diagUnit_eq_six_unipotent q

private theorem map_whiteheadKernelPath
    {R : Type uR} {S : Type uS} [Ring R] [Semiring S]
    [Module ℝ R] (σ : R →+* S) (q : GL I R)
    (hq : mapRingHom σ q = 1) (t : unitInterval) :
    mapRingHom σ (whiteheadKernelPath q t) = 1 := by
  rw [whiteheadKernelPath, map_mul, map_inv, mul_inv_eq_one]
  simp only [whiteheadTriple, map_mul, map_inv, inv_one]
  -- Compare the lower units before inversion so we need no negation on S.
  refine congrArg₂ (fun u l : GL (I ⊕ I) S => u * l⁻¹ * u) ?_ ?_
  all_goals
    apply Units.ext
    simp only [coe_mapRingHom, BlockElementary.coe_upperUnit, BlockElementary.coe_lowerUnit,
      Matrix.fromBlocks_map, scaledMatrixPath, Matrix.map_mul]
    simp only [← coe_mapRingHom, map_inv, hq, inv_one, map_one]

private def whiteheadKernelCurve
    {R : Type uR} {S : Type uS} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [Module ℝ R] [ContinuousSMul ℝ R]
    [Semiring S] (σ : R →+* S)
    (q : (mapRingHom (n := I) σ).ker) :
    C(unitInterval, (mapRingHom (n := I ⊕ I) σ).ker) :=
  ⟨fun t => ⟨whiteheadKernelPath q.1 t,
      MonoidHom.mem_ker.mpr
        (map_whiteheadKernelPath σ q.1
          (MonoidHom.mem_ker.mp q.property) t)⟩,
    (continuous_whiteheadKernelPath q.1).subtype_mk _⟩

private theorem whiteheadKernelCurve_zero
    {R : Type uR} {S : Type uS} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [Module ℝ R] [ContinuousSMul ℝ R]
    [Semiring S] (σ : R →+* S)
    (q : (mapRingHom (n := I) σ).ker) :
    whiteheadKernelCurve σ q 0 = 1 := by
  apply Subtype.ext
  exact whiteheadKernelPath_zero q.1

private theorem whiteheadKernelCurve_one
    {R : Type uR} {S : Type uS} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [Module ℝ R] [ContinuousSMul ℝ R]
    [Semiring S] (σ : R →+* S)
    (q : (mapRingHom (n := I) σ).ker) :
    (whiteheadKernelCurve σ q 1).1 = diagUnit q.1 := by
  exact whiteheadKernelPath_one q.1

open scoped commutatorElement

/-- **Padded coefficient-kernel commutator lies in the identity component.**

Let I be a finite index type, R a topological ring with a continuous real-module scalar
action, S a semiring and σ:R→+*S a coefficient homomorphism. Put K_I=ker(mapRingHom
σ:GL(I,R)→GL(I,S)) and K_(I⊕I)=ker(mapRingHom σ:GL(I⊕I,R)→GL(I⊕I,S)), with their induced
topologies. For g,h∈K_I, there exists z∈K_(I⊕I) whose underlying matrix is
diag(g*h*g⁻¹*h⁻¹,I_I) and which belongs to the connected component of 1 in K_(I⊕I).
-/
theorem paddedCommutator_mem_connectedComponent_ker
    {R : Type uR} {S : Type uS} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [Module ℝ R] [ContinuousSMul ℝ R]
    [Semiring S] (σ : R →+* S)
    (g h : (mapRingHom (n := I) σ).ker) :
    ∃ z : (mapRingHom (n := I ⊕ I) σ).ker,
      z.1 = blockDiagonalOne I I R ⁅g.1, h.1⁆ ∧
        z ∈ connectedComponent
          (1 : (mapRingHom (n := I ⊕ I) σ).ker) := by
  let q : (mapRingHom (n := I) σ).ker := g⁻¹ * h⁻¹
  let Pg := whiteheadKernelCurve σ g
  let Ph := whiteheadKernelCurve σ h
  let Pq := whiteheadKernelCurve σ q
  let P : C(unitInterval, (mapRingHom (n := I ⊕ I) σ).ker) :=
    Pg * Ph * Pq
  have hP0 : P 0 = 1 := by
    simp only [P, Pg, Ph, Pq, ContinuousMap.mul_apply,
      whiteheadKernelCurve_zero, mul_one]
  have hP1 : (P 1).1 = blockDiagonalOne I I R ⁅g.1, h.1⁆ := by
    change (whiteheadKernelCurve σ g 1).1 *
        (whiteheadKernelCurve σ h 1).1 *
          (whiteheadKernelCurve σ q 1).1 = _
    rw [whiteheadKernelCurve_one, whiteheadKernelCurve_one,
      whiteheadKernelCurve_one]
    exact diagUnit_commutator_eq g.1 h.1
  have hjoined : Joined
      (1 : (mapRingHom (n := I ⊕ I) σ).ker) (P 1) :=
    ⟨Path.mk P hP0 rfl⟩
  refine ⟨P 1, hP1, ?_⟩
  exact pathComponent_subset_component
    (1 : (mapRingHom (n := I ⊕ I) σ).ker) hjoined

end KernelPaddedCommutator
end Matrix.GeneralLinearGroup
