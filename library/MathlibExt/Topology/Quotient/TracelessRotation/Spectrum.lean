/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import MathlibExt.Analysis.PDE.EulerReynolds
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# The rotation action and spectral classification of traceless symmetric matrices
-/

public noncomputable section
open Matrix Set Function Topology
namespace Topology.TracelessRotation

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "G" => specialOrthogonalGroup (Fin 3) ℝ
-- The traceless symmetric real `3 × 3` matrices, as a set of matrices.
local notation "space" =>
  (MathlibExt.Analysis.PDE.EulerReynolds.symmetricTraceFree 3 : Set (Matrix (Fin 3) (Fin 3) ℝ))

/-- A traceless symmetric real matrix is Hermitian over $\mathbb R$. -/
lemma space_isHermitian (A : space) : A.val.IsHermitian := isHermitian_iff_isSymm.mpr A.property.1

lemma orthoL {n : Type*} [DecidableEq n] [Fintype n] (Q : specialOrthogonalGroup n ℝ) :
    Q.valᵀ * Q.val = 1 := (mem_orthogonalGroup_iff' n ℝ).mp Q.property.1

lemma orthoR {n : Type*} [DecidableEq n] [Fintype n] (Q : specialOrthogonalGroup n ℝ) :
    Q.val * Q.valᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp Q.property.1

/-- **Conjugation by a rotation.** A proper rotation $Q$ sends $A$ to $QAQ^{\mathsf T}$, which is
again symmetric and traceless. -/
@[expose]
def rotate (Q : G) (A : space) : space :=
  ⟨Q.val * A.val * Q.valᵀ, isHermitian_iff_isSymm.mp
      (isHermitian_mul_mul_conjTranspose _ (space_isHermitian A)),by
    rw [trace_mul_cycle,orthoL,one_mul]; exact A.property.2⟩

/-- **The rotation action.** Proper rotations act on traceless symmetric matrices by
`rotate`, that is $Q\cdot A=QAQ^{\mathsf T}$. -/
scoped instance rotations : MulAction G space where
  smul := rotate
  one_smul A := Subtype.ext (by change (1 : M)*A.val*(1 : M)ᵀ = A.val; simp)
  mul_smul g h A := Subtype.ext (by
    change (g.val*h.val)*A.val*(g.val*h.val)ᵀ = g.val*(h.val*A.val*h.valᵀ)*g.valᵀ
    rw [transpose_mul]; simp only [Matrix.mul_assoc])

lemma rotate_read (Q : G) (A : space) : (Q • A).val = Q.val * A.val * Q.valᵀ := rfl

lemma continuous_rotation : Continuous (fun p : G × space => p.1 • p.2) := by
  apply Continuous.subtype_mk; change Continuous fun p : G × space => p.1.val * p.2.val * p.1.valᵀ
  fun_prop

lemma charpoly_rotation (Q : G) (A : space) : (Q • A).val.charpoly = A.val.charpoly := by
  rw [rotate_read,charpoly_mul_comm,← Matrix.mul_assoc,orthoL,one_mul]

lemma mem_stabilizer (Q : G) (A : space) :
    Q ∈ MulAction.stabilizer G A ↔ Q.val*A.val = A.val*Q.val := by
  rw [MulAction.mem_stabilizer_iff,Subtype.ext_iff,rotate_read]; constructor
  · intro h; have e := congrArg (· * Q.val) h; simpa only [Matrix.mul_assoc,orthoL,mul_one] using e
  · intro h; rw [h,Matrix.mul_assoc,orthoR,mul_one]

local notation "O" => orthogonalGroup (Fin 3) ℝ

lemma det_sign {n : Type*} [Fintype n] [DecidableEq n] (U : orthogonalGroup n ℝ) :
    U.val.det = 1 ∨ U.val.det = -1 := by
  exact Unitary.mem_iff_eq_one_or_eq_neg_one.mp (Matrix.det_of_mem_unitary U.property)

lemma proper_frame (U : O) : ∃ Q : G, ∀ A : M, Q.val*A*Q.valᵀ = U.val*A*U.valᵀ := by
  rcases det_sign U with d|d
  · exact ⟨⟨U.val,U.property,d⟩,fun _ => rfl⟩
  · refine ⟨⟨-U.val,?_,?_⟩,?_⟩
    · apply (mem_orthogonalGroup_iff (Fin 3) ℝ).mpr
      simpa using (mem_orthogonalGroup_iff _ _).mp U.property
    · norm_num [det_neg,d]
    · intro A; simp

private lemma frame (A : space) : ∃ Q : G,
    A.val = Q.val * diagonal (space_isHermitian A).eigenvalues * Q.valᵀ := by
  let U := (space_isHermitian A).eigenvectorUnitary
  obtain ⟨Q,hQ⟩ := proper_frame (⟨U.val,U.property⟩ : O); use Q
  rw [hQ]; exact (space_isHermitian A).spectral_theorem

/-- **Equal spectra characterize rotation orbits of traceless symmetric three-by-three matrices.**
Two real symmetric trace-zero matrices of size three lie in the same $SO(3)$ conjugation orbit
exactly when their characteristic polynomials are equal, with eigenvalue multiplicities retained.

Derived here; no outside source is cited.
-/
theorem orbit_iff (A B : space) : A ∈ MulAction.orbit G B ↔ A.val.charpoly = B.val.charpoly := by
  constructor
  · rintro ⟨Q,rfl⟩; exact charpoly_rotation Q B
  · intro e
    have eq := ((space_isHermitian A).eigenvalues_eq_eigenvalues_iff (space_isHermitian B)).mpr e
    obtain ⟨Q,hQ⟩ := frame A; obtain ⟨R,hR⟩ := frame B
    refine ⟨Q*R⁻¹,Subtype.ext ?_⟩
    change (Q.val*R.valᵀ)*B.val*(Q.val*R.valᵀ)ᵀ = A.val
    rw [hR,hQ,eq,transpose_mul,transpose_transpose]; simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc,orthoL,mul_one]

end Topology.TracelessRotation
