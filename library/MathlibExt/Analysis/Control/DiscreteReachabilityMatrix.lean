/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.ControlTheory.TimeVarying.Discrete

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Finite-horizon reachability matrices

The horizon-`N` reachability matrix has blocks `B, A * B, …, A ^ (N - 1) * B` over
any semiring. Over a field, its action on the reversed inputs gives the finite-horizon
endpoint formula and the criteria for reachability, controllability and null-controllability.
The column span stabilizes at the state dimension. Zero state and input dimensions are allowed.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed., Texts in Applied Mathematics 6, Springer, 1998, Section 3.2, Corollaries 3.2.7 and
  3.2.10, equation (3.1), Theorem 2 and the Cayley–Hamilton argument at (3.2), pp. 86–89.
  Exercise 3.2.11 distinguishes null-controllability from controllability; Exercise 3.3.14(2),
  p. 99, gives the column-space test at the state dimension for eventual null-controllability.
* The Cayley–Hamilton reduction is the matrix analogue of `pow_apply_mem_kalmanSubspace` in
  `MathlibExt/Analysis/Control/LinearControllability.lean`.
-/

open Matrix BigOperators Polynomial

@[expose] public section

namespace MathlibExt.Analysis.Control

section Matrix

variable {K : Type*} [Semiring K] {n m N : ℕ}

/-- **Finite-horizon reachability matrix.** The column with index `(j, a)` is column `a`
of `A ^ j * B`, so the `N` blocks are `[B, A * B, …, A ^ (N - 1) * B]` in order.
At `N = 0` there are no columns. This is Sontag's equation (3.1) with `N` in place of `n`,
over any semiring. -/
def reachabilityMatrix (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (N : ℕ) : Matrix (Fin n) (Fin N × Fin m) K :=
  Matrix.of fun i (j, a) => (A ^ (j : ℕ) * B) i a

/-- **Action of the reachability matrix.** Over a semiring, multiplying the matrix with `N`
blocks by a vector `v` indexed by time block and input coordinate gives the sum of
`(A ^ j * B) *ᵥ (fun a => v (j, a))` over `j : Fin N`. For `N = 0` the sum is zero. -/
theorem reachabilityMatrix_mulVec (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (v : Fin N × Fin m → K) :
    reachabilityMatrix A B N *ᵥ v = ∑ j : Fin N, (A ^ (j : ℕ) * B) *ᵥ (fun a => v (j, a)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, reachabilityMatrix, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_apply]

end Matrix

variable {K : Type*} [Field K] {n m : ℕ}
variable (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)

local notation "R" => reachabilityMatrix A B
local notation "traj" => ControlTheory.tvTraj (fun _ => A) (fun _ => B)

private theorem orderedProd_const_sub (k j : ℕ) :
    ControlTheory.orderedProd (fun _ => A) k j = A ^ (k - j) := by
  induction k with
  | zero => rw [ControlTheory.orderedProd_of_le _ (Nat.zero_le j), Nat.zero_sub, pow_zero]
  | succ k ih =>
    by_cases h : j ≤ k
    · rw [ControlTheory.orderedProd_succ_of_le _ h, ih,
        show k + 1 - j = k - j + 1 by omega, pow_succ']
    · rw [ControlTheory.orderedProd_of_le _ (show k + 1 ≤ j by omega),
        show k + 1 - j = 0 by omega, pow_zero]

private theorem endpoint_sum (N : ℕ) (x : Fin n → K) (u : ℕ → Fin m → K) :
    traj u x N = A ^ N *ᵥ x + ∑ j : Fin N, (A ^ (N - 1 - (j : ℕ)) * B) *ᵥ u j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (A ^ (N - 1 - j) * B) *ᵥ u j)]
  simpa only [orderedProd_const_sub, Nat.sub_zero, Nat.sub_sub, Nat.add_comm 1,
    Matrix.mulVec_mulVec] using
    ControlTheory.tvTraj_eq_orderedProd (fun _ => A) (fun _ => B) u x N

private theorem endpoint_matrix (N : ℕ) (x : Fin n → K) (u : ℕ → Fin m → K) :
    traj u x N = A ^ N *ᵥ x + R N *ᵥ (fun c => u (c.1.rev : Fin N) c.2) := by
  rw [endpoint_sum, reachabilityMatrix_mulVec]
  congr 1
  simpa only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, Nat.sub_sub, Nat.add_comm 1] using
    Equiv.sum_comp (Fin.revPerm (n := N)) (fun j => (A ^ (j : ℕ) * B) *ᵥ u j.rev)

private theorem endpoint_of_mulVec {N : ℕ} (x : Fin n → K) (w : Fin N × Fin m → K) :
    traj (fun t a => if h : t < N then w ((⟨t, h⟩ : Fin N).rev, a) else 0) x N =
      A ^ N *ᵥ x + R N *ᵥ w := by
  rw [endpoint_matrix]
  congr 2 with c
  rcases c with ⟨j, a⟩
  exact (dite_eq_left j.rev.isLt).trans (by rw [Fin.rev_rev])

private theorem reachable_from_zero (N : ℕ) :
    Set.range (fun u => traj u 0 N) =
      (Submodule.span K (Set.range (R N).col) : Set (Fin n → K)) := by
  rw [← Matrix.range_mulVecLin]
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(fun c => u (c.1.rev : Fin N) c.2), ?_⟩
    simp [endpoint_matrix]
  · rintro ⟨w, rfl⟩
    exact ⟨_, by simpa using endpoint_of_mulVec A B 0 w⟩

private theorem reachabilityMatrix_span_mono {N M : ℕ} (h : N ≤ M) :
    Submodule.span K (Set.range (R N).col) ≤ Submodule.span K (Set.range (R M).col) := by
  apply Submodule.span_mono
  rintro _ ⟨⟨j, a⟩, rfl⟩
  exact ⟨(Fin.castLE h j, a), rfl⟩

private theorem pow_col_mem (k : ℕ) (a : Fin m) :
    (A ^ k * B).col a ∈ Submodule.span K (Set.range (R n).col) := by
  by_cases hn : n = 0
  · subst n
    rw [Subsingleton.elim ((A ^ k * B).col a) 0]
    exact Submodule.zero_mem _
  let P := Submodule.span K (Set.range (R n).col)
  let f := Matrix.toLinAlgEquiv' A
  have hdeg : f.charpoly.natDegree = n := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  have hne : f.charpoly ≠ 1 := by
    intro h
    exact hn (by simpa [h] using hdeg.symm)
  set p := X ^ k %ₘ f.charpoly with hp
  have hlt : p.natDegree < n :=
    hdeg ▸ Polynomial.natDegree_modByMonic_lt (X ^ k) f.charpoly_monic hne
  have hsum : (f ^ k) (B.col a) =
      ∑ j ∈ Finset.range n, p.coeff j • (f ^ j) (B.col a) := by
    rw [LinearMap.pow_eq_aeval_mod_charpoly, ← hp, Polynomial.aeval_eq_sum_range' hlt,
      LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
  have hpow (j : ℕ) : (f ^ j) (B.col a) = (A ^ j * B).col a := by
    rw [show f ^ j = Matrix.toLinAlgEquiv' (A ^ j) from (map_pow _ _ _).symm,
      Matrix.toLinAlgEquiv'_apply]
    rfl
  rw [← hpow, hsum]
  refine Submodule.sum_mem P fun j hj => Submodule.smul_mem P _ ?_
  rw [hpow]
  exact Submodule.subset_span ⟨(⟨j, Finset.mem_range.mp hj⟩, a), rfl⟩

private theorem reachabilityMatrix_span_le (N : ℕ) :
    Submodule.span K (Set.range (R N).col) ≤ Submodule.span K (Set.range (R n).col) := by
  rw [Submodule.span_le]
  rintro _ ⟨⟨j, a⟩, rfl⟩
  exact pow_col_mem A B j a

private theorem all_endpoints_of_rank {N : ℕ} (h : (R N).rank = n) (x z : Fin n → K) :
    ∃ u : ℕ → Fin m → K, traj u x N = z := by
  obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using h)
    (z - A ^ N *ᵥ x)
  exact ⟨_, by rw [endpoint_of_mulVec A B x w, hw, add_sub_cancel]⟩

private theorem rank_of_range_eq_univ {N : ℕ} (h : Set.range (fun u => traj u 0 N) = Set.univ) :
    (R N).rank = n := by
  have hr : LinearMap.range (R N).mulVecLin = ⊤ := by
    rw [Matrix.range_mulVecLin]
    apply SetLike.coe_injective
    simpa only [reachable_from_zero, Submodule.top_coe] using h
  have hs : Function.Surjective (R N).mulVec := LinearMap.range_eq_top.mp hr
  simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hs

private theorem null_iff (N : ℕ) :
    (∀ x : Fin n → K, ∃ u : ℕ → Fin m → K, traj u x N = 0) ↔
      Submodule.span K (Set.range (A ^ N).col) ≤ Submodule.span K (Set.range (R N).col) := by
  rw [← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin]
  constructor
  · intro h z hz
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨u, hu⟩ := h x
    rw [endpoint_matrix] at hu
    refine ⟨- (fun c => u (c.1.rev : Fin N) c.2), ?_⟩
    rw [map_neg, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    exact (eq_neg_of_add_eq_zero_left hu).symm
  · intro h x
    obtain ⟨w, hw⟩ := (LinearMap.range (R N).mulVecLin).neg_mem (h ⟨x, rfl⟩)
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hw
    exact ⟨_, by rw [endpoint_of_mulVec A B x w, hw, add_neg_cancel]⟩

/-- **Discrete-time reachability and null-controllability over a field.** For `n` state
coordinates and `m` input coordinates over any field, let `R N` be the matrix of the first `N`
blocks `A ^ j * B`. At `N = 0` it has column span `⊥` and rank zero. From `x` the trajectory at
step `N` is `A ^ N *ᵥ x` plus either the convolution sum or `R N` times the reversed first `N`
inputs. The endpoints from zero are exactly the column span of `R N`. All pairs of states can be
steered in exactly `N` steps iff `R N` has rank `n`. Any right inverse `S` supplies such a control:
reverse the blocks of `S *ᵥ (z - A ^ N *ᵥ x)` and take the input to be zero after that prefix.
The column span of `R N` equals that of `R n` for `N ≥ n`; thus all pairs can be steered in some
number of steps iff `R n` has rank `n`. Finally, every state can be steered to zero in exactly
`N` steps iff the column span of `A ^ N` is contained in that of `R N`. Neither `n` nor `m` is
required to be positive.

See Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed.,
Section 3.2, Theorem 2 and equations (3.1)–(3.2), pp. 88–89, and Exercise 3.3.14(2), p. 99. -/
theorem discrete_reachability_and_null_controllability_of_field :
    (Submodule.span K (Set.range (R 0).col) = ⊥ ∧ (R 0).rank = 0) ∧
    (∀ N x u,
      traj u x N = A ^ N *ᵥ x + ∑ j : Fin N, (A ^ (N - 1 - (j : ℕ)) * B) *ᵥ u j) ∧
    (∀ N x u, traj u x N = A ^ N *ᵥ x + R N *ᵥ (fun c => u (c.1.rev : Fin N) c.2)) ∧
    (∀ N, Set.range (fun u => traj u 0 N) =
      (Submodule.span K (Set.range (R N).col) : Set (Fin n → K))) ∧
    (∀ N, (∀ x z, ∃ u, traj u x N = z) ↔ (R N).rank = n) ∧
    (∀ N (S : Matrix (Fin N × Fin m) (Fin n) K), R N * S = 1 → ∀ x z,
      traj (fun t a => if h : t < N then
        (S *ᵥ (z - A ^ N *ᵥ x)) ((⟨t, h⟩ : Fin N).rev, a) else 0) x N = z) ∧
    (∀ N, n ≤ N → Submodule.span K (Set.range (R N).col) =
      Submodule.span K (Set.range (R n).col)) ∧
    ((∀ x z, ∃ N u, traj u x N = z) ↔ (R n).rank = n) ∧
    (∀ N, (∀ x, ∃ u, traj u x N = 0) ↔
      Submodule.span K (Set.range (A ^ N).col) ≤ Submodule.span K (Set.range (R N).col)) := by
  refine ⟨?_, endpoint_sum A B, endpoint_matrix A B, reachable_from_zero A B, ?_, ?_, ?_, ?_,
    null_iff A B⟩
  · have h : Set.range (R 0).col = ∅ := Set.range_eq_empty _
    rw [← Matrix.finrank_span_range_col, h, Submodule.span_empty, finrank_bot]
    exact ⟨rfl, rfl⟩
  · intro N
    refine ⟨fun h => rank_of_range_eq_univ A B ?_, all_endpoints_of_rank A B⟩
    exact Set.range_eq_univ.mpr fun z => h 0 z
  · intro N S h x z
    rw [endpoint_of_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec, add_sub_cancel]
  · intro N h
    exact le_antisymm (reachabilityMatrix_span_le A B N) (reachabilityMatrix_span_mono A B h)
  · refine ⟨fun h => rank_of_range_eq_univ A B ?_, fun h x z => ?_⟩
    · rw [reachable_from_zero]
      apply Set.eq_univ_of_forall
      intro z
      obtain ⟨N, u, hu⟩ := h 0 z
      apply reachabilityMatrix_span_le A B N
      rw [← SetLike.mem_coe, ← reachable_from_zero]
      exact ⟨u, hu⟩
    · obtain ⟨u, hu⟩ := all_endpoints_of_rank A B h x z
      exact ⟨n, u, hu⟩

end MathlibExt.Analysis.Control
