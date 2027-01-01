/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.FactorialNodalHypersurfaces
import Mathlib.Tactic

/-!
# Tests for the factoriality of nodal hypersurfaces in projective 4-space

The theorem applies to the smooth Fermat hypersurfaces and to a cubic with exactly one node. The
cone over the Fermat cubic surface is singular at its vertex, which is not a node.
-/

open MvPolynomial
open MathlibExt.AlgebraicGeometry.FactorialHypersurfacesAIMAlgebraicGeometryProblem318Wanted

-- The conclusion of the theorem is Mathlib's notion of a unique factorization domain.
private theorem isDomain_and_uniqueFactorizationMonoid {d : ℕ} {f : MvPolynomial (Fin 5) ℂ}
    (hd : 3 ≤ d) (hf : f.IsHomogeneous d) (hn : HasOnlyFinitelyManyNodes f)
    (hb : (singularLocus f).ncard < (d - 1) ^ 2) :
    IsDomain (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}) ∧
      UniqueFactorizationMonoid (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}) := by
  obtain ⟨h, h'⟩ := factorialBelowBound_holds d f hd hf hn hb
  exact ⟨h, .of_exists_prime_factors h'⟩

-- The Fermat hypersurface of degree `d ≥ 3` has no singular point.
example (d : ℕ) (hd : 3 ≤ d) :
    UniqueFactorizationMonoid
      (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {(∑ i, X i ^ d : MvPolynomial (Fin 5) ℂ)}) := by
  have h0 : singularLocus (∑ i, X i ^ d) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun P hP => P.rep_ne_zero (funext fun i => ?_)
    have h := hP i
    simp [pderiv_X, Pi.single_apply, show d ≠ 0 by omega] at h
    exact h.1
  refine (isDomain_and_uniqueFactorizationMonoid hd
    (.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X ℂ i).pow d)
    ⟨by simp [h0], by simp [h0]⟩ ?_).2
  rw [h0, Set.ncard_empty]
  exact pow_pos (by omega) 2

private noncomputable def nodalCubic : MvPolynomial (Fin 5) ℂ :=
  X 0 * (X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 + X 4 ^ 2) + X 1 ^ 3 + X 2 ^ 3 + X 3 ^ 3 + X 4 ^ 3

private theorem mem_singularLocus_nodalCubic {P : Projectivization ℂ (Fin 5 → ℂ)} :
    P ∈ singularLocus nodalCubic ↔ ∀ i : Fin 5, i ≠ 0 → P.rep i = 0 := by
  constructor
  · intro h i hi
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    simp [nodalCubic, pderiv_X] at h0 h1 h2 h3 h4
    fin_cases i
    · exact absurd rfl hi
    all_goals simp only [Fin.mk_one, Fin.reduceFinMk]; grind
  · intro h i
    fin_cases i <;> simp [nodalCubic, pderiv_X, h]

-- The only singular point of the cubic is `(1 : 0 : 0 : 0 : 0)`.
private theorem singularLocus_nodalCubic :
    singularLocus nodalCubic = {Projectivization.mk ℂ (Pi.single 0 1) (by simp)} := by
  ext P
  rw [mem_singularLocus_nodalCubic, Set.mem_singleton_iff]
  constructor
  · intro h
    rw [← P.mk_rep]
    refine (Projectivization.mk_eq_mk_iff' ..).mpr ⟨P.rep 0, ?_⟩
    ext i
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, h i hi]
  · rintro rfl i hi
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (Pi.single 0 1 : Fin 5 → ℂ) (by simp)
    rw [← hc]
    simp [hi]

private theorem hessianAt_nodalCubic {a : Fin 5 → ℂ} (ha : ∀ i, i ≠ 0 → a i = 0) :
    hessianAt nodalCubic a = Matrix.diagonal fun i => if i = 0 then 0 else 2 * a 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hessianAt, nodalCubic, pderiv_X, ha, mul_comm]

-- It is a node, and one node is below the bound `(3 - 1) ^ 2 = 4`.
example : IsDomain (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {nodalCubic}) ∧
    UniqueFactorizationMonoid (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {nodalCubic}) := by
  refine isDomain_and_uniqueFactorizationMonoid le_rfl ?_ ⟨?_, fun P hP => ?_⟩ ?_
  · have h (i : Fin 5) (n : ℕ) : (X i ^ n : MvPolynomial (Fin 5) ℂ).IsHomogeneous n := by
      simpa using (isHomogeneous_X ℂ i).pow n
    exact (((((isHomogeneous_X ℂ 0).mul ((((h 1 2).add (h 2 2)).add (h 3 2)).add (h 4 2))).add
      (h 1 3)).add (h 2 3)).add (h 3 3)).add (h 4 3)
  · rw [singularLocus_nodalCubic]
    exact Set.finite_singleton _
  · have h := mem_singularLocus_nodalCubic.mp hP
    have h0 : P.rep 0 ≠ 0 := fun h0 => P.rep_ne_zero (funext fun i => by
      by_cases hi : i = 0
      · rw [hi, h0]
        rfl
      · exact h i hi)
    rw [hessianAt_nodalCubic h, Matrix.rank_diagonal]
    simp [h0]
  · rw [singularLocus_nodalCubic, Set.ncard_singleton]
    norm_num

-- At the vertex of the cone the Hessian is zero.
example : ¬ HasOnlyFinitelyManyNodes (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 + X 3 ^ 3) := by
  intro h
  let P := Projectivization.mk ℂ (Pi.single 4 1 : Fin 5 → ℂ) (by simp)
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (Pi.single 4 1 : Fin 5 → ℂ) (by simp)
  have hP : ∀ i, i ≠ 4 → P.rep i = 0 := by
    intro i hi
    rw [show P.rep = c • Pi.single 4 1 from hc.symm]
    simp [hi]
  have h4 := h.2 P fun i => by fin_cases i <;> simp [pderiv_X, hP]
  have h0 : hessianAt (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 + X 3 ^ 3) P.rep = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hessianAt, pderiv_X, hP]
  simp [h0] at h4
