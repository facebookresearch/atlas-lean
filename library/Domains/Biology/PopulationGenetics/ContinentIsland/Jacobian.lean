/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.ContinentIsland.Equilibria
public import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Jacobians and boundary characteristic polynomials -/

open Matrix Polynomial

@[expose] public section

namespace Domains.Biology.PopulationGenetics.ContinentIsland

/-- Matrix of partial derivatives of (2.5), with both rows and columns ordered `p,q,D`.

Source: Bürger and Akerman, [PMC3257863, equation (2.5) and §3.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

These entries are derived and checked by coordinate differentiation. -/
def jacobian (R : Rates) (z : State) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![R.a * (1 - 2 * z 0) - R.m, 0, R.b;
     0, R.b * (1 - 2 * z 1) - R.m, R.a;
     R.m * z 1 - 2 * R.a * z 2, R.m * z 0 - 2 * R.b * z 2,
       R.a * (1 - 2 * z 0) + R.b * (1 - 2 * z 1) - R.m - R.r]

/-- Varying coordinate `j` at a point gives entry `(i,j)` of the Jacobian for field component
`i`. The derivative is in the ambient coordinate space, even at the simplex boundary.

Source: Bürger and Akerman, [PMC3257863, equation (2.5) and the linearization in §3.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The derivative is derived from the exact quadratic in the coordinate displacement. -/
theorem jacobian_entry (R : Rates) (z : State) (i j : Fin 3) :
    deriv (fun t : ℝ => field R (z + t • (Pi.single j 1 : State)) i) 0 = jacobian R z i j := by
  let c : ℝ := if i = 0 ∧ j = 0 then -R.a else if i = 1 ∧ j = 1 then -R.b else 0
  have he : (fun t : ℝ => field R (z + t • (Pi.single j 1 : State)) i) =
      fun t => field R z i + jacobian R z i j * t + c * t ^ 2 := by
    funext t
    fin_cases i <;> fin_cases j <;>
      simp [field, jacobian, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c] <;> ring
  rw [he]
  have hlin := (hasDerivAt_id (0 : ℝ)).const_mul (jacobian R z i j)
  have hquad := ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul c
  change deriv (((fun _ : ℝ => field R z i) + (fun t => jacobian R z i j * t)) +
    (fun t => c * t ^ 2)) 0 = _
  simpa using (((hasDerivAt_const (0 : ℝ) (field R z i)).add hlin).add hquad).deriv

/-- The ambient Fréchet derivative is represented by the stated matrix in the standard
`(p,q,D)` basis, as required by the linearized stability theorem.

Source: Bürger and Akerman, [PMC3257863, equation (2.5) and §3.1 linearization](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The matrix representation is derived from the directional coordinate derivatives. -/
theorem hasFDerivAt_field (R : Rates) (z : State) :
    HasFDerivAt (field R) (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian R z))) z := by
  have hd : DifferentiableAt ℝ (field R) z := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · change DifferentiableAt ℝ (fun x : State => R.a * x 0 * (1 - x 0) - R.m * x 0 + R.b * x 2) z
      fun_prop
    · change DifferentiableAt ℝ (fun x : State => R.b * x 1 * (1 - x 1) - R.m * x 1 + R.a * x 2) z
      fun_prop
    · change DifferentiableAt ℝ (fun x : State =>
        (R.a * (1 - 2 * x 0) + R.b * (1 - 2 * x 1)) * x 2 +
          R.m * (x 0 * x 1 - x 2) - R.r * x 2) z
      fun_prop
  have hbasis (j : Fin 3) : fderiv ℝ (field R) z (Pi.single j 1) =
      LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian R z)) (Pi.single j 1) := by
    have hl : HasDerivAt (fun t : ℝ => z + t • (Pi.single j 1 : State)) (Pi.single j 1) 0 := by
      change HasDerivAt ((fun _ : ℝ => z) + (fun t : ℝ => t • (Pi.single j 1 : State))) _ 0
      simpa only [zero_add, one_smul, id_eq] using ((hasDerivAt_const (0 : ℝ) z).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : State)))
    have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    ext i
    have hι := (hasDerivAt_pi.mp hh i).deriv
    change deriv (fun t : ℝ => field R (z + t • (Pi.single j 1 : State)) i) 0 = _ at hι
    rw [jacobian_entry R z i j] at hι
    simpa [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col] using hι.symm
  have hlin : fderiv ℝ (field R) z =
      LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian R z)) := by
    ext v : 1
    have hv : v = ∑ j : Fin 3, v j • (Pi.single j 1 : State) := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, hbasis]
  rw [← hlin]
  exact hd.hasFDerivAt

/-- The third eigenvalue at the continental equilibrium changes sign at `α+β−ρ`.

Source: Bürger and Akerman, [PMC3257863, equation (3.4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
def continentThreshold (R : Rates) : ℝ := R.a + R.b - R.r

private theorem polynomial_C_two : (C (2 : ℝ) : ℝ[X]) = 2 := by
  rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]

/-- Characteristic polynomial of the continental equilibrium. Its three real roots are
`α−m`, `β−m`, and `α+β−ρ−m`, with multiplicity.

Source: Bürger and Akerman, [PMC3257863, §3.1.1, equations (3.3)–(3.4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The factorization is derived from the upper-triangular Jacobian. -/
theorem charpoly_continent (R : Rates) :
    (jacobian R continent).charpoly =
      (X - C (R.a - R.m)) * (X - C (R.b - R.m)) * (X - C (continentThreshold R - R.m)) := by
  rw [Matrix.charpoly_fin_three, Matrix.det_fin_three, Matrix.trace_fin_three]
  simp [jacobian, continent, continentThreshold, map_add, map_sub, map_mul]
  ring

/-- The characteristic polynomial of the first marginal polymorphism. The first factor
is tangent to its edge; the quadratic gives the transverse eigenvalues in (3.6).

Source: Bürger and Akerman, [PMC3257863, equations (3.5)–(3.6)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The factorization is derived from the decoupled first column. -/
theorem charpoly_firstEdge (R : Rates) (ha : R.a ≠ 0) :
    (jacobian R (firstEdge R)).charpoly =
      (X - C (R.m - R.a)) *
        (X ^ 2 - C (2 * R.b - R.a - R.r) * X + C (R.b * (R.b - R.a - R.r) + R.m * R.r)) := by
  have h : R.a * (1 - 2 * (1 - R.m / R.a)) = 2 * R.m - R.a := by
    field_simp [ha]
    ring
  have h' : R.a * (R.m * (1 - R.m / R.a)) = R.m * (R.a - R.m) := by
    field_simp [ha]
  rw [Matrix.charpoly_fin_three, Matrix.det_fin_three, Matrix.trace_fin_three]
  have h1 := congrArg (C : ℝ →+* ℝ[X]) h'
  simp only [map_sub, map_mul, map_one] at h1
  norm_num [jacobian, firstEdge, h, map_sub, map_add, map_mul, polynomial_C_two]
  linear_combination (C R.m - C R.a - X) * h1

/-- The characteristic polynomial of the second marginal polymorphism. The second allele's
edge contributes the eigenvalue `m−β`; the remaining block has trace `2α−β−ρ`.

Source: Bürger and Akerman, [PMC3257863, equations (3.9)–(3.10)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The factorization and the explicit quadratic constant are derived here. -/
theorem charpoly_secondEdge (R : Rates) (hb : R.b ≠ 0) :
    (jacobian R (secondEdge R)).charpoly =
      (X - C (R.m - R.b)) *
        (X ^ 2 - C (2 * R.a - R.b - R.r) * X + C (R.a * (R.a - R.b - R.r) + R.m * R.r)) := by
  have h : R.b * (1 - 2 * (1 - R.m / R.b)) = 2 * R.m - R.b := by
    field_simp [hb]
    ring
  have h' : R.b * (R.m * (1 - R.m / R.b)) = R.m * (R.b - R.m) := by
    field_simp [hb]
  rw [Matrix.charpoly_fin_three, Matrix.det_fin_three, Matrix.trace_fin_three]
  have h1 := congrArg (C : ℝ →+* ℝ[X]) h'
  simp only [map_sub, map_mul, map_one] at h1
  norm_num [jacobian, secondEdge, h, map_sub, map_add, map_mul, polynomial_C_two]
  linear_combination (C R.m - C R.b - X) * h1

/-- At zero recombination the coupling polymorphism has eigenvalues `−α`, `−β`, and
`m−(α+β)`, including degeneracies when rates coincide.

Source: Bürger and Akerman, [PMC3257863, §3.1.3 after equation (3.14)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

This characteristic factorization is derived from the Jacobian before taking signs. -/
theorem charpoly_couplingEdge (R : Rates) (hs : R.a + R.b ≠ 0) (hr : R.r = 0) :
    (jacobian R (couplingEdge R)).charpoly =
      (X - C (-R.a)) * (X - C (-R.b)) * (X - C (R.m - (R.a + R.b))) := by
  let p := 1 - R.m / (R.a + R.b)
  have hm : R.m = (R.a + R.b) * (1 - p) := by
    dsimp [p]
    rw [sub_sub_cancel, mul_comm, div_mul_cancel₀ _ hs]
  change (jacobian R ![p, p, p * (1 - p)]).charpoly = _
  rw [Matrix.charpoly_fin_three, Matrix.det_fin_three, Matrix.trace_fin_three]
  norm_num [jacobian, hm, hr, map_sub, map_add, map_mul, polynomial_C_two]
  ring

end Domains.Biology.PopulationGenetics.ContinentIsland
