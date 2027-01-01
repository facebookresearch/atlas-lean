/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.PhylosymmetricAlgebra
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Trace
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Tactic.Ring

/-!
# Brownian motion tree models

We use the cluster hierarchy on the observed leaves. There is one edge per cluster, including
an edge from the extra leaf `none` (the root) to the vertex for the whole set. The model has
shared-path covariances and a concentration parametrization by products along paths. The ML
degree counts distinct critical matrices, not their lifts to edge parameters.

`det_starConcentration` gives the determinant of the star concentration matrix.

## References

* [J. I. Coons, S. Cox, A. Maraj and I. Nometa, *ML degrees of Brownian motion tree models:
  Star trees and root invariance* (Theorems 1.2, 1.3 and 3.5, Corollary 3.6 and Proposition 5.2,
  numbering of arXiv:2402.10322)][coons2026ml] (not read; unverified).
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.Phylogenetics.BrownianMotionTree

open Finset Matrix
open scoped symmDiff
open Domains.Biology.Phylogenetics.PhylosymmetricAlgebra (mrca)

variable {n : ℕ}

-- All leaves except the designated root are observed.
def star (n : ℕ) : Finset (Finset (Fin n)) :=
  insert univ (univ.image ({·}))

-- Two rooted hierarchies agree after forgetting the labels and the choice of root exactly
-- when some permutation of all leaves identifies their unordered edge splits.
def SameTopology (H G : Finset (Finset (Fin n))) : Prop :=
  ∃ π : Equiv.Perm (Option (Fin n)),
    (H.image fun C => let D := C.image (π ∘ some); s(D, Dᶜ)) =
      (G.image fun C => let D := C.image some; s(D, Dᶜ))

variable (H : Finset (Finset (Fin n)))

-- The ancestral edges of a vertex, up to and including the edge entering it.
def rootPath (C : Finset (Fin n)) : Finset H :=
  H.attach.filter fun e => C ⊆ e.val

def leafPath : Option (Fin n) → Finset H
  | none => ∅
  | some i => rootPath H {i}

-- Real nonnegative lengths give the Gaussian model; complex lengths give the linear space
-- in which likelihood critical points are taken.
def covariance {R : Type*} [AddCommMonoid R] (t : H → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ∑ e ∈ rootPath H (mrca H i j), t e

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

-- Delete the row and column of the root from the weighted Laplacian.
def concentrationOf (p : Option (Fin n) → Option (Fin n) → ℂ) : Mat n :=
  Matrix.of fun i j => if i = j then ∑ k ∈ univ.erase (some i), p (some i) k
    else -p (some i) (some j)

def concentration (θ : H → ℂ) : Mat n :=
  concentrationOf fun i j => ∏ e ∈ leafPath H i ∆ leafPath H j, θ e

def starConcentration (θ : Option (Fin n) → ℂ) : Mat n :=
  concentrationOf fun i j => θ i * θ j

-- The star determinant, including parameters for which the matrix is singular.
theorem det_starConcentration (hn : 1 ≤ n) (θ : Option (Fin n) → ℂ) :
    (starConcentration θ).det = (∏ i, θ i) * (∑ i, θ i) ^ (n - 1) := by
  have h : starConcentration θ = diagonal (fun i => θ (some i)) *
      ((∑ i, θ i) • (1 : Mat n) + vecMulVec (fun _ => (-1 : ℂ)) (fun i => θ (some i))) := by
    ext i j
    rw [diagonal_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply]
    by_cases hij : i = j
    · subst j
      simp only [starConcentration, concentrationOf, of_apply, ↓reduceIte, smul_eq_mul, mul_one,
        neg_one_mul, ← sub_eq_add_neg, sum_erase_eq_sub (mem_univ _), mul_sub, Finset.mul_sum]
    · simp [starConcentration, concentrationOf, hij]
  rw [h, det_mul, det_diagonal, det_add_vecMulVec, det_smul, det_one, adjugate_smul,
    adjugate_one, smul_mulVec, one_mulVec, dotProduct_smul, Fintype.card_fin,
    Fintype.prod_option, Fintype.sum_option]
  simp only [dotProduct, mul_neg_one, Finset.sum_neg_distrib, smul_eq_mul]
  rw [show ∀ z : ℂ, z ^ n = z ^ (n - 1) * z from fun z => by
    rw [← pow_succ, Nat.sub_add_cancel hn]]
  ring

-- Equality of Zariski closures, expressed by testing all polynomials in the matrix entries.
def IsPathParametrization : Prop :=
  ∀ P : MvPolynomial (Fin n × Fin n) ℂ,
    (∀ t : H → ℝ, (∀ e, 0 ≤ t e) →
      let V := covariance H (fun e => (t e : ℂ))
      V.det ≠ 0 → MvPolynomial.eval (Function.uncurry (V⁻¹)) P = 0) ↔
    ∀ θ : H → ℂ, MvPolynomial.eval (Function.uncurry (concentration H θ)) P = 0

-- Use the local logarithm at the identity, normalizing away a constant to avoid a branch cut.
def HasScore (S : Mat n) (K : ℂ → Mat n) (d : ℂ) : Prop :=
  (K 0).det ≠ 0 ∧ HasDerivAt (fun z => Complex.log ((K z).det / (K 0).det) -
    (S * K z).trace) d 0

def criticalPoints (S : Mat n) : Set (Mat n) :=
  {K | ∃ t : H → ℂ, (covariance H t).det ≠ 0 ∧ K = (covariance H t)⁻¹ ∧
    ∀ u : H → ℂ, HasScore S (fun z => (covariance H (t + z • u))⁻¹) 0}

-- A principal open set in the space of symmetric data must be nonempty there, not just in
-- the space of all matrices. The extended cardinality distinguishes infinite sets from ∅.
def HasMLDegree (d : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin n × Fin n) ℂ,
    (∃ S : Mat n, S.IsSymm ∧ MvPolynomial.eval (Function.uncurry S) P ≠ 0) ∧
    ∀ S : Mat n, S.IsSymm → MvPolynomial.eval (Function.uncurry S) P ≠ 0 →
      (criticalPoints H S).encard = d

def contrast (S : Mat n) : Option (Fin n) → Option (Fin n) → ℂ
  | none, none => 0
  | some i, none | none, some i => S i i
  | some i, some j => S i i + S j j - 2 * S i j

end Domains.Biology.Phylogenetics.BrownianMotionTree
