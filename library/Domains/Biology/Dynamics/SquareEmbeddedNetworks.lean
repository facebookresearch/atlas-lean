/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MassActionInjectivity
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.Ring

/-!
# Orientations of square embedded reaction networks

For a square network the orientation is the sign of the determinant of the negative
mass-action Jacobian at positive concentrations and rate constants. It is independent
of the two enumerations. Negative one-square embeddings detect precisely the reactions
with a self-catalyst.

The conventions are those of the ATLAS page *Jacobian criterion reduces to orientations
of square embedded networks*, Setting. Reactions retain their indices under restriction,
even if two restricted reactions coincide.
-/

public section

noncomputable section

namespace Domains.Biology.Dynamics.SquareEmbeddedNetworks

open MathlibExt.Biology.Dynamics.ComplexBalanced
open Domains.Biology.Dynamics.MassActionInjectivity
open scoped Matrix

variable {S ρ : Type*} {n : ℕ} (N : ReactionNetwork S ρ)

/-- The reactant matrix has one row per reaction and one column per species. Its entry
at $(r,i)$ is the multiplicity of species $i$ in the source of reaction $r$. -/
def reactantMatrix : Matrix ρ S ℝ := Matrix.of fun r i => N.src r i

/-- The reaction matrix has one row per reaction and one column per species. Its entry
at $(r,i)$ is the source multiplicity minus the product multiplicity of species $i$. -/
def reactionMatrix : Matrix ρ S ℝ := Matrix.of fun r i => (N.src r i : ℝ) - N.prod r i

/-- For a network with the same finite index type for reactions and species, the orientation
is the sign of $\det M\det R$, where $M$ records source multiplicities and $R$ records
source minus product multiplicities. The empty square has orientation $1$.

Source: ATLAS, *Jacobian criterion reduces to orientations of square embedded networks*,
Setting, which credits Joshi and Shiu, Definitions 2.2, 2.6 and 4.6 (not read; unverified). -/
def orientation [Fintype S] [DecidableEq S] (Q : ReactionNetwork S S) : ℝ :=
  Real.sign ((reactantMatrix Q).det * (reactionMatrix Q).det)

/-- Restrict the network to the species and reactions indexed by two lists of length $n$.
Each selected reaction keeps only the selected coordinates of its source and product.
The lists need not be injective. -/
def squareRestriction (s : Fin n → S) (r : Fin n → ρ) : ReactionNetwork (Fin n) (Fin n) where
  src a b := N.src (r a) (s b)
  prod a b := N.prod (r a) (s b)

/-- A flow is an inflow $0 \to X_i$ or an outflow $X_i \to 0$ for some species $i$. -/
def IsFlow [DecidableEq S] (r : ρ) : Prop :=
  ∃ i, (N.src r = 0 ∧ N.prod r = Pi.single i 1) ∨ (N.src r = Pi.single i 1 ∧ N.prod r = 0)

/-- A square embedding selects $n$ distinct species and $n$ distinct non-flow reaction
indices. Each selected species must occur on at least one side of some selected reaction.
The empty selection is allowed. A flow here means a unit inflow or unit outflow.

Source: ATLAS, *Jacobian criterion reduces to orientations of square embedded networks*,
Setting, which credits Joshi and Shiu, Definitions 2.2, 2.6 and 4.6 (not read; unverified). -/
def IsSquareEmbedding [DecidableEq S] (s : Fin n → S) (r : Fin n → ρ) : Prop :=
  Function.Injective s ∧ Function.Injective r ∧ (∀ a, ¬ IsFlow N (r a)) ∧
    ∀ b, ∃ a, 0 < N.src (r a) (s b) ∨ 0 < N.prod (r a) (s b)

/-- A reaction is self-catalyzing when some species occurs in its source and has strictly
higher multiplicity in its product.

Source: ATLAS, *Jacobian criterion reduces to orientations of square embedded networks*,
Setting, which credits Joshi and Shiu, Definitions 2.2, 2.6 and 4.6 (not read; unverified). -/
def IsSelfCatalyzing (r : ρ) : Prop :=
  ∃ i, 0 < N.src r i ∧ N.src r i < N.prod r i

/-- Independent permutations of the selected species and reaction lists preserve orientation,
including when either list has repetitions. -/
theorem orientation_reindex (s : Fin n → S) (r : Fin n → ρ) (σ τ : Equiv.Perm (Fin n)) :
    orientation (squareRestriction N (s ∘ σ) (r ∘ τ)) = orientation (squareRestriction N s r) := by
  let M := reactantMatrix (squareRestriction N s r)
  let R := reactionMatrix (squareRestriction N s r)
  change Real.sign ((M.submatrix τ σ).det * (R.submatrix τ σ).det) = Real.sign (M.det * R.det)
  -- The middle permutation cancels in the matrix product.
  rw [← Matrix.det_transpose (M.submatrix τ σ), ← Matrix.det_mul, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.det_submatrix_equiv_self, Matrix.det_mul,
    Matrix.det_transpose]

/-- A square restriction has orientation zero if one selected species is absent from the
sources of all selected reactions. -/
theorem orientation_eq_zero_of_nonreactant (s : Fin n → S) (r : Fin n → ρ) (b : Fin n)
    (h : ∀ a, N.src (r a) (s b) = 0) : orientation (squareRestriction N s r) = 0 := by
  have hz : (reactantMatrix (squareRestriction N s r)).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero b
    intro a
    simp [reactantMatrix, squareRestriction, h]
  rw [orientation, hz, zero_mul, Real.sign_zero]

/-- For lists of length one, with source and product multiplicities $a,b$ of the selected
species in the selected reaction, the orientation is $\operatorname{sign}(a(a-b))$. -/
theorem orientation_one (s : Fin 1 → S) (r : Fin 1 → ρ) :
    orientation (squareRestriction N s r) =
      Real.sign ((N.src (r 0) (s 0) : ℝ) * (N.src (r 0) (s 0) - (N.prod (r 0) (s 0) : ℝ))) := by
  rw [orientation, Matrix.det_fin_one, Matrix.det_fin_one]
  rfl

/-- A one-square restriction is negatively oriented precisely when its selected species
is a self-catalyst of the selected reaction. -/
theorem orientation_one_neg_iff (s : Fin 1 → S) (r : Fin 1 → ρ) :
    orientation (squareRestriction N s r) < 0 ↔
      0 < N.src (r 0) (s 0) ∧ N.src (r 0) (s 0) < N.prod (r 0) (s 0) := by
  have hsign (x : ℝ) : Real.sign x < 0 ↔ x < 0 := by
    by_cases hx : x < 0
    · simp [Real.sign_of_neg hx, hx]
    · simp [Real.sign, hx, apply_ite (· < (0 : ℝ)), not_lt.mpr zero_le_one]
  rw [orientation_one, hsign, mul_neg_iff]
  simp [sub_neg]

/-- An indexed reaction is self-catalyzing if and only if it occurs in a negative
one-square embedding. This holds even for networks with repeated reactions or self-loops. -/
theorem isSelfCatalyzing_iff_exists_negative_embedding [DecidableEq S] (a : ρ) :
    IsSelfCatalyzing N a ↔ ∃ s : Fin 1 → S, IsSquareEmbedding N s (fun _ => a) ∧
      orientation (squareRestriction N s (fun _ => a)) < 0 := by
  constructor
  · rintro ⟨i, hi, hlt⟩
    have hn : ¬ IsFlow N a := by
      rintro ⟨j, ⟨h, _⟩ | ⟨_, h⟩⟩
      · simp [h] at hi
      · simp [h] at hlt
    exact ⟨fun _ => i, ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _,
      fun _ => hn, fun _ => ⟨0, Or.inl hi⟩⟩, (orientation_one_neg_iff N _ _).2 ⟨hi, hlt⟩⟩
  · rintro ⟨s, _, h⟩
    exact ⟨s 0, (orientation_one_neg_iff N _ _).1 h⟩

/-- All one-square embeddings have nonnegative orientation if and only if no reaction
is self-catalyzing. No outflow or finiteness hypothesis on the ambient network is needed. -/
theorem orientation_one_nonneg_iff [DecidableEq S] :
    (∀ (s : Fin 1 → S) (r : Fin 1 → ρ), IsSquareEmbedding N s r →
      0 ≤ orientation (squareRestriction N s r)) ↔ ∀ a, ¬ IsSelfCatalyzing N a := by
  constructor
  · intro h a ha
    obtain ⟨s, hs, hneg⟩ := (isSelfCatalyzing_iff_exists_negative_embedding N a).1 ha
    exact hneg.not_ge (h s _ hs)
  · intro h s r _
    exact le_of_not_gt fun hneg => h (r 0) ⟨s 0, (orientation_one_neg_iff N s r).1 hneg⟩

/-- At a strictly positive concentration vector $c$, the negative Jacobian of a finite
mass-action network with real rate constants $k$ is $R^T D M C^{-1}$. Here $R$ records
source minus product multiplicities, $M$ records source multiplicities, $D$ is diagonal
with entries $k_r \prod_i c_i^{M_{ri}}$, and $C$ is diagonal with entries $c_i$. -/
theorem negJacobian_eq [Fintype S] [DecidableEq S] [Fintype ρ] [DecidableEq ρ]
    (k : ρ → ℝ) {c : S → ℝ} (hc : ∀ i, 0 < c i) :
    (Matrix.of fun i j => -(fderiv ℝ (N.massActionField k) c (Pi.single j 1) i)) =
      (reactionMatrix N)ᵀ * Matrix.diagonal (N.rate k c) *
        (reactantMatrix N * Matrix.diagonal (fun i => (c i)⁻¹)) := by
  ext i j
  rw [Matrix.of_apply, fderiv_massActionField_apply N k hc, Finset.sum_apply,
    ← Finset.sum_neg_distrib, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp [Matrix.mul_diagonal, reactionMatrix, reactantMatrix, Pi.single_apply, div_eq_mul_inv]
  ring

/-- For a square network with finitely many species, at any strictly positive concentrations
and strictly positive rate constants, the sign of the determinant of the negative Jacobian
of the mass-action field equals the orientation. This includes singular Jacobians. -/
theorem sign_det_negJacobian_eq_orientation [Fintype S] [DecidableEq S]
    (Q : ReactionNetwork S S) {k c : S → ℝ} (hk : ∀ a, 0 < k a) (hc : ∀ i, 0 < c i) :
    Real.sign (Matrix.of fun i j => -(fderiv ℝ (Q.massActionField k) c (Pi.single j 1) i)).det =
      orientation Q := by
  rw [negJacobian_eq Q k hc, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal, Matrix.det_diagonal, orientation]
  have hpos : 0 < (∏ a, Q.rate k c a) * ∏ i, (c i)⁻¹ :=
    mul_pos (Finset.prod_pos fun a _ => mul_pos (hk a)
      (Finset.prod_pos fun i _ => pow_pos (hc i) _)) (Finset.prod_pos fun i _ => inv_pos.mpr (hc i))
  have hsign (x y : ℝ) (hy : 0 < y) : Real.sign (x * y) = Real.sign x := by
    simp [Real.sign, mul_neg_iff, hy, hy.not_gt, mul_pos_iff_of_pos_right hy]
  rw [← hsign ((reactantMatrix Q).det * (reactionMatrix Q).det) _ hpos]
  congr 1
  ac_rfl

end Domains.Biology.Dynamics.SquareEmbeddedNetworks
