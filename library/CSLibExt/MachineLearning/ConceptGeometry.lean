/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import MathlibExt.Probability.FiniteProbability
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.Order.Star.Real

/-!
# Counterfactual concept directions and causal inner products

The concept-direction predicates take counterfactual outputs as data. When the vocabulary
covariance is positive definite, uncorrelated projections give orthogonality on the selected
concept basis for its inverse, and identity projected covariance recovers the original causal
inner product on all separable pairs.
-/

@[expose] public section

open MeasureTheory
open MathlibExt.Probability.FiniteProbability (covMatrix covMatrix_mulVec)
open scoped Matrix

namespace Cslib.MachineLearning.ConceptGeometry

variable {V X : Type*} {d : ℕ}

local notation "uniformWeight" => (fun _ : V => (Fintype.card V : ℝ)⁻¹)

/-- A binary concept on a vocabulary assigns each token a Boolean label, or no label if
it expresses neither value of the concept. For a labelled token the value is determined
by the token, not by the context.

Source: [Park, Choe and Veitch, *The Linear Representation Hypothesis and the Geometry
of Large Language Models* (§2.1, pp. 2–3)][park2024conceptgeometry]. -/
abbrev Concept (V : Type*) := V → Option Bool

/-- The two concepts can be varied jointly: for each pair of intended labels the supplied
counterfactual table gives a token with those labels. The table is supplied; this condition
does not infer that a token is a counterfactual just from its labels.

Source: [Park, Choe and Veitch, *The Linear Representation Hypothesis and the Geometry
of Large Language Models* (§2.1, p. 3)][park2024conceptgeometry]. The table representation
is specified here. -/
def IsJointCounterfactualTable (W Z : Concept V) (tokens : Bool → Bool → V) : Prop :=
  ∀ w z, W (tokens w z) = some w ∧ Z (tokens w z) = some z

/-- Two concepts are causally separable for the supplied counterfactual experiment when
all four joint interventions return tokens, each having the prescribed two labels.
A missing counterfactual is not filled in by searching the vocabulary.

Source: [Park, Choe and Veitch, *The Linear Representation Hypothesis and the Geometry
of Large Language Models* (§2.1, p. 3)][park2024conceptgeometry]. The partial-table
interface is specified here. -/
def IsCausallySeparable (W Z : Concept V) (tokens : Bool → Bool → Option V) : Prop :=
  ∃ output, (∀ w z, tokens w z = some (output w z)) ∧ IsJointCounterfactualTable W Z output

/-- A next-token law for a context whose embedding is the vector `x`, with token
unembedding vectors `γ`. The weight of each token is the softmax of its dot product
with the context embedding.

Source: [Park, Choe and Veitch, *The Linear Representation Hypothesis and the Geometry
of Large Language Models* (softmax formula before §2, p. 2)][park2024conceptgeometry]. -/
noncomputable def tokenLaw [Fintype V] [Nonempty V] (γ : V → Fin d → ℝ) (x : Fin d → ℝ) :
    Convexity.StdSimplex ℝ V := Real.softmaxDist fun y => x ⬝ᵥ γ y

/-- An unembedding direction for a binary concept is nonzero, and the unembedding
difference from the label-zero token to the label-one token is a strictly positive
multiple of that direction almost surely under the supplied counterfactual pair law.
The two endpoints have the correct labels almost surely.

Source: [Park, Choe and Veitch, *The Linear Representation Hypothesis and the Geometry
of Large Language Models* (§2.1 and Definition 2.1, pp. 2–3)][park2024conceptgeometry]. -/
def IsUnembeddingDirection [MeasurableSpace (V × V)] (γ : V → Fin d → ℝ) (W : Concept V)
    (pairs : ProbabilityMeasure (V × V)) (u : Fin d → ℝ) : Prop :=
  u ≠ 0 ∧ ∀ᵐ y ∂(pairs : Measure (V × V)),
    W y.1 = some false ∧ W y.2 = some true ∧ ∃ a : ℝ, 0 < a ∧ γ y.2 - γ y.1 = a • u

/-- The marginal probability of a concept label under a context embedding is the sum of
softmax probabilities of tokens bearing that label. Tokens without that label are omitted.

Source: derived here from the token law and deterministic reading of labels in
[Park, Choe and Veitch, *The Linear Representation Hypothesis and the Geometry
of Large Language Models*
(softmax formula before §2, p. 2; §2.1, pp. 2–3)][park2024conceptgeometry]. -/
noncomputable def labelMass [Fintype V] [Nonempty V] (γ : V → Fin d → ℝ)
    (W : Concept V) (x : Fin d → ℝ) (w : Bool) : ℝ := by
  classical
  exact ∑ y, if W y = some w then (tokenLaw γ x).weights y else 0

/-- A label realized by at least one token has positive mass in every context.
In particular both label masses of a concept with a separable partner are positive,
so conditional probabilities may be compared by cross-multiplying those masses.

Source: derived here from the softmax law in [Park, Choe and Veitch,
*The Linear Representation Hypothesis and the Geometry of Large Language Models*
(softmax formula before §2, p. 2)][park2024conceptgeometry]. -/
lemma labelMass_pos [Fintype V] [Nonempty V] (γ : V → Fin d → ℝ)
    (W : Concept V) (x : Fin d → ℝ) {w : Bool} {y : V} (hy : W y = some w) :
    0 < labelMass γ W x w := by
  classical
  have weight_pos (z : V) : 0 < (tokenLaw γ x).weights z := by
    simpa only [tokenLaw, Real.softmaxDist_weights] using Real.softmax_pos (fun j => x ⬝ᵥ γ j) z
  unfold labelMass
  have h : (tokenLaw γ x).weights y ≤
      ∑ z, if W z = some w then (tokenLaw γ x).weights z else 0 := by
    simpa only [hy, ite_true] using
      (Finset.single_le_sum (f := fun z => if W z = some w then (tokenLaw γ x).weights z else 0)
        (fun z _ => by split_ifs <;> simp [(weight_pos z).le]) (Finset.mem_univ y))
  exact (weight_pos y).trans_le h

/-- The joint probability of two concept labels under a context embedding is the sum
of softmax probabilities of tokens bearing both specified labels.

Source: derived here from the token law and deterministic reading of labels in
[Park, Choe and Veitch, *The Linear Representation Hypothesis and the Geometry
of Large Language Models*
(softmax formula before §2, p. 2; §2.1, pp. 2–3)][park2024conceptgeometry]. -/
noncomputable def jointMass [Fintype V] [Nonempty V] (γ : V → Fin d → ℝ)
    (W Z : Concept V) (x : Fin d → ℝ) (w z : Bool) : ℝ := by
  classical
  exact ∑ y, if W y = some w ∧ Z y = some z then (tokenLaw γ x).weights y else 0

/-- An embedding direction for a concept `W` is nonzero. For any contexts in which the
probability of label one increases and the conditional label probabilities of every
causally separable concept are preserved at both labels of `W`, the change in context
embedding is a strictly positive multiple of the direction. The supplied partial tables
specify which pairs of concepts admit all four joint counterfactuals.
Conditional probabilities are expressed by cross-multiplying their masses.

Source: [Park, Choe and Veitch, *The Linear Representation Hypothesis and the Geometry
of Large Language Models* (§2.1 and Definition 2.3, p. 3)][park2024conceptgeometry].
The division-free condition on joint and marginal masses is specified here. -/
def IsEmbeddingDirection [Fintype V] [Nonempty V] (γ : V → Fin d → ℝ)
    (embed : X → Fin d → ℝ) (W : Concept V) (joint : Concept V → Bool → Bool → Option V)
    (u : Fin d → ℝ) : Prop :=
  u ≠ 0 ∧ ∀ x₀ x₁ : X,
    labelMass γ W (embed x₀) true < labelMass γ W (embed x₁) true →
    (∀ Z, IsCausallySeparable W Z (joint Z) → ∀ w z,
      jointMass γ W Z (embed x₁) w z * labelMass γ W (embed x₀) w =
        jointMass γ W Z (embed x₀) w z * labelMass γ W (embed x₁) w) →
    ∃ a : ℝ, 0 < a ∧ embed x₁ - embed x₀ = a • u

/-- A causal inner product is represented by a real positive-definite matrix. For any
causally separable pair of concepts under the supplied joint tables, all pairs of
unembedding directions under their respective counterfactual laws are orthogonal.

Source: [Park, Choe and Veitch, *The Linear Representation Hypothesis and the Geometry
of Large Language Models* (Definition 3.1, p. 4)][park2024conceptgeometry]. -/
def IsCausalInnerProduct [MeasurableSpace (V × V)] (γ : V → Fin d → ℝ)
    (pairs : Concept V → ProbabilityMeasure (V × V))
    (joint : Concept V → Concept V → Bool → Bool → Option V)
    (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  M.PosDef ∧ ∀ W Z u v, IsCausallySeparable W Z (joint W Z) →
    IsUnembeddingDirection γ W (pairs W) u → IsUnembeddingDirection γ Z (pairs Z) v →
    u ⬝ᵥ (M *ᵥ v) = 0

/-- With an invertible matrix `G` of concept directions, suppose that its columns
are orthonormal for the symmetric metric `M`, and the coordinate projections
given by `Gᵀ * M` have diagonal covariance with diagonal `v` under a positive-definite
covariance matrix `cov`. Then `M⁻¹ = G * Gᵀ` and the inverse covariance has diagonal matrix
`diag (1 / v)` in the same basis. In particular, the inverse covariance is positive definite
and makes distinct basis directions orthogonal.

Source: [Park, Choe and Veitch, *The Linear Representation Hypothesis and the Geometry
of Large Language Models*
(Theorem 3.4 and Eq. (3.2), p. 5; §B.5, p. 15)][park2024conceptgeometry]. This is the matrix step
from the orthonormality and projected covariance identities, not a derivation of those
identities from causal separability. -/
theorem whitening_basis (G M cov : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hM : Mᵀ = M) (hcov : cov.PosDef)
    (hNorm : Gᵀ * M * G = 1)
    (hCov : Gᵀ * M * cov * M * G = Matrix.diagonal v) :
    M⁻¹ = G * Gᵀ ∧ cov⁻¹.PosDef ∧ (∀ i, 0 < v i) ∧
      Gᵀ * cov⁻¹ * G = Matrix.diagonal (fun i => (v i)⁻¹) := by
  have hG := Matrix.isUnit_det_of_left_inverse hNorm
  have hL : Gᵀ * M = G⁻¹ := (Matrix.inv_eq_left_inv hNorm).symm
  have hR : M * G = Gᵀ⁻¹ := by
    have ht := congrArg Matrix.transpose hL
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hM,
      Matrix.transpose_nonsing_inv] using ht
  have hGt : IsUnit Gᵀ.det := Matrix.isUnit_det_transpose G hG
  have hM' : M = Gᵀ⁻¹ * G⁻¹ := by
    rw [← hR, Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG, Matrix.mul_one]
  have hDiag : G⁻¹ * cov * Gᵀ⁻¹ = Matrix.diagonal v := by
    rw [← hL, ← hR, ← Matrix.mul_assoc]
    exact hCov
  have hInj : Function.Injective (Gᵀ⁻¹).mulVec := by
    intro x y h
    have hh := congrArg (fun z => Gᵀ *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGt, Matrix.one_mulVec] using hh
  have hPD := hcov.conjTranspose_mul_mul_same hInj
  have hPos : ∀ i, 0 < v i := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose, hDiag] at hPD
    exact Matrix.posDef_diagonal_iff.mp hPD
  have hInvDiag : (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i => (v i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hPos _).ne', Matrix.diagonal_one]
  refine ⟨?_, hcov.inv, hPos, ?_⟩
  · rw [hM', Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hG,
      Matrix.nonsing_inv_nonsing_inv _ hGt]
  · have h := congrArg Inv.inv hDiag
    simpa only [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hG,
      Matrix.nonsing_inv_nonsing_inv _ hGt, hInvDiag, Matrix.mul_assoc] using h

/-- With a symmetric metric `M` and a basis `G` orthonormal for `M`, if the covariance
in the dual coordinates `Gᵀ * M` is the identity, the inverse of the original
positive-definite covariance `cov` equals `M`.

Source: [Park, Choe and Veitch, *The Linear Representation Hypothesis and the Geometry
of Large Language Models* (Eq. (3.3), identity choice for D, p. 5)][park2024conceptgeometry]. -/
lemma inverseCovariance_eq_of_whitened (G M cov : Matrix (Fin d) (Fin d) ℝ)
    (hM : Mᵀ = M) (hcov : cov.PosDef)
    (hNorm : Gᵀ * M * G = 1) (hCov : Gᵀ * M * cov * M * G = 1) : cov⁻¹ = M := by
  have hGram := (whitening_basis G M cov (fun _ => 1) hM hcov hNorm
    (by simpa only [Matrix.diagonal_one] using hCov)).2.2.2
  have hEq : Gᵀ * cov⁻¹ * G = Gᵀ * M * G := by
    rw [hNorm]
    simpa only [inv_one, Matrix.diagonal_one] using hGram
  have hG := Matrix.isUnit_det_of_left_inverse hNorm
  have hGt := Matrix.isUnit_det_transpose G hG
  have cancel (A : Matrix (Fin d) (Fin d) ℝ) : Gᵀ⁻¹ * (Gᵀ * A * G) * G⁻¹ = A := by
    rw [Matrix.mul_assoc Gᵀ A G, Matrix.nonsing_inv_mul_cancel_left _ _ hGt,
      Matrix.mul_nonsing_inv_cancel_right _ _ hG]
  simpa only [cancel] using congrArg (fun A => Gᵀ⁻¹ * A * G⁻¹) hEq

/-- Suppose the vocabulary covariance is positive definite, the selected basis is orthonormal
for `M` and its dual-coordinate projections have pairwise zero covariance under a uniform
vocabulary draw. The inverse vocabulary covariance is then positive definite and makes the
distinct basis columns orthogonal. Any positive diagonal projected covariance is allowed.

Source: derived here from [Park, Choe and Veitch, *The Linear Representation Hypothesis and
 the Geometry of Large Language Models* (Theorem 3.4 and Eq. (3.2), p. 5;
 §B.5, p. 15)][park2024conceptgeometry]. -/
lemma inverseCovariance_orthogonal_basis [Fintype V] (γ : V → Fin d → ℝ)
    (G M : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M)
    (hcov : (covMatrix uniformWeight γ).PosDef) (hNorm : Gᵀ * M * G = 1)
    (hUncorr : ∀ i j, i ≠ j → covMatrix uniformWeight (fun y => (Gᵀ * M) *ᵥ γ y) i j = 0) :
    (covMatrix uniformWeight γ)⁻¹.PosDef ∧
      ∀ i j : Fin d, i ≠ j →
        (fun k => G k i) ⬝ᵥ ((covMatrix uniformWeight γ)⁻¹ *ᵥ fun k => G k j) = 0 := by
  let projCov := covMatrix uniformWeight (fun y => (Gᵀ * M) *ᵥ γ y)
  have hDiag : projCov = Matrix.diagonal (fun i => projCov i i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
    · exact (hUncorr i j hij).trans (Matrix.diagonal_apply_ne _ hij).symm
  have hProj : projCov = Gᵀ * M * covMatrix uniformWeight γ * M * G := by
    dsimp only [projCov]
    simp only [covMatrix_mulVec, Matrix.transpose_mul, Matrix.transpose_transpose,
      hM, Matrix.mul_assoc]
  obtain ⟨_, hPos, _, hGram⟩ := whitening_basis G M _ _ hM hcov hNorm (hProj.symm.trans hDiag)
  refine ⟨hPos, fun i j hij => ?_⟩
  have hEntry : (Gᵀ * ((covMatrix uniformWeight γ)⁻¹ * G)) i j = 0 := by
    rw [← Matrix.mul_assoc, hGram, Matrix.diagonal_apply_ne _ hij]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct] using hEntry

/-- For an existing causal inner product `M` and an `M`-orthonormal basis `G`, if the
uniform-vocabulary projections in the dual coordinates have identity covariance, then
the inverse vocabulary covariance is a causal inner product for every separable pair.

Source: derived here from [Park, Choe and Veitch, *The Linear Representation Hypothesis
and the Geometry of Large Language Models*
(Definition 3.1, p. 4; Eq. (3.3), p. 5)][park2024conceptgeometry]. -/
lemma inverseCovariance_isCausalInnerProduct_of_whitened [Fintype V] [MeasurableSpace (V × V)]
    (γ : V → Fin d → ℝ) (pairs : Concept V → ProbabilityMeasure (V × V))
    (joint : Concept V → Concept V → Bool → Bool → Option V)
    (G M : Matrix (Fin d) (Fin d) ℝ) (hM : IsCausalInnerProduct γ pairs joint M)
    (hcov : (covMatrix uniformWeight γ).PosDef) (hNorm : Gᵀ * M * G = 1)
    (hWhitened : covMatrix uniformWeight (fun y => (Gᵀ * M) *ᵥ γ y) = 1) :
    IsCausalInnerProduct γ pairs joint (covMatrix uniformWeight γ)⁻¹ := by
  have hSymm := (Matrix.isHermitian_iff_isSymm.mp hM.1.isHermitian).eq
  have hCov : Gᵀ * M * covMatrix uniformWeight γ * M * G = 1 := by
    simpa only [covMatrix_mulVec, Matrix.transpose_mul, Matrix.transpose_transpose, hSymm,
      Matrix.mul_assoc] using hWhitened
  rw [inverseCovariance_eq_of_whitened G M _ hSymm hcov hNorm hCov]
  exact hM

end Cslib.MachineLearning.ConceptGeometry
