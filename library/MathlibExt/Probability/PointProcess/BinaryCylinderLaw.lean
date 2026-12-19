/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the OpenAI math repository (`openai/math`):
`lean/ComparatorChallenges/StronglyRayleighDPP.lean`,
revision `3344da59991ed94f9ba711217b29c1d760badfa6`, lines 15–62 and 98–130.
Project authors (formalization catalog preamble): OpenAI.
File-history author: Anonymous. The source file has no separate copyright notice.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import MathlibExt.Algebra.MvPolynomial.Stable

/-!
# Binary cylinder laws

A binary law is a probability measure on configurations with the product σ-algebra. We define
finite marginals, generating polynomials, the strongly Rayleigh property, and determinantal
cylinder identities. Finite marginal conditions apply to arbitrary index types, including the
countable sets of interest. On groups we distinguish shift invariance of a law from entrywise
invariance of a kernel, and specify pointwise equivariant factors of IID uniform labels.

## References

* J. Borcea, P. Brändén, and T. M. Liggett, *Negative dependence and the geometry of polynomials*,
  J. Amer. Math. Soc. 22 (2009), 521–567 ([arXiv:0707.2340](https://arxiv.org/abs/0707.2340v2)),
  Definitions 2.9, 2.10, and 2.13 for stability and strongly Rayleigh laws.
* R. Lyons, *Determinantal probability measures*, Publ. Math. IHÉS 98 (2003), 167–212
  ([arXiv:math/0204325](https://arxiv.org/abs/math/0204325v4)), (1.1) and §8 for determinantal
  laws and positive contractions.
-/

@[expose] public section

open Finset MeasureTheory MvPolynomial
open scoped BigOperators ComplexOrder

/-- A probability law on binary configurations with the product measurable space. -/
abbrev BinaryCylinderLaw (I : Type*) := ProbabilityMeasure (I → Bool)

namespace BinaryCylinderLaw

variable {I F Γ : Type*}

/-- An atom of a finite marginal has the mass of the corresponding cylinder. -/
theorem marginal_apply_singleton (μ : BinaryCylinderLaw I) (s : Finset I) (x : s → Bool) :
    (ProbabilityMeasure.map μ (s.restrict : (I → Bool) → s → Bool) : Measure (s → Bool)) {x} =
      (μ : Measure (I → Bool)) (MeasureTheory.cylinder s {x}) := by
  change (ProbabilityMeasure.map μ (s.restrict : (I → Bool) → s → Bool)).toMeasure {x} = _
  rw [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_apply (measurable_restrict s) (measurableSet_singleton x)

/-- Average the squarefree monomial of the occupied sites using the real atom masses. -/
noncomputable def generatingPolynomial [Fintype F] (μ : BinaryCylinderLaw F) :
    MvPolynomial F ℂ := by
  classical
  exact ∑ x : F → Bool, C (((μ : Measure (F → Bool)) {x}).toReal : ℂ) *
    ∏ i : F, if x i = true then X i else 1

/-- Evaluation is the expectation of the product of the arguments at the occupied sites. -/
theorem eval_generatingPolynomial [Fintype F] [DecidableEq F] (μ : BinaryCylinderLaw F)
    (z : F → ℂ) :
    eval z μ.generatingPolynomial =
      ∑ x : F → Bool, (((μ : Measure (F → Bool)) {x}).toReal : ℂ) *
        ∏ i : F, if x i = true then z i else 1 := by
  simp only [generatingPolynomial, map_sum, map_mul, eval_C, map_prod]
  -- The classical and caller-provided instances enumerate the same configurations.
  refine Finset.sum_congr (Finset.ext fun x ↦ by simp only [Finset.mem_univ]) fun x _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : x i = true <;> simp [hi]

/-- The generating polynomial has real coefficients: conjugating them fixes the polynomial. -/
theorem map_star_generatingPolynomial [Fintype F] (μ : BinaryCylinderLaw F) :
    MvPolynomial.map (starRingEnd ℂ) μ.generatingPolynomial = μ.generatingPolynomial := by
  classical
  have hreal (r : ℝ) : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := by simp
  simp only [generatingPolynomial, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MvPolynomial.map_C, hreal]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : x i = true <;> simp [hi]

/-- The generating polynomial is multiaffine, since each site contributes at most one factor. -/
theorem degreeOf_generatingPolynomial_le [Fintype F] (μ : BinaryCylinderLaw F) (i : F) :
    μ.generatingPolynomial.degreeOf i ≤ 1 := by
  classical
  unfold generatingPolynomial
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le_iff.mpr ?_)
  intro x _
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le i _ _).trans ?_)
  calc
    (∑ j : F, (if x j = true then (X j : MvPolynomial F ℂ) else 1).degreeOf i) ≤
        ∑ j : F, if j = i then 1 else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : x j = true
      · simp [hj, degreeOf_X, eq_comm]
      · simp [hj]
    _ = 1 := by simp

/-- A finite binary law is strongly Rayleigh when its generating polynomial is real stable. -/
def StronglyRayleighFinite [Fintype F] (μ : BinaryCylinderLaw F) : Prop :=
  μ.generatingPolynomial.IsRealStable

/-- A binary law is strongly Rayleigh when every finite marginal is strongly Rayleigh. -/
def StronglyRayleigh (μ : BinaryCylinderLaw I) : Prop :=
  ∀ s : Finset I,
    StronglyRayleighFinite (F := s) (ProbabilityMeasure.map μ (s.restrict : (I → Bool) → s → Bool))

/-- A complex matrix is a positive contraction if it and its complement in the identity
are positive semidefinite. In particular, both matrices are Hermitian. -/
def PositiveContractionMatrix [DecidableEq I] (K : Matrix I I ℂ) : Prop :=
  K.PosSemidef ∧ (1 - K).PosSemidef

/-- A matrix is a positive contraction if and only if every finite principal submatrix is. -/
theorem positiveContractionMatrix_iff_submatrix_finset [DecidableEq I] (K : Matrix I I ℂ) :
    PositiveContractionMatrix K ↔
      ∀ s : Finset I, PositiveContractionMatrix (K.submatrix (↑) (↑) : Matrix s s ℂ) := by
  have hsub (s : Finset I) :
      (1 - K).submatrix (Subtype.val : s → I) (Subtype.val : s → I) =
        (1 : Matrix s s ℂ) - K.submatrix (Subtype.val : s → I) (Subtype.val : s → I) := by
    calc
      _ = (1 : Matrix I I ℂ).submatrix (Subtype.val : s → I) (Subtype.val : s → I) -
          K.submatrix (Subtype.val : s → I) (Subtype.val : s → I) :=
        congrFun (congrFun (Matrix.submatrix_sub (1 : Matrix I I ℂ) K)
          (Subtype.val : s → I)) (Subtype.val : s → I)
      _ = _ := by rw [Matrix.submatrix_one _ Subtype.val_injective]
  constructor
  · intro h s
    refine ⟨Matrix.posSemidef_iff_submatrix_finset.mp h.1 s, ?_⟩
    rw [← hsub s]
    exact Matrix.posSemidef_iff_submatrix_finset.mp h.2 s
  · intro h
    refine ⟨Matrix.posSemidef_iff_submatrix_finset.mpr fun s ↦ (h s).1, ?_⟩
    refine Matrix.posSemidef_iff_submatrix_finset.mpr fun s ↦ ?_
    rw [hsub s]
    exact (h s).2

/-- For every finite set of sites, including the empty set, the mass of the event that they are
all occupied equals the corresponding principal minor. The kernel condition is separate. -/
def IsDeterminantalLaw (μ : BinaryCylinderLaw I) (K : Matrix I I ℂ) : Prop := by
  classical
  exact ∀ s : Finset I,
    (((μ : Measure (I → Bool)) (MeasureTheory.cylinder s {fun _ ↦ true})).toReal : ℂ) =
      (K.submatrix (↑) (↑) : Matrix s s ℂ).det

/-- The left action of a group on configurations by inverse translation of the sites. -/
def leftShift {α : Type*} [Group Γ] (g : Γ) (x : Γ → α) : Γ → α :=
  fun h ↦ x (g⁻¹ * h)

/-- Left shifts are measurable for the product measurable space. -/
theorem measurable_leftShift {α : Type*} [MeasurableSpace α] [Group Γ] (g : Γ) :
    Measurable (leftShift (α := α) g) :=
  measurable_pi_iff.mpr fun h ↦ measurable_pi_apply (g⁻¹ * h)

/-- A law is left-shift invariant when every left shift preserves its measure. -/
def InvariantBinaryLaw [Group Γ] (μ : BinaryCylinderLaw Γ) : Prop :=
  ∀ g : Γ, Measure.map (leftShift g) (μ : Measure (Γ → Bool)) = (μ : Measure (Γ → Bool))

/-- A kernel is left-translation invariant when translating both sites leaves its entries fixed. -/
def TranslationInvariantKernel [Group Γ] (K : Matrix Γ Γ ℂ) : Prop :=
  ∀ g h k : Γ, K (g * h) (g * k) = K h k

/-- The product of independent uniform closed-unit-interval labels, one at each site. -/
noncomputable def iidUnitLabels (I : Type*) : ProbabilityMeasure (I → unitInterval) :=
  (Measure.infinitePi (fun _ : I ↦ (volume : Measure unitInterval))).toProbabilityMeasure

/-- A specified map is a factor of the IID label law if it is measurable, commutes with each
left shift at every label configuration, and pushes the IID law forward to the given law. -/
structure IsEquivariantIIDFactor [Group Γ] (μ : BinaryCylinderLaw Γ)
    (φ : (Γ → unitInterval) → (Γ → Bool)) : Prop where
  measurable : Measurable φ
  equivariant : ∀ g u, φ (leftShift g u) = leftShift g (φ u)
  map_eq : Measure.map φ (iidUnitLabels Γ : Measure (Γ → unitInterval)) = (μ : Measure (Γ → Bool))

/-- The given law is the pushforward of IID uniform labels by an everywhere left-equivariant
measurable map. This is the factor property used for laws on countable groups. -/
def HasEquivariantIIDFactor [Group Γ] (μ : BinaryCylinderLaw Γ) : Prop :=
  ∃ φ, IsEquivariantIIDFactor μ φ

/-! ### Finite subset laws and counts in blocks -/

section Subsets

variable [Fintype F] [DecidableEq F]

private def subsetConfig : Finset F ≃ (F → Bool) where
  toFun S i := decide (i ∈ S)
  invFun x := univ.filter fun i ↦ x i = true
  left_inv S := by ext i; simp
  right_inv x := by funext i; simp

/-- **The binary configuration law of a random subset.**
Encode a finite subset of the site type by its membership bits and transport its probability
mass function to the existing binary law. The site type itself need not be finite: the outcomes
are the finite subsets, including the empty set, and when the site type is infinite no infinite
subset is an outcome.

Source: [J. Borcea, P. Brändén and T. M. Liggett, *Negative Dependence and the Geometry of
Polynomials* (§2.1, pp. 4–5)][borcea2008negative] identify subsets of a finite ground set with
binary configurations. This map implements that identification in the finite case. -/
noncomputable def ofSubsetPMF (p : PMF (Finset F)) : BinaryCylinderLaw F :=
  (p.map (fun S i ↦ decide (i ∈ S))).toMeasure.toProbabilityMeasure

private theorem atom_ofSubsetPMF (p : PMF (Finset F)) (S : Finset F) :
    (ofSubsetPMF p : Measure (F → Bool)) {subsetConfig S} = p S := by
  rw [ofSubsetPMF, Measure.coe_toProbabilityMeasure, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _), PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single S]
  · exact ite_eq_left (show subsetConfig S = (fun i ↦ decide (i ∈ S)) from rfl)
  · intro T _ hT
    exact ite_eq_right (fun h ↦ hT ((subsetConfig (F := F)).injective h).symm)
  · simp

/-- **Subset expansion of the binary generating polynomial.**
For a probability mass function on the subsets of a finite ground set, its binary generating
polynomial is the sum of the squarefree monomials indexed by those subsets, with coefficients
their atom probabilities. The empty subset contributes its probability as the constant term.

Source: [J. Borcea, P. Brändén and T. M. Liggett, *Negative Dependence and the Geometry of
Polynomials* (§2.1, formula (1), p. 5)][borcea2008negative]. -/
theorem generatingPolynomial_ofSubsetPMF (p : PMF (Finset F)) :
    (ofSubsetPMF p).generatingPolynomial =
      ∑ S : Finset F, C ((p S).toReal : ℂ) * ∏ i ∈ S, X i := by
  classical
  unfold generatingPolynomial
  symm
  apply Finset.sum_bijective (subsetConfig (F := F)) subsetConfig.bijective (fun _ ↦ by simp)
  intro S _
  rw [atom_ofSubsetPMF]
  congr 1
  simp only [subsetConfig, Equiv.coe_fn_mk, decide_eq_true_eq, Finset.prod_ite_mem,
    Finset.univ_inter]

private noncomputable def exponent (S : Finset F) : F →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

omit [Fintype F] [DecidableEq F] in
private theorem exponent_injective : Function.Injective (exponent (F := F)) := by
  classical
  intro S T h
  have entry (U : Finset F) (i : F) : exponent U i = if i ∈ U then 1 else 0 := by
    simp [exponent, Finsupp.single_apply]
  ext i
  have hi := congrArg (fun d : F →₀ ℕ ↦ d i) h
  simp only [entry] at hi
  split_ifs at hi <;> simp_all

omit [Fintype F] [DecidableEq F] in
private theorem degree_exponent (S : Finset F) : (exponent S).degree = S.card := by
  simp [exponent, Finsupp.degree_single]

private theorem monomial_expansion (p : PMF (Finset F)) :
    (ofSubsetPMF p).generatingPolynomial =
      ∑ S : Finset F, monomial (exponent S) ((p S).toReal : ℂ) := by
  rw [generatingPolynomial_ofSubsetPMF]
  exact Finset.sum_congr rfl fun S _ ↦ (monomial_sum_index S (fun i ↦ Finsupp.single i 1) _).symm

/-- **A squarefree coefficient recovers the corresponding subset probability.**
For a finite subset law, the coefficient with exponent one at the sites of $S$ and zero
elsewhere equals the probability of exactly $S$, not the probability of containing $S$.

Source: [J. Borcea, P. Brändén and T. M. Liggett, *Negative Dependence and the Geometry of
Polynomials* (§2.1, formula (1), p. 5)][borcea2008negative]. -/
theorem coeff_generatingPolynomial_ofSubsetPMF (p : PMF (Finset F)) (S : Finset F) :
    (ofSubsetPMF p).generatingPolynomial.coeff (∑ i ∈ S, Finsupp.single i 1) =
      ((p S).toReal : ℂ) := by
  classical
  rw [monomial_expansion]
  change (∑ T : Finset F, monomial (exponent T) ((p T).toReal : ℂ)).coeff (exponent S) = _
  simp only [coeff_sum, coeff_monomial, exponent_injective.eq_iff, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **Homogeneity detects support on subsets of one size.**
For a random subset of a finite ground set, its generating polynomial is homogeneous of degree
$k$ exactly when every subset of size different from $k$ has probability zero.

Source: [J. Borcea, P. Brändén and T. M. Liggett, *Negative Dependence and the Geometry of
Polynomials* (§2.1, formula (1), p. 5)][borcea2008negative], for the identification of atoms with
squarefree coefficients; the fixed-size criterion follows here by comparing their degrees. -/
theorem homogeneous_ofSubsetPMF_iff (p : PMF (Finset F)) (k : ℕ) :
    (ofSubsetPMF p).generatingPolynomial.IsHomogeneous k ↔ ∀ S ∈ p.support, S.card = k := by
  classical
  constructor
  · intro h S hS
    by_contra bad
    have hz := h.coeff_eq_zero (d := exponent S) (by rwa [degree_exponent])
    rw [exponent, coeff_generatingPolynomial_ofSubsetPMF] at hz
    exact hS (by simpa [ENNReal.toReal_eq_zero_iff, p.apply_ne_top S] using hz)
  · intro h
    rw [monomial_expansion]
    apply IsHomogeneous.sum
    intro S _
    by_cases hS : S ∈ p.support
    · exact isHomogeneous_monomial _ ((degree_exponent S).trans (h S hS))
    · have hz : p S = 0 := not_ne_iff.mp hS
      simp [hz, isHomogeneous_zero]

/-- **Joint generating function of counts in blocks of sites.**
For any finite family of blocks in a finite ground set, giving a site the product of the
variables of blocks containing it turns the subset polynomial into the joint generating
function of the block counts. The exponent for a block is the size of its intersection with
the sampled subset. The blocks need not cover the ground set and may even overlap.

Source: [J. Borcea, P. Brändén and T. M. Liggett, *Negative Dependence and the Geometry of
Polynomials* (§2.1, p. 5)][borcea2008negative], for the subset generating polynomial. The
substitution for possibly overlapping blocks is derived here. -/
theorem eval_blockCounts {J : Type*} [Fintype J] (p : PMF (Finset F)) (A : J → Finset F)
    (z : J → ℂ) :
    eval (fun i ↦ ∏ j, if i ∈ A j then z j else 1) (ofSubsetPMF p).generatingPolynomial =
      ∑ S : Finset F, ((p S).toReal : ℂ) * ∏ j, z j ^ (S ∩ A j).card := by
  rw [generatingPolynomial_ofSubsetPMF, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [map_mul, eval_C, map_prod, eval_X]
  rw [Finset.prod_comm]
  simp [Finset.prod_ite_mem]

/-- **Strongly Rayleigh probability measures on subsets of a finite ground set.**
The squarefree subset generating polynomial of a probability mass function has no zero
when all arguments lie in the open upper half-plane exactly when its binary law is strongly
Rayleigh. Homogeneity of degree $k$ is equivalent to support on $k$-element subsets.
For a selection of disjoint blocks, the generating function of their total occupancy is
obtained by setting the variables on their union to $z$ and the remaining variables to one.
The union need not cover the ground set.

Source: [J. Borcea, P. Brändén and T. M. Liggett, *Negative Dependence and the Geometry of
Polynomials* (§2.1, formula (1), p. 5, and Definitions 2.9–2.10, p. 9)][borcea2008negative], for the
generating polynomial and stability criterion; [A. R. Karlin, N. Klein and S. Oveis Gharan, *A
(Slightly) Improved Approximation Algorithm for Metric TSP* (§2.4, pp. 7 and
9)][karlin2023improved], for homogeneity and the intersection counts. The finite-support and
disjoint-union identities are proved here. -/
theorem stronglyRayleigh_subset_spec (p : PMF (Finset F)) (k : ℕ) :
    ((ofSubsetPMF p).StronglyRayleighFinite ↔ ∀ z : F → ℂ, (∀ i, 0 < (z i).im) →
      (∑ S : Finset F, ((p S).toReal : ℂ) * ∏ i ∈ S, z i) ≠ 0) ∧
    ((ofSubsetPMF p).generatingPolynomial.IsHomogeneous k ↔ ∀ S ∈ p.support, S.card = k) ∧
    ∀ {r : ℕ} (I : Finset (Fin r)) (A : Fin r → Finset F), (I : Set (Fin r)).PairwiseDisjoint A →
      ∀ z : ℂ,
        eval (fun i ↦ if i ∈ I.biUnion A then z else 1) (ofSubsetPMF p).generatingPolynomial =
        ∑ S : Finset F, ((p S).toReal : ℂ) * z ^ (∑ j ∈ I, (S ∩ A j).card) := by
  refine ⟨?_, homogeneous_ofSubsetPMF_iff p k, ?_⟩
  · rw [StronglyRayleighFinite, MvPolynomial.IsRealStable, map_star_generatingPolynomial]
    simp only [true_and, MvPolynomial.IsStable, generatingPolynomial_ofSubsetPMF, map_sum,
      map_mul, eval_C, map_prod, eval_X]
  · intro r I A dis z
    rw [generatingPolynomial_ofSubsetPMF, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [map_mul, eval_C, map_prod, eval_X, Finset.prod_ite_mem, Finset.prod_const]
    rw [Finset.inter_biUnion, Finset.card_biUnion (dis.mono fun _ ↦ Finset.inter_subset_right)]

/-- **Grouping a strongly Rayleigh law by a partition gives a real-stable count polynomial.**
Assign each site of a finite ground set a block label. In the generating polynomial of the
block counts a sampled subset contributes the block variables raised to its respective
occupancy counts. This polynomial is real stable if the original law is strongly Rayleigh;
a block may be empty or contain several sites, so the result need not be multiaffine.

Source: [J. Borcea, P. Brändén and T. M. Liggett, *Negative Dependence and the Geometry of
Polynomials* (§2.1, formula (1), and Definition 2.10)][borcea2008negative], for the subset
polynomial and its stability test. The labelled-partition specialization is deduced here by
identifying variables. -/
theorem stronglyRayleigh_blockPolynomial {J : Type*} [Fintype J] [DecidableEq J]
    (p : PMF (Finset F)) (h : (ofSubsetPMF p).StronglyRayleighFinite) (label : F → J) :
    let q := rename label (ofSubsetPMF p).generatingPolynomial
    q.IsRealStable ∧ ∀ z : J → ℂ, eval z q =
      ∑ S : Finset F, ((p S).toReal : ℂ) * ∏ j, z j ^ (S.filter fun i ↦ label i = j).card := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [map_rename, map_star_generatingPolynomial]
  · intro z hz
    rw [eval_rename]; exact h.2 _ fun i ↦ hz (label i)
  · intro z
    rw [eval_rename, generatingPolynomial_ofSubsetPMF, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [map_mul, eval_C, map_prod, eval_X]
    congr 1
    rw [← Finset.prod_fiberwise S label (z ∘ label)]
    apply Finset.prod_congr rfl; intro j _
    calc
      _ = ∏ _i ∈ S.filter (fun i ↦ label i = j), z j :=
        Finset.prod_congr rfl fun i hi ↦ congrArg z (Finset.mem_filter.mp hi).2
      _ = _ := by simp

end Subsets

end BinaryCylinderLaw
