/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ConnesRigidity.lean`, lines 97–200 (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portions: `GroupL2`, `reindexL2` (lemma for lemma from `l2Reindex`), `leftRegularOperator`
and `leftRegularRepresentation`, and the proof pattern of `centralizer_centralizer'`; the same block
is in `ComparatorChallenges/E_ConnesRigidity.lean`.
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.RingTheory.Idempotents
import Batteries.Util.ProofWanted

namespace MathlibExt.Analysis.IsomorphismOfFreeGroupFactorsWanted

open scoped ENNReal Pointwise

noncomputable section

/-- Coordinate reindexing is a unitary operator on an `ℓ²` space. -/
def reindexL2 {ι : Type*} (e : ι ≃ ι) :
    lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun f := ⟨fun i ↦ f (e i), by
    change Memℓp (fun i ↦ f (e i)) 2
    rw [memℓp_gen_iff (by norm_num)]
    simpa [Function.comp_def] using
      (e.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp f.property))⟩
  invFun f := ⟨fun i ↦ f (e.symm i), by
    change Memℓp (fun i ↦ f (e.symm i)) 2
    rw [memℓp_gen_iff (by norm_num)]
    simpa [Function.comp_def] using
      (e.symm.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp f.property))⟩
  left_inv f := by
    apply lp.ext
    funext i
    simp
  right_inv f := by
    apply lp.ext
    funext i
    simp
  map_add' f g := by
    apply lp.ext
    rfl
  map_smul' c f := by
    apply lp.ext
    rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    simpa using e.tsum_eq (fun i ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

/-- The Hilbert space of square-summable complex functions indexed by `G`. -/
abbrev GroupL2 (G : Type*) := lp (fun _ : G ↦ ℂ) 2

/-- The left regular operator, with `(λ(g)ξ)(h) = ξ(g⁻¹h)`. -/
def leftRegularOperator (G : Type*) [Group G] (g : G) : GroupL2 G →L[ℂ] GroupL2 G :=
  (reindexL2 (Equiv.mulLeft g⁻¹)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem leftRegularOperator_apply (G : Type*) [Group G] (g : G) (ξ : GroupL2 G) (h : G) :
    leftRegularOperator G g ξ h = ξ (g⁻¹ * h) := rfl

/-- The left regular representation `λ : G → B(ℓ²(G))`. -/
def leftRegularRepresentation (G : Type*) [Group G] :
    G →* (GroupL2 G →L[ℂ] GroupL2 G) where
  toFun := leftRegularOperator G
  map_one' := by
    ext ξ h
    simp [leftRegularOperator_apply]
  map_mul' g k := by
    ext ξ h
    simp [leftRegularOperator_apply, mul_assoc]

/-- The free group of rank `n`, represented as the free group on `Fin n`. -/
abbrev RankFreeGroup (n : ℕ) := FreeGroup (Fin n)

/-- The commutant `λ(Fₙ)'`, bundled as a concrete von Neumann algebra. -/
def freeGroupVonNeumannAlgebra (n : ℕ) :
    VonNeumannAlgebra (GroupL2 (RankFreeGroup n)) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (Set.range (leftRegularRepresentation (RankFreeGroup n)))
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (Set.centralizer
      (Set.range (leftRegularRepresentation (RankFreeGroup n)) ∪
        star (Set.range (leftRegularRepresentation (RankFreeGroup n)))))) =
      Set.centralizer
        (Set.range (leftRegularRepresentation (RankFreeGroup n)) ∪
          star (Set.range (leftRegularRepresentation (RankFreeGroup n))))
    exact Set.centralizer_centralizer_centralizer _

/-- The type of elements of the free-group von Neumann factor `λ(Fₙ)'`. -/
abbrev FreeGroupFactor (n : ℕ) := (freeGroupVonNeumannAlgebra n).toStarSubalgebra

/-- The compression `P A P` of a star algebra by a projection `P`, with `P` as its unit. -/
abbrev Compression {A : Type*} [Semiring A] [Star A] {P : A} (hP : IsStarProjection P) : Type _ :=
  hP.isIdempotentElem.Corner

instance compressionSMul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Star A] {P : A} (hP : IsStarProjection P) : SMul R (Compression hP) where
  smul c x := ⟨c • x.1, by
    rcases x.property with ⟨a, ha⟩
    refine ⟨c • a, ?_⟩
    rw [← ha]
    simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]⟩

instance compressionStar {A : Type*} [Semiring A] [StarRing A] {P : A}
    (hP : IsStarProjection P) : Star (Compression hP) where
  star x := ⟨star x.1, by
    rcases x.property with ⟨a, ha⟩
    refine ⟨star a, ?_⟩
    rw [← ha]
    simp only [star_mul, hP.isSelfAdjoint.star_eq]
    simp [mul_assoc]⟩

instance compressionStarRing {A : Type*} [Semiring A] [StarRing A] {P : A}
    (hP : IsStarProjection P) : StarRing (Compression hP) where
  star_involutive x := by
    apply Subtype.ext
    exact star_star x.1
  star_mul x y := by
    apply Subtype.ext
    exact star_mul x.1 y.1
  star_add x y := by
    apply Subtype.ext
    exact StarAddMonoid.star_add x.1 y.1

instance compressionModule {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Star A] {P : A} (hP : IsStarProjection P) : Module R (Compression hP) where
  one_smul x := by apply Subtype.ext; exact one_smul R x.1
  mul_smul a b x := by apply Subtype.ext; exact mul_smul a b x.1
  smul_zero a := by apply Subtype.ext; exact smul_zero a
  smul_add a x y := by apply Subtype.ext; exact smul_add a x.1 y.1
  add_smul a b x := by apply Subtype.ext; exact add_smul a b x.1
  zero_smul x := by apply Subtype.ext; exact zero_smul R x.1

instance compressionAlgebra {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Star A] {P : A} (hP : IsStarProjection P) : Algebra R (Compression hP) :=
  Algebra.ofModule
    (fun c x y ↦ by apply Subtype.ext; exact Algebra.smul_mul_assoc c x.1 y.1)
    (fun c x y ↦ by apply Subtype.ext; exact Algebra.mul_smul_comm c x.1 y.1)

instance compressionStarModule {R A : Type*} [CommSemiring R] [StarRing R]
    [Semiring A] [StarRing A] [Algebra R A] [StarModule R A]
    {P : A} (hP : IsStarProjection P) : StarModule R (Compression hP) where
  star_smul c x := by
    apply Subtype.ext
    exact star_smul c x.1

/-- The positive answer to the distinct finite-rank free-group-factor isomorphism question. -/
def PairwiseFiniteRankIsomorphic : Prop :=
  ∀ n m : ℕ, 1 < n → 1 < m → n ≠ m →
    Nonempty (FreeGroupFactor n ≃⋆ₐ[ℂ] FreeGroupFactor m)

/-- The positive answer to the equivalent proper-compression question. -/
def EveryProperCompressionIsomorphic : Prop :=
  ∀ (n : ℕ), 1 < n → ∀ (P : FreeGroupFactor n) (hP : IsStarProjection P),
    P ≠ 0 → P ≠ 1 →
      Nonempty (FreeGroupFactor n ≃⋆ₐ[ℂ] Compression hP)

/-- The finite-rank free-group-factor isomorphism problem and its equivalent compression form. -/
def statement : Prop :=
  PairwiseFiniteRankIsomorphic ∧
      EveryProperCompressionIsomorphic ∧
      (PairwiseFiniteRankIsomorphic ↔ EveryProperCompressionIsomorphic)

end
/--
The statement that, for all `n, m > 1` with `n ≠ m`, the free group factors `λ(Fₙ)'` and `λ(Fₘ)'`
are isomorphic as complex `*`-algebras (`PairwiseFiniteRankIsomorphic`); for every `n > 1`, `λ(Fₙ)'`
is isomorphic to its compression by every projection other than `0` and `1`
(`EveryProperCompressionIsomorphic`); and these two statements are equivalent.

Dykema (1994) writes that "[o]ne hopes to eventually be able to solve the isomorphism question,
first raised by R. V. Kadison of whether `L(Fₙ) ≅ L(Fₘ)` for `n ≠ m`" (introduction), and proves
that "we must have one of two extremes": either `L(F_r) ≅ L(F_r')` for all `1 < r, r' < ∞`, or
`L(F_r) ≇ L(F_r')` for all `1 < r < r' < ∞` (Corollary 4.2, which also states the matching
fundamental groups); he writes that this was "also observed" by Rădulescu (introduction, citing
Rădulescu's 1991 preprint): K. Dykema, *Interpolated free group factors*, Pacific J. Math. 163
(1994), no. 1, 123–135, <https://doi.org/10.2140/pjm.1994.163.123>; F. Rădulescu, *Random matrices,
amalgamated free products and subfactors of the von Neumann algebra of a free group, of noninteger
index*, Invent. Math. 115 (1994), 347–389, <https://doi.org/10.1007/BF01231764>.

Ioana (2019, §4.1; arXiv:1712.00151v1) calls it "the famous, still unsolved, free group factor
problem which asks whether `L(Fₙ)` and `L(Fₘ)` are isomorphic or not, for `n ≠ m`": A. Ioana,
*Rigidity for von Neumann algebras*, Proceedings of the ICM 2018 (2019),
1639–1672, <https://doi.org/10.1142/9789813272880_0111>.

OpenAI's preprint *An isomorphism of the free group factors* (OpenAI Math Release, 23 September
2026), an unrefereed manuscript, writes in its abstract: "We solve the free group factor isomorphism
problem affirmatively by proving that `L(F₂)` and `L(F₃)` are isomorphic as tracial von Neumann
algebras."

Source: <https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/An-isomorphism-of-the-free-group-factors-September-23-2026>.

Sources: The only source given for this statement is OpenAI's published material (the openai/math repository at revision 231fff3d), which we have not read; we have not checked the statement against a source. -/
theorem_wanted statement_holds : statement

end MathlibExt.Analysis.IsomorphismOfFreeGroupFactorsWanted
