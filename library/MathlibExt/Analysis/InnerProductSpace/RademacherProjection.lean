/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Analysis.Fourier.BooleanCube
public import MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype
public import MathlibExt.Dynamics.ScottishBook116b
public import MathlibExt.Probability.RandomSignSequenceShared
import Mathlib.Probability.Independence.InfinitePi

/-!
# First Rademacher projection

A sign sequence is encoded by a sequence of Booleans, with `true` denoting
one and `false` denoting negative one. The first position has Lean index zero.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.InnerProductSpace.RademacherProjection

open MeasureTheory ProbabilityTheory BooleanCube RademacherTypeCotype
open MathlibExt.Dynamics.ScottishBook116bWanted (coinFlip coinMeasure)
open MathlibExt.Probability.RandomSignSequenceShared

/-- The uniform product law on sign sequences, given by
`MathlibExt.Dynamics.ScottishBook116bWanted.coinMeasure`. -/
abbrev signMeasure : Measure (ℕ → Bool) := coinMeasure

/-- The real coordinate sign at position `j + 1` of a sign sequence. -/
def sign (j : ℕ) (ω : ℕ → Bool) : ℝ := cubeVal (ω j)

/-- On every finite prefix the coordinates agree with `rademacherSign`. -/
theorem sign_eq_rademacherSign (ω : ℕ → Bool) {n : ℕ} (i : Fin n) :
    sign i.val ω = rademacherSign ℝ (fun k : Fin n => ω k.val) i := by
  cases h : ω i.val <;> simp [sign, rademacherSign, h]

/-- Under the product measure the coordinate signs form a measurable independent
sequence, with values in `{1, -1}` almost surely and probability `1/2` of one. -/
theorem isRandomSignSequence_sign :
    @IsRandomSignSequence (ℕ → Bool) { volume := signMeasure } sign := by
  refine ⟨fun j => (measurable_of_finite cubeVal).comp (measurable_pi_apply j), ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => coinFlip)
      (X := fun _ => cubeVal) (fun _ => measurable_of_finite _)
  · exact fun j => Filter.Eventually.of_forall fun ω => by
      unfold sign
      cases ω j <;> norm_num
  · intro j
    change signMeasure {ω | sign j ω = 1} = 1 / 2
    have h : {ω | sign j ω = 1} = (Function.eval j : (ℕ → Bool) → Bool) ⁻¹' {true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, sign, Set.mem_preimage, Function.eval, Set.mem_singleton_iff]
      cases ω j <;> norm_num
    rw [h, signMeasure, coinMeasure,
      (measurePreserving_eval_infinitePi (fun _ : ℕ => coinFlip) j).measure_preimage
        (measurableSet_singleton true).nullMeasurableSet]
    simp [coinFlip]

/-- Every coordinate sign is square-integrable under the product probability law. -/
theorem memLp_sign (j : ℕ) : MemLp (sign j) 2 signMeasure := by
  have hprob : IsProbabilityMeasure signMeasure := by
    unfold signMeasure coinMeasure
    infer_instance
  refine (memLp_const (μ := signMeasure) (p := 2) (1 : ℝ)).mono
    (isRandomSignSequence_sign.1 j).aestronglyMeasurable ?_
  filter_upwards [isRandomSignSequence_sign.2.2.1 j] with ω hω
  rcases hω with h | h <;> simp [h]

/-- The real `L²` class of the sign at position `j + 1`. -/
def coordinate (j : ℕ) : Lp ℝ 2 signMeasure :=
  (memLp_sign j).toLp (sign j)

/-- The closed real linear span in `L²` of all the coordinate signs. -/
def coordinateSpan : ClosedSubmodule ℝ (Lp ℝ 2 signMeasure) :=
  (Submodule.span ℝ (Set.range coordinate)).closure

/-- The first Rademacher projection is the orthogonal projection of real `L²` onto
the closed linear span of the coordinate signs on the infinite product of fair signs.

Source: G. Pisier, Semi-groupes holomorphes et K-convexité, Séminaire d’analyse
fonctionnelle (École Polytechnique), 1980–1981, Exposé 2, §1, p. II.2, paragraph
immediately preceding Definition 1.1,
https://www.numdam.org/item/SAF_1980-1981____A2_0.pdf (not read; unverified) -/
def firstRademacherProjection : Lp ℝ 2 signMeasure →L[ℝ] Lp ℝ 2 signMeasure :=
  coordinateSpan.toSubmodule.starProjection

/-- The first Rademacher projection fixes each coordinate class by
`Submodule.starProjection_eq_self_iff`. -/
theorem firstRademacherProjection_coordinate (j : ℕ) :
    firstRademacherProjection (coordinate j) = coordinate j := by
  apply Submodule.starProjection_eq_self_iff.mpr
  exact (Submodule.span ℝ (Set.range coordinate)).le_topologicalClosure
    (Submodule.subset_span (Set.mem_range_self j))

/-- A representative of the projected coordinate equals the original sign almost
everywhere, as in `MemLp.coeFn_toLp`. -/
theorem firstRademacherProjection_coordinate_ae_eq (j : ℕ) :
    firstRademacherProjection (coordinate j) =ᵐ[signMeasure] sign j := by
  rw [firstRademacherProjection_coordinate]
  exact MemLp.coeFn_toLp (memLp_sign j)

end MathlibExt.Analysis.InnerProductSpace.RademacherProjection

end
