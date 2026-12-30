/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.Support
public import MathlibExt.AlgebraicGeometry.TemperedDistributionSectionModels
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity

/-!
# Disjoint supports in the distribution–test function pairing

A finite partition of unity on the support of a test function turns local vanishing of a
distribution into vanishing of its pairing with the whole test function.
-/

open Set TopologicalSpace Distribution
open MathlibExt.AlgebraicGeometry.TemperedDistributionSectionModels
  (ComplexDistribution ComplexTest)
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted
  (testFunction_partitionOfUnity)

namespace MathlibExt.Analysis.Distribution

private theorem pairing_eq_zero_of_finite_cover {n : ℕ} (T : ComplexDistribution (Rn n) ⊤)
    (φ : ComplexTest (Rn n) ⊤) {ι : Type*} [Finite ι] (U : ι → Opens (Rn n))
    (hcover : tsupport φ ⊆ ⋃ i, ↑(U i)) (hvan : ∀ i, IsVanishingOn T (U i)) : T φ = 0 := by
  let instFintype : Fintype ι := Fintype.ofFinite ι
  obtain ⟨χ, -, hχ, hone⟩ := testFunction_partitionOfUnity φ.hasCompactSupport hcover
  let piece (i : ι) : ComplexTest (Rn n) ⊤ :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) φ.contDiff (χ i)
  have hsum : ∑ i, piece i = φ := by
    ext x
    rw [FunLike.coe_sum, Finset.sum_apply]
    change ∑ i, χ i x • φ x = φ x
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ tsupport φ
    · rw [hone x hx, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  rw [← hsum, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ hvan i (piece i)
    ((tsupport_smul_subset_left (χ i) φ).trans (hχ i))

/-- **A distribution vanishes on tests with disjoint support.** If a complex distribution $T$ on
$\mathbb{R}^n$ and a smooth, compactly supported complex test function $\varphi$ have disjoint
closed supports, then $\langle T,\varphi\rangle=0$.

Source: [S. Dyatlov, *Lecture notes for 18.155: distributions, elliptic regularity,
and applications to PDEs* (§4.1, Definition 4.1 and Proposition 4.2,
pp. 45–46)][dyatlov2026distributions]. -/
public theorem pairing_eq_zero_of_disjoint_support {n : ℕ} (T : ComplexDistribution (Rn n) ⊤)
    (φ : ComplexTest (Rn n) ⊤) (h : Disjoint (dsupport T) (tsupport φ)) : T φ = 0 := by
  classical
  let V := {U : Opens (Rn n) // IsVanishingOn T U}
  have hcover : tsupport φ ⊆ ⋃ U : V, (U.val : Set (Rn n)) := by
    intro x hx
    obtain ⟨s, hs, hopen, hxs⟩ := (notMem_dsupport_iff x).mp (Set.disjoint_left.mp h.symm hx)
    exact mem_iUnion.mpr ⟨⟨⟨s, hopen⟩, hs⟩, hxs⟩
  obtain ⟨S, hS⟩ := φ.hasCompactSupport.elim_finite_subcover _ (fun U : V ↦ U.val.isOpen) hcover
  exact pairing_eq_zero_of_finite_cover T φ (fun i : S ↦ i.val.val)
    (by simpa only [Set.iUnion_subtype] using hS) fun i ↦ i.val.property

end MathlibExt.Analysis.Distribution
