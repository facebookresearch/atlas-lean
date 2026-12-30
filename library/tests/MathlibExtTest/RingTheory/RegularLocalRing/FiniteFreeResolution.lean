/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.RegularLocalRing.FiniteFreeResolution

/-!
# Tests: finite free models of complexes over regular local rings
-/

open CategoryTheory IsLocalRing

universe v u

namespace MathlibExtTest.RingTheory.RegularLocalRing.FiniteFreeResolution

/-- Over a field, a complex whose cohomology is finite dimensional and vanishes outside the degrees
`[a, b]` has a finite free model in the same degrees. -/
example {k : Type u} [Field k] (K : CochainComplex (ModuleCat.{u} k) ℤ) (a b : ℤ) [K.IsGE a]
    [K.IsLE b] (hK : ∀ i, Module.Finite k (K.homology i)) :
    ∃ (P : CochainComplex (ModuleCat.{u} k) ℤ) (f : P ⟶ K), QuasiIso f ∧ P.IsStrictlyGE a ∧
      P.IsStrictlyLE b ∧ ∀ i, Module.Finite k (P.X i) ∧ Module.Free k (P.X i) := by
  have h : ringKrullDim k ≤ (0 : ℕ) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, maximalIdeal_eq_bot,
      Submodule.spanFinrank_bot]
  simpa using IsRegularLocalRing.exists_quasiIso_finite_free h K a b hK

section DVR

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Over a discrete valuation ring, a complex whose cohomology is finitely generated and vanishes
outside the degrees `[a, b]` has a finite free model in the degrees `[a - 1, b]`. -/
example (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) [K.IsGE a] [K.IsLE b]
    (hK : ∀ i, Module.Finite R (K.homology i)) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (f : P ⟶ K), QuasiIso f ∧ P.IsStrictlyGE (a - 1) ∧
      P.IsStrictlyLE b ∧ ∀ i, Module.Finite R (P.X i) ∧ Module.Free R (P.X i) := by
  simpa using IsRegularLocalRing.exists_quasiIso_finite_free (n := 1)
    (IsDiscreteValuationRing.ringKrullDim_eq_one R).le K a b hK

/-- The new degree cannot be dropped: over a discrete valuation ring, a complex whose cohomology in
degree zero is the residue field has no free model in degree zero only. -/
example (K P : CochainComplex (ModuleCat.{u} R) ℤ) (e : K.homology 0 ≅ .of R (ResidueField R))
    [P.IsStrictlyGE 0] [P.IsStrictlyLE 0] [Module.Free R (P.X 0)] (f : P ⟶ K) : ¬ QuasiIso f := by
  intro _
  have := P.isIso_iCycles 0 1 (by simp) ((P.isZero_of_isStrictlyLE 0 1).eq_of_tgt _ _)
  have := P.isIso_homologyπ (-1) 0 (by simp) ((P.isZero_of_isStrictlyGE 0 (-1)).eq_of_src _ _)
  let i := (asIso (P.iCycles 0)).symm ≪≫ asIso (P.homologyπ 0) ≪≫ isoOfQuasiIsoAt f 0 ≪≫ e
  have : Module.Free R (ResidueField R) := .of_equiv i.toLinearEquiv
  obtain ⟨x, hx⟩ := IsDiscreteValuationRing.exists_irreducible R
  have h : IsSMulRegular (ResidueField R) x := .of_ne_zero hx.ne_zero
  refine one_ne_zero (h (?_ : x • (1 : ResidueField R) = x • 0))
  rw [smul_zero, Algebra.smul_def, mul_one]
  exact (residue_eq_zero_iff x).2 ((mem_maximalIdeal x).2 hx.not_isUnit)

end DVR

end MathlibExtTest.RingTheory.RegularLocalRing.FiniteFreeResolution
