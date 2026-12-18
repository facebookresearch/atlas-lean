/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Reduced coordinates for conserved pools

`WantedExt.Biology.ReducedCoordinatesWanted.IsConservedPoolPresentation` describes bases
of the stoichiometric subspace and its conservation relations.

## Main results

* `WantedExt.Biology.ReducedCoordinatesWanted.exists_reduced_stoichiometric_matrix`
  gives reduced coordinates, conservation, and changes of bases for finite real matrices
  of rank `q`, with `p = |M| - q`, and a conserved-pool presentation.

The private lemmas `WantedExt.Biology.ReducedCoordinatesWanted.factor_matrix` and
`WantedExt.Biology.ReducedCoordinatesWanted.presentation_facts` establish factorization
and the conservation kernel. `WantedExt.Biology.ReducedCoordinatesWanted.affine_coordinates`
gives the affine parametrization,
`WantedExt.Biology.ReducedCoordinatesWanted.pool_dynamics` proves conservation along
absolutely continuous solutions, and
`WantedExt.Biology.ReducedCoordinatesWanted.change_columns` compares bases.

Source: K. Smallbone, E. Simeonidis, N. Swainston and P. Mendes,
"Towards a genome-scale kinetic model of cellular metabolism", BMC Systems Biology 4
(2010), article 6, doi:10.1186/1752-0509-4-6, Methods, "Control analysis", equations
(5)–(7) and the paragraph after equation (11).
-/

@[expose] public section

namespace WantedExt.Biology.ReducedCoordinatesWanted

open Matrix MeasureTheory

/-- `(B, L)` is a conserved-pool presentation of the real matrix `N` (finite index types `M`,
`R`): the columns of `B` form a basis of the stoichiometric subspace `im N`, and the rows of
`L` form a basis of the left kernel of `N`. -/
def IsConservedPoolPresentation {M R : Type*} [Fintype M] [Fintype R]
    {q p : ℕ} (N : Matrix M R ℝ) (B : Matrix M (Fin q) ℝ)
    (L : Matrix (Fin p) M ℝ) : Prop :=
  LinearIndependent ℝ B.col ∧
    Submodule.span ℝ (Set.range B.col) = LinearMap.range N.mulVecLin ∧
    LinearIndependent ℝ L.row ∧
    Submodule.span ℝ (Set.range L.row) = LinearMap.ker N.transpose.mulVecLin

private theorem factor_matrix {I J K : Type*} [Fintype J] [Fintype K]
    (A : Matrix I J ℝ) (B : Matrix I K ℝ)
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    ∃ C : Matrix K J ℝ, A = B * C := by
  classical
  have hc (j : J) : ∃ z, B *ᵥ z = A.col j := by
    apply h
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose z hz using hc
  refine ⟨fun i j => z j i, ?_⟩
  ext i j
  exact (congrFun (hz j) i).symm

private theorem presentation_facts {M R : Type*} [Fintype M] [Fintype R]
    (N : Matrix M R ℝ) (q p : ℕ) (hq : N.rank = q)
    (hp : p = Fintype.card M - q) (B : Matrix M (Fin q) ℝ)
    (L : Matrix (Fin p) M ℝ) (hBL : IsConservedPoolPresentation N B L) :
    L * N = 0 ∧ L * B = 0 ∧
      LinearMap.ker L.mulVecLin = LinearMap.range N.mulVecLin ∧
      LinearMap.range N.mulVecLin = LinearMap.range B.mulVecLin := by
  classical
  obtain ⟨_, hBN, hL, hLN⟩ := hBL
  have hrange : LinearMap.range N.mulVecLin = LinearMap.range B.mulVecLin := by
    rw [Matrix.range_mulVecLin B, hBN]
  have hzero : L * N = 0 := by
    ext i j
    have hi : N.transpose *ᵥ L.row i = 0 := by
      change N.transpose.mulVecLin (L.row i) = 0
      apply LinearMap.mem_ker.mp
      rw [← hLN]
      exact Submodule.subset_span ⟨i, rfl⟩
    change (L.row i ᵥ* N) j = 0
    exact congrFun (by simpa only [Matrix.mulVec_transpose] using hi) j
  have hann (v : R → ℝ) : L *ᵥ (N *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hzero, Matrix.zero_mulVec]
  have hle : LinearMap.range N.mulVecLin ≤ LinearMap.ker L.mulVecLin := by
    rintro x ⟨v, rfl⟩
    exact hann v
  have hker : LinearMap.ker L.mulVecLin = LinearMap.range N.mulVecLin := by
    apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hdim := L.mulVecLin.finrank_range_add_finrank_ker
    have hLp : L.rank = p := by simpa using hL.rank_matrix
    have hbound : q ≤ Fintype.card M := by simpa [hq] using N.rank_le_card_height
    change L.rank + Module.finrank ℝ (LinearMap.ker L.mulVecLin) =
      Module.finrank ℝ (M → ℝ) at hdim
    rw [hLp, Module.finrank_pi] at hdim
    change N.rank = Module.finrank ℝ (LinearMap.ker L.mulVecLin)
    rw [hq]
    omega
  have hLB : L * B = 0 := by
    ext i j
    have hj : B.col j ∈ LinearMap.ker L.mulVecLin := by
      rw [hker, hrange, Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact congrFun (LinearMap.mem_ker.mp hj) i
  exact ⟨hzero, hLB, hker, hrange⟩

private theorem affine_coordinates {M R : Type*} [Fintype M] [Fintype R]
    (N : Matrix M R ℝ) (q p : ℕ) (B : Matrix M (Fin q) ℝ)
    (L : Matrix (Fin p) M ℝ) (hB : LinearIndependent ℝ B.col)
    (hLB : L * B = 0) (hker : LinearMap.ker L.mulVecLin = LinearMap.range N.mulVecLin)
    (hrange : LinearMap.range N.mulVecLin = LinearMap.range B.mulVecLin)
    (s_ref : M → ℝ) :
    (∃ f : (Fin q → ℝ) →ᵃ[ℝ] (M → ℝ),
      (∀ z, f z = s_ref + B *ᵥ z) ∧
      Set.BijOn f Set.univ {s | L *ᵥ s = L *ᵥ s_ref}) ∧
    {s | L *ᵥ s = L *ᵥ s_ref} =
      {s | s - s_ref ∈ LinearMap.range N.mulVecLin} := by
  have hclass : {s | L *ᵥ s = L *ᵥ s_ref} =
      {s | s - s_ref ∈ LinearMap.range N.mulVecLin} := by
    ext s
    rw [← hker]
    change L *ᵥ s = L *ᵥ s_ref ↔ L *ᵥ (s - s_ref) = 0
    rw [Matrix.mulVec_sub, sub_eq_zero]
  refine ⟨?_, hclass⟩
  let f : (Fin q → ℝ) →ᵃ[ℝ] (M → ℝ) :=
    AffineMap.const ℝ (Fin q → ℝ) s_ref + B.mulVecLin.toAffineMap
  refine ⟨f, fun _ => rfl, ?_, ?_, ?_⟩
  · intro z _
    change L *ᵥ (s_ref + B *ᵥ z) = L *ᵥ s_ref
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hLB, Matrix.zero_mulVec, add_zero]
  · intro z _ w _ h
    apply Matrix.mulVec_injective_iff.mpr hB
    exact add_left_cancel h
  · intro s hs
    rw [hclass] at hs
    obtain ⟨z, hz⟩ := hrange ▸ hs
    refine ⟨z, Set.mem_univ _, ?_⟩
    change s_ref + B.mulVecLin z = s
    rw [hz]
    abel

private theorem pool_dynamics {M R : Type*} [Fintype M] [Fintype R]
    (N : Matrix M R ℝ) (p : ℕ) (L : Matrix (Fin p) M ℝ)
    (hann : ∀ v : R → ℝ, L *ᵥ (N *ᵥ v) = 0)
    (a b : ℝ) (s : ℝ → M → ℝ) (v : ℝ → R → ℝ)
    (hab : a ≤ b) (hs : AbsolutelyContinuousOnInterval s a b)
    (hode : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasDerivAt s (N *ᵥ v t) t) :
    ∀ t ∈ Set.Icc a b, L *ᵥ s t = L *ᵥ s a := by
  let cL := L.mulVecLin.toContinuousLinearMap
  have hac : AbsolutelyContinuousOnInterval (fun t => L *ᵥ s t) a b :=
    cL.lipschitzWith.comp_absolutelyContinuousOnInterval hs
  have hade : ∀ᵐ t, t ∈ Set.Icc a b → HasDerivAt s (N *ᵥ v t) t :=
    (ae_restrict_iff' measurableSet_Icc).mp hode
  have hzero : ∀ᵐ t, t ∈ Set.uIcc a b → HasDerivAt (fun t => L *ᵥ s t) 0 t := by
    filter_upwards [hade] with t ht hmem
    have hder := ht (by simpa only [Set.uIcc_of_le hab] using hmem)
    have h := cL.hasFDerivAt.comp_hasDerivAt t hder
    change HasDerivAt (fun t => L *ᵥ s t) (L *ᵥ (N *ᵥ v t)) t at h
    simpa only [hann] using h
  obtain ⟨C, hC⟩ := hac.const_of_ae_hasDerivAt_zero hzero
  intro t ht
  exact (hC t (by simpa only [Set.uIcc_of_le hab] using ht)).trans
    (hC a (by simp only [Set.uIcc_of_le hab, Set.mem_Icc, le_refl, hab, and_self])).symm

private theorem change_columns {I K : Type*} [Fintype K] [DecidableEq K]
    (A B : Matrix I K ℝ) (hB : LinearIndependent ℝ B.col)
    (hrange : LinearMap.range B.mulVecLin = LinearMap.range A.mulVecLin) :
    ∃ P : Matrix K K ℝ, IsUnit P ∧ B = A * P := by
  classical
  obtain ⟨P, hP⟩ := factor_matrix B A hrange.le
  refine ⟨P, Matrix.mulVec_injective_iff_isUnit.mp ?_, hP⟩
  intro x y hxy
  apply Matrix.mulVec_injective_iff.mpr hB
  simp only [hP, ← Matrix.mulVec_mulVec, hxy]

/-- **Reduced stoichiometric matrix and coordinates of a conservation class, as a statement.**
For a finite real stoichiometric matrix
of rank `q` with `p = |M| - q`, every conserved-pool presentation gives a unique reduced
matrix of rank `q`. Conservation relations annihilate the stoichiometric subspace, which
is exactly their common kernel. For every reference concentration `s_ref`, reduced
coordinates give an affine bijection onto the class with totals `T = L *ᵥ s_ref`.
The full and reduced matrices have the same flux kernel, and pool totals are constant
along absolutely continuous solutions of the stoichiometric ODE. Invertible changes of
both bases transform the reduced matrix and totals without changing the class. The
zero-dimensional cases give a singleton class when `q = 0` and an invertible coordinate
map with no pools when `p = 0`.

The dynamic clause is stated on every closed interval `[a, b]`, with `a ≤ b` and the ODE
holding almost everywhere with respect to Lebesgue measure. Concentrations range over
all of `ℝ^M`; no positivity or nonempty-index assumption is imposed. Smallbone et al. build
their link matrix, which plays the role of `B`, from the linearly independent rows of `N ε'`
and report Reder's stoichiometric version `N = L' N_r'`, with `N_r'` the linearly independent
rows of `N`; here `B` is any basis of `im N` and `L` any basis of the left kernel.

Source: K. Smallbone, E. Simeonidis, N. Swainston and P. Mendes,
"Towards a genome-scale kinetic model of cellular metabolism", BMC Systems Biology 4
(2010), article 6, doi:10.1186/1752-0509-4-6, Methods, "Control analysis", equations
(5)–(7) and the paragraph after equation (11). -/
public theorem exists_reduced_stoichiometric_matrix {M R : Type*}
    [Fintype M] [Fintype R]
    (N : Matrix M R ℝ) (q p : ℕ) (hq : N.rank = q)
    (hp : p = Fintype.card M - q) (B : Matrix M (Fin q) ℝ)
    (L : Matrix (Fin p) M ℝ) (hBL : IsConservedPoolPresentation N B L) :
    ∃ NR : Matrix (Fin q) R ℝ,
      N = B * NR ∧
      (∀ NR' : Matrix (Fin q) R ℝ, N = B * NR' → NR' = NR) ∧
      NR.rank = q ∧
      L * B = 0 ∧
      LinearMap.ker L.mulVecLin = LinearMap.range N.mulVecLin ∧
      LinearMap.range N.mulVecLin = LinearMap.range B.mulVecLin ∧
      (∀ s_ref : M → ℝ,
        (∃ f : (Fin q → ℝ) →ᵃ[ℝ] (M → ℝ),
          (∀ z, f z = s_ref + B *ᵥ z) ∧
          Set.BijOn f Set.univ {s | L *ᵥ s = L *ᵥ s_ref}) ∧
        {s | L *ᵥ s = L *ᵥ s_ref} =
          {s | s - s_ref ∈ LinearMap.range N.mulVecLin}) ∧
      (∀ v : R → ℝ, N *ᵥ v = 0 ↔ NR *ᵥ v = 0) ∧
      (∀ v : R → ℝ, L *ᵥ (N *ᵥ v) = 0) ∧
      (∀ (a b : ℝ) (s : ℝ → M → ℝ) (v : ℝ → R → ℝ)
          (hab : a ≤ b) (hs : AbsolutelyContinuousOnInterval s a b)
          (hode : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasDerivAt s (N *ᵥ v t) t),
        ∀ t ∈ Set.Icc a b, L *ᵥ s t = L *ᵥ s a) ∧
      (∀ (B' : Matrix M (Fin q) ℝ) (L' : Matrix (Fin p) M ℝ),
        IsConservedPoolPresentation N B' L' →
        ∃ (P : Matrix (Fin q) (Fin q) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ),
          IsUnit P ∧ IsUnit Q ∧ B' = B * P ∧
          (∀ NR' : Matrix (Fin q) R ℝ, N = B' * NR' → NR' = P⁻¹ * NR) ∧
          L' = Q * L ∧
          (∀ s_ref : M → ℝ,
            L' *ᵥ s_ref = Q *ᵥ (L *ᵥ s_ref) ∧
            {s | L' *ᵥ s = L' *ᵥ s_ref} = {s | L *ᵥ s = L *ᵥ s_ref})) ∧
      (q = 0 → IsEmpty (Fin q) ∧
        ∀ s_ref : M → ℝ, {s | L *ᵥ s = L *ᵥ s_ref} = {s_ref}) ∧
      (p = 0 → IsEmpty (Fin p) ∧ Function.Bijective B.mulVecLin)
    := by
  classical
  have hBi := Matrix.mulVec_injective_iff.mpr hBL.1
  obtain ⟨hLN, hLB, hker, hrange⟩ := presentation_facts N q p hq hp B L hBL
  obtain ⟨NR, hNR⟩ := factor_matrix N B hrange.le
  have hcancel : Function.Injective (fun A : Matrix (Fin q) R ℝ => B * A) := by
    obtain hR | hR := isEmpty_or_nonempty R
    · exact Function.injective_of_subsingleton _
    · exact Matrix.mul_right_injective_iff_mulVec_injective.mpr hBi
  have huniq (NR' : Matrix (Fin q) R ℝ) (h : N = B * NR') : NR' = NR :=
    hcancel (h.symm.trans hNR)
  have hNRrank : NR.rank = q := by
    apply le_antisymm
    · simpa using NR.rank_le_card_height
    · simpa only [← hNR, hq] using Matrix.rank_mul_le_right B NR
  have hann (v : R → ℝ) : L *ᵥ (N *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hLN, Matrix.zero_mulVec]
  have hcoords := affine_coordinates N q p B L hBL.1 hLB hker hrange
  refine ⟨NR, hNR, huniq, hNRrank, hLB, hker, hrange, hcoords, ?_, hann,
    ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hNR, ← Matrix.mulVec_mulVec]
    exact ⟨fun h => hBi (h.trans (Matrix.mulVec_zero B).symm), fun h => by
      rw [h, Matrix.mulVec_zero]⟩
  · intro a b s v hab hs hode
    exact pool_dynamics N p L hann a b s v hab hs hode
  · intro B' L' hBL'
    have hrange' : LinearMap.range B'.mulVecLin = LinearMap.range B.mulVecLin := by
      rw [Matrix.range_mulVecLin B', hBL'.2.1, hrange]
    obtain ⟨P, hP, hBP⟩ := change_columns B B' hBL'.1 hrange'
    have hrows : LinearMap.range L'.transpose.mulVecLin =
        LinearMap.range L.transpose.mulVecLin := by
      rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, Matrix.col_transpose,
        Matrix.col_transpose, hBL'.2.2.2, hBL.2.2.2]
    obtain ⟨S, hS, hLS⟩ := change_columns L.transpose L'.transpose
      (by simpa only [Matrix.col_transpose] using hBL'.2.2.1) hrows
    have hLQ : L' = S.transpose * L := by
      simpa only [Matrix.transpose_transpose, Matrix.transpose_mul] using
        congrArg Matrix.transpose hLS
    refine ⟨P, S.transpose, hP, (Matrix.isUnit_transpose S).mpr hS, hBP, ?_, hLQ, ?_⟩
    · intro NR' hNR'
      have hPN : P * NR' = NR := huniq _ (by rw [← Matrix.mul_assoc, ← hBP]; exact hNR')
      calc
        NR' = (P⁻¹ * P) * NR' := by rw [Matrix.nonsing_inv_mul _
          (P.isUnit_iff_isUnit_det.mp hP), Matrix.one_mul]
        _ = P⁻¹ * NR := by rw [Matrix.mul_assoc, hPN]
    · intro s_ref
      refine ⟨by rw [hLQ, ← Matrix.mulVec_mulVec], ?_⟩
      ext s
      change L' *ᵥ s = L' *ᵥ s_ref ↔ L *ᵥ s = L *ᵥ s_ref
      rw [hLQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact (Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_transpose S).mpr hS)).eq_iff
  · intro hq0
    subst hq0
    refine ⟨inferInstance, ?_⟩
    have hBrange : LinearMap.range B.mulVecLin = ⊥ := by
      rw [LinearMap.range_eq_bot]
      ext x i
      simp [Matrix.mulVec, dotProduct]
    intro s_ref
    ext s
    rw [(hcoords s_ref).2]
    change s - s_ref ∈ LinearMap.range N.mulVecLin ↔ s = s_ref
    rw [hrange, hBrange, Submodule.mem_bot, sub_eq_zero]
  · intro hp0
    subst hp0
    refine ⟨inferInstance, hBi, ?_⟩
    apply LinearMap.range_eq_top.mp
    rw [← hrange, ← hker, LinearMap.ker_eq_top]
    ext x i
    exact Fin.elim0 i

end WantedExt.Biology.ReducedCoordinatesWanted
