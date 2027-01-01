/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Order.WithBotTop
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.RingTheory.Length
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import MathlibExt.CategoryTheory.Filtration.ModuleLength
public import MathlibExt.Algebra.Homology.TotalComplexSymmetryDownNat
public import MathlibExt.Algebra.Homology.SpectralSequence.LengthEuler
public import MathlibExt.Algebra.Homology.PartialTotalFiniteConvergence
public import MathlibExt.Algebra.Homology.FiniteLengthEuler

/-!
# Bounded bicomplex homology length Euler identities

The actual finite filtration on total homology counts its genuine graded
lengths. Finite second-page lengths earn finite total homology lengths through
the constructed spectral sequence, with no finite-length assumption on the
original complex terms.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u v

namespace HomologicalComplex₂

variable {R : Type u} [CommRing R] {H : ModuleCat.{v} R}

/-- The actual canonical map between consecutive integer filtration stages. -/
private def moduleCatFiltrationStep (F : CategoryTheory.Filtration H EInt) (p : ℕ) :
    F.obj (@WithBotTop.coe ℤ ((p : ℤ) - 1)) ⟶ F.obj ((p : ℤ) : EInt) :=
  F.moduleLengthStep p

private theorem moduleCatFiltrationStep_length (F : CategoryTheory.Filtration H EInt)
    (p : ℕ) :
    Module.length R (F.obj ((p : ℤ) : EInt)) =
      Module.length R (F.obj (@WithBotTop.coe ℤ ((p : ℤ) - 1))) +
        Module.length R (cokernel (C := ModuleCat.{v} R) (moduleCatFiltrationStep F p)) :=
  F.moduleLengthStep_length p

private theorem moduleCatFiltration_length_eq (F : CategoryTheory.Filtration H EInt) (n : ℕ)
    (hzero : IsZero (F.obj ((-1 : ℤ) : EInt)))
    (hexhaustive : IsIso (F.ι.app ((n : ℤ) : EInt))) :
    Module.length R H = ∑ p ∈ Finset.range (n + 1), Module.length R
      (cokernel (C := ModuleCat.{v} R) (moduleCatFiltrationStep F p)) :=
  F.moduleLength_eq_sum_cokernels n hzero hexhaustive

private theorem page_length_ne_top_of_secondPage
    (E : CategoryTheory.SpectralSequence (ModuleCat.{v} R)
      (fun r : ℤ => ComplexShape.spectralSequenceNat ⟨-r, r - 1⟩) 1)
    (hE₂ : ∀ pq : ℕ × ℕ, Module.length R ((E.page 2 (by omega)).X pq) ≠ ⊤)
    (t : ℕ) (pq : ℕ × ℕ) :
    Module.length R ((E.page ((t : ℤ) + 2) (by omega)).X pq) ≠ ⊤ := by
  induction t with
  | zero => exact hE₂ pq
  | succ t ih =>
    let e : (E.page ((t : ℤ) + 2) (by omega)).homology pq ≅
        (E.page (((t + 1 : ℕ) : ℤ) + 2) (by omega)).X pq :=
      E.iso ((t : ℤ) + 2) (((t : ℤ) + 2) + 1) pq rfl (by omega) ≪≫
        E.pageXIsoOfEq pq (((t : ℤ) + 2) + 1) (((t + 1 : ℕ) : ℤ) + 2)
          (by omega) (by omega)
    rw [← e.toLinearEquiv.length_eq]
    exact ((E.page ((t : ℤ) + 2) (by omega)).sc pq).moduleCat_homology_length_ne_top ih

variable (K : HomologicalComplex₂ (ModuleCat.{v} R)
  (ComplexShape.down ℕ) (ComplexShape.down ℕ))

local notation "S" => K.partialTotalSpectralObject.spectralSequence
  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The canonical cokernel of a filtration step is its actual associated graded object. -/
private def moduleCatFiltrationGradedIso (p q : ℕ) :
    (cokernel (C := ModuleCat.{v} R)
      (moduleCatFiltrationStep (K.partialTotalHomologyFiltration (p + q)) p)) ≅
      K.partialTotalHomologyGradedPiece (p + q) p := by
  let F := K.partialTotalHomologyFiltration (p + q)
  have hprev : WithBotTop.coe ((p : ℤ) - 1 : ℤ) = partialTotalHomologyPreviousIndex p :=
    (partialTotalHomologyPreviousIndex_eq_sub p).symm
  let eprev := F.diagram.mapIso (eqToIso hprev)
  exact cokernel.mapIso (moduleCatFiltrationStep F p)
    (K.partialTotalHomologyFiltrationAdjacentHom (p + q) p) eprev (Iso.refl _) (by
      let left : WithBotTop.coe ((p : ℤ) - 1 : ℤ) ⟶ ((p : ℤ) : EInt) :=
        homOfLE (WithBotTop.coe_monotone (show (p : ℤ) - 1 ≤ p by omega))
      let right : partialTotalHomologyPreviousIndex p ⟶ ((p : ℤ) : EInt) :=
        homOfLE (partialTotalHomologyPreviousIndex_le p)
      have hleft : moduleCatFiltrationStep F p = F.diagram.map left := rfl
      have hright : K.partialTotalHomologyFiltrationAdjacentHom (p + q) p =
          F.diagram.map right := rfl
      have hchart : eprev.hom = F.diagram.map (eqToHom hprev) := rfl
      rw [hleft, hright, hchart, Iso.refl_hom, Category.comp_id]
      exact (F.diagram.congr_map (Subsingleton.elim left (eqToHom hprev ≫ right))).trans
        (F.diagram.map_comp (eqToHom hprev) right))

private theorem moduleCatFiltrationGraded_length (n p : ℕ) (hp : p ≤ n) :
    Module.length R (cokernel (C := ModuleCat.{v} R)
      (moduleCatFiltrationStep (K.partialTotalHomologyFiltration n) p)) =
      Module.length R (((S).page
        ((n : ℤ) + 2) (by omega)).X (p, n - p)) := by
  have hdegree : p + (n - p) = n := Nat.add_sub_of_le hp
  have hchange := congrArg (fun k : ℕ => Module.length R
    (cokernel (C := ModuleCat.{v} R)
      (moduleCatFiltrationStep (K.partialTotalHomologyFiltration k) p))) hdegree
  have hgraded := (moduleCatFiltrationGradedIso K p (n - p)).toLinearEquiv.length_eq
  exact hchange.symm.trans (hgraded.trans
    (K.partialTotalStablePageHomologyGradedIso ((n : ℤ) + 2) (by omega)
      p (n - p) (by omega) (by omega)).toLinearEquiv.length_eq.symm)

/-- The actual finite filtration decomposes total homology length, including infinite lengths. -/
theorem horizontalTotalHomology_length_eq_stablePage (n : ℕ) :
    Module.length R ((K.total (ComplexShape.down ℕ)).homology n) =
      ∑ p ∈ Finset.range (n + 1), Module.length R
        (((S).page ((n : ℤ) + 2)).X (p, n - p)) := by
  let F := K.partialTotalHomologyFiltration n
  have h := moduleCatFiltration_length_eq F n
    (K.isZero_partialTotalHomologyFiltration_obj_of_neg n (-1) (by omega))
    (K.partialTotalHomologyFiltration_exhaustive_at_degree n)
  exact h.trans (Finset.sum_congr rfl (fun p hp =>
    moduleCatFiltrationGraded_length K n p (Nat.le_of_lt_succ (Finset.mem_range.mp hp))))

/-- Finite actual E2 lengths earn finite total homology and its genuine finite filtration length. -/
theorem horizontalTotalHomology_length_of_secondPage
    (hE₂ : ∀ p q : ℕ, Module.length R
      (((S).page 2).X (p, q)) ≠ ⊤) (n : ℕ) :
    Module.length R ((K.total (ComplexShape.down ℕ)).homology n) ≠ ⊤ ∧
    Module.length R ((K.total (ComplexShape.down ℕ)).homology n) =
      ∑ p ∈ Finset.range (n + 1), Module.length R
        (((S).page ((n : ℤ) + 2)).X (p, n - p)) ∧
    (Module.length R ((K.total (ComplexShape.down ℕ)).homology n)).toNat =
      ∑ p ∈ Finset.range (n + 1), (Module.length R
        (((S).page ((n : ℤ) + 2)).X (p, n - p))).toNat := by
  have hEq := horizontalTotalHomology_length_eq_stablePage K n
  have hfin (p : ℕ) (_ : p ∈ Finset.range (n + 1)) :
      Module.length R
        (((S).page ((n : ℤ) + 2)).X (p, n - p)) ≠ ⊤ :=
    page_length_ne_top_of_secondPage (S)
      (fun pq => hE₂ pq.1 pq.2) n (p, n - p)
  refine ⟨?_, hEq, ?_⟩
  · rw [hEq]
    exact ENat.sum_ne_top.mpr hfin
  · rw [hEq, ENat.toNat_sum hfin]

/-- A zero original term gives a zero actual second-page object at the same bidegree. -/
theorem horizontalSecondPage_isZero_of_term_isZero (p q : ℕ)
    (h : IsZero ((K.X p).X q)) :
    IsZero (((S).page 2).X (p, q)) := by
  have hv : IsZero ((K.X p).homology q) :=
    ShortComplex.isZero_homology_of_isZero_X₂ ((K.X p).sc q) h
  have hx : IsZero ((K.verticalHomologyComplexOfShapes q).X p) := hv
  have hh : IsZero ((K.verticalHomologyComplexOfShapes q).homology p) :=
    ShortComplex.isZero_homology_of_isZero_X₂ ((K.verticalHomologyComplexOfShapes q).sc p) hx
  exact hh.of_iso (K.partialTotalSecondPageVerticalHorizontalHomologyIso p q)

/-- Real term bounds earn zero total homology beyond the sum of the two degree bounds. -/
theorem horizontalTotalHomology_isZero_of_bounded (m n : ℕ)
    (hbound : ∀ p q : ℕ, m < p ∨ n < q → IsZero ((K.X p).X q))
    (j : ℕ) (hj : m + n < j) : IsZero ((K.total (ComplexShape.down ℕ)).homology j) := by
  have hlen : Module.length R ((K.total (ComplexShape.down ℕ)).homology j) = 0 := by
    rw [horizontalTotalHomology_length_eq_stablePage K j]
    apply Finset.sum_eq_zero
    intro p hp
    have hpj : p ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
    have hzero := horizontalSecondPage_isZero_of_term_isZero K p (j - p)
      (hbound p (j - p) (by omega))
    have hlate := K.isZero_partialTotalPage_add_two_of_isZero_secondPage p (j - p) j hzero
    exact Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hlate)
  exact ModuleCat.isZero_iff_subsingleton.mpr (Module.length_eq_zero_iff.mp hlen)

private theorem bounded_secondPage_length_ne_top (m n : ℕ)
    (hbound : ∀ p q : ℕ, m < p ∨ n < q → IsZero ((K.X p).X q))
    (hlen : ∀ p ≤ m, ∀ q ≤ n,
      Module.length R ((K.verticalHomologyComplexOfShapes q).homology p) ≠ ⊤)
    (p q : ℕ) :
    Module.length R (((S).page 2).X (p, q)) ≠ ⊤ := by
  by_cases hpq : p ≤ m ∧ q ≤ n
  · rw [(K.partialTotalSecondPageVerticalHorizontalHomologyIso p q).toLinearEquiv.length_eq]
    exact hlen p hpq.1 q hpq.2
  · have hz := horizontalSecondPage_isZero_of_term_isZero K p q
      (hbound p q (by omega))
    rw [Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hz)]
    exact ENat.zero_ne_top

/-- Actual bounded terms and finite iterated homology earn finite total-homology data. -/
def boundedBicomplexFiniteLengthHomologyData (m n : ℕ)
    (hbound : ∀ p q : ℕ, m < p ∨ n < q → IsZero ((K.X p).X q))
    (hlen : ∀ p ≤ m, ∀ q ≤ n,
      Module.length R ((K.verticalHomologyComplexOfShapes q).homology p) ≠ ⊤) :
    HomologicalComplex.FiniteLengthHomologyData R (K.total (ComplexShape.down ℕ)) where
  cutoff := m + n + 1
  length_ne_top j _ := by
    exact (horizontalTotalHomology_length_of_secondPage K
      (bounded_secondPage_length_ne_top K m n hbound hlen) j).1
  vanishes j hj := horizontalTotalHomology_isZero_of_bounded K m n hbound j (by omega)

/-- Every sufficiently late actual page gives the finite-filtration length in a fixed degree. -/
theorem horizontalTotalHomology_length_eq_latePage (j : ℕ) (r : ℤ)
    (hr : (j : ℤ) + 2 ≤ r) :
    Module.length R ((K.total (ComplexShape.down ℕ)).homology j) =
      ∑ p ∈ Finset.range (j + 1), Module.length R
        (((S).page r (by omega)).X (p, j - p)) := by
  apply (horizontalTotalHomology_length_eq_stablePage K j).trans
  apply Finset.sum_congr rfl
  intro p hp
  have hpj : p ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
  exact (K.partialTotalStablePageHomologyGradedIso ((j : ℤ) + 2) (by omega)
    p (j - p) (by omega) (by omega)).toLinearEquiv.length_eq.trans
      (K.partialTotalStablePageHomologyGradedIso r (by omega)
        p (j - p) (by omega) (by omega)).toLinearEquiv.length_eq.symm

private theorem sum_diagonals_eq_rectangle (m n : ℕ) (f : ℕ × ℕ → ℤ)
    (hzero : ∀ p q, m < p ∨ n < q → f (p, q) = 0) :
    (∑ j ∈ Finset.range (m + n + 1), ∑ p ∈ Finset.range (j + 1), f (p, j - p)) =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (n + 1), f (p, q) := by
  let triangle := (Finset.range (m + n + 1)).biUnion Finset.HasAntidiagonal.antidiagonal
  let rectangle := Finset.range (m + 1) ×ˢ Finset.range (n + 1)
  have hdis : Set.PairwiseDisjoint {i : ℕ | i ∈ Finset.range (m + n + 1)}
      (Finset.HasAntidiagonal.antidiagonal : ℕ → Finset (ℕ × ℕ)) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro pq hi hj
    exact hij ((Finset.HasAntidiagonal.mem_antidiagonal.mp hi).symm.trans
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hj))
  have hsub : rectangle ⊆ triangle := by
    intro pq hpq
    simp only [rectangle, Finset.mem_product, Finset.mem_range] at hpq
    apply Finset.mem_biUnion.mpr
    exact ⟨pq.1 + pq.2, Finset.mem_range.mpr (by omega),
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
  have hsmall : (∑ pq ∈ rectangle, f pq) = ∑ pq ∈ triangle, f pq := by
    apply Finset.sum_subset hsub
    intro pq _ hpq
    simp only [rectangle, Finset.mem_product, Finset.mem_range] at hpq
    exact hzero pq.1 pq.2 (by omega)
  calc
    (∑ j ∈ Finset.range (m + n + 1), ∑ p ∈ Finset.range (j + 1), f (p, j - p)) =
        ∑ j ∈ Finset.range (m + n + 1), ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal j, f pq :=
      Finset.sum_congr rfl (fun j _ =>
        (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk f j).symm)
    _ = ∑ pq ∈ triangle, f pq := (Finset.sum_biUnion hdis).symm
    _ = ∑ pq ∈ rectangle, f pq := hsmall.symm
    _ = _ := Finset.sum_product _ _ _

/-- Actual bounded total homology has the same Euler sum as the genuine finite E2 page. -/
theorem boundedBicomplex_euler_eq_secondPage (m n : ℕ)
    (hbound : ∀ p q : ℕ, m < p ∨ n < q → IsZero ((K.X p).X q))
    (hlen : ∀ p ≤ m, ∀ q ≤ n,
      Module.length R ((K.verticalHomologyComplexOfShapes q).homology p) ≠ ⊤) :
    HomologicalComplex.finiteLengthEulerCharacteristic R
      (boundedBicomplexFiniteLengthHomologyData K m n hbound hlen) =
      (S).lengthEuler 2 (by omega) m n := by
  let E := S
  let T := m + n
  let f (pq : ℕ × ℕ) : ℤ := (-1 : ℤ) ^ (pq.1 + pq.2) *
    (Module.length R ((E.page ((T : ℤ) + 2) (by omega)).X pq)).toNat
  have hE₂ := bounded_secondPage_length_ne_top K m n hbound hlen
  have hz₂ (p q : ℕ) (hpq : m < p ∨ n < q) : IsZero ((E.page 2 (by omega)).X (p, q)) :=
    horizontalSecondPage_isZero_of_term_isZero K p q (hbound p q hpq)
  have hfzero (p q : ℕ) (hpq : m < p ∨ n < q) : f (p, q) = 0 := by
    have hz := K.isZero_partialTotalPage_add_two_of_isZero_secondPage p q T (hz₂ p q hpq)
    have hzlen : Module.length R ((E.page ((T : ℤ) + 2) (by omega)).X (p, q)) = 0 :=
      Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hz)
    dsimp only [f]
    rw [hzlen]
    simp
  have hLen (j : ℕ) (hj : j ∈ Finset.range (T + 1)) :
      (Module.length R ((K.total (ComplexShape.down ℕ)).homology j)).toNat =
        ∑ p ∈ Finset.range (j + 1),
          (Module.length R ((E.page ((T : ℤ) + 2) (by omega)).X (p, j - p))).toNat := by
    have he := horizontalTotalHomology_length_eq_latePage K j ((T : ℤ) + 2) (by
      have hjT : j ≤ T := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      omega)
    have hfin (p : ℕ) (_ : p ∈ Finset.range (j + 1)) :
        Module.length R ((E.page ((T : ℤ) + 2) (by omega)).X (p, j - p)) ≠ ⊤ :=
      page_length_ne_top_of_secondPage E (fun pq => hE₂ pq.1 pq.2) T (p, j - p)
    exact (congrArg ENat.toNat he).trans (ENat.toNat_sum hfin)
  have hStep (j : ℕ) (hj : j ∈ Finset.range (T + 1)) :
      (-1 : ℤ) ^ j * (Module.length R ((K.total (ComplexShape.down ℕ)).homology j)).toNat =
        ∑ p ∈ Finset.range (j + 1), f (p, j - p) := by
    rw [hLen j hj, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only [f]
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hp))]
  have hPages := E.lengthEuler_from_secondPage m n
    (fun p _ q _ => hE₂ p q) hz₂ T
  change (∑ j ∈ Finset.range (T + 1), (-1 : ℤ) ^ j *
    (Module.length R ((K.total (ComplexShape.down ℕ)).homology j)).toNat) =
      E.lengthEuler 2 (by omega) m n
  exact (Finset.sum_congr rfl hStep).trans
    ((sum_diagonals_eq_rectangle m n f hfzero).trans hPages.2.2)

/-- The total homology Euler sum equals literal iterated vertical then horizontal homology. -/
theorem boundedBicomplex_euler_eq_iterated (m n : ℕ)
    (hbound : ∀ p q : ℕ, m < p ∨ n < q → IsZero ((K.X p).X q))
    (hlen : ∀ p ≤ m, ∀ q ≤ n,
      Module.length R ((K.verticalHomologyComplexOfShapes q).homology p) ≠ ⊤) :
    HomologicalComplex.finiteLengthEulerCharacteristic R
      (boundedBicomplexFiniteLengthHomologyData K m n hbound hlen) =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ (p + q) *
        (Module.length R ((K.verticalHomologyComplexOfShapes q).homology p)).toNat := by
  apply (boundedBicomplex_euler_eq_secondPage K m n hbound hlen).trans
  unfold CategoryTheory.SpectralSequence.lengthEuler
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [(K.partialTotalSecondPageVerticalHorizontalHomologyIso p q).toLinearEquiv.length_eq]

/-- Horizontal-first iterated homology earns actual total finiteness through canonical symmetry. -/
def boundedBicomplexFiniteLengthHomologyDataHorizontalFirst (m n : ℕ)
    (hbound : ∀ p q : ℕ, m < p ∨ n < q → IsZero ((K.X p).X q))
    (hlen : ∀ p ≤ m, ∀ q ≤ n,
      Module.length R ((K.flip.verticalHomologyComplexOfShapes p).homology q) ≠ ⊤) :
    HomologicalComplex.FiniteLengthHomologyData R (K.total (ComplexShape.down ℕ)) :=
  (boundedBicomplexFiniteLengthHomologyData K.flip n m
    (fun q p h => by simpa only [flip_X_X] using hbound p q (Or.comm.mp h))
    (fun q hq p hp => hlen p hp q hq)).mapIso R (K.totalFlipIso (ComplexShape.down ℕ))

/-- Canonical total symmetry gives Euler equality for horizontal then vertical homology. -/
theorem boundedBicomplex_euler_eq_horizontalFirst (m n : ℕ)
    (hbound : ∀ p q : ℕ, m < p ∨ n < q → IsZero ((K.X p).X q))
    (hlen : ∀ p ≤ m, ∀ q ≤ n,
      Module.length R ((K.flip.verticalHomologyComplexOfShapes p).homology q) ≠ ⊤) :
    HomologicalComplex.finiteLengthEulerCharacteristic R
      (boundedBicomplexFiniteLengthHomologyDataHorizontalFirst K m n hbound hlen) =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ (p + q) *
        (Module.length R ((K.flip.verticalHomologyComplexOfShapes p).homology q)).toNat := by
  let hb : ∀ q p : ℕ, n < q ∨ m < p → IsZero ((K.flip.X q).X p) :=
    fun q p h => by simpa only [flip_X_X] using hbound p q (Or.comm.mp h)
  let hf : ∀ q ≤ n, ∀ p ≤ m,
      Module.length R ((K.flip.verticalHomologyComplexOfShapes p).homology q) ≠ ⊤ :=
    fun q hq p hp => hlen p hp q hq
  let hflip := boundedBicomplexFiniteLengthHomologyData K.flip n m hb hf
  have ht := HomologicalComplex.finiteLengthEulerCharacteristic_mapIso R hflip
    (K.totalFlipIso (ComplexShape.down ℕ))
  apply ht.symm.trans
  apply (boundedBicomplex_euler_eq_iterated K.flip n m hb hf).trans
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [Nat.add_comm]

end HomologicalComplex₂
