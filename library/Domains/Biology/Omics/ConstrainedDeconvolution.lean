/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Constrained least-squares deconvolution with an uncharacterized remainder

A sample's expression `m` on `G` signature genes is deconvolved against a nonnegative signature
matrix `S` of `C` cell types by least squares, `‖S F - m‖₂²`, over the cell type fractions
`F` that are nonnegative and sum to at most one. The slack `1 - ∑ c, F c` is the estimated
fraction of uncharacterized cells. The constraint set is a nonempty compact convex set and the
objective is a convex quadratic, so an estimate exists, and it is unique when `S` has full column
rank. Dividing each fraction by the mRNA content of its cell type and rescaling to the same total
keeps the uncharacterized fraction and turns the ratios between modelled types into ratios of
mRNA fractions divided by ratios of mRNA contents.

## Main definitions and results

* `IsDeconvolutionEstimate`: `F` minimizes `‖S F - m‖₂²` over the fractions that are nonnegative
  and sum to at most one, for a nonnegative signature matrix `S`.
* `isDeconvolutionEstimate_spec`: existence of an estimate and its uniqueness under full column
  rank, the remainder `∑ c, F c ∈ [0, 1]`, and the mRNA-content correction.

## References

* F. Finotello, C. Mayer, C. Plattner et al., "Molecular and pharmacological modulators of the
  tumor immune contexture revealed by deconvolution of RNA-seq data", *Genome Medicine* 11 (2019),
  34, Methods, "Deconvolution". https://doi.org/10.1186/s13073-019-0638-6
-/

namespace Domains.Biology.Omics.ConstrainedDeconvolution

open Matrix

variable {G C : ℕ}

/-- **Constrained least-squares deconvolution with an uncharacterized remainder** (Finotello et
al. 2019, Methods, "Deconvolution"). Let `S` be a `G × C` signature matrix with nonnegative
entries, of `C` cell types over the `G` signature genes present in a sample, and let `m` be the
sample's expression on those genes. The deconvolution estimate is any solution `F` of

`F ∈ argmin_{F ∈ Δ} ‖S F - m‖₂²`, where `‖S F - m‖₂² = ∑ g, ((S *ᵥ F) g - m g) ^ 2` and
`Δ = {F | (∀ c, 0 ≤ F c) ∧ ∑ c, F c ≤ 1}`.

`IsDeconvolutionEstimate S m F` states that the entries of `S` are nonnegative, that `F ∈ Δ` and
that `F` minimizes `‖S F - m‖₂²` over `Δ`. An estimate exists, and it is unique when `S` has full
column rank `C`; `∑ c, F c ∈ [0, 1]` is the fraction of the signal explained by the modelled cell
types and `1 - ∑ c, F c` the estimated fraction of uncharacterized cells; and the mRNA-content
correction keeps that fraction (`isDeconvolutionEstimate_spec`). -/
@[expose] public def IsDeconvolutionEstimate (S : Matrix (Fin G) (Fin C) ℝ) (m : Fin G → ℝ)
    (F : Fin C → ℝ) : Prop :=
  (∀ g c, 0 ≤ S g c) ∧ (∀ c, 0 ≤ F c) ∧ ∑ c, F c ≤ 1 ∧
    ∀ F' : Fin C → ℝ, (∀ c, 0 ≤ F' c) → ∑ c, F' c ≤ 1 →
      ∑ g, ((S *ᵥ F) g - m g) ^ 2 ≤ ∑ g, ((S *ᵥ F') g - m g) ^ 2

/-- The Jensen gap of the least-squares objective: for weights `a + b = 1`, it is `a * b` times
the squared length of `S *ᵥ (x - y)`. -/
private lemma jensen_gap (S : Matrix (Fin G) (Fin C) ℝ) (m : Fin G → ℝ) (x y : Fin C → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    a * ∑ g, ((S *ᵥ x) g - m g) ^ 2 + b * ∑ g, ((S *ᵥ y) g - m g) ^ 2 -
        ∑ g, ((S *ᵥ (a • x + b • y)) g - m g) ^ 2 =
      a * b * ∑ g, ((S *ᵥ (x - y)) g) ^ 2 := by
  obtain rfl : b = 1 - a := by linarith
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, mulVec_add,
    mulVec_smul, mulVec_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun g _ ↦ by ring

/-- **Existence, uniqueness, remainder and mRNA-content correction of constrained least-squares
deconvolution.** For the estimate and the correction of Finotello et al. 2019 (Methods,
"Deconvolution"), let `S` be a `G × C` signature matrix with nonnegative entries and `m` a
sample's expression on the `G` genes, let
`Δ = {F | (∀ c, 0 ≤ F c) ∧ ∑ c, F c ≤ 1}` and `‖S F - m‖₂² = ∑ g, ((S *ᵥ F) g - m g) ^ 2`, and
call `F̂` an estimate when `IsDeconvolutionEstimate S m F̂`. Then:

1. *Existence and uniqueness.* `Δ`, cut out by `C + 1` linear inequalities, is nonempty, compact
   and convex, and the quadratic objective `F ↦ ‖S F - m‖₂²` is convex, so an estimate exists. If
   `S` has full column rank, `S.rank = C`, the objective is strictly convex and the estimate is
   unique.
2. *Remainder.* For every estimate `F̂`, `f = ∑ c, F̂ c` lies in `[0, 1]`: it is the fraction of
   the signal explained by the modelled cell types, and `1 - f` is the estimated fraction of
   uncharacterized cells.
3. *mRNA-content correction.* Given mRNA contents `n c > 0`, set `F' c = F̂ c / n c` and, when
   `f' = ∑ c, F' c > 0`, `F'' c = F' c * f / f'`. Then `F'' c ≥ 0` and `∑ c, F'' c = f`, so the
   uncharacterized fraction `1 - f` is unchanged, and for any two types with `F̂ d > 0`,
   `F'' c / F'' d = (F̂ c / n c) / (F̂ d / n d)`: relative abundances among modelled types are
   mRNA-fraction ratios divided by mRNA-content ratios.

The source defines the estimate, the correction and the uncharacterized fraction
`1 - ∑ c, F'' c`; items 1 and 2 are standard facts of convex quadratic programming, and item 3 is
direct algebra. -/
public theorem isDeconvolutionEstimate_spec {S : Matrix (Fin G) (Fin C) ℝ}
    (hS : ∀ g c, 0 ≤ S g c) (m : Fin G → ℝ) :
    ({F : Fin C → ℝ | (∀ c, 0 ≤ F c) ∧ ∑ c, F c ≤ 1}.Nonempty ∧
        IsCompact {F : Fin C → ℝ | (∀ c, 0 ≤ F c) ∧ ∑ c, F c ≤ 1} ∧
        Convex ℝ {F : Fin C → ℝ | (∀ c, 0 ≤ F c) ∧ ∑ c, F c ≤ 1} ∧
        ConvexOn ℝ Set.univ fun F : Fin C → ℝ ↦ ∑ g, ((S *ᵥ F) g - m g) ^ 2) ∧
      (∃ F, IsDeconvolutionEstimate S m F) ∧
      (S.rank = C →
        (StrictConvexOn ℝ Set.univ fun F : Fin C → ℝ ↦ ∑ g, ((S *ᵥ F) g - m g) ^ 2) ∧
          ∀ F₁ F₂, IsDeconvolutionEstimate S m F₁ → IsDeconvolutionEstimate S m F₂ → F₁ = F₂) ∧
      ∀ F, IsDeconvolutionEstimate S m F →
        ∑ c, F c ∈ Set.Icc 0 1 ∧
          ∀ n F'' : Fin C → ℝ, (∀ c, 0 < n c) → 0 < ∑ c, F c / n c →
            (∀ c, F'' c = F c / n c * (∑ d, F d) / ∑ d, F d / n d) →
            (∀ c, 0 ≤ F'' c) ∧ ∑ c, F'' c = ∑ c, F c ∧
              ∀ c d, 0 < F d → F'' c / F'' d = (F c / n c) / (F d / n d) := by
  set Δ : Set (Fin C → ℝ) := {F | (∀ c, 0 ≤ F c) ∧ ∑ c, F c ≤ 1}
  set obj : (Fin C → ℝ) → ℝ := fun F ↦ ∑ g, ((S *ᵥ F) g - m g) ^ 2 with hobj
  have hne : Δ.Nonempty := ⟨0, fun _ ↦ le_rfl, by simp⟩
  have hconv : Convex ℝ Δ := by
    rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
    refine ⟨fun c ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx0 c)) (mul_nonneg hb (hy0 c))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      nlinarith
  have hcompact : IsCompact Δ := by
    refine (isCompact_Icc (a := (0 : Fin C → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · have hclosed : IsClosed {F : Fin C → ℝ | ∀ c, 0 ≤ F c} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun c ↦ isClosed_le continuous_const (continuous_apply c)
      exact hclosed.inter
        (isClosed_le (continuous_finsetSum _ fun c _ ↦ continuous_apply c) continuous_const)
    · rintro F ⟨hF0, hF1⟩
      exact ⟨hF0, fun c ↦ (Finset.single_le_sum (fun d _ ↦ hF0 d) (Finset.mem_univ c)).trans hF1⟩
  have hconvex : ConvexOn ℝ Set.univ obj := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := jensen_gap S m x y hab
    simp only [hobj, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb)
      (Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) ↦ sq_nonneg ((S *ᵥ (x - y)) g))]
  have hest : ∀ F, IsDeconvolutionEstimate S m F ↔ F ∈ Δ ∧ IsMinOn obj Δ F := by
    intro F
    refine ⟨fun ⟨_, h0, h1, hmin⟩ ↦ ⟨⟨h0, h1⟩, fun F' hF' ↦ hmin F' hF'.1 hF'.2⟩,
      fun ⟨⟨h0, h1⟩, hmin⟩ ↦ ⟨hS, h0, h1, fun F' h0' h1' ↦ hmin ⟨h0', h1'⟩⟩⟩
  refine ⟨⟨hne, hcompact, hconv, hconvex⟩, ?_, fun hrank ↦ ?_, fun F hF ↦ ?_⟩
  · obtain ⟨F, hF, hmin⟩ := hcompact.exists_isMinOn hne (f := obj)
      (Continuous.continuousOn (by simp only [hobj]; fun_prop))
    exact ⟨F, (hest F).2 ⟨hF, hmin⟩⟩
  · have hinj : Function.Injective S.mulVec := by
      have h := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
      rw [Matrix.finrank_range_mulVecLin, hrank, Module.finrank_fin_fun] at h
      have hker : LinearMap.ker S.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      exact LinearMap.ker_eq_bot.mp hker
    have hstrict : StrictConvexOn ℝ Set.univ obj := by
      refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
      have h := jensen_gap S m x y hab
      have hpos : 0 < ∑ g, ((S *ᵥ (x - y)) g) ^ 2 := by
        obtain ⟨g, hg⟩ : ∃ g, (S *ᵥ (x - y)) g ≠ 0 := by
          by_contra! hzero
          exact hxy (sub_eq_zero.mp (hinj (by rw [mulVec_zero]; exact funext hzero)))
        exact Finset.sum_pos' (fun g _ ↦ sq_nonneg _) ⟨g, Finset.mem_univ g, by positivity⟩
      simp only [hobj, smul_eq_mul]
      nlinarith [mul_pos (mul_pos ha hb) hpos]
    refine ⟨hstrict, fun F₁ F₂ h₁ h₂ ↦ ?_⟩
    obtain ⟨hF₁, hmin₁⟩ := (hest F₁).1 h₁
    obtain ⟨hF₂, hmin₂⟩ := (hest F₂).1 h₂
    exact (hstrict.subset (Set.subset_univ Δ) hconv).eq_of_isMinOn hmin₁ hmin₂ hF₁ hF₂
  · obtain ⟨-, h0, h1, -⟩ := hF
    refine ⟨⟨Finset.sum_nonneg fun c _ ↦ h0 c, h1⟩, fun n F'' hn hf' hF'' ↦ ?_⟩
    have hf : 0 ≤ ∑ c, F c := Finset.sum_nonneg fun c _ ↦ h0 c
    refine ⟨fun c ↦ ?_, ?_, fun c d hd ↦ ?_⟩
    · rw [hF'']
      exact div_nonneg (mul_nonneg (div_nonneg (h0 c) (hn c).le) hf) hf'.le
    · simp_rw [hF'']
      rw [← Finset.sum_div, ← Finset.sum_mul]
      field_simp
    · have hfpos : 0 < ∑ c, F c :=
        lt_of_lt_of_le hd (Finset.single_le_sum (fun c _ ↦ h0 c) (Finset.mem_univ d))
      rw [hF'', hF'', div_div_div_cancel_right₀ hf'.ne', mul_div_mul_right _ _ hfpos.ne']

end Domains.Biology.Omics.ConstrainedDeconvolution
