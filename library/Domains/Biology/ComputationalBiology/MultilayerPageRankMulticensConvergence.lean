/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.MultilayerPageRank
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Convergence of MultiCens centralities

This module proves `WantedExt.Biology.MultilayerPageRankWanted.multicens_convergence`.
-/

@[expose] public section

namespace WantedExt.Biology.MultilayerPageRankWanted

open scoped Topology Matrix ENNReal

section Helpers

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma powers_nonneg (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ k i j, 0 ≤ (B ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (ih i a) (hB a j)

private lemma powers_le (B M : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (hM : ∀ i j, 0 ≤ M i j) (hle : ∀ i j, B i j ≤ M i j) :
    ∀ k i j, (B ^ k) i j ≤ (M ^ k) i j := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro i j
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.sum_le_sum fun a _ =>
      mul_le_mul (ih i a) (hle a j) (hB a j) (powers_nonneg M hM k i a)

private lemma op_norm_le (B M : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (hM : ∀ i j, 0 ≤ M i j) (hle : ∀ i j, B i j ≤ M i j) : ‖B‖ ≤ ‖M‖ := by
  change (‖B‖₊ : ℝ) ≤ (‖M‖₊ : ℝ)
  apply NNReal.coe_le_coe.mpr
  simp only [Matrix.linfty_opNNNorm_def]
  apply Finset.sup_mono_fun
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply NNReal.coe_le_coe.mp
  change ‖B i j‖ ≤ ‖M i j‖
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hB i j), abs_of_nonneg (hM i j)]
    using hle i j

private lemma radius_real_le (M : Matrix ι ι ℝ) (hρ : matrixSpectralRadius M ≤ 1) :
    gelfandRadius M ≤ 1 := by
  have heq : gelfandRadius M = gelfandRadius (M.map (algebraMap ℝ ℂ)) := by
    apply gelfandRadius_eq_of_norm_pow_eq
    intro k
    rw [← Matrix.map_pow]
    change (‖M ^ k‖₊ : ℝ) = (‖(M ^ k).map (algebraMap ℝ ℂ)‖₊ : ℝ)
    congr 1
    simp only [Matrix.linfty_opNNNorm_def, Matrix.map_apply]
    simp
  rw [heq]
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp
  simpa only [matrixSpectralRadius, spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.ofReal_one] using hρ

private lemma summable_damped_powers (B M : Matrix ι ι ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hM : ∀ i j, 0 ≤ M i j)
    (hle : ∀ i j, B i j ≤ M i j) (hρ : matrixSpectralRadius M ≤ 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Summable (fun k : ℕ => (p • B) ^ k) := by
  have hrad : gelfandRadius B ≤ 1 := by
    refine le_trans (gelfandRadius_le_of_norm_pow_le (a := B) (b := M) 1 ?_)
      (radius_real_le M hρ)
    intro k
    simpa only [one_mul] using op_norm_le (B ^ k) (M ^ k)
      (powers_nonneg B hB k) (powers_nonneg M hM k) (powers_le B M hB hM hle k)
  have hlt : gelfandRadius (p • B) < 1 := by
    rw [gelfandRadius_smul, Real.norm_eq_abs, abs_of_nonneg hp0]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrad hp0) (by simpa using hp1)
  obtain ⟨r, hr, hr1⟩ := exists_between hlt
  obtain ⟨D, _, hD⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (p • B) hr
  have hs := (summable_geometric_of_lt_one ((gelfandRadius_nonneg _).trans hr.le) hr1).mul_left D
  exact hs.of_norm_bounded hD

private lemma affine_convergence (T : Matrix ι ι ℝ)
    (hT : Summable (fun k : ℕ => T ^ k)) (c : ι → ℝ) :
    ∃! x : ι → ℝ, (x = T *ᵥ x + c) ∧
      ∀ y0 : ι → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => T *ᵥ y + c)^[k] y0) Filter.atTop (𝓝 x) := by
  let S := ∑' k : ℕ, T ^ k
  have hS : S = T * S + 1 := by
    have h := hT.one_sub_mul_tsum_pow
    change (1 - T) * S = 1 at h
    rw [sub_mul, one_mul] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  let x := S *ᵥ c
  have hx : x = T *ᵥ x + c := by
    change S *ᵥ c = T *ᵥ (S *ᵥ c) + c
    conv_lhs => rw [hS]
    simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.one_mulVec]
  have hlim (y : ι → ℝ) : Filter.Tendsto
      (fun k : ℕ => (fun z => T *ᵥ z + c)^[k] y) Filter.atTop (𝓝 x) := by
    have herr : ∀ k : ℕ, (fun z => T *ᵥ z + c)^[k] y = T ^ k *ᵥ (y - x) + x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Matrix.mulVec_add]
        rw [Matrix.mulVec_mulVec, ← pow_succ']
        rw [add_assoc, ← hx]
    have hc : Continuous (fun B : Matrix ι ι ℝ => B *ᵥ (y - x)) := by
      unfold Matrix.mulVec dotProduct
      fun_prop
    have hz := (hc.tendsto 0).comp hT.tendsto_atTop_zero
    simpa only [Function.comp_apply, herr, Matrix.zero_mulVec, zero_add] using hz.add_const x
  refine ⟨x, ⟨hx, hlim⟩, ?_⟩
  intro z hz
  have hi : ∀ k : ℕ, (fun y => T *ᵥ y + c)^[k] z = z := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, ← hz.1]
  exact tendsto_nhds_unique (by simpa only [hi] using hlim z) tendsto_const_nhds |>.symm

private lemma damped_affine_convergence [Nonempty ι] (B M : Matrix ι ι ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hM : ∀ i j, 0 ≤ M i j)
    (hle : ∀ i j, B i j ≤ M i j) (hρ : matrixSpectralRadius M ≤ 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (c : ι → ℝ) :
    ∃! x : ι → ℝ, (x = p • (B *ᵥ x) + c) ∧
      ∀ y0 : ι → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • (B *ᵥ y) + c)^[k] y0) Filter.atTop (𝓝 x) := by
  simpa only [Matrix.smul_mulVec] using
    affine_convergence (p • B) (summable_damped_powers B M hB hM hle hρ p hp0 hp1) c

end Helpers

/-- **Convergence of the MultiCens multilayer centralities.** On a multilayer
network with `L` layers over `n` genes (`N = n * L` gene-tissue nodes, indexed
here by `Fin n × Fin L`), let the supra-adjacency matrix split as `M = A + C`
with `A` block-diagonal (within-layer edges) and `C` having zero diagonal
blocks (between-layer edges), entrywise nonnegative, with `ρ(M) ≤ 1`. For
damping `0 ≤ p < 1`, each of the seven fixed-point equations below — versatility
`x`, local centrality `l`, per-layer local centrality `lᵢ`, global centrality `g`
(given `l`), layer-specific centrality `gᵢ` (given `lᵢ`), local-set centrality
`s` and query-set centrality `q` (given `s`) — has a unique solution, and its
defining iteration `y ↦ p * B * y + c` converges to that solution from any
starting vector.

The hypotheses `0 < n` and `0 < L` (nonempty gene set and tissue set) and the
block structure of `A` and `C` are the page's setup, made explicit. The source's
Theorem 1 asserts convergence of the centralities of Eqs 5-10 for an undirected
network, and its proof takes `A + C` to be row stochastic; the hypothesis
`ρ(M) ≤ 1`, the versatility equation and uniqueness make this statement a more
general form of it.

Source: T. Kumar, R. Sethuraman, S. Mitra, B. Ravindran, M. Narayanan,
"MultiCens: Multilayer network centrality measures to uncover molecular
mediators of tissue-tissue communication", PLoS Computational Biology (2023),
Methods Eqs. 1-10, Lemmas 1-4 and Theorem 1 (convergence),
https://doi.org/10.1371/journal.pcbi.1011022. -/
public theorem multicens_convergence
    (n L : ℕ) (hn : 0 < n) (hL : 0 < L)
    (A C : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ)
    (hA_nonneg : ∀ x y, 0 ≤ A x y)
    (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hA_block : ∀ x y, x.2 ≠ y.2 → A x y = 0)
    (hC_block : ∀ x y, x.2 = y.2 → C x y = 0)
    (hρ : matrixSpectralRadius (A + C) ≤ 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (∃! x : Fin n × Fin L → ℝ,
      (x = p • ((A + C) *ᵥ x) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((A + C) *ᵥ y) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)^[k] y0)
        Filter.atTop (𝓝 x))) ∧
    (∃! l : Fin n × Fin L → ℝ,
      (l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • (A *ᵥ y) +
          ((1 - p) / (n : ℝ)) • allOnesVec n L)^[k] y0)
        Filter.atTop (𝓝 l))) ∧
    (∀ i : Fin L, ∃! li : Fin n × Fin L → ℝ,
      (li = p • ((colBlockZero n L A i) *ᵥ li) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((colBlockZero n L A i) *ᵥ y) +
          ((1 - p) / (n : ℝ)) • layerIndicator n L i)^[k] y0)
        Filter.atTop (𝓝 li))) ∧
    (∀ l : Fin n × Fin L → ℝ,
      l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L →
      ∃! g : Fin n × Fin L → ℝ,
        (g = p • (((A + C) *ᵥ g) + (C *ᵥ l)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ l)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)^[k] y0)
          Filter.atTop (𝓝 g))) ∧
    (∀ (i : Fin L) (li : Fin n × Fin L → ℝ),
      li = p • ((colBlockZero n L A i) *ᵥ li) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i →
      ∃! gi : Fin n × Fin L → ℝ,
        (gi = p • (((A + C) *ᵥ gi) + (C *ᵥ li)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ li)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i)^[k] y0)
          Filter.atTop (𝓝 gi))) ∧
    (∀ (i : Fin L) (Q : Finset (Fin n)), ∃! s : Fin n × Fin L → ℝ,
      (s = p • ((colBlockZero n L A i) *ᵥ s) +
        ((1 - p) / (n : ℝ)) • queryIndicator n L i Q) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((colBlockZero n L A i) *ᵥ y) +
          ((1 - p) / (n : ℝ)) • queryIndicator n L i Q)^[k] y0)
        Filter.atTop (𝓝 s))) ∧
    (∀ (i : Fin L) (Q : Finset (Fin n)) (s : Fin n × Fin L → ℝ),
      s = p • ((colBlockZero n L A i) *ᵥ s) +
        ((1 - p) / (n : ℝ)) • queryIndicator n L i Q →
      ∃! q : Fin n × Fin L → ℝ,
        (q = p • (((A + C) *ᵥ q) + (C *ᵥ s)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ s)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q)^[k] y0)
          Filter.atTop (𝓝 q)))
    := by
  have : Nonempty (Fin n × Fin L) := ⟨⟨⟨0, hn⟩, ⟨0, hL⟩⟩⟩
  have hM : ∀ x y, 0 ≤ (A + C) x y := fun x y => add_nonneg (hA_nonneg x y) (hC_nonneg x y)
  have hAM : ∀ x y, A x y ≤ (A + C) x y := by
    intro x y
    by_cases h : x.2 = y.2
    · simp only [Matrix.add_apply, hC_block x y h, add_zero, le_refl]
    · simp only [Matrix.add_apply, hA_block x y h, zero_add]
      exact hC_nonneg x y
  have hcol (i : Fin L) : ∀ x y, 0 ≤ colBlockZero n L A i x y := by
    intro x y
    classical
    unfold colBlockZero
    split_ifs
    · exact hA_nonneg x y
    · exact le_rfl
  have hcolM (i : Fin L) : ∀ x y, colBlockZero n L A i x y ≤ (A + C) x y := by
    intro x y
    classical
    unfold colBlockZero
    split_ifs
    · exact hAM x y
    · exact hM x y
  have hconvM := damped_affine_convergence (A + C) (A + C) hM hM
    (fun _ _ => le_rfl) hρ p hp0 hp1
  have hconvA := damped_affine_convergence A (A + C) hA_nonneg hM hAM hρ p hp0 hp1
  have hconvCol (i : Fin L) := damped_affine_convergence (colBlockZero n L A i)
    (A + C) (hcol i) hM (hcolM i) hρ p hp0 hp1
  refine ⟨hconvM _, hconvA _, fun i => hconvCol i _, ?_, ?_,
    fun i Q => hconvCol i _, ?_⟩
  · intro l _
    simpa only [smul_add, add_assoc] using
      hconvM (p • (C *ᵥ l) + ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)
  · intro i li _
    simpa only [smul_add, add_assoc] using
      hconvM (p • (C *ᵥ li) + ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i)
  · intro i Q s _
    simpa only [smul_add, add_assoc] using
      hconvM (p • (C *ᵥ s) + ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q)

end WantedExt.Biology.MultilayerPageRankWanted
