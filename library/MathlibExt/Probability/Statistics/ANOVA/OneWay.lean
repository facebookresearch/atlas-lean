/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.CochranIndependence
public import MathlibExt.Probability.Distributions.CochranTheorem
public import MathlibExt.Probability.Distributions.SnedecorF

/-!
# One-way analysis of variance: chi-square laws and the `F` test

For i.i.d. `N(μ, v)` observations labelled by groups (all groups nonempty, `v ≠ 0`), under the
null hypothesis of equal group means:

* `ProbabilityTheory.hasLaw_sumSqBetween_div`: `SSB / v ~ χ²_{G-1}` when `G ≥ 2`;
* `ProbabilityTheory.hasLaw_sumSqWithin_div`: `SSW / v ~ χ²_{n-G}` when `n > G`;
* `ProbabilityTheory.hasLaw_oneWay_ANOVA_F`: `((SSB / v) / (G - 1)) / ((SSW / v) / (n - G))
  ~ F(G-1, n-G)`, the standardized ratio;
* `ProbabilityTheory.hasLaw_oneWay_ANOVA_F_varianceFree`: the observable statistic
  `(SSB / (G - 1)) / (SSW / (n - G)) ~ F(G-1, n-G)`, free of the unknown variance `v`.

The sums of squares are quadratic forms `Zᵀ P_B Z` and `Zᵀ P_W Z` of the standardized vector in
the symmetric idempotents built from group averaging and grand-mean centering; their ranks are
`G - 1` and `n - G`. Independence is `indepFun_sumSqBetween_sumSqWithin`, and the ratio law is
`map_div_chiSquare_eq_snedecorF`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

@[expose] public section

open MeasureTheory Matrix Finset

private theorem coord_std {m0 : ℝ} {v : NNReal} (hv : v ≠ 0) :
    Measure.map (fun x : ℝ => (x - m0) / Real.sqrt (v : ℝ)) (gaussianReal m0 v)
      = gaussianReal 0 1 := by
  have hne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg v) (Ne.symm hne)
  have hfun : (fun x : ℝ => (x - m0) / Real.sqrt (v : ℝ))
      = (fun y : ℝ => y / Real.sqrt (v : ℝ)) ∘ (fun x : ℝ => x - m0) := rfl
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop)]
  rw [gaussianReal_map_sub_const]
  rw [gaussianReal_map_div_const]
  have hsv : (Real.sqrt (v : ℝ)) ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
  have hmk : NNReal.mk ((Real.sqrt (v : ℝ)) ^ 2) (sq_nonneg _) = v := by
    ext
    simp only [NNReal.coe_mk]
    exact hsv
  simp only [sub_self, zero_div]
  rw [hmk]
  rw [div_self hv]

private theorem pi_std {ι : Type*} [Fintype ι] {m0 : ℝ} {v : NNReal} (hv : v ≠ 0) :
    Measure.map (fun x : ι → ℝ => fun i => (x i - m0) / Real.sqrt (v : ℝ))
      (Measure.pi fun _ : ι => gaussianReal m0 v)
      = Measure.pi fun _ : ι => gaussianReal 0 1 := by
  have h := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal m0 v)
    (f := fun _ : ι => fun y : ℝ => (y - m0) / Real.sqrt (v : ℝ))
    (fun i => by fun_prop)
  calc Measure.map (fun x : ι → ℝ => fun i => (x i - m0) / Real.sqrt (v : ℝ))
        (Measure.pi fun _ : ι => gaussianReal m0 v)
      = Measure.pi fun i => Measure.map
          ((fun _ : ι => fun y : ℝ => (y - m0) / Real.sqrt (v : ℝ)) i)
          (gaussianReal m0 v) := h
    _ = Measure.pi fun _ : ι => gaussianReal 0 1 := by
        simp only [coord_std hv]

private theorem hasLaw_std {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ι → ℝ} {m0 : ℝ} {v : NNReal}
    (hv : v ≠ 0) (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal m0 v) μ) :
    HasLaw (fun ω => fun i => (X ω i - m0) / Real.sqrt (v : ℝ))
      (Measure.pi fun _ : ι => gaussianReal 0 1) μ := by
  have hf : Measurable (fun x : ι → ℝ => fun i => (x i - m0) / Real.sqrt (v : ℝ)) := by
    fun_prop
  refine ⟨hf.comp_aemeasurable hX.aemeasurable, ?_⟩
  have hcomp : (fun ω => (fun x : ι → ℝ => fun i => (x i - m0) / Real.sqrt (v : ℝ)) (X ω))
      = (fun x : ι → ℝ => fun i => (x i - m0) / Real.sqrt (v : ℝ)) ∘ X := rfl
  have hmap : μ.map (fun ω => (fun x : ι → ℝ => fun i => (x i - m0) / Real.sqrt (v : ℝ)) (X ω))
      = (Measure.pi fun _ : ι => gaussianReal m0 v).map
        (fun x : ι → ℝ => fun i => (x i - m0) / Real.sqrt (v : ℝ)) := by
    rw [hcomp, ← hX.map_eq, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hX.aemeasurable]
  calc μ.map (fun ω => fun i => (X ω i - m0) / Real.sqrt (v : ℝ))
      = (Measure.pi fun _ : ι => gaussianReal m0 v).map
        (fun x : ι → ℝ => fun i => (x i - m0) / Real.sqrt (v : ℝ)) := hmap
    _ = Measure.pi fun _ : ι => gaussianReal 0 1 := pi_std hv

/-- For a grouping `grp : ι → G` with finite index type `ι` and decidable equality on `G`, if
every group is nonempty, then the cardinality of the fiber over `g`, cast to `ℝ`, is nonzero. -/
private theorem card_fiber_ne_zero {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (g : G) :
    ((#{i | grp i = g} : ℕ) : ℝ) ≠ 0 := by
  obtain ⟨i0, hi0⟩ := hne g
  exact_mod_cast Finset.card_ne_zero.mpr ⟨i0, by simp [hi0]⟩

private theorem groupMean_affine {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g)
    (z : ι → ℝ) (m0 s : ℝ) (g : G) :
    groupMean grp (fun i => m0 + s * z i) g = m0 + s * groupMean grp z g := by
  classical
  unfold groupMean
  have hcardR := card_fiber_ne_zero grp hne g
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp

private theorem grandMean_affine {ι : Type*} [Fintype ι]
    (z : ι → ℝ) (m0 s : ℝ) (hn : 0 < Fintype.card ι) :
    (∑ i, (m0 + s * z i)) / Fintype.card ι = m0 + s * ((∑ i, z i) / Fintype.card ι) := by
  have hnR : ((Fintype.card ι : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp

private noncomputable def cellMat {ι G : Type*} [Fintype ι] [DecidableEq G] (grp : ι → G) :
    Matrix ι ι ℝ :=
  fun i j => if grp j = grp i then ((#{k | grp k = grp i} : ℕ) : ℝ)⁻¹ else 0

private noncomputable def grandMat {ι : Type*} [Fintype ι] : Matrix ι ι ℝ :=
  fun _ _ => ((Fintype.card ι : ℕ) : ℝ)⁻¹

private theorem cellMat_mulVec {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (x : ι → ℝ) (i : ι) :
    (cellMat grp *ᵥ x) i = groupMean grp x (grp i) := by
  simp only [Matrix.mulVec, dotProduct, cellMat, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  rw [← Finset.mul_sum]
  unfold groupMean
  rw [div_eq_inv_mul]
private theorem grandMat_mulVec {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    (grandMat *ᵥ x) i = (∑ j, x j) / Fintype.card ι := by
  simp only [Matrix.mulVec, dotProduct, grandMat]
  rw [← Finset.mul_sum]
  rw [div_eq_inv_mul]

private theorem cellMat_hermitian {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) : (cellMat grp).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, cellMat]
  by_cases h : grp j = grp i
  · simp [h]
  · have h' : grp i ≠ grp j := Ne.symm h
    simp [h, h']

private theorem grandMat_hermitian {ι : Type*} [Fintype ι] :
    (grandMat (ι := ι)).IsHermitian := by
  classical
  ext i j
  simp [Matrix.conjTranspose_apply, grandMat]

private theorem grandMat_idem {ι : Type*} [Fintype ι]
    (hn : 0 < Fintype.card ι) : grandMat (ι := ι) * grandMat = grandMat := by
  classical
  ext i j
  simp only [Matrix.mul_apply, grandMat]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnR : ((Fintype.card ι : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  field_simp
private theorem cellMat_idem {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) :
    cellMat grp * cellMat grp = cellMat grp := by
  classical
  ext i j
  simp only [Matrix.mul_apply, cellMat]
  by_cases h : grp j = grp i
  · simp only [h, ↓reduceIte]
    have hterm : ∀ k : ι,
        (if grp k = grp i then ((#{a | grp a = grp i} : ℕ) : ℝ)⁻¹ else 0) *
        (if grp i = grp k then ((#{a | grp a = grp k} : ℕ) : ℝ)⁻¹ else 0)
        = if grp k = grp i then
            ((#{a | grp a = grp i} : ℕ) : ℝ)⁻¹ * ((#{a | grp a = grp i} : ℕ) : ℝ)⁻¹
          else 0 := by
      intro k
      by_cases hk : grp k = grp i
      · simp [hk]
      · have hk' : ¬ (grp i = grp k) := fun e => hk e.symm
        simp [hk, hk']
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    rw [Finset.sum_const]
    have hcard_eq :
        (Finset.filter (fun k => grp k = grp i) Finset.univ).card = #{k | grp k = grp i} := rfl
    rw [hcard_eq, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (card_fiber_ne_zero grp hne (grp i)), one_mul]
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro k _
    by_cases hk : grp k = grp i
    · simp [hk, h]
    · simp [hk]
private theorem cellMat_row_sum {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (i : ι) :
    ∑ k, cellMat grp i k = 1 := by
  simp only [cellMat]
  rw [← Finset.sum_filter, Finset.sum_const]
  have hcard_eq :
      (Finset.filter (fun k => grp k = grp i) Finset.univ).card = #{k | grp k = grp i} := rfl
  rw [hcard_eq, nsmul_eq_mul, mul_inv_cancel₀ (card_fiber_ne_zero grp hne (grp i))]

private theorem cellMat_col_sum {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (j : ι) :
    ∑ k, cellMat grp k j = 1 := by
  rw [← cellMat_hermitian grp]
  simp only [Matrix.conjTranspose_apply, star_trivial]
  exact cellMat_row_sum grp hne j

private theorem cellMat_mul_grandMat {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) :
    cellMat grp * grandMat = grandMat := by
  classical
  ext i j
  simp only [Matrix.mul_apply, grandMat]
  rw [← Finset.sum_mul, cellMat_row_sum grp hne i, one_mul]

private theorem grandMat_mul_cellMat {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) :
    grandMat * cellMat grp = grandMat := by
  classical
  ext i j
  simp only [Matrix.mul_apply, grandMat]
  rw [← Finset.mul_sum, cellMat_col_sum grp hne j, mul_one]
private noncomputable def btwMat {ι G : Type*} [Fintype ι] [DecidableEq G] (grp : ι → G) :
    Matrix ι ι ℝ :=
  cellMat grp - grandMat

private noncomputable def wthMat {ι G : Type*} [Fintype ι] [DecidableEq G] [DecidableEq ι]
    (grp : ι → G) : Matrix ι ι ℝ :=
  1 - cellMat grp

private theorem btwMat_hermitian {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) : (btwMat grp).IsHermitian := by
  classical
  unfold btwMat
  exact (cellMat_hermitian grp).sub (grandMat_hermitian)

private theorem wthMat_hermitian {ι G : Type*} [Fintype ι] [DecidableEq G] [DecidableEq ι]
    (grp : ι → G) : (wthMat grp).IsHermitian := by
  unfold wthMat
  exact Matrix.isHermitian_one.sub (cellMat_hermitian grp)

private theorem btwMat_idem {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (hn : 0 < Fintype.card ι) :
    btwMat grp * btwMat grp = btwMat grp := by
  classical
  simp only [btwMat]
  rw [sub_mul, mul_sub, mul_sub, cellMat_idem grp hne, cellMat_mul_grandMat grp hne,
    grandMat_mul_cellMat grp hne, grandMat_idem hn]
  rw [sub_self, sub_zero]

private theorem wthMat_idem {ι G : Type*} [Fintype ι] [DecidableEq G] [DecidableEq ι]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) :
    wthMat grp * wthMat grp = wthMat grp := by
  simp only [wthMat]
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, cellMat_idem grp hne]
  rw [sub_self, sub_zero]

private theorem dotProduct_mulVec_eq {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hMM : M * M = M) (x : ι → ℝ) :
    x ⬝ᵥ M *ᵥ x = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  classical
  have hT : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  calc x ⬝ᵥ M *ᵥ x = x ⬝ᵥ (M * M) *ᵥ x := by rw [hMM]
    _ = x ⬝ᵥ M *ᵥ (M *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = (x ᵥ* M) ⬝ᵥ (M *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
    _ = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by rw [← Matrix.mulVec_transpose, hT]

private theorem btwMat_mulVec {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (x : ι → ℝ) (i : ι) :
    (btwMat grp *ᵥ x) i = groupMean grp x (grp i) - (∑ j, x j) / Fintype.card ι := by
  classical
  simp only [btwMat, Matrix.sub_mulVec, Pi.sub_apply, cellMat_mulVec, grandMat_mulVec]

private theorem wthMat_mulVec {ι G : Type*} [Fintype ι] [DecidableEq G] [DecidableEq ι]
    (grp : ι → G) (x : ι → ℝ) (i : ι) :
    (wthMat grp *ᵥ x) i = x i - groupMean grp x (grp i) := by
  simp only [wthMat, Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, cellMat_mulVec]

open LinearMap in
private theorem rank_eq_of_idem_of_trace {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hAA : A * A = A) {n : ℕ} (htr : A.trace = n) : A.rank = n := by
  classical
  have h : IsIdempotentElem A.mulVecLin := (mulVecLin_mul A A).symm.trans (congrArg mulVecLin hAA)
  have hr : (A.rank : ℝ) = A.trace := h.isProj_range.trace.symm.trans (trace_toLin'_eq A)
  exact Nat.cast_injective (hr.trans htr)

private theorem trace_cellMat {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) : (cellMat grp).trace = (Fintype.card G : ℝ) := by
  classical
  simp only [Matrix.trace, Matrix.diag, cellMat, ↓reduceIte]
  rw [← Finset.sum_fiberwise Finset.univ grp (fun i => ((#{k | grp k = grp i} : ℕ) : ℝ)⁻¹)]
  have hinner : ∀ g : G, (∑ i with grp i = g, ((#{k | grp k = grp i} : ℕ) : ℝ)⁻¹) = 1 := by
    intro g
    have hrewrite : (∑ i with grp i = g, ((#{k | grp k = grp i} : ℕ) : ℝ)⁻¹)
        = ∑ i with grp i = g, ((#{k | grp k = g} : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hgi : grp i = g := by simpa using hi
      rw [hgi]
    obtain ⟨i0, hi0⟩ := hne g
    rw [hrewrite, ← cellMat_row_sum grp hne i0]
    simp only [cellMat, hi0, Finset.sum_filter]
  simp_rw [hinner]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem trace_grandMat {ι : Type*} [Fintype ι]
    (hn : 0 < Fintype.card ι) : (grandMat (ι := ι)).trace = 1 := by
  classical
  simp only [Matrix.trace, Matrix.diag, grandMat]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnR : ((Fintype.card ι : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  exact mul_inv_cancel₀ hnR

private theorem trace_btwMat {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (hn : 0 < Fintype.card ι) :
    (btwMat grp).trace = (Fintype.card G : ℝ) - 1 := by
  classical
  simp only [btwMat, Matrix.trace_sub, trace_cellMat grp hne, trace_grandMat hn]

private theorem trace_wthMat {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G] [DecidableEq ι]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) :
    (wthMat grp).trace = (Fintype.card ι : ℝ) - (Fintype.card G : ℝ) := by
  simp only [wthMat, Matrix.trace_sub, Matrix.trace_one, trace_cellMat grp hne]

private theorem rank_btwMat {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (hn : 0 < Fintype.card ι)
    (hG : 2 ≤ Fintype.card G) : (btwMat grp).rank = Fintype.card G - 1 := by
  apply rank_eq_of_idem_of_trace (btwMat_idem grp hne hn)
  rw [trace_btwMat grp hne hn, Nat.cast_sub (by omega : 1 ≤ Fintype.card G), Nat.cast_one]

private theorem rank_wthMat {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G] [DecidableEq ι]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g)
    (hι : Fintype.card G < Fintype.card ι) :
    (wthMat grp).rank = Fintype.card ι - Fintype.card G := by
  apply rank_eq_of_idem_of_trace (wthMat_idem grp hne)
  rw [trace_wthMat grp hne, Nat.cast_sub hι.le]

private theorem meas_quad {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    Measurable (fun x : ι → ℝ => x ⬝ᵥ M *ᵥ x) := by
  classical
  fun_prop

end

end ProbabilityTheory

namespace ProbabilityTheory

@[expose] public section


open MeasureTheory

/-- Between-group sum of squares `SSB = ∑ᵢ (x̄_{grp i} - x̄)²`. -/
noncomputable def sumSqBetween {ι G : Type*} [Fintype ι] [DecidableEq G] (grp : ι → G)
    (x : ι → ℝ) : ℝ :=
  ∑ i, (groupMean grp x (grp i) - (∑ j, x j) / Fintype.card ι) ^ 2

/-- Within-group sum of squares `SSW = ∑ᵢ (xᵢ - x̄_{grp i})²`. -/
noncomputable def sumSqWithin {ι G : Type*} [Fintype ι] [DecidableEq G] (grp : ι → G)
    (x : ι → ℝ) : ℝ :=
  ∑ i, (x i - groupMean grp x (grp i)) ^ 2

open Matrix Finset in private theorem sumSqBetween_affine {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (hn : 0 < Fintype.card ι)
    (z : ι → ℝ) (m0 s v : ℝ) (hs2 : s ^ 2 = v) (hv0 : v ≠ 0) :
    sumSqBetween grp (fun i => m0 + s * z i) / v = sumSqBetween grp z := by
  unfold sumSqBetween
  have hterm : ∀ i : ι, (groupMean grp (fun j => m0 + s * z j) (grp i)
      - (∑ j, (m0 + s * z j)) / Fintype.card ι) ^ 2
      = s ^ 2 * (groupMean grp z (grp i) - (∑ j, z j) / Fintype.card ι) ^ 2 := by
    intro i
    rw [groupMean_affine grp hne z m0 s (grp i), grandMean_affine z m0 s hn]
    ring
  simp_rw [hterm, ← Finset.mul_sum, hs2]
  exact mul_div_cancel_left₀ _ hv0

open Matrix Finset in private theorem sumSqWithin_affine {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g)
    (z : ι → ℝ) (m0 s v : ℝ) (hs2 : s ^ 2 = v) (hv0 : v ≠ 0) :
    sumSqWithin grp (fun i => m0 + s * z i) / v = sumSqWithin grp z := by
  unfold sumSqWithin
  have hterm : ∀ i : ι, ((m0 + s * z i) - groupMean grp (fun j => m0 + s * z j) (grp i)) ^ 2
      = s ^ 2 * (z i - groupMean grp z (grp i)) ^ 2 := by
    intro i
    rw [groupMean_affine grp hne z m0 s (grp i)]
    ring
  simp_rw [hterm, ← Finset.mul_sum, hs2]
  exact mul_div_cancel_left₀ _ hv0

open Matrix Finset in
private theorem quad_btw {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (hn : 0 < Fintype.card ι) (x : ι → ℝ) :
    x ⬝ᵥ btwMat grp *ᵥ x = sumSqBetween grp x := by
  classical
  rw [dotProduct_mulVec_eq (btwMat_hermitian grp) (btwMat_idem grp hne hn) x]
  unfold sumSqBetween
  simp only [dotProduct, btwMat_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_two]

open Matrix Finset in
private theorem quad_wth {ι G : Type*} [Fintype ι] [DecidableEq G] [DecidableEq ι]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (x : ι → ℝ) :
    x ⬝ᵥ wthMat grp *ᵥ x = sumSqWithin grp x := by
  rw [dotProduct_mulVec_eq (wthMat_hermitian grp) (wthMat_idem grp hne) x]
  unfold sumSqWithin
  simp only [dotProduct, wthMat_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_two]

open Matrix Finset in
private theorem meas_ssb {ι G : Type*} [Fintype ι] [DecidableEq G] (grp : ι → G) :
    Measurable (fun x : ι → ℝ => sumSqBetween grp x) := by
  unfold sumSqBetween groupMean
  fun_prop

open Matrix Finset in
private theorem meas_ssw {ι G : Type*} [Fintype ι] [DecidableEq G] (grp : ι → G) :
    Measurable (fun x : ι → ℝ => sumSqWithin grp x) := by
  unfold sumSqWithin groupMean
  fun_prop

/-- Let `X` be a random vector indexed by a finite type, with i.i.d. `N(m₀, v)` coordinates under
`μ`, where `v ≠ 0`. If `M` is a symmetric idempotent matrix of positive rank and
`S (m₀ + s • z) / v = zᵀ M z` for every `z` and every `s` with `s ^ 2 = v`, then
`S X / v ~ χ²_{rank M}`. -/
private theorem hasLaw_div_of_eq_quad {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ} {m0 : ℝ} {v : NNReal}
    (hv : v ≠ 0) (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal m0 v) μ)
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hMM : M * M = M) (hrank : 0 < M.rank)
    (S : (ι → ℝ) → ℝ)
    (hS : ∀ (z : ι → ℝ) (s : ℝ), s ^ 2 = (v : ℝ) →
      S (fun i => m0 + s * z i) / (v : ℝ) = dotProduct z (Matrix.mulVec M z)) :
    HasLaw (fun ω => S (X ω) / (v : ℝ)) (chiSquareMeasure M.rank) μ := by
  have hneR : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hs0 : Real.sqrt (v : ℝ) ≠ 0 := by
    rw [Real.sqrt_ne_zero']
    exact lt_of_le_of_ne (NNReal.coe_nonneg v) (Ne.symm hneR)
  have hs2 : (Real.sqrt (v : ℝ)) ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
  set Z : Ω → ι → ℝ := fun ω i => (X ω i - m0) / Real.sqrt (v : ℝ) with hZdef
  have hZ : HasLaw Z (Measure.pi fun _ : ι => gaussianReal 0 1) μ := hasLaw_std hv hX
  have hXeq : ∀ ω, X ω = fun i => m0 + Real.sqrt (v : ℝ) * Z ω i := by
    intro ω
    funext i
    simp only [hZdef]
    field_simp
    ring
  have hquad : ∀ ω, S (X ω) / (v : ℝ) = dotProduct (Z ω) (Matrix.mulVec M (Z ω)) := by
    intro ω
    rw [hXeq ω]
    exact hS (Z ω) (Real.sqrt (v : ℝ)) hs2
  have hpi : HasLaw (fun x : ι → ℝ => dotProduct x (Matrix.mulVec M x))
      (chiSquareMeasure M.rank) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    ⟨(meas_quad M).aemeasurable, pi_gaussianReal_map_dotProduct_mulVec hM hMM hrank⟩
  rw [funext hquad]
  exact hpi.fun_comp hZ

/-- **Between-group chi-square law**: under `H₀` (all group means equal) with i.i.d. `N(μ, v)`
observations, `v ≠ 0`, and all groups nonempty, `SSB / v ~ χ²_{G-1}`. -/
theorem hasLaw_sumSqBetween_div {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (hG : 2 ≤ Fintype.card G)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ} {m0 : ℝ} {v : NNReal}
    (hv : v ≠ 0) (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal m0 v) μ) :
    HasLaw (fun ω => sumSqBetween grp (X ω) / (v : ℝ))
      (chiSquareMeasure (Fintype.card G - 1)) μ := by
  classical
  have hsurj : Function.Surjective grp := fun g => hne g
  have hle : Fintype.card G ≤ Fintype.card ι := Fintype.card_le_of_surjective grp hsurj
  have hn : 0 < Fintype.card ι := by omega
  have hrank : (btwMat grp).rank = Fintype.card G - 1 := rank_btwMat grp hne hn hG
  have hrankpos : 0 < (btwMat grp).rank := by rw [hrank]; omega
  rw [← hrank]
  refine hasLaw_div_of_eq_quad hv hX (btwMat_hermitian grp) (btwMat_idem grp hne hn) hrankpos
    (sumSqBetween grp) fun z s hs2 => ?_
  rw [sumSqBetween_affine grp hne hn z m0 s (v : ℝ) hs2 (NNReal.coe_ne_zero.mpr hv),
    quad_btw grp hne hn z]

/-- **Within-group chi-square law**: under the same hypotheses with `n > G`,
`SSW / v ~ χ²_{n-G}`. -/
theorem hasLaw_sumSqWithin_div {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (hι : Fintype.card G < Fintype.card ι)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ} {m0 : ℝ} {v : NNReal}
    (hv : v ≠ 0) (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal m0 v) μ) :
    HasLaw (fun ω => sumSqWithin grp (X ω) / (v : ℝ))
      (chiSquareMeasure (Fintype.card ι - Fintype.card G)) μ := by
  classical
  have hrank : (wthMat grp).rank = Fintype.card ι - Fintype.card G := rank_wthMat grp hne hι
  have hrankpos : 0 < (wthMat grp).rank := by rw [hrank]; omega
  rw [← hrank]
  refine hasLaw_div_of_eq_quad hv hX (wthMat_hermitian grp) (wthMat_idem grp hne) hrankpos
    (sumSqWithin grp) fun z s hs2 => ?_
  rw [sumSqWithin_affine grp hne z m0 s (v : ℝ) hs2 (NNReal.coe_ne_zero.mpr hv),
    quad_wth grp hne z]

/-- **One-way ANOVA `F` test**: under `H₀`, with the `n` observations i.i.d. `N(m₀, v)` for
`v ≠ 0` and split into `G ≥ 2` nonempty groups with `n > G`, the standardized ratio
`((SSB / v) / (G - 1)) / ((SSW / v) / (n - G)) ~ F(G - 1, n - G)`. -/
theorem hasLaw_oneWay_ANOVA_F {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (hG : 2 ≤ Fintype.card G)
    (hι : Fintype.card G < Fintype.card ι)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ} {m0 : ℝ} {v : NNReal}
    (hv : v ≠ 0) (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal m0 v) μ) :
    HasLaw (fun ω => (sumSqBetween grp (X ω) / (v : ℝ) / ((Fintype.card G - 1 : ℕ) : ℝ)) /
        (sumSqWithin grp (X ω) / (v : ℝ) / ((Fintype.card ι - Fintype.card G : ℕ) : ℝ)))
      (snedecorFMeasure (Fintype.card G - 1) (Fintype.card ι - Fintype.card G)) μ := by
  classical
  have hV1 : HasLaw (fun ω => sumSqBetween grp (X ω) / (v : ℝ))
      (chiSquareMeasure (Fintype.card G - 1)) μ :=
    hasLaw_sumSqBetween_div grp hne hG hv hX
  have hV2 : HasLaw (fun ω => sumSqWithin grp (X ω) / (v : ℝ))
      (chiSquareMeasure (Fintype.card ι - Fintype.card G)) μ :=
    hasLaw_sumSqWithin_div grp hne hι hv hX
  have := hX.isProbabilityMeasure
  have hIndepPi := indepFun_sumSqBetween_sumSqWithin (G := G) grp m0 v
  have hf : Measurable (fun x : ι → ℝ => sumSqBetween grp x) := meas_ssb grp
  have hg : Measurable (fun x : ι → ℝ => sumSqWithin grp x) := meas_ssw grp
  have hAZ : AEMeasurable (fun ω => sumSqBetween grp (X ω)) μ :=
    hf.comp_aemeasurable hX.aemeasurable
  have hBZ : AEMeasurable (fun ω => sumSqWithin grp (X ω)) μ :=
    hg.comp_aemeasurable hX.aemeasurable
  have hIndepX : IndepFun (fun ω => sumSqBetween grp (X ω))
      (fun ω => sumSqWithin grp (X ω)) μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hAZ hBZ]
    have hpair : μ.map (fun ω => (sumSqBetween grp (X ω), sumSqWithin grp (X ω)))
        = (Measure.pi fun _ : ι => gaussianReal m0 v).map
          (fun x => (sumSqBetween grp x, sumSqWithin grp x)) := by
      have hcomp : (fun ω => (sumSqBetween grp (X ω), sumSqWithin grp (X ω)))
          = (fun x : ι → ℝ => (sumSqBetween grp x, sumSqWithin grp x)) ∘ X := rfl
      rw [hcomp, ← hX.map_eq,
        AEMeasurable.map_map_of_aemeasurable (hf.prodMk hg).aemeasurable hX.aemeasurable]
    have hfX : μ.map (fun ω => sumSqBetween grp (X ω))
        = (Measure.pi fun _ : ι => gaussianReal m0 v).map (fun x => sumSqBetween grp x) := by
      have hcomp : (fun ω => sumSqBetween grp (X ω))
          = (fun x : ι → ℝ => sumSqBetween grp x) ∘ X := rfl
      rw [hcomp, ← hX.map_eq, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hX.aemeasurable]
    have hgX : μ.map (fun ω => sumSqWithin grp (X ω))
        = (Measure.pi fun _ : ι => gaussianReal m0 v).map (fun x => sumSqWithin grp x) := by
      have hcomp : (fun ω => sumSqWithin grp (X ω))
          = (fun x : ι → ℝ => sumSqWithin grp x) ∘ X := rfl
      rw [hcomp, ← hX.map_eq, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX.aemeasurable]
    rw [hpair, hfX, hgX]
    exact hIndepPi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  have hV : IndepFun (fun ω => sumSqBetween grp (X ω) / (v : ℝ))
      (fun ω => sumSqWithin grp (X ω) / (v : ℝ)) μ :=
    hIndepX.comp (φ := fun y : ℝ => y / (v : ℝ)) (ψ := fun y : ℝ => y / (v : ℝ))
      (by fun_prop) (by fun_prop)
  have hd1 : 0 < Fintype.card G - 1 := by omega
  have hd2 : 0 < Fintype.card ι - Fintype.card G := by omega
  have hFmap := map_div_chiSquare_eq_snedecorF hd1 hd2 hV1 hV2 hV
  have hF : Measurable (fun x : ι → ℝ =>
      (sumSqBetween grp x / (v : ℝ) / ((Fintype.card G - 1 : ℕ) : ℝ)) /
      (sumSqWithin grp x / (v : ℝ) / ((Fintype.card ι - Fintype.card G : ℕ) : ℝ))) := by
    unfold sumSqBetween sumSqWithin groupMean
    fun_prop
  refine ⟨hF.comp_aemeasurable hX.aemeasurable, hFmap⟩

/-- **One-way ANOVA `F` test, observable form**: under the hypotheses of
`hasLaw_oneWay_ANOVA_F`, the variance-free statistic `(SSB / (G - 1)) / (SSW / (n - G))` has law
`F(G - 1, n - G)`. The unknown variance `v` cancels from the standardized ratio. -/
theorem hasLaw_oneWay_ANOVA_F_varianceFree {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (hG : 2 ≤ Fintype.card G)
    (hι : Fintype.card G < Fintype.card ι)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ} {m0 : ℝ} {v : NNReal}
    (hv : v ≠ 0) (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal m0 v) μ) :
    HasLaw (fun ω => (sumSqBetween grp (X ω) / ((Fintype.card G - 1 : ℕ) : ℝ)) /
        (sumSqWithin grp (X ω) / ((Fintype.card ι - Fintype.card G : ℕ) : ℝ)))
      (snedecorFMeasure (Fintype.card G - 1) (Fintype.card ι - Fintype.card G)) μ := by
  have hneR : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hd1 : ((Fintype.card G - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card G - 1 := by omega
    exact_mod_cast this.ne'
  have hd2 : ((Fintype.card ι - Fintype.card G : ℕ) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card ι - Fintype.card G := by omega
    exact_mod_cast this.ne'
  have halg : ∀ a b : ℝ, (a / ((Fintype.card G - 1 : ℕ) : ℝ)) /
        (b / ((Fintype.card ι - Fintype.card G : ℕ) : ℝ))
      = (a / (v : ℝ) / ((Fintype.card G - 1 : ℕ) : ℝ)) /
        (b / (v : ℝ) / ((Fintype.card ι - Fintype.card G : ℕ) : ℝ)) := by
    intro a b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [div_eq_div_iff (div_ne_zero hb hd2) (div_ne_zero (div_ne_zero hb hneR) hd2)]
      field_simp
  have hfun : (fun ω => (sumSqBetween grp (X ω) / ((Fintype.card G - 1 : ℕ) : ℝ)) /
        (sumSqWithin grp (X ω) / ((Fintype.card ι - Fintype.card G : ℕ) : ℝ)))
      = fun ω => (sumSqBetween grp (X ω) / (v : ℝ) / ((Fintype.card G - 1 : ℕ) : ℝ)) /
        (sumSqWithin grp (X ω) / (v : ℝ) / ((Fintype.card ι - Fintype.card G : ℕ) : ℝ)) :=
    funext fun ω => halg _ _
  rw [hfun]
  exact hasLaw_oneWay_ANOVA_F grp hne hG hι hv hX

end

end ProbabilityTheory
