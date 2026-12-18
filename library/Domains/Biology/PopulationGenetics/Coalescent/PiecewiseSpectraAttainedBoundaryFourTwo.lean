/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
public import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Attained boundary for four lineages and two epochs

For an epoch factor strictly between zero and one, the epoch parameterization has an
invertible derivative when the two positive sizes differ. Its normalized image is then
relatively interior. Equal sizes normalize to the constant-size point, which lies on the
relative frontier by a line of unattainable points in the affine span.

## Main results

* `Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.attained_boundary_four_two`
  identifies the attained relative boundary as the constant-size point.

The private parameterization, derivative, normalization and boundary helpers are
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.epochMap`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.epochJac`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.epochMap_mem`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.epochJac_det`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.epochMap_deriv`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.epochMap_interior`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.coal_four_form`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.sumPlane`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.normalized_span_sum`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.normalized_interior`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.normalized_equal_sizes`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.normalized_section`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.constant_mem`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.constant_frontier`.

## References

* [Z. Rosen, A. Bhaskar, S. Roch and Y. S. Song, *Geometry of the sample frequency
  spectrum and the perils of demographic inference* (Proposition 3)][rosen2018geometry]

[rosen2018geometry]: https://doi.org/10.1534/genetics.118.300733
-/

public noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

open Set Filter Topology

private def epochMap (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 + (p 1 - p 0) * p 2, (p 0 + (p 1 - p 0) * p 2 ^ 3) / 3,
    (p 0 + (p 1 - p 0) * p 2 ^ 6) / 6]

private def epochJac (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 - p 2, p 2, p 1 - p 0],
    ![(1 - p 2 ^ 3) / 3, p 2 ^ 3 / 3, (p 1 - p 0) * p 2 ^ 2],
    ![(1 - p 2 ^ 6) / 6, p 2 ^ 6 / 6, (p 1 - p 0) * p 2 ^ 5]]

private lemma epochMap_mem (p : Fin 3 → ℝ) (hu : 0 < p 0) (hv : 0 < p 1)
    (hx : p 2 ∈ Ioo 0 1) : epochMap p ∈ coalSet 4 2 := by
  refine (mem_coalSet_iff_epochSum (n := 4) (k := 2) (by decide) _).mpr
    ⟨(fun j => if j = 0 then p 2 else 0),
      (fun j => if j = 0 then p 0 else p 1), ?_, ?_, ?_, ?_⟩
  · intro j hj
    have : j = 0 := by omega
    simpa [this] using hx
  · norm_num
  · intro j _
    dsimp only
    split <;> assumption
  · intro i
    fin_cases i <;> norm_num [epochMap, epochSum, Finset.sum_range_succ, Nat.choose] <;> ring

private lemma epochJac_det (p : Fin 3 → ℝ) :
    (epochJac p).det = (p 1 - p 0) * p 2 ^ 3 * (p 2 - 1) ^ 2 *
      (3 * p 2 ^ 3 + 6 * p 2 ^ 2 + 4 * p 2 + 2) / 18 := by
  rw [Matrix.det_fin_three]
  norm_num [epochJac]
  ring

private lemma epochMap_deriv (p : Fin 3 → ℝ) :
    HasStrictFDerivAt epochMap
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (epochJac p))) p := by
  have h0 := hasStrictFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) p
  have h1 := hasStrictFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) p
  have h2 := hasStrictFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) p
  have g0 := h0.add ((h1.sub h0).mul h2)
  have g1 := (h0.add ((h1.sub h0).mul (h2.pow 3))).mul_const ((3 : ℝ)⁻¹)
  have g2 := (h0.add ((h1.sub h0).mul (h2.pow 6))).mul_const ((6 : ℝ)⁻¹)
  let e (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let D : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ![e 0 + (p 1 - p 0) • e 2 +
        p 2 • (e 1 - e 0),
      (3 : ℝ)⁻¹ • (e 0 +
        ((p 1 - p 0) • (3 * p 2 ^ 2) • e 2 +
          p 2 ^ 3 • (e 1 - e 0))),
      (6 : ℝ)⁻¹ • (e 0 +
        ((p 1 - p 0) • (6 * p 2 ^ 5) • e 2 +
          p 2 ^ 6 • (e 1 - e 0)))]
  have h : HasStrictFDerivAt epochMap (ContinuousLinearMap.pi D) p := by
    apply hasStrictFDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert g0 using 1
      · ext z
        simp [epochMap, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
      · simp [D, e, add_assoc]
    · simpa [epochMap, D, e, div_eq_mul_inv] using g1
    · simpa [epochMap, D, e, div_eq_mul_inv] using g2
  apply h.congr_fderiv
  ext z i
  change (D i) z = ((Matrix.toLin' (epochJac p)) z) i
  rw [Matrix.toLin'_apply]
  fin_cases i <;> simp [D, e, epochJac, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, smul_eq_mul] <;> ring

private lemma epochMap_interior (p : Fin 3 → ℝ) (hu : 0 < p 0) (hv : 0 < p 1)
    (hx : p 2 ∈ Ioo 0 1) (hne : p 1 ≠ p 0) : epochMap p ∈ interior (coalSet 4 2) := by
  have hxpos := hx.1
  have hd : (epochJac p).det ≠ 0 := by
    rw [epochJac_det]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne)
      (pow_ne_zero _ hx.1.ne')) (pow_ne_zero _ (by linarith [hx.2])))
      (by positivity)) (by norm_num)
  have hs : Function.Surjective (epochJac p).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  have hr : (LinearMap.toContinuousLinearMap (Matrix.toLin' (epochJac p))).range = ⊤ :=
    LinearMap.range_eq_top.mpr hs
  rw [mem_interior_iff_mem_nhds, ← (epochMap_deriv p).map_nhds_eq_of_surj hr, Filter.mem_map]
  have h0 : {q : Fin 3 → ℝ | 0 < q 0} ∈ 𝓝 p :=
    (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hu
  have h1 : {q : Fin 3 → ℝ | 0 < q 1} ∈ 𝓝 p :=
    (isOpen_lt continuous_const (continuous_apply 1)).mem_nhds hv
  have h2 : {q : Fin 3 → ℝ | q 2 ∈ Ioo 0 1} ∈ 𝓝 p :=
    (isOpen_Ioo.preimage (continuous_apply 2)).mem_nhds hx
  filter_upwards [h0, h1, h2] with q hq0 hq1 hq2
  exact epochMap_mem q hq0 hq1 hq2

private lemma coal_four_form (c : Fin 3 → ℝ) (hc : c ∈ coalSet 4 2) :
    ∃ p : Fin 3 → ℝ, 0 < p 0 ∧ 0 < p 1 ∧ p 2 ∈ Ioo 0 1 ∧ c = epochMap p := by
  obtain ⟨x, y, hx, hl, hy, he⟩ := (mem_coalSet_iff_epochSum (n := 4) (k := 2) (by decide) c).mp hc
  refine ⟨![y 0, y 1, x 0], hy 0 (by decide), hy 1 (by decide), hx 0 (by decide), ?_⟩
  have hl' : x 1 = 0 := hl
  ext i
  rw [he i]
  fin_cases i <;> norm_num [epochMap, epochSum, Finset.sum_range_succ, hl', Nat.choose] <;> ring

private def sumPlane : AffineSubspace ℝ (Fin 3 → ℝ) where
  carrier := {v | ∑ i, v i = 1}
  smul_vsub_vadd_mem' t a b c ha hb hc := by
    change ∑ i, (t * (a i - b i) + c i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ha, hb, hc]
    ring

private lemma normalized_span_sum (v : affineSpan ℝ (normalize '' coalSet 4 2)) :
    ∑ i, (v : Fin 3 → ℝ) i = 1 := by
  have h : affineSpan ℝ (normalize '' coalSet 4 2) ≤ sumPlane := by
    apply affineSpan_le.mpr
    rintro _ ⟨c, ⟨h, rfl⟩, rfl⟩
    exact (normalize_pos_sum (d := 3) (by decide) (coalVector_pos (n := 4) h (by decide))).2
  exact h v.property

private lemma normalized_interior (c : Fin 3 → ℝ) (hc : c ∈ interior (coalSet 4 2)) :
    normalize c ∈ intrinsicInterior ℝ (normalize '' coalSet 4 2) := by
  have hcm := interior_subset hc
  obtain ⟨h, he⟩ := hcm
  have hcm : c ∈ coalSet 4 2 := ⟨h, he⟩
  have hp : ∀ i, 0 < c i := by rw [← he]; exact coalVector_pos (n := 4) h (by decide)
  have hs : 0 < ∑ i, c i := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  let v : affineSpan ℝ (normalize '' coalSet 4 2) :=
    ⟨normalize c, subset_affineSpan _ _ ⟨c, hcm, rfl⟩⟩
  have hv : (∑ i, c i) • (v : Fin 3 → ℝ) = c := by
    ext i
    simp only [v, normalize, Pi.smul_apply, smul_eq_mul]
    field_simp [hs.ne']
  have ht : Continuous (fun z : affineSpan ℝ (normalize '' coalSet 4 2) =>
      (∑ i, c i) • (z : Fin 3 → ℝ)) := by fun_prop
  refine ⟨v, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
  have hn := (ht.continuousAt (x := v)).preimage_mem_nhds
    (by simpa only [hv] using mem_interior_iff_mem_nhds.mp hc)
  filter_upwards [hn] with z hz
  refine ⟨(∑ i, c i) • (z : Fin 3 → ℝ), hz, ?_⟩
  ext i
  simp [normalize, smul_eq_mul, ← Finset.mul_sum, normalized_span_sum z, hs.ne']

private lemma normalized_equal_sizes (p : Fin 3 → ℝ) (hu : 0 < p 0)
    (he : p 1 = p 0) : normalize (epochMap p) = (![2 / 3, 2 / 9, 1 / 9] : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;> norm_num [normalize, epochMap, he, Fin.sum_univ_succ] <;>
    field_simp [hu.ne'] <;> ring

private lemma normalized_section (z : Fin 3 → ℝ) (hz : z ∈ normalize '' coalSet 4 2)
    (he : z 0 = 3 * z 1) : z = (![2 / 3, 2 / 9, 1 / 9] : Fin 3 → ℝ) := by
  obtain ⟨c, hc, rfl⟩ := hz
  obtain ⟨p, hu, hv, hx, rfl⟩ := coal_four_form c hc
  have hp : ∀ i, 0 < epochMap p i := by
    obtain ⟨h, hh⟩ := epochMap_mem p hu hv hx
    rw [← hh]
    exact coalVector_pos (n := 4) h (by decide)
  have hs : (∑ i, epochMap p i) ≠ 0 :=
    (Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty).ne'
  have hE : (p 1 - p 0) * (p 2 - p 2 ^ 3) = 0 := by
    change (p 0 + (p 1 - p 0) * p 2) / (∑ i, epochMap p i) =
      3 * ((p 0 + (p 1 - p 0) * p 2 ^ 3) / 3 / (∑ i, epochMap p i)) at he
    field_simp [hs] at he
    linear_combination he
  have hx2 : p 2 ^ 2 < 1 := pow_lt_one₀ hx.1.le hx.2 (by decide)
  have hx3 : p 2 ^ 3 < p 2 := by
    nlinarith [mul_pos hx.1 (sub_pos.mpr hx2)]
  have heq : p 1 = p 0 := sub_eq_zero.mp
    ((mul_eq_zero.mp hE).resolve_right (sub_pos.mpr hx3).ne')
  exact normalized_equal_sizes p hu heq

private lemma constant_mem :
    (![2 / 3, 2 / 9, 1 / 9] : Fin 3 → ℝ) ∈ normalize '' coalSet 4 2 := by
  refine ⟨epochMap ![1, 1, 1 / 2], epochMap_mem _ (by norm_num) (by norm_num)
    (by constructor <;> norm_num), ?_⟩
  exact normalized_equal_sizes _ (by norm_num) (by norm_num)

private lemma constant_frontier :
    (![2 / 3, 2 / 9, 1 / 9] : Fin 3 → ℝ) ∈ intrinsicFrontier ℝ
      (normalize '' coalSet 4 2) := by
  let p : Fin 3 → ℝ := ![2 / 3, 2 / 9, 1 / 9]
  let q : Fin 3 → ℝ := ![576 / 785, 144 / 785, 65 / 785]
  let r : Fin 3 → ℝ := ![2916 / 4037, 756 / 4037, 365 / 4037]
  have hq : q ∈ normalize '' coalSet 4 2 := by
    refine ⟨epochMap ![1, 2, 1 / 2], epochMap_mem _ (by norm_num) (by norm_num)
      (by constructor <;> norm_num), ?_⟩
    ext i
    fin_cases i <;> norm_num [normalize, epochMap, q, Fin.sum_univ_succ]
  have hr : r ∈ normalize '' coalSet 4 2 := by
    refine ⟨epochMap ![1, 2, 1 / 3], epochMap_mem _ (by norm_num) (by norm_num)
      (by constructor <;> norm_num), ?_⟩
    ext i
    fin_cases i <;> norm_num [normalize, epochMap, r, Fin.sum_univ_succ]
  let A := affineSpan ℝ (normalize '' coalSet 4 2)
  have hpA : p ∈ A := subset_affineSpan _ _ constant_mem
  have hqA : q ∈ A := subset_affineSpan _ _ hq
  have hrA : r ∈ A := subset_affineSpan _ _ hr
  let a : Fin 3 → ℝ := (9 * 785 : ℝ) • (q - p) + p
  let b : Fin 3 → ℝ := (2 * 4037 : ℝ) • (r - p) + p
  have ha : a ∈ A := A.smul_vsub_vadd_mem _ hqA hpA hpA
  have hb : b ∈ A := A.smul_vsub_vadd_mem _ hrA hpA hpA
  have hab : a - b = (![74 / 3, 74 / 9, -296 / 9] : Fin 3 → ℝ) := by
    ext i
    fin_cases i <;> norm_num [a, b, p, q, r, Pi.smul_apply, smul_eq_mul]
  let f (t : ℝ) : A := ⟨t • (a - b) + p, A.smul_vsub_vadd_mem t ha hb hpA⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    fun_prop
  have hf0 : f 0 = ⟨p, hpA⟩ := by apply Subtype.ext; simp [f]
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (⟨p, hpA⟩ : A)) := by
    rw [← hf0]
    exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hout : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ (Subtype.val ⁻¹' (normalize '' coalSet 4 2))ᶜ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro htmem
    have he : (f t : Fin 3 → ℝ) 0 = 3 * (f t : Fin 3 → ℝ) 1 := by
      norm_num [f, hab, p, Pi.smul_apply, smul_eq_mul]
      ring
    have heq := normalized_section _ htmem he
    have he1 := congrFun heq 1
    norm_num [f, hab, p, Pi.smul_apply, smul_eq_mul] at he1
    change 0 < t at ht
    linarith
  refine ⟨⟨p, hpA⟩, ?_, rfl⟩
  rw [frontier, Set.mem_sdiff]
  refine ⟨subset_closure constant_mem, ?_⟩
  have hc := mem_closure_of_tendsto hlim hout
  simpa only [closure_compl, mem_compl_iff] using hc

/-- For four lineages and two epochs, the intersection of the normalized coalescence image
with its relative frontier is exactly `{(2/3,2/9,1/9)}`, the constant-size point. -/
public theorem attained_boundary_four_two :
    (normalize '' coalSet 4 2) ∩ intrinsicFrontier ℝ (normalize '' coalSet 4 2) =
      {(![2 / 3, 2 / 9, 1 / 9] : Fin 3 → ℝ)}
    := by
  ext z
  constructor
  · rintro ⟨hz, hf⟩
    obtain ⟨c, hc, rfl⟩ := hz
    obtain ⟨p, hu, hv, hx, rfl⟩ := coal_four_form c hc
    by_cases he : p 1 = p 0
    · exact normalized_equal_sizes p hu he
    · have hi := normalized_interior _ (epochMap_interior p hu hv hx he)
      rw [← intrinsicClosure_sdiff_intrinsicInterior] at hf
      exact False.elim (hf.2 hi)
  · rintro rfl
    exact ⟨constant_mem, constant_frontier⟩

end Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
