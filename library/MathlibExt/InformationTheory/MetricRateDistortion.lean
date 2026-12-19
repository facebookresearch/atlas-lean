/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteRateDistortion
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import MathlibExt.InformationTheory.InformationMeasures
import MathlibExt.InformationTheory.DonskerVaradhan
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Metric entropy and worst-source rate-distortion on a finite metric space

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §27.6, Theorem 27.16, (27.47), p. 542.
-/

public section

namespace InformationTheory

open Metric Real MeasureTheory Finset
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [Fintype X]

private lemma sum_mass {A : Type*} [Fintype A] (p : PMF A) : ∑ x, (p x).toReal = 1 := by
  have h : ∑ x, p x = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun i _ ↦ p.apply_ne_top i), h, ENNReal.toReal_one]

omit [Fintype X] in
private lemma cover_finite [Finite X] (ε : ℝ≥0) : coveringNumber ε (Set.univ : Set X) ≠ ⊤ :=
  ((coveringNumber_le_encard_self _).trans_lt (Set.toFinite _).encard_lt_top).ne

omit [Fintype X] in
private lemma pack_finite [Finite X] (ε : ℝ≥0) : packingNumber ε (Set.univ : Set X) ≠ ⊤ :=
  ((packingNumber_le_encard_self _).trans_lt (Set.toFinite _).encard_lt_top).ne

private lemma cover_bound (ε : ℝ≥0) :
    (⨆ p : PMF X, finiteRateDistortion p nndist ε) ≤
      ENNReal.ofReal (logb 2 (coveringNumber ε (Set.univ : Set X)).toNat) := by
  classical
  obtain ⟨S, _, _, hcover, hcard⟩ := exists_set_encard_eq_coveringNumber (cover_finite (X := X) ε)
  have h (x : X) : ∃ y : S, dist x y ≤ ε := by
    obtain ⟨y, hy, hd⟩ := hcover (Set.mem_univ x)
    change edist x y ≤ ε at hd
    rw [edist_nndist] at hd
    exact ⟨⟨y, hy⟩, ENNReal.coe_le_coe.mp hd⟩
  choose g hg using h
  let f (x : X) : X := g x
  have hnum : (coveringNumber ε (Set.univ : Set X)).toNat = Fintype.card S := by
    simp [← hcard, Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  rw [hnum]
  refine iSup_le fun p ↦ ?_
  let F (x : X) := (x, f x)
  have hJ : (p.bind fun x ↦ (PMF.pure (f x)).map (Prod.mk x)) = p.map F := by
    simp only [PMF.pure_map]; exact PMF.bind_pure_comp F p
  apply iInf_le_of_le (fun x ↦ PMF.pure (f x))
  rw [hJ]
  apply iInf_le_of_le (show distortionMean nndist (p.map F) ≤ ε from ?_)
  · apply ENNReal.ofReal_le_ofReal
    rw [finiteMutualInformation_eq, PMF.map_comp, PMF.map_comp]
    change shannonEntropy (p.map id) + shannonEntropy (p.map f) - shannonEntropy (p.map F) ≤ _
    rw [PMF.map_id, shannonEntropy_map_of_injective p F (fun _ _ h ↦ congrArg Prod.fst h)]
    change _ + shannonEntropy (p.map (Subtype.val ∘ g)) - _ ≤ _
    rw [← PMF.map_comp, shannonEntropy_map_of_injective _ _ Subtype.val_injective]
    linarith [shannonEntropy_le_logb_card (p.map g)]
  · unfold distortionMean
    rw [← sum_toReal_mul_comp p F (fun t : X × X ↦ (nndist t.1 t.2 : ℝ))]
    calc _ ≤ ∑ x, (p x).toReal * (ε : ℝ) := sum_le_sum fun x _ ↦
           mul_le_mul_of_nonneg_left (hg x) ENNReal.toReal_nonneg
         _ = _ := by rw [← sum_mul, sum_mass, one_mul]

omit [MetricSpace X] [Fintype X] in
private lemma channel_fst (p : PMF X) (W : X → PMF X) :
    (p.bind fun x ↦ (W x).map (Prod.mk x)).map Prod.fst = p := by
  simp only [PMF.map_bind, PMF.map_comp]
  change (p.bind fun x ↦ (W x).map (Function.const X x)) = p
  simp [PMF.map_const, PMF.bind_pure]

/- The coarse Fano bound follows by testing the KL variational inequality on the event that the
nearest packing point is the true input. This also allows zero-mass atoms in the channel. -/
private lemma packing_channel_bound (ε : ℝ≥0) (he : 0 < ε) {c : ℝ} (S : Finset X)
    (hS : S.Nonempty) (hsep : IsSeparated ε (S : Set X)) (W : X → PMF X) :
    let p := PMF.uniformFinset S hS
    let j := p.bind fun x ↦ (W x).map (Prod.mk x)
    distortionMean nndist j ≤ c * ε →
      (1 - 2 * c) * logb 2 S.card - 1 ≤ finiteMutualInformation j := by
  classical
  intro p j hD
  let : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let M : ℝ := S.card
  let L := log M
  have hM : 1 ≤ M := by dsimp [M]; exact_mod_cast (show 1 ≤ S.card from hS.card_pos)
  have hMp : 0 < M := by linarith
  have hL : 0 ≤ L := log_nonneg hM
  have he' : 0 < (ε : ℝ) := he
  have hnear (y : X) := Finset.exists_min_image S (dist y) hS
  choose g hg hmin using hnear
  let T (t : X × X) := if t.1 = g t.2 then L else 0
  have hj : j.map Prod.fst = p := channel_fst p W
  have hp (x : X) (hx : x ∈ S) : (p x).toReal = M⁻¹ := by
    simp [p, PMF.uniformFinset_apply, hx, M]
  have hgeo (x y : X) (hx : x ∈ S) (hne : x ≠ g y) : (ε : ℝ) ≤ 2 * dist x y := by
    have hxy : (ε : ℝ≥0∞) < edist x (g y) := hsep hx (hg y) hne
    rw [edist_nndist, ENNReal.coe_lt_coe] at hxy
    have ht := dist_triangle x y (g y)
    have hd := hmin y x hx
    rw [dist_comm y x] at hd
    linarith [show (ε : ℝ) < dist x (g y) from hxy]
  have hpoint (t : X × X) : (j t).toReal * (L - 2 * L / ε * dist t.1 t.2) ≤ (j t).toReal * T t := by
    by_cases hx : t.1 ∈ S
    · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      by_cases heq : t.1 = g t.2
      · simp only [T, heq, ite_true]; exact sub_le_self _ (by positivity)
      · simp only [T, ite_eq_right heq]
        have h := mul_le_mul_of_nonneg_left (hgeo _ _ hx heq) hL
        apply (sub_nonpos.mpr ?_)
        rw [div_mul_eq_mul_div, le_div_iff₀ he']; linarith
    · have hz := le_map_apply j Prod.fst t
      rw [hj] at hz
      have hp0 : p t.1 = 0 := by simp [p, PMF.uniformFinset_apply, hx]
      simp [bot_unique (hz.trans hp0.le)]
  have hmean : (1 - 2*c) * L ≤ ∫ t, T t ∂j.toMeasure := by
    rw [integral_fintype Integrable.of_finite]
    simp only [toMeasure_real_singleton, smul_eq_mul]
    have h := sum_le_sum (fun t (_ : t ∈ univ) ↦ hpoint t)
    simp_rw [mul_sub, mul_left_comm (j _).toReal (2 * L / ε)] at h
    rw [sum_sub_distrib, ← sum_mul, sum_mass, one_mul, ← mul_sum] at h
    change L - (2 * L / ε) * distortionMean nndist j ≤ _ at h
    have h' := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2 * L / ε by positivity)
    have hcancel : 2 * L / (ε : ℝ) * (c * ε) = 2 * c * L := by field_simp
    rw [hcancel] at h'; linarith
  have hexp (y : X) : (∫ x, exp (T (x, y)) ∂p.toMeasure) ≤ 2 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [toMeasure_real_singleton, smul_eq_mul]
    calc _ ≤ ∑ x, ((p x).toReal + (if x = g y then (p x).toReal * M else 0)) := by
           apply sum_le_sum; intro x _; by_cases h : x = g y
           · simp [T, h, L, exp_log hMp, ENNReal.toReal_nonneg]
           · simp [T, h]
         _ = _ := by norm_num [sum_add_distrib, sum_mass, hp _ (hg y), hMp.ne']
  let ν := (j.map Prod.fst).toMeasure.prod (j.map Prod.snd).toMeasure
  have hb : (∫ t, exp (T t) ∂ν) ≤ 2 := by
    dsimp only [ν]
    rw [integral_prod_symm _ Integrable.of_finite, hj]
    exact (integral_mono Integrable.of_finite (integrable_const _) hexp).trans_eq (by simp)
  have hkl := klDiv_ne_top (toMeasure_absolutelyContinuous_prod j) Integrable.of_finite
  have hdv :=
    MathlibExt.InformationTheory.DonskerVaradhan.integral_sub_log_integral_exp_le_toReal_klDiv
      hkl (f := T) Measurable.of_discrete (C := L) (fun t ↦ by
        dsimp only [T]; split_ifs <;> simp [abs_of_nonneg hL, hL])
  rw [toReal_klDiv_prod, ← finiteMutualInformation_eq] at hdv
  have hlog := Real.log_le_log (integral_exp_pos (μ := ν) (f := T) Integrable.of_finite) hb
  change (∫ t, T t ∂j.toMeasure) - log (∫ t, exp (T t) ∂ν) ≤
    finiteMutualInformation j * log 2 at hdv
  change (1 - 2*c) * (L / log 2) - 1 ≤ _
  have htwo := Real.log_pos one_lt_two
  rw [← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ htwo]
  linarith

/-- **Metric entropy compared with rate-distortion.** On a nonempty finite metric space let
$\phi(D)$ denote the supremum of the rate-distortion values over source laws. Use distance as the
single-symbol distortion. Write $N$ for the minimum number of closed radius-$\varepsilon$ balls
covering the space and $M$ for the maximum number of points at pairwise distances strictly greater
than $\varepsilon$. For $0<c<1/2$ and $\varepsilon>0$, in bits,
$\phi(\varepsilon)\le\log_2 N\le\log_2 M\le(\phi(c\varepsilon)+1)/(1-2c)$.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §27.6, Theorem 27.16, (27.47), p. 542. Here the
space is finite, and the logarithms and rates are expressed in bits. -/
theorem metric_rateDistortion_covering_packing (X : Type*) [MetricSpace X] [Fintype X] [Nonempty X]
    (ε : ℝ≥0) (he : 0 < ε) {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 2) :
    let φ := fun D : ℝ ↦ (⨆ p : PMF X, finiteRateDistortion p nndist D).toReal
    let N := (coveringNumber ε (Set.univ : Set X)).toNat
    let M := (packingNumber ε (Set.univ : Set X)).toNat
    φ ε ≤ logb 2 N ∧ logb 2 N ≤ logb 2 M ∧ logb 2 M ≤ (φ (c * ε) + 1) / (1 - 2*c) := by
  classical
  intro φ N M
  have hN : 0 < N :=
    ENat.toNat_pos (coveringNumber_pos_iff.mpr Set.univ_nonempty).ne' (cover_finite _)
  have hNM : N ≤ M := ENat.toNat_le_toNat (coveringNumber_le_packingNumber _ _) (pack_finite _)
  refine ⟨ENNReal.toReal_le_of_le_ofReal (logb_nonneg one_lt_two (by exact_mod_cast hN))
    (cover_bound ε), (logb_le_logb one_lt_two (by exact_mod_cast hN)
      (by exact_mod_cast hN.trans_le hNM)).2 (by exact_mod_cast hNM), ?_⟩
  obtain ⟨S, _, _, hsep, hs⟩ := exists_set_encard_eq_packingNumber (pack_finite (X := X) ε)
  have hM : M = S.toFinset.card := by simp [M, ← hs, Set.encard_eq_coe_toFinset_card]
  have hS : S.toFinset.Nonempty := Finset.card_pos.mp (hM ▸ hN.trans_le hNM)
  let δ : ℝ≥0 := ⟨c * ε, by positivity⟩
  have hfin : (⨆ p : PMF X, finiteRateDistortion p nndist (c * ε)) ≠ ∞ :=
    ((cover_bound (X := X) δ).trans_lt ENNReal.ofReal_lt_top).ne
  apply (le_div_iff₀ (by linarith : 0 < 1 - 2*c)).2
  rw [mul_comm, ← sub_le_iff_le_add]
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
  apply le_trans _ (le_iSup (fun p : PMF X ↦ finiteRateDistortion p nndist (c * ε))
    (PMF.uniformFinset S.toFinset hS))
  refine le_iInf fun W ↦ le_iInf fun hW ↦ ENNReal.ofReal_le_ofReal ?_
  rw [hM]
  exact packing_channel_bound ε he S.toFinset hS (by simpa using hsep) W hW

end InformationTheory
