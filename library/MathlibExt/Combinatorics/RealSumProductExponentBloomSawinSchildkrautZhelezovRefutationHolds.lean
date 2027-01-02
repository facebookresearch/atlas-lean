/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.RealSumProductExponent
public import MathlibExt.Combinatorics.RealSumProductExponentRudnevStevensLowerBoundHolds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import MathlibExt.Combinatorics.UnitDistanceConjectureFalse

/-!
# The real sum-product exponent is less than two

This file proves that the real sum-product exponent is less than `2`, as the theorem
MathlibExt.Combinatorics.RealSumProductExponentWanted.bloomSawinSchildkrautZhelezovRefutation_holds.

The sets are built in totally real number fields `K` of unbounded degree `d` whose discriminants
satisfy `√|disc K| ≤ R' ^ d` for a fixed `R' ≥ 1`; `UnitDistanceConstruction.totallyRealTower`
supplies these fields. Choose `L` large in terms of `R'` (`2 ^ 22 * R' ^ 4 ≤ 2 * L + 1`), set
`t = 64 * 256 ^ L * (64 * R' ^ 2) ^ 3`, and take `d ≥ 4 * L + 2`. By pigeonhole, select a
shifted fiber `Sh` of integer shape vectors `k` (entries in `[-2L, 2L]`, coordinate sum in
`[0, d)`) of cardinality at least `(2L + 1) ^ (d - 1)`. For each `k ∈ Sh`, let `A_k` be the
finite set of algebraic integers `a` with `w a ≤ t * 4 ^ k w` at every infinite place `w`, and
let `A = ⋃_{k ∈ Sh} A_k`. A counting form of Blichfeldt's principle bounds each `|A_k|` from
below; algebraic-integer separation bounds `|A_k ∩ A_k'|`, `|A + A|`, and `|A * A|` from above.
Applying Cauchy–Schwarz over `x ∈ A` yields `|A * A| * 2 ^ d ≤ |A| ^ 2`, `|A + A| ^ 2 ≤ |A| ^ 3`,
and `|A| ≥ 2 ^ d`, so the image of `A` under a real embedding has sum-product ratio at most
`2 - c` for a fixed `c > 0` independent of `d`.

## Main results

MathlibExt.Combinatorics.RealSumProductExponentWanted.bloomSawinSchildkrautZhelezovRefutation_holds:
the real sum-product exponent is less than `2`.

## References

* Thomas F. Bloom, Will Sawin, Carl Schildkraut, and Dmitrii Zhelezov, The sum-product
  conjecture is false for real numbers, arXiv:2605.28781 (2026),
  https://arxiv.org/abs/2605.28781
-/

public section

namespace MathlibExt.Combinatorics.RealSumProductExponentWanted

open MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open Finset Filter
open scoped ENNReal NNReal Pointwise nonZeroDivisors

/-! ### A counting form of Blichfeldt's principle -/

/- If the measure of `s` exceeds `k` times the measure of a fundamental domain of `L`, then some
point lies in more than `k` translates of `s`. -/
private theorem exists_finset_vadd_mem {E L : Type*} [MeasurableSpace E] {μ : Measure E}
    {F s : Set E} [AddGroup L] [Countable L] [AddAction L E] [MeasurableSpace L]
    [MeasurableVAdd L E] [VAddInvariantMeasure L E μ] (fund : IsAddFundamentalDomain L F μ)
    (hS : NullMeasurableSet s μ) (k : ℕ) (h : k * μ F < μ s) :
    ∃ (y : E) (T : Finset L), k < T.card ∧ ∀ g ∈ T, y ∈ g +ᵥ s := by
  by_contra! hc
  have hpt : ∀ y, ∑' g : L, (g +ᵥ s).indicator (1 : E → ℝ≥0∞) y ≤ (k : ℝ≥0∞) := by
    intro y
    have h1 : ∑' g : L, (g +ᵥ s).indicator (1 : E → ℝ≥0∞) y =
        ∑' g : L, {g : L | y ∈ g +ᵥ s}.indicator (1 : L → ℝ≥0∞) g := rfl
    rw [h1, ← _root_.tsum_subtype]
    simp only [Pi.one_apply]
    rw [ENNReal.tsum_set_one]
    by_contra! hk
    have hk' : ((k + 1 : ℕ) : ℕ∞) ≤ {g : L | y ∈ g +ᵥ s}.encard := by
      have : (k : ℕ∞) < {g : L | y ∈ g +ᵥ s}.encard := by exact_mod_cast hk
      exact_mod_cast Order.add_one_le_of_lt this
    obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq hk'
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    obtain ⟨g, hg, hgy⟩ := hc y htf.toFinset (by
      rw [← Set.ncard_eq_toFinset_card t htf, Set.ncard_def, htc]
      exact Nat.lt_succ_self k)
    exact hgy (hts ((Set.Finite.mem_toFinset htf).mp hg))
  have hle : μ s ≤ k * μ F := by
    rw [fund.measure_eq_tsum s]
    calc ∑' g : L, μ ((g +ᵥ s) ∩ F)
        = ∑' g : L, ∫⁻ y in F, (g +ᵥ s).indicator (1 : E → ℝ≥0∞) y ∂μ := by
          congr 1; ext g
          rw [lintegral_indicator_one₀
              ((hS.vadd g).mono_ac Measure.restrict_le_self.absolutelyContinuous),
            Measure.restrict_apply₀
              ((hS.vadd g).mono_ac Measure.restrict_le_self.absolutelyContinuous)]
      _ = ∫⁻ y in F, ∑' g : L, (g +ᵥ s).indicator (1 : E → ℝ≥0∞) y ∂μ := by
          rw [lintegral_tsum]
          intro g
          exact aemeasurable_one.indicator₀
            ((hS.vadd g).mono_ac Measure.restrict_le_self.absolutelyContinuous)
      _ ≤ ∫⁻ _ in F, (k : ℝ≥0∞) ∂μ := lintegral_mono hpt
      _ = k * μ F := by rw [setLIntegral_const]
  exact absurd h (not_lt.mpr hle)

open scoped Classical in
/- If the Minkowski bound times `k` is less than the volume of `convexBodyLT K f`, then more than
`k` algebraic integers `a` satisfy `w a < f w` at every infinite place `w`. -/
private theorem exists_many_lt (K : Type*) [Field K] [NumberField K]
    {f : InfinitePlace K → ℝ≥0} (k : ℕ)
    (h : k * minkowskiBound K 1 < volume (convexBodyLT K f)) :
    ∃ T : Finset (𝓞 K), k < T.card ∧ ∀ a ∈ T, ∀ w : InfinitePlace K, w (a : K) < f w := by
  have h_fund := ZSpan.isAddFundamentalDomain' (fractionalIdealLatticeBasis K 1) volume
  have : Countable
      (Submodule.span ℤ (Set.range (fractionalIdealLatticeBasis K 1))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (fractionalIdealLatticeBasis K 1)))
    infer_instance
  have h_vol : (k : ℝ≥0∞) * volume (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K 1)) <
      volume ((2⁻¹ : ℝ) • convexBodyLT K f) := by
    rw [Measure.addHaar_smul_of_nonneg volume (by simp : 0 ≤ (2 : ℝ)⁻¹),
      ← ENNReal.mul_lt_mul_iff_left (pow_ne_zero (finrank ℝ (mixedSpace K)) (two_ne_zero' _))
        (by finiteness), ENNReal.ofReal_pow (by simp : 0 ≤ (2 : ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos zero_lt_two]
    rw [ENNReal.ofReal_ofNat]
    have hc : (2⁻¹ : ℝ≥0∞) ^ finrank ℝ (mixedSpace K) * volume (convexBodyLT K f) *
        2 ^ finrank ℝ (mixedSpace K) = volume (convexBodyLT K f) := by
      rw [mul_right_comm, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
        one_pow, one_mul]
    rw [hc]
    calc (k : ℝ≥0∞) * volume (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K 1)) *
          2 ^ finrank ℝ (mixedSpace K) = k * minkowskiBound K 1 := by
          rw [minkowskiBound, mul_assoc]
      _ < _ := h
  obtain ⟨y, T, hT, hy⟩ := exists_finset_vadd_mem h_fund
    (Convex.nullMeasurableSet volume ((convexBodyLT_convex K f).smul (2⁻¹ : ℝ))) k h_vol
  obtain ⟨g₀, hg₀⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  have hmem : ∀ g ∈ T, ∃ a : 𝓞 K, mixedEmbedding K (a : K) =
      ((g : mixedSpace K) - g₀) ∧ ∀ w : InfinitePlace K, w (a : K) < f w := by
    intro g hg
    have hin : ((g : mixedSpace K) - g₀) ∈ convexBodyLT K f := by
      obtain ⟨v, hv, hvy⟩ := Set.mem_vadd_set.mp (hy g hg)
      obtain ⟨v₀, hv₀, hvy₀⟩ := Set.mem_vadd_set.mp (hy g₀ hg₀)
      obtain ⟨a, ha, rfl⟩ := hv
      obtain ⟨a₀, ha₀, rfl⟩ := hv₀
      have he : (g : mixedSpace K) - g₀ = (2⁻¹ : ℝ) • a₀ + (2⁻¹ : ℝ) • (-a) := by
        have h1 : (g : mixedSpace K) + (2⁻¹ : ℝ) • a = g₀ + (2⁻¹ : ℝ) • a₀ := by
          rw [← hvy₀] at hvy
          simpa [AddSubgroup.vadd_def, vadd_eq_add] using hvy
        rw [smul_neg]
        linear_combination (exp := 1) h1
      rw [he]
      exact convexBodyLT_convex K f ha₀ (convexBodyLT_neg_mem K f a ha) (by norm_num)
        (by norm_num) (by norm_num)
    have hlat : ((g : mixedSpace K) - g₀) ∈
        Submodule.span ℤ (Set.range (fractionalIdealLatticeBasis K 1)) :=
      Submodule.sub_mem _ g.2 g₀.2
    rw [mem_span_fractionalIdealLatticeBasis] at hlat
    obtain ⟨x, hx, hxe⟩ := hlat
    have hx' : x ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by simpa using hx
    obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hx'
    exact ⟨a, hxe, (convexBodyLT_mem K f).mp (hxe ▸ hin)⟩
  choose! φ hφ using hmem
  refine ⟨T.image φ, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact hT
    · intro g hg g' hg' he
      have he' : (g : mixedSpace K) = g' := by
        have : ((g : mixedSpace K) - g₀) = ((g' : mixedSpace K) - g₀) := by
          rw [← (hφ g hg).1, ← (hφ g' hg').1, show φ g = φ g' from he]
        simpa using this
      exact Subtype.ext he'
  · intro a ha
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
    exact (hφ g hg).2

/-! ### Counting algebraic integers in boxes of a totally real field -/

open scoped Classical in
private theorem minkowskiBound_one_eq (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    minkowskiBound K 1 = (NNReal.sqrt ‖discr K‖₊ : ℝ≥0∞) * 2 ^ finrank ℚ K := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
    FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis,
    IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_mul]

open scoped Classical in
private theorem volume_convexBodyLT_eq (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (f : InfinitePlace K → ℝ≥0) :
    volume (convexBodyLT K f) = 2 ^ finrank ℚ K * ((∏ w, f w : ℝ≥0) : ℝ≥0∞) := by
  rw [convexBodyLT_volume, convexBodyLTFactor, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero,
    mul_one, ← IsTotallyReal.finrank]
  simp [IsTotallyReal.mult_eq]

/- Every finite set of algebraic integers containing all `a` with `w a < f w` at each place `w`
has at least `∏ w, f w / √|disc K|` elements. -/
private theorem prod_le_sqrt_discr_mul_card (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] (f : InfinitePlace K → ℝ≥0) (S : Finset (𝓞 K))
    (hS : ∀ a : 𝓞 K, (∀ w : InfinitePlace K, w (a : K) < f w) → a ∈ S) :
    ∏ w, (f w : ℝ) ≤ √|(discr K : ℝ)| * S.card := by
  classical
  by_contra! hlt
  have key : (S.card : ℝ≥0) * NNReal.sqrt ‖discr K‖₊ < ∏ w, f w := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    rw [Int.norm_eq_abs, mul_comm]
    exact_mod_cast hlt
  have h : (S.card : ℝ≥0∞) * minkowskiBound K 1 < volume (convexBodyLT K f) := by
    rw [minkowskiBound_one_eq, volume_convexBodyLT_eq, ← mul_assoc, mul_comm (2 ^ _ : ℝ≥0∞)]
    have h2 : (2 : ℝ≥0∞) ^ finrank ℚ K ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2' : (2 : ℝ≥0∞) ^ finrank ℚ K ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [ENNReal.mul_lt_mul_iff_left h2 h2']
    exact_mod_cast key
  obtain ⟨T, hT, hTS⟩ := exists_many_lt K S.card h
  have hsub : T ⊆ S := fun a ha => hS a (hTS a ha)
  exact absurd (Finset.card_le_card hsub) (not_le.mpr hT)

private theorem exists_one_le (K : Type*) [Field K] [NumberField K] (a : 𝓞 K) (ha : a ≠ 0) :
    ∃ w : InfinitePlace K, 1 ≤ w (a : K) := by
  by_contra! h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact absurd (one_le_of_lt_one ha (fun z _ => h z)) (not_le.mpr (h w))

/- The real embedding attached to an infinite place of a totally real field. -/
private noncomputable def emb (K : Type*) [Field K] [IsTotallyReal K] (w : InfinitePlace K) :
    K →+* ℝ :=
  embedding_of_isReal (IsTotallyReal.isReal w)

private theorem abs_emb (K : Type*) [Field K] [IsTotallyReal K] (w : InfinitePlace K) (x : K) :
    |emb K w x| = w x := by
  rw [← Real.norm_eq_abs]
  exact norm_embedding_of_isReal _ x

/- Distinct algebraic integers differ by at least `1` at some place, so the integer parts of
their real embeddings determine them. -/
private theorem floor_injective (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    Function.Injective (fun (a : 𝓞 K) (w : InfinitePlace K) => ⌊emb K w (a : K)⌋) := by
  intro a b hab
  by_contra hne
  obtain ⟨w, hw⟩ := exists_one_le K (a - b) (sub_ne_zero.mpr hne)
  have h1 : 1 ≤ |emb K w (a : K) - emb K w (b : K)| := by
    rw [← map_sub, abs_emb]
    simpa using hw
  have h2 : |emb K w (a : K) - emb K w (b : K)| < 1 :=
    Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hab w)
  linarith

private theorem floor_mem_piFinset (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    [DecidableEq (InfinitePlace K)] (c : InfinitePlace K → ℝ) (x : K) (hx : ∀ w, w x ≤ c w) :
    (fun w => ⌊emb K w x⌋) ∈ Fintype.piFinset (fun w => Icc ⌊-c w⌋ ⌊c w⌋) := by
  rw [Fintype.mem_piFinset]
  intro w
  have hb : |emb K w x| ≤ c w := by rw [abs_emb]; exact hx w
  rw [mem_Icc]
  exact ⟨Int.floor_le_floor (by linarith [neg_abs_le (emb K w x)]),
    Int.floor_le_floor (le_trans (le_abs_self _) hb)⟩

private theorem boxSet_finite (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (c : InfinitePlace K → ℝ) : {a : 𝓞 K | ∀ w, w (a : K) ≤ c w}.Finite := by
  classical
  refine Set.Finite.of_finite_image ?_ (floor_injective K).injOn
  refine (Fintype.piFinset (fun w => Icc ⌊-c w⌋ ⌊c w⌋)).finite_toSet.subset ?_
  rintro _ ⟨a, ha, rfl⟩
  exact floor_mem_piFinset K c a ha

/- The algebraic integers `a` with `w a ≤ c w` at every infinite place `w`. -/
private noncomputable def box (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (c : InfinitePlace K → ℝ) : Finset (𝓞 K) :=
  (boxSet_finite K c).toFinset

private theorem mem_box {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    {c : InfinitePlace K → ℝ} {a : 𝓞 K} : a ∈ box K c ↔ ∀ w, w (a : K) ≤ c w := by
  simp [box]

private theorem card_box_le_prod (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (c : InfinitePlace K → ℝ) (hc : ∀ w, 0 ≤ c w) :
    ((box K c).card : ℝ) ≤ ∏ w, (2 * c w + 2) := by
  classical
  let φ : 𝓞 K → (InfinitePlace K → ℤ) := fun a w => ⌊emb K w (a : K)⌋
  have hmaps : ∀ a ∈ box K c, φ a ∈ Fintype.piFinset (fun w => Icc ⌊-c w⌋ ⌊c w⌋) :=
    fun a ha => floor_mem_piFinset K c a (mem_box.mp ha)
  calc ((box K c).card : ℝ) = ((box K c).image φ).card := by
        rw [card_image_of_injective _ (floor_injective K)]
    _ ≤ (Fintype.piFinset (fun w => Icc ⌊-c w⌋ ⌊c w⌋)).card := by
        exact_mod_cast card_le_card (image_subset_iff.mpr hmaps)
    _ = ∏ w, ((Icc ⌊-c w⌋ ⌊c w⌋).card : ℝ) := by rw [Fintype.card_piFinset]; push_cast; rfl
    _ ≤ ∏ w, (2 * c w + 2) := by
        refine Finset.prod_le_prod₀ (fun w _ => by positivity) (fun w _ => ?_)
        rw [Int.card_Icc]
        have h1 : (⌊c w⌋ : ℝ) ≤ c w := Int.floor_le _
        have h2 : -c w - 1 < (⌊-c w⌋ : ℝ) := by
          have := Int.lt_floor_add_one (-c w); linarith
        rcases le_or_gt 0 (⌊c w⌋ + 1 - ⌊-c w⌋) with h | h
        · rw [show ((⌊c w⌋ + 1 - ⌊-c w⌋).toNat : ℝ) = ((⌊c w⌋ + 1 - ⌊-c w⌋ : ℤ) : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg h]
          push_cast
          linarith
        · rw [Int.toNat_of_nonpos h.le]
          push_cast
          linarith [hc w]

private theorem card_box_le (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (c : InfinitePlace K → ℝ) (hc : ∀ w, 1 ≤ c w) :
    ((box K c).card : ℝ) ≤ 4 ^ Fintype.card (InfinitePlace K) * ∏ w, c w := by
  refine (card_box_le_prod K c (fun w => by linarith [hc w])).trans ?_
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun w _ => by linarith [hc w]) (fun w _ => by linarith [hc w])

private theorem le_card_box (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (c : InfinitePlace K → ℝ) (hc : ∀ w, 0 ≤ c w) :
    ∏ w, c w ≤ √|(discr K : ℝ)| * (box K c).card :=
  prod_le_sqrt_discr_mul_card K (fun w => ⟨c w, hc w⟩) _ fun _ ha =>
    mem_box.mpr fun w => (ha w).le

/-! ### Shapes of boxes -/

private theorem exists_shapes (ι : Type*) [Fintype ι] (hd : 0 < Fintype.card ι)
    (L : ℕ) :
    ∃ Sh : Finset (ι → ℤ), (∀ k ∈ Sh, ∀ w, -(2 * L : ℤ) ≤ k w ∧ k w ≤ 2 * L) ∧
      (∀ k ∈ Sh, 0 ≤ ∑ w, k w ∧ ∑ w, k w < Fintype.card ι) ∧
      (2 * L + 1) ^ (Fintype.card ι - 1) ≤ Sh.card := by
  classical
  set d := Fintype.card ι with hd_def
  let S0 : Finset (ι → ℤ) := Fintype.piFinset (fun _ => Icc (-(L : ℤ)) L)
  have hIcc : (Icc (-(L : ℤ)) L).card = 2 * L + 1 := by
    rw [Int.card_Icc]; omega
  have hS0 : S0.card = (2 * L + 1) ^ d := by
    simp only [S0, Fintype.card_piFinset, hIcc, prod_const, card_univ, hd_def]
  let f : (ι → ℤ) → ℤ := fun k => (∑ w, k w) / d
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hsum : ∀ k ∈ S0, -(L * d : ℤ) ≤ ∑ w, k w ∧ ∑ w, k w ≤ L * d := by
    intro k hk
    rw [Fintype.mem_piFinset] at hk
    constructor
    · calc -(L * d : ℤ) = ∑ _w : ι, (-(L : ℤ)) := by simp [hd_def]; ring
        _ ≤ ∑ w, k w := sum_le_sum fun w _ => (mem_Icc.mp (hk w)).1
    · calc ∑ w, k w ≤ ∑ _w : ι, (L : ℤ) := sum_le_sum fun w _ => (mem_Icc.mp (hk w)).2
        _ = L * d := by simp [hd_def]; ring
  have hf : ∀ k ∈ S0, f k ∈ Icc (-(L : ℤ)) L := by
    intro k hk
    obtain ⟨h1, h2⟩ := hsum k hk
    rw [mem_Icc]
    constructor
    · exact Int.le_ediv_of_mul_le hdz (by linarith)
    · exact Int.ediv_le_of_le_mul hdz (by linarith)
  have hne : (Icc (-(L : ℤ)) L).Nonempty := nonempty_Icc.mpr (by omega)
  have hn : (Icc (-(L : ℤ)) L).card * (2 * L + 1) ^ (d - 1) ≤ S0.card := by
    rw [hIcc, hS0, ← pow_succ']
    exact le_of_eq (by congr 1; omega)
  obtain ⟨j, -, hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hf hne hn
  let g : (ι → ℤ) → (ι → ℤ) := fun k w => k w - j
  have hg : Function.Injective g := by
    intro a b hab
    funext w
    have := congrFun hab w
    simp only [g] at this
    omega
  refine ⟨(S0.filter fun k => f k = j).image g, ?_, ?_, ?_⟩
  · intro k hk w
    obtain ⟨k₀, hk₀, rfl⟩ := mem_image.mp hk
    obtain ⟨hk₀S, hk₀j⟩ := mem_filter.mp hk₀
    have hj' := hf k₀ hk₀S
    rw [hk₀j, mem_Icc] at hj'
    have := mem_Icc.mp ((Fintype.mem_piFinset.mp hk₀S) w)
    simp only [g]
    constructor <;> omega
  · intro k hk
    obtain ⟨k₀, hk₀, rfl⟩ := mem_image.mp hk
    obtain ⟨-, hk₀j⟩ := mem_filter.mp hk₀
    have hsub : ∑ w, g k₀ w = (∑ w, k₀ w) - d * j := by
      simp only [g, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hd_def]
    rw [hsub, ← hk₀j]
    have h1 := Int.emod_nonneg (∑ w, k₀ w) hdz.ne'
    have h2 := Int.emod_lt_of_pos (∑ w, k₀ w) hdz
    have h3 := Int.emod_def (∑ w, k₀ w) d
    simp only [f]
    constructor <;> linarith
  · rw [card_image_of_injective _ hg]
    exact hj

/-! ### Elementary estimates -/

private theorem prod_zpow_eq {ι : Type*} (a : ℝ) (ha : a ≠ 0) (s : Finset ι) (k : ι → ℤ) :
    ∏ w ∈ s, a ^ (k w) = a ^ (∑ w ∈ s, k w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [prod_insert hx, sum_insert hx, ih, zpow_add₀ ha]

private theorem four_zpow_min (a b : ℤ) :
    (4 : ℝ) ^ (min a b) = 2 ^ a * 2 ^ b * (2 : ℝ) ^ (-|a - b|) := by
  have h4 : (4 : ℝ) = 2 ^ (2 : ℤ) := by norm_num
  rw [h4, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

private theorem sum_zpow_neg_abs_le (c : ℤ) (s : Finset ℤ) :
    ∑ m ∈ s, (2 : ℝ) ^ (-|c - m|) ≤ 4 := by
  classical
  have hrw : ∀ m : ℤ, (2 : ℝ) ^ (-|c - m|) = (1 / 2 : ℝ) ^ (c - m).natAbs := by
    intro m
    rw [one_div, inv_pow, ← zpow_natCast, Int.natCast_natAbs, zpow_neg]
  simp_rw [hrw]
  rw [Finset.sum_comp (fun j => (1 / 2 : ℝ) ^ j) (fun m => (c - m).natAbs)]
  set I := s.image (fun m => (c - m).natAbs)
  have hfib : ∀ j ∈ I, ((s.filter fun m => (c - m).natAbs = j).card : ℝ) ≤ 2 := by
    intro j _
    have hsub : (s.filter fun m => (c - m).natAbs = j) ⊆ {c - j, c + j} := by
      intro m hm
      rw [mem_filter] at hm
      rw [mem_insert, mem_singleton]
      omega
    have := card_le_card hsub
    have h2 : ({c - (j : ℤ), c + j} : Finset ℤ).card ≤ 2 := card_le_two
    exact_mod_cast this.trans h2
  calc ∑ j ∈ I, (s.filter fun m => (c - m).natAbs = j).card • (1 / 2 : ℝ) ^ j
      ≤ ∑ j ∈ I, 2 * (1 / 2 : ℝ) ^ j := by
        refine sum_le_sum fun j hj => ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hfib j hj) (by positivity)
    _ ≤ ∑ j ∈ range (I.sup id + 1), 2 * (1 / 2 : ℝ) ^ j := by
        refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
        rw [mem_range]
        exact Nat.lt_succ_of_le (le_sup (f := id) hj)
    _ = 2 * ∑ j ∈ range (I.sup id + 1), (1 / 2 : ℝ) ^ j := by rw [mul_sum]
    _ ≤ 2 * 2 := by gcongr; exact sum_geometric_two_le _
    _ = 4 := by norm_num

private theorem sum_prod_zpow_neg_abs_le {ι : Type*} [Fintype ι] (N : ℤ)
    (Sh : Finset (ι → ℤ)) (hSh : ∀ k ∈ Sh, ∀ w, -N ≤ k w ∧ k w ≤ N) (k : ι → ℤ) :
    ∑ k' ∈ Sh, ∏ w, (2 : ℝ) ^ (-|k w - k' w|) ≤ 4 ^ Fintype.card ι := by
  classical
  have hsub : Sh ⊆ Fintype.piFinset (fun _ => Icc (-N) N) := by
    intro k' hk'
    rw [Fintype.mem_piFinset]
    intro w
    exact mem_Icc.mpr (hSh k' hk' w)
  calc ∑ k' ∈ Sh, ∏ w, (2 : ℝ) ^ (-|k w - k' w|)
      ≤ ∑ k' ∈ Fintype.piFinset (fun _ => Icc (-N) N), ∏ w, (2 : ℝ) ^ (-|k w - k' w|) :=
        sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => prod_nonneg fun _ _ => zpow_nonneg (by norm_num) _)
    _ = ∏ w, ∑ m ∈ Icc (-N) N, (2 : ℝ) ^ (-|k w - m|) :=
        (prod_univ_sum (t := fun _ => Icc (-N) N) (f := fun w m => (2 : ℝ) ^ (-|k w - m|))).symm
    _ ≤ ∏ _w : ι, (4 : ℝ) :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => zpow_nonneg (by norm_num) _)
          (fun w _ => sum_zpow_neg_abs_le _ _)
    _ = 4 ^ Fintype.card ι := by rw [prod_const, card_univ]

/-! ### The sets in one field -/

private theorem one_le_mul_four_zpow {t : ℝ} {n : ℕ} {z : ℤ} (hz : -(n : ℤ) ≤ z)
    (ht : 4 ^ n ≤ t) :
    1 ≤ t * 4 ^ z := by
  have h1 : (4 : ℝ) ^ (-(n : ℤ)) ≤ 4 ^ z := zpow_le_zpow_right₀ (by norm_num) hz
  rw [zpow_neg, zpow_natCast] at h1
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  calc (1 : ℝ) = 4 ^ n * (4 ^ n)⁻¹ := by field_simp
    _ ≤ t * 4 ^ z := mul_le_mul ht h1 (by positivity) (by linarith)

open scoped Classical in
private theorem main_field (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (R : ℝ)
    (hR : 1 ≤ R)
    (hΔ : √|(discr K : ℝ)| ≤ R ^ Fintype.card (InfinitePlace K))
    (L : ℕ) (t : ℝ) (ht : 256 ^ L ≤ t) :
    ∃ A : Finset (𝓞 K),
      (2 * L + 1 : ℝ) ^ (Fintype.card (InfinitePlace K) - 1) *
          t ^ Fintype.card (InfinitePlace K) ≤
        (64 * R ^ 2) ^ Fintype.card (InfinitePlace K) * A.card ∧
      (A.card : ℝ) ≤ (4 * (t * 16 ^ L)) ^ Fintype.card (InfinitePlace K) ∧
      ((A * A).card : ℝ) ≤ (8 * L + 1) ^ Fintype.card (InfinitePlace K) *
          64 ^ Fintype.card (InfinitePlace K) * t ^ (2 * Fintype.card (InfinitePlace K)) ∧
      ((A + A).card : ℝ) ≤ (8 * (t * 16 ^ L)) ^ Fintype.card (InfinitePlace K) := by
  classical
  set d := Fintype.card (InfinitePlace K) with hd
  have hd0 : 0 < d := Fintype.card_pos
  obtain ⟨Sh, hSh1, hSh2, hSh3⟩ := exists_shapes (InfinitePlace K) hd0 L
  have h256 : (1 : ℝ) ≤ 256 ^ L := one_le_pow₀ (by norm_num)
  have ht1 : 1 ≤ t := h256.trans ht
  have ht0 : 0 < t := by linarith
  have h16t : (4 : ℝ) ^ (2 * L) ≤ t := by
    rw [pow_mul]; norm_num
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num) L).trans ht
  have h256t : (4 : ℝ) ^ (4 * L) ≤ t ^ 2 := by
    rw [pow_mul]; norm_num
    exact ht.trans (by nlinarith)
  let Ak : (InfinitePlace K → ℤ) → Finset (𝓞 K) := fun k => box K (fun w => t * 4 ^ (k w))
  let A := Sh.biUnion Ak
  have hAk_sub : ∀ k ∈ Sh, Ak k ⊆ A := fun k hk => subset_biUnion_of_mem Ak hk
  -- lower bound for each box
  have hlow : ∀ k ∈ Sh, t ^ d ≤ R ^ d * (Ak k).card := by
    intro k hk
    have h1 := le_card_box K (fun w => t * 4 ^ (k w)) (fun w => by positivity)
    rw [prod_mul_distrib, prod_const, card_univ, prod_zpow_eq 4 (by norm_num)] at h1
    have h2 : (1 : ℝ) ≤ 4 ^ (∑ w, k w) := one_le_zpow₀ (by norm_num) (hSh2 k hk).1
    calc t ^ d ≤ t ^ d * 4 ^ (∑ w, k w) := le_mul_of_one_le_right (by positivity) h2
      _ ≤ √|(discr K : ℝ)| * (Ak k).card := h1
      _ ≤ R ^ d * (Ak k).card := mul_le_mul_of_nonneg_right hΔ (by positivity)
  -- intersections
  have hint : ∀ k ∈ Sh, ∀ k' ∈ Sh, ((Ak k ∩ Ak k').card : ℝ) ≤
      16 ^ d * t ^ d * ∏ w, (2 : ℝ) ^ (-|k w - k' w|) := by
    intro k hk k' hk'
    have hsub : Ak k ∩ Ak k' ⊆ box K (fun w => t * 4 ^ (min (k w) (k' w))) := by
      intro a ha
      rw [mem_inter] at ha
      rw [mem_box]
      intro w
      have h1 := mem_box.mp ha.1 w
      have h2 := mem_box.mp ha.2 w
      rcases le_total (k w) (k' w) with h | h
      · rw [min_eq_left h]; exact h1
      · rw [min_eq_right h]; exact h2
    have hc : ∀ w, 1 ≤ t * 4 ^ (min (k w) (k' w)) := by
      intro w
      refine one_le_mul_four_zpow (n := 2 * L) ?_ h16t
      have := (hSh1 k hk w).1
      have := (hSh1 k' hk' w).1
      push_cast
      omega
    have hb := card_box_le K _ hc
    have hprod : ∏ w, (t * (4 : ℝ) ^ (min (k w) (k' w))) =
        t ^ d * (2 ^ (∑ w, k w) * 2 ^ (∑ w, k' w) * ∏ w, (2 : ℝ) ^ (-|k w - k' w|)) := by
      rw [prod_mul_distrib, prod_const, card_univ]
      congr 1
      simp_rw [four_zpow_min]
      rw [prod_mul_distrib, prod_mul_distrib, prod_zpow_eq 2 (by norm_num),
        prod_zpow_eq 2 (by norm_num)]
    have hk1 : (2 : ℝ) ^ (∑ w, k w) ≤ 2 ^ d := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (hSh2 k hk).2.le
    have hk2 : (2 : ℝ) ^ (∑ w, k' w) ≤ 2 ^ d := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (hSh2 k' hk').2.le
    have hP : 0 ≤ ∏ w, (2 : ℝ) ^ (-|k w - k' w|) :=
      prod_nonneg fun _ _ => zpow_nonneg (by norm_num) _
    calc ((Ak k ∩ Ak k').card : ℝ)
        ≤ (box K (fun w => t * 4 ^ (min (k w) (k' w)))).card := by
          exact_mod_cast card_le_card hsub
      _ ≤ 4 ^ d * (t ^ d * (2 ^ (∑ w, k w) * 2 ^ (∑ w, k' w) *
            ∏ w, (2 : ℝ) ^ (-|k w - k' w|))) := by rw [← hprod]; exact hb
      _ ≤ 4 ^ d * (t ^ d * (2 ^ d * 2 ^ d * ∏ w, (2 : ℝ) ^ (-|k w - k' w|))) := by
          gcongr
      _ = 16 ^ d * t ^ d * ∏ w, (2 : ℝ) ^ (-|k w - k' w|) := by
          rw [show (16 : ℝ) ^ d = 4 ^ d * (2 ^ d * 2 ^ d) by
            rw [← mul_pow, ← mul_pow]; norm_num]
          ring
  have hrow : ∀ k ∈ Sh, ∑ k' ∈ Sh, ((Ak k ∩ Ak k').card : ℝ) ≤ 64 ^ d * t ^ d := by
    intro k hk
    calc ∑ k' ∈ Sh, ((Ak k ∩ Ak k').card : ℝ)
        ≤ ∑ k' ∈ Sh, 16 ^ d * t ^ d * ∏ w, (2 : ℝ) ^ (-|k w - k' w|) :=
          sum_le_sum fun k' hk' => hint k hk k' hk'
      _ = 16 ^ d * t ^ d * ∑ k' ∈ Sh, ∏ w, (2 : ℝ) ^ (-|k w - k' w|) := by rw [mul_sum]
      _ ≤ 16 ^ d * t ^ d * 4 ^ d := by
          gcongr
          exact sum_prod_zpow_neg_abs_le (2 * L : ℤ) Sh hSh1 k
      _ = 64 ^ d * t ^ d := by
          rw [show (64 : ℝ) ^ d = 16 ^ d * 4 ^ d by rw [← mul_pow]; norm_num]
          ring
  -- Cauchy-Schwarz
  let m : 𝓞 K → ℝ := fun x => ∑ k ∈ Sh, if x ∈ Ak k then (1 : ℝ) else 0
  have hcard1 : ∀ k ∈ Sh, ((Ak k).card : ℝ) = ∑ x ∈ A, if x ∈ Ak k then (1 : ℝ) else 0 := by
    intro k hk
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hAk_sub k hk)]
  have hcard2 : ∀ k ∈ Sh, ∀ k' ∈ Sh, ((Ak k ∩ Ak k').card : ℝ) =
      ∑ x ∈ A, (if x ∈ Ak k then (1 : ℝ) else 0) * (if x ∈ Ak k' then (1 : ℝ) else 0) := by
    intro k hk k' _
    simp_rw [ite_zero_mul_ite_zero, mul_one]
    rw [sum_boole]
    congr 2
    ext x
    simp only [mem_filter, mem_inter]
    constructor
    · rintro ⟨hx, hx'⟩; exact ⟨hAk_sub k hk hx, hx, hx'⟩
    · rintro ⟨-, hx, hx'⟩; exact ⟨hx, hx'⟩
  have hS1 : ∑ k ∈ Sh, ((Ak k).card : ℝ) = ∑ x ∈ A, m x := by
    rw [sum_congr rfl hcard1, sum_comm]
  have hS2 : ∑ k ∈ Sh, ∑ k' ∈ Sh, ((Ak k ∩ Ak k').card : ℝ) = ∑ x ∈ A, m x ^ 2 := by
    rw [sum_congr rfl fun k hk => sum_congr rfl fun k' hk' => hcard2 k hk k' hk']
    have hm : ∀ x, m x ^ 2 = ∑ k ∈ Sh, ∑ k' ∈ Sh,
        (if x ∈ Ak k then (1 : ℝ) else 0) * (if x ∈ Ak k' then (1 : ℝ) else 0) := by
      intro x; rw [sq, sum_mul_sum]
    rw [sum_congr rfl fun x _ => hm x]
    calc ∑ k ∈ Sh, ∑ k' ∈ Sh, ∑ x ∈ A,
          (if x ∈ Ak k then (1 : ℝ) else 0) * (if x ∈ Ak k' then (1 : ℝ) else 0)
        = ∑ k ∈ Sh, ∑ x ∈ A, ∑ k' ∈ Sh,
          (if x ∈ Ak k then (1 : ℝ) else 0) * (if x ∈ Ak k' then (1 : ℝ) else 0) :=
          sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  have hCS : (∑ x ∈ A, m x) ^ 2 ≤ A.card * ∑ x ∈ A, m x ^ 2 :=
    sq_sum_le_card_mul_sum_sq (s := A) (f := m)
  have hShpos : (0 : ℝ) < Sh.card := by
    have : 0 < (2 * L + 1) ^ (d - 1) := by positivity
    exact_mod_cast this.trans_le hSh3
  have hlowsum : (Sh.card : ℝ) * t ^ d ≤ R ^ d * ∑ k ∈ Sh, ((Ak k).card : ℝ) := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hlow
  have hupsum : ∑ k ∈ Sh, ∑ k' ∈ Sh, ((Ak k ∩ Ak k').card : ℝ) ≤ Sh.card * (64 ^ d * t ^ d) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hrow
  have hRd : (0 : ℝ) < R ^ d := by positivity
  have htd : (0 : ℝ) < t ^ d := by positivity
  have hmain : (Sh.card : ℝ) * t ^ d ≤ (64 * R ^ 2) ^ d * A.card := by
    have h1 : ((Sh.card : ℝ) * t ^ d) ^ 2 ≤
        (R ^ d) ^ 2 * (A.card * (Sh.card * (64 ^ d * t ^ d))) := by
      calc ((Sh.card : ℝ) * t ^ d) ^ 2 ≤ (R ^ d * ∑ k ∈ Sh, ((Ak k).card : ℝ)) ^ 2 := by
            gcongr
        _ = (R ^ d) ^ 2 * (∑ x ∈ A, m x) ^ 2 := by rw [hS1, mul_pow]
        _ ≤ (R ^ d) ^ 2 * (A.card * ∑ x ∈ A, m x ^ 2) := by gcongr
        _ ≤ (R ^ d) ^ 2 * (A.card * (Sh.card * (64 ^ d * t ^ d))) := by
            rw [← hS2]; gcongr
    have h2 : (64 * R ^ 2) ^ d = (R ^ d) ^ 2 * 64 ^ d := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 d, pow_mul]; ring
    rw [h2]
    have hpos : (0 : ℝ) < Sh.card * t ^ d := by positivity
    nlinarith [hpos]
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · calc (2 * L + 1 : ℝ) ^ (d - 1) * t ^ d ≤ Sh.card * t ^ d := by
          gcongr; exact_mod_cast hSh3
      _ ≤ (64 * R ^ 2) ^ d * A.card := hmain
  · have hsub : A ⊆ box K (fun _ => t * 16 ^ L) := by
      intro a ha
      obtain ⟨k, hk, hak⟩ := mem_biUnion.mp ha
      rw [mem_box]
      intro w
      refine (mem_box.mp hak w).trans ?_
      gcongr
      have h := (hSh1 k hk w).2
      calc (4 : ℝ) ^ (k w) ≤ 4 ^ ((2 * L : ℕ) : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
        _ = 16 ^ L := by rw [zpow_natCast, pow_mul]; norm_num
    have hc : ∀ _w : InfinitePlace K, (1 : ℝ) ≤ t * 16 ^ L :=
      fun _ => one_le_mul_of_one_le_of_one_le ht1 (one_le_pow₀ (by norm_num))
    calc (A.card : ℝ) ≤ (box K (fun _ => t * 16 ^ L)).card := by exact_mod_cast card_le_card hsub
      _ ≤ 4 ^ d * ∏ _w : InfinitePlace K, (t * 16 ^ L) := card_box_le K _ hc
      _ = (4 * (t * 16 ^ L)) ^ d := by rw [prod_const, card_univ, ← hd]; ring
  · -- products
    let Sh2 := image₂ (fun k k' : InfinitePlace K → ℤ => k + k') Sh Sh
    let C : (InfinitePlace K → ℤ) → Finset (𝓞 K) := fun k => box K (fun w => t ^ 2 * 4 ^ (k w))
    have hsub : A * A ⊆ Sh2.biUnion C := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hx
      obtain ⟨k, hk, hak⟩ := mem_biUnion.mp ha
      obtain ⟨k', hk', hbk⟩ := mem_biUnion.mp hb
      refine mem_biUnion.mpr ⟨k + k', mem_image₂_of_mem hk hk', ?_⟩
      rw [mem_box]
      intro w
      have h1 := mem_box.mp hak w
      have h2 := mem_box.mp hbk w
      rw [show ((a * b : 𝓞 K) : K) = (a : K) * b from rfl, map_mul, Pi.add_apply,
        zpow_add₀ (by norm_num)]
      calc w (a : K) * w (b : K) ≤ (t * 4 ^ (k w)) * (t * 4 ^ (k' w)) :=
            mul_le_mul h1 h2 (apply_nonneg _ _) (by positivity)
        _ = t ^ 2 * (4 ^ (k w) * 4 ^ (k' w)) := by ring
    have hC : ∀ k'' ∈ Sh2, ((C k'').card : ℝ) ≤ 64 ^ d * t ^ (2 * d) := by
      intro k'' hk''
      obtain ⟨k, hk, k', hk', rfl⟩ := mem_image₂.mp hk''
      have hc : ∀ w, 1 ≤ t ^ 2 * 4 ^ ((k + k') w) := by
        intro w
        refine one_le_mul_four_zpow (n := 4 * L) ?_ h256t
        have := (hSh1 k hk w).1
        have := (hSh1 k' hk' w).1
        simp only [Pi.add_apply]
        push_cast
        omega
      have hb := card_box_le K _ hc
      rw [prod_mul_distrib, prod_const, card_univ, prod_zpow_eq 4 (by norm_num), ← hd] at hb
      have hsum : ∑ w, (k + k') w ≤ ((2 * d : ℕ) : ℤ) := by
        simp only [Pi.add_apply, sum_add_distrib]
        have := (hSh2 k hk).2
        have := (hSh2 k' hk').2
        push_cast
        omega
      have h4 : (4 : ℝ) ^ (∑ w, (k + k') w) ≤ 4 ^ (2 * d) := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ (by norm_num) hsum
      calc ((C (k + k')).card : ℝ) ≤ 4 ^ d * ((t ^ 2) ^ d * 4 ^ (∑ w, (k + k') w)) := hb
        _ ≤ 4 ^ d * ((t ^ 2) ^ d * 4 ^ (2 * d)) := by gcongr
        _ = 64 ^ d * t ^ (2 * d) := by
          rw [← pow_mul, pow_mul (4 : ℝ) 2 d, show (64 : ℝ) ^ d = 4 ^ d * (4 ^ 2) ^ d by
            rw [← mul_pow]; norm_num, mul_comm 2 d]
          ring
    have hSh2card : (Sh2.card : ℝ) ≤ (8 * L + 1) ^ d := by
      have hsub2 : Sh2 ⊆ Fintype.piFinset (fun _ => Icc (-(4 * L : ℤ)) (4 * L)) := by
        intro k'' hk''
        obtain ⟨k, hk, k', hk', rfl⟩ := mem_image₂.mp hk''
        rw [Fintype.mem_piFinset]
        intro w
        have := hSh1 k hk w
        have := hSh1 k' hk' w
        rw [mem_Icc, Pi.add_apply]
        constructor <;> omega
      have hcard : (Fintype.piFinset (fun _ : InfinitePlace K => Icc (-(4 * L : ℤ)) (4 * L))).card =
          (8 * L + 1) ^ d := by
        rw [Fintype.card_piFinset, prod_const, card_univ, ← hd, Int.card_Icc]
        congr 1
        omega
      have := card_le_card hsub2
      rw [hcard] at this
      exact_mod_cast this
    calc ((A * A).card : ℝ) ≤ (Sh2.biUnion C).card := by exact_mod_cast card_le_card hsub
      _ ≤ ∑ k'' ∈ Sh2, ((C k'').card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _k'' ∈ Sh2, (64 ^ d * t ^ (2 * d) : ℝ) := sum_le_sum hC
      _ = Sh2.card * (64 ^ d * t ^ (2 * d)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (8 * L + 1) ^ d * (64 ^ d * t ^ (2 * d)) := by gcongr
      _ = (8 * L + 1) ^ d * 64 ^ d * t ^ (2 * d) := by ring
  · -- sums
    have hsub : A + A ⊆ box K (fun _ => 2 * (t * 16 ^ L)) := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
      have hA : ∀ y ∈ A, ∀ w : InfinitePlace K, w (y : K) ≤ t * 16 ^ L := by
        intro y hy w
        obtain ⟨k, hk, hyk⟩ := mem_biUnion.mp hy
        refine (mem_box.mp hyk w).trans ?_
        gcongr
        have h := (hSh1 k hk w).2
        calc (4 : ℝ) ^ (k w) ≤ 4 ^ ((2 * L : ℕ) : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
          _ = 16 ^ L := by rw [zpow_natCast, pow_mul]; norm_num
      rw [mem_box]
      intro w
      rw [show ((a + b : 𝓞 K) : K) = (a : K) + b from rfl]
      calc w ((a : K) + b) ≤ w (a : K) + w (b : K) := w.1.add_le _ _
        _ ≤ t * 16 ^ L + t * 16 ^ L := add_le_add (hA a ha w) (hA b hb w)
        _ = 2 * (t * 16 ^ L) := by ring
    have hc : ∀ _w : InfinitePlace K, (1 : ℝ) ≤ 2 * (t * 16 ^ L) := by
      intro _
      have : (1 : ℝ) ≤ t * 16 ^ L := one_le_mul_of_one_le_of_one_le ht1 (one_le_pow₀ (by norm_num))
      linarith
    calc ((A + A).card : ℝ) ≤ (box K (fun _ => 2 * (t * 16 ^ L))).card := by
          exact_mod_cast card_le_card hsub
      _ ≤ 4 ^ d * ∏ _w : InfinitePlace K, (2 * (t * 16 ^ L)) := card_box_le K _ hc
      _ = (8 * (t * 16 ^ L)) ^ d := by
          rw [prod_const, card_univ, ← hd, ← mul_pow]; ring

/-! ### The exponent -/

private theorem log_bound {n p s Q : ℝ} {d : ℕ} (hn : 1 ≤ n) (hp : 0 < p) (hs : 0 < s) (hQ : 4 ≤ Q)
    (hA : p * 2 ^ d ≤ n ^ 2) (hB : n ≤ Q ^ d) (hC : s ^ 2 ≤ n ^ 3) :
    Real.log (max s p) ≤ (2 - Real.log 2 / Real.log Q) * Real.log n := by
  have hn0 : 0 < n := by linarith
  have hln : 0 ≤ Real.log n := Real.log_nonneg hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlQ : 2 * Real.log 2 ≤ Real.log Q := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num; linarith)
  have hlQ0 : 0 < Real.log Q := by linarith
  have hc0 : Real.log 2 / Real.log Q ≤ 1 / 2 := by
    rw [div_le_iff₀ hlQ0]; linarith
  have h1 : Real.log n ≤ d * Real.log Q := by
    rw [← Real.log_pow]
    exact Real.log_le_log hn0 hB
  have h2 : Real.log 2 / Real.log Q * Real.log n ≤ d * Real.log 2 := by
    calc Real.log 2 / Real.log Q * Real.log n ≤ Real.log 2 / Real.log Q * (d * Real.log Q) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hl2.le hlQ0.le)
      _ = d * Real.log 2 := by field_simp
  have h3 : Real.log p + d * Real.log 2 ≤ 2 * Real.log n := by
    have := Real.log_le_log (by positivity) hA
    rwa [Real.log_mul hp.ne' (by positivity), Real.log_pow, Real.log_pow] at this
  have h4 : 2 * Real.log s ≤ 3 * Real.log n := by
    have := Real.log_le_log (by positivity) hC
    rwa [Real.log_pow, Real.log_pow] at this
  rcases le_total s p with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

private theorem ineq_AA {d L : ℕ} {R' t n p : ℝ} (hR1 : 1 ≤ R')
    (hL1 : (2 : ℝ) ^ 22 * R' ^ 4 ≤ 2 * L + 1)
    (hLd : ((2 * L + 1 : ℝ)) ^ 2 ≤ 2 ^ d) (hd1 : 1 ≤ d) (ht0 : 0 < t)
    (h1 : (2 * L + 1 : ℝ) ^ (d - 1) * t ^ d ≤ (64 * R' ^ 2) ^ d * n)
    (h3 : p ≤ (8 * L + 1) ^ d * 64 ^ d * t ^ (2 * d)) : p * 2 ^ d ≤ n ^ 2 := by
  have hY : (0 : ℝ) < (64 * R' ^ 2) ^ d := by positivity
  have hkey : (8 * L + 1 : ℝ) * 64 * 4 * (64 * R' ^ 2) ^ 2 ≤ (2 * L + 1) ^ 2 := by
    have hR4 : (0 : ℝ) ≤ R' ^ 4 := by positivity
    have e : (8 * L + 1 : ℝ) * 64 * 4 * (64 * R' ^ 2) ^ 2 = (8 * L + 1) * (2 ^ 20 * R' ^ 4) := by
      ring
    rw [e]
    have hL0 : (0 : ℝ) ≤ L := by positivity
    have h8 : (8 * L + 1 : ℝ) ≤ 4 * (2 * L + 1) := by linarith
    calc (8 * L + 1 : ℝ) * (2 ^ 20 * R' ^ 4) ≤ 4 * (2 * L + 1) * (2 ^ 20 * R' ^ 4) :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = (2 * L + 1) * (2 ^ 22 * R' ^ 4) := by ring
      _ ≤ (2 * L + 1) * (2 * L + 1) := mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = (2 * L + 1) ^ 2 := by ring
  have hkeyd : ((8 * L + 1 : ℝ) * 64 * 4 * (64 * R' ^ 2) ^ 2) ^ d ≤ ((2 * L + 1) ^ 2) ^ d :=
    pow_le_pow_left₀ (by positivity) hkey d
  have hk1 : (2 * L + 1 : ℝ) ^ d * t ^ d ≤ (2 * L + 1) * ((64 * R' ^ 2) ^ d * n) := by
    have e : (2 * L + 1 : ℝ) ^ d = (2 * L + 1) * (2 * L + 1) ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hk2 : ((2 * L + 1 : ℝ) ^ d * t ^ d) ^ 2 ≤ 2 ^ d * ((64 * R' ^ 2) ^ d) ^ 2 * n ^ 2 := by
    calc ((2 * L + 1 : ℝ) ^ d * t ^ d) ^ 2 ≤ ((2 * L + 1) * ((64 * R' ^ 2) ^ d * n)) ^ 2 := by
          gcongr
      _ = (2 * L + 1) ^ 2 * (((64 * R' ^ 2) ^ d) ^ 2 * n ^ 2) := by ring
      _ ≤ 2 ^ d * (((64 * R' ^ 2) ^ d) ^ 2 * n ^ 2) := by gcongr
      _ = 2 ^ d * ((64 * R' ^ 2) ^ d) ^ 2 * n ^ 2 := by ring
  have e : ((8 * L + 1 : ℝ) * 64 * 4 * (64 * R' ^ 2) ^ 2) ^ d * (t ^ d) ^ 2 =
      ((8 * L + 1) ^ d * 64 ^ d * t ^ (2 * d)) * (2 ^ d * (2 ^ d * ((64 * R' ^ 2) ^ d) ^ 2)) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num]
    simp only [mul_pow, ← pow_mul]
    ring
  have e1 : p * 2 ^ d * (2 ^ d * ((64 * R' ^ 2) ^ d) ^ 2) ≤
      ((8 * L + 1 : ℝ) * 64 * 4 * (64 * R' ^ 2) ^ 2) ^ d * (t ^ d) ^ 2 := by
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have e2 : ((8 * L + 1 : ℝ) * 64 * 4 * (64 * R' ^ 2) ^ 2) ^ d * (t ^ d) ^ 2 ≤
      ((2 * L + 1 : ℝ) ^ d * t ^ d) ^ 2 := by
    have hkeyd' : ((8 * L + 1 : ℝ) * 64 * 4 * (64 * R' ^ 2) ^ 2) ^ d ≤
        ((2 * L + 1 : ℝ) ^ d) ^ 2 := by
      rw [← pow_mul, mul_comm d 2, pow_mul]; exact hkeyd
    rw [mul_pow ((2 * L + 1 : ℝ) ^ d)]
    exact mul_le_mul_of_nonneg_right hkeyd' (by positivity)
  have e3 : p * 2 ^ d * (2 ^ d * ((64 * R' ^ 2) ^ d) ^ 2) ≤
      n ^ 2 * (2 ^ d * ((64 * R' ^ 2) ^ d) ^ 2) := by
    calc _ ≤ _ := e1.trans (e2.trans hk2)
      _ = n ^ 2 * (2 ^ d * ((64 * R' ^ 2) ^ d) ^ 2) := by ring
  exact le_of_mul_le_mul_right e3 (by positivity)

private theorem ineq_ss {d L : ℕ} {R' t n s : ℝ} (ht : t = 64 * 256 ^ L * (64 * R' ^ 2) ^ 3)
    (hR1 : 1 ≤ R') (hs0 : 0 ≤ s) (hnX : t ^ d ≤ (64 * R' ^ 2) ^ d * n)
    (h4 : s ≤ (8 * (t * 16 ^ L)) ^ d) : s ^ 2 ≤ n ^ 3 := by
  have hpos : (0 : ℝ) < ((64 * R' ^ 2) ^ d) ^ 3 := by positivity
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have e1 : s ^ 2 ≤ (64 * t ^ 2 * 256 ^ L) ^ d := by
    calc s ^ 2 ≤ ((8 * (t * 16 ^ L)) ^ d) ^ 2 := by gcongr
      _ = (64 * t ^ 2 * 256 ^ L) ^ d := by
        rw [← pow_mul, mul_comm d 2, pow_mul]
        congr 1
        rw [show (256 : ℝ) ^ L = (16 ^ L) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        ring
  have e2 : (64 * t ^ 2 * 256 ^ L) ^ d * ((64 * R' ^ 2) ^ d) ^ 3 = (t ^ d) ^ 3 := by
    rw [← pow_mul, mul_comm d 3, pow_mul, ← mul_pow, ← pow_mul, mul_comm d 3, pow_mul]
    congr 1
    rw [ht]
    ring
  have e3 : (t ^ d) ^ 3 ≤ ((64 * R' ^ 2) ^ d * n) ^ 3 := by gcongr
  have : s ^ 2 * ((64 * R' ^ 2) ^ d) ^ 3 ≤ n ^ 3 * ((64 * R' ^ 2) ^ d) ^ 3 := by
    calc s ^ 2 * ((64 * R' ^ 2) ^ d) ^ 3 ≤ (64 * t ^ 2 * 256 ^ L) ^ d * ((64 * R' ^ 2) ^ d) ^ 3 :=
          mul_le_mul_of_nonneg_right e1 hpos.le
      _ = (t ^ d) ^ 3 := e2
      _ ≤ ((64 * R' ^ 2) ^ d * n) ^ 3 := e3
      _ = n ^ 3 * ((64 * R' ^ 2) ^ d) ^ 3 := by ring
  exact le_of_mul_le_mul_right this hpos

private theorem field_step (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] {R' : ℝ}
    (hR1 : 1 ≤ R') {L : ℕ} (hL1 : (2 : ℝ) ^ 22 * R' ^ 4 ≤ 2 * L + 1) {t : ℝ}
    (ht : t = 64 * 256 ^ L * (64 * R' ^ 2) ^ 3) (N0 : ℕ)
    (hΔ : √|(discr K : ℝ)| ≤ R' ^ Fintype.card (InfinitePlace K))
    (hdN : N0 ≤ Fintype.card (InfinitePlace K)) (hdL : 4 * L + 2 ≤ Fintype.card (InfinitePlace K)) :
    ∃ B : Finset ℝ, N0 ≤ B.card ∧
      sumProductRatio B ≤ 2 - Real.log 2 / Real.log (4 * (t * 16 ^ L)) := by
  classical
  set d := Fintype.card (InfinitePlace K) with hd
  have hd1 : 1 ≤ d := by omega
  have h256 : (1 : ℝ) ≤ 256 ^ L := one_le_pow₀ (by norm_num)
  have hR2 : (1 : ℝ) ≤ 64 * R' ^ 2 := by nlinarith
  have ht256 : (256 : ℝ) ^ L ≤ t := by
    have : (1 : ℝ) ≤ 64 * (64 * R' ^ 2) ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hR2]
    rw [ht]; nlinarith
  have ht0 : 0 < t := by linarith
  have hX : 2 * (64 * R' ^ 2) ≤ t := by
    have h3 : 64 * R' ^ 2 ≤ (64 * R' ^ 2) ^ 3 := by
      calc 64 * R' ^ 2 = (64 * R' ^ 2) ^ 1 := (pow_one _).symm
        _ ≤ (64 * R' ^ 2) ^ 3 := pow_le_pow_right₀ hR2 (by norm_num)
    rw [ht]; nlinarith
  have hQ4 : 4 ≤ 4 * (t * 16 ^ L) := by
    have : (1 : ℝ) ≤ 16 ^ L := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨A, h1, h2, h3, h4⟩ := main_field K R' hR1 hΔ L t ht256
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let f : 𝓞 K →+* ℝ := (emb K w₀).comp (algebraMap (𝓞 K) K)
  have hf : Function.Injective f := (emb K w₀).injective.comp RingOfIntegers.coe_injective
  let B : Finset ℝ := A.image f
  have hBA : B.card = A.card := card_image_of_injective _ hf
  have hBadd : (B + B).card = (A + A).card := by
    rw [← image_add, card_image_of_injective _ hf]
  have hBmul : (B * B).card = (A * A).card := by
    rw [← image_mul, card_image_of_injective _ hf]
  have hnX : t ^ d ≤ (64 * R' ^ 2) ^ d * A.card := by
    refine le_trans ?_ h1
    have : (1 : ℝ) ≤ (2 * L + 1) ^ (d - 1) := one_le_pow₀ (by linarith)
    nlinarith [pow_pos ht0 d]
  have hn2 : (2 : ℝ) ^ d ≤ A.card := by
    have h2d : (2 * (64 * R' ^ 2)) ^ d ≤ t ^ d := pow_le_pow_left₀ (by positivity) hX d
    rw [mul_pow] at h2d
    have hpos : (0 : ℝ) < (64 * R' ^ 2) ^ d := by positivity
    nlinarith
  have h2le : (2 : ℝ) ≤ 2 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd1
  have hn1 : (1 : ℝ) ≤ A.card := by linarith
  have hLd : ((2 * L + 1 : ℝ)) ^ 2 ≤ 2 ^ d := by
    have h1' : (2 * L + 1 : ℝ) ≤ 2 ^ (2 * L + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 2 * L + 1)).le
    calc ((2 * L + 1 : ℝ)) ^ 2 ≤ (2 ^ (2 * L + 1)) ^ 2 := by gcongr
      _ = 2 ^ (4 * L + 2) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hdL
  have hAne : A.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < A.card := by linarith
    exact_mod_cast this
  have hp0 : (0 : ℝ) < (A * A).card := by
    have : 0 < (A * A).card := card_pos.mpr (hAne.mul hAne)
    exact_mod_cast this
  have hs0 : (0 : ℝ) < (A + A).card := by
    have : 0 < (A + A).card := card_pos.mpr (hAne.add hAne)
    exact_mod_cast this
  have hAA := ineq_AA hR1 hL1 hLd hd1 ht0 h1 h3
  have hss := ineq_ss ht hR1 hs0.le hnX h4
  have hlog := log_bound hn1 hp0 hs0 hQ4 hAA h2 hss
  refine ⟨B, ?_, ?_⟩
  · rw [hBA]
    have : (d : ℝ) < 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self
    have : (N0 : ℝ) ≤ d := by exact_mod_cast hdN
    have : (N0 : ℝ) < A.card := by linarith
    exact_mod_cast this.le
  · rw [sumProductRatio_eq, sumProductMaxCard_eq, hBA, hBadd, hBmul, Nat.cast_max]
    have hlogn : 0 < Real.log (A.card : ℝ) := Real.log_pos (by linarith)
    rw [div_le_iff₀ hlogn]
    exact hlog

private theorem exponent_lt_two (R : ℝ) (hR : 0 < R)
    (hL : ∀ N : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K),
      N ≤ finrank ℚ K ∧ |(discr K : ℝ)| ≤ R ^ finrank ℚ K) :
    sumProductExponent < 2 := by
  set R' := max R 1 with hR'
  have hR1 : 1 ≤ R' := le_max_right _ _
  set L : ℕ := ⌈(2 : ℝ) ^ 21 * R' ^ 4⌉₊ with hLdef
  have hL1 : (2 : ℝ) ^ 22 * R' ^ 4 ≤ 2 * L + 1 := by
    have := Nat.le_ceil ((2 : ℝ) ^ 21 * R' ^ 4)
    rw [← hLdef] at this
    linarith
  set t : ℝ := 64 * 256 ^ L * (64 * R' ^ 2) ^ 3 with htdef
  have hQ1 : 1 < 4 * (t * 16 ^ L) := by
    have h1 : (1 : ℝ) ≤ 256 ^ L := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 16 ^ L := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (64 * R' ^ 2) ^ 3 := one_le_pow₀ (by nlinarith)
    have : (1 : ℝ) ≤ t := by rw [htdef]; nlinarith
    nlinarith
  have hc0 : 0 < Real.log 2 / Real.log (4 * (t * 16 ^ L)) :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos hQ1)
  have hfreq : ∃ᶠ n in atTop,
      sumProductLevelMinimum n ≤ 2 - Real.log 2 / Real.log (4 * (t * 16 ^ L)) := by
    rw [frequently_atTop]
    intro N0
    obtain ⟨K, _, _, _, hN, hdisc⟩ := hL (max N0 (4 * L + 2))
    have hcard : Fintype.card (InfinitePlace K) = finrank ℚ K := by
      rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero,
        add_zero, IsTotallyReal.finrank]
    have hΔ : √|(discr K : ℝ)| ≤ R' ^ Fintype.card (InfinitePlace K) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : |(discr K : ℝ)| ≤ R' ^ Fintype.card (InfinitePlace K) := by
        rw [hcard]
        exact hdisc.trans (pow_le_pow_left₀ hR.le (le_max_left _ _) _)
      have h2 : R' ^ Fintype.card (InfinitePlace K) ≤
          (R' ^ Fintype.card (InfinitePlace K)) ^ 2 := by
        have : 1 ≤ R' ^ Fintype.card (InfinitePlace K) := one_le_pow₀ hR1
        nlinarith
      linarith
    obtain ⟨B, hB, hBr⟩ := field_step K hR1 hL1 htdef N0 hΔ (by omega) (by omega)
    exact ⟨B.card, hB, (sumProductLevelMinimum_le_sumProductRatio B).trans hBr⟩
  calc sumProductExponent ≤ 2 - Real.log 2 / Real.log (4 * (t * 16 ^ L)) :=
        Filter.liminf_le_of_frequently_le hfreq sumProductLevelMinimum_isBoundedUnder_ge
    _ < 2 := by linarith

/--
**The real sum-product exponent is less than 2 (Bloom–Sawin–Schildkraut–Zhelezov).** The real
sum-product exponent $C$ satisfies $C < 2$. Here, for a finite set $A \subset \mathbb{R}$,
$A + A$ and $A \cdot A$ are the sets of sums $a + b$ and products $ab$ with $a, b \in A$, and
$M(A) = \max(|A + A|, |A \cdot A|)$; for $n \ge 2$, $m(n)$ is the minimum of
$\log M(A) / \log |A|$ over all $A \subset \mathbb{R}$ with $|A| = n$; and
$C = \liminf_{n \to \infty} m(n)$.

This refutes the historical Erdős–Szemerédi conjecture $C = 2$ for real sets: Bloom, Sawin,
Schildkraut and Zhelezov (arXiv:2605.28781) construct arbitrarily large finite sets
$A \subset \mathbb{R}$ with $M(A) \le |A|^{2 - c}$ for an absolute constant $c > 0$.

Source: Paul Erdős and Endre Szemerédi, On sums and products of integers, Studies in Pure
Mathematics (1983), 213-218, https://doi.org/10.1007/978-3-0348-5438-2_19; György Elekes, On the
number of sums and products, Acta Arithmetica 81 (1997), no. 4, 365-367,
https://doi.org/10.4064/aa-81-4-365-367; József Solymosi, On the number of sums and products,
Bulletin of the London Mathematical Society 37 (2005), no. 4, 491-494,
https://doi.org/10.1112/S0024609305004261; József Solymosi, Bounding multiplicative energy by
the sumset, Advances in Mathematics 222 (2009), no. 2, 402-408,
https://doi.org/10.1016/j.aim.2009.04.006; Misha Rudnev and Sophie Stevens, An update on the
sum-product problem, Mathematical Proceedings of the Cambridge Philosophical Society 173 (2022),
no. 2, 411-430, https://arxiv.org/abs/2005.11145; Thomas F. Bloom, A history of the sum-product
problem, https://thomasbloom.org/notes/sumproduct.html; Adam Cushman, A note on the sum-product
problem and the convex sumset problem, arXiv:2512.13849 (2025),
https://arxiv.org/abs/2512.13849; Thomas F. Bloom, Will Sawin, Carl Schildkraut, and Dmitrii
Zhelezov, The sum-product conjecture is false for real numbers, arXiv:2605.28781 (2026),
https://arxiv.org/abs/2605.28781; Optimization Problems, record 84b, Sum-product exponent for
the reals, tables of known upper and lower bounds (source commit
2c1968cd520b60f1cf3cf50749f7285e800e4e15),
https://github.com/teorth/optimizationproblems/blob/2c1968cd520b60f1cf3cf50749f7285e800e4e15/constants/84b.md.
Moved from `OpenConjectures/Combinatorics/RealSumProductExponent`.
-/
public theorem bloomSawinSchildkrautZhelezovRefutation_holds :
    bloomSawinSchildkrautZhelezovRefutation := by
  obtain ⟨_, R, _, hR, _, hL⟩ := UnitDistanceConstruction.totallyRealTower
  refine exponent_lt_two R hR fun N => ?_
  obtain ⟨K, _, _, _, hN, hd, -⟩ := hL N
  exact ⟨K, inferInstance, inferInstance, inferInstance, hN, hd⟩

end MathlibExt.Combinatorics.RealSumProductExponentWanted
