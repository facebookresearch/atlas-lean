/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import MathlibExt.GroupTheory.KazhdanPropertyT
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.UrysohnsLemma
import MathlibExt.GroupTheory.KazhdanPropertyTQuotient

/-!
# Groups with property (T) have compact abelianization

A locally compact Hausdorff topological group `G` with Kazhdan's property (T) has compact
topological abelianization `G ⧸ (commutator G).topologicalClosure`. In particular, if `G` is
discrete, then its abelianization `G ⧸ commutator G` is finite.

## Main results

* `compactSpace_quotient_closure_commutator_of_hasPropertyT`: a locally compact Hausdorff group
  with property (T) has compact quotient by the closure of its commutator subgroup, and a discrete
  group with property (T) has finite abelianization.

## Implementation notes

By `hasPropertyT_quotient`, the abelian quotient `A = G ⧸ (commutator G).topologicalClosure` is a
locally compact Hausdorff abelian group with property (T). Endowing `A` with the Borel σ-algebra
and a left Haar measure `μ`, we form the left regular representation `λ` on `L²(A, μ)` via
`MeasureTheory.Lp.compMeasurePreservingₗᵢ`. It is unitary, strongly continuous (by density of
compactly supported continuous functions in `L²(A, μ)`), has no nonzero invariant vector when `A`
is non-compact (by packing infinitely many disjoint translates of a compact set carrying positive
`L²`-mass), and almost has invariant vectors (by convolving a normalized `C_c(A, ℝ≥0)` function
with a finite abelian grid average over a cover of the compact set `Q`, then taking square roots).
Contradicting `hasPropertyT_spec` shows `A` is compact; the discrete assertion follows since
every subgroup of a discrete group is closed and every compact discrete space is finite.

## References

* [B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)* (Chapter 1,
  Corollary 1.3.6)][bekka2008kazhdan] (not read; unverified).
-/

public section

namespace WantedExt.GroupTheory.PropertyTCompactAbelianizationWanted

open Filter MeasureTheory Measure TopologicalSpace Topology
open scoped ENNReal Pointwise commutatorElement
open MathlibExt.GroupTheory.KazhdanPropertyTWanted

universe u

section RegularRep

variable {A : Type u} [TopologicalSpace A] [Group A] [IsTopologicalGroup A]
  [T2Space A] [LocallyCompactSpace A]

-- Uniform-continuity estimate for left translates of a compactly supported continuous function
-- into a normed additive group.
omit [T2Space A] [LocallyCompactSpace A] in
private theorem exists_nhds_one_translate_sub_lt {E : Type*} [NormedAddCommGroup E]
    (f : A → E) (hf : Continuous f) (hfc : HasCompactSupport f)
    {V₀ : Set A} (hV₀c : IsCompact V₀) (hV₀n : V₀ ∈ 𝓝 (1 : A))
    {η : ℝ} (hη : 0 < η) :
    ∃ W : Set A, IsOpen W ∧ (1 : A) ∈ W ∧ W ⊆ V₀ ∧
      (∀ h ∈ W, ∀ x : A, ‖f (h⁻¹ * x) - f x‖ < η) ∧
      (∀ h ∈ W, ∀ x : A, x ∉ V₀ * tsupport f → f (h⁻¹ * x) - f x = 0) := by
  let S : Set A := tsupport f
  have hS : IsCompact S := hfc
  have hVS : IsCompact (V₀ * S) := hV₀c.mul hS
  have hpt : ∀ x ∈ V₀ * S, ∃ Wx Ux : Set A,
      IsOpen Wx ∧ (1 : A) ∈ Wx ∧ IsOpen Ux ∧ x ∈ Ux ∧
      ∀ h ∈ Wx, ∀ y ∈ Ux, ‖f (h⁻¹ * y) - f y‖ < η := by
    intro x _
    have hcont : Continuous fun p : A × A => f (p.1⁻¹ * p.2) :=
      hf.comp ((continuous_fst.inv).mul continuous_snd)
    have hnhds : { p : A × A | ‖f (p.1⁻¹ * p.2) - f x‖ < η / 2 } ∈
        𝓝 ((1 : A), x) := by
      have : Continuous fun p : A × A => ‖f (p.1⁻¹ * p.2) - f x‖ :=
        (hcont.sub continuous_const).norm
      have hopen : IsOpen { p : A × A | ‖f (p.1⁻¹ * p.2) - f x‖ < η / 2 } :=
        isOpen_lt this continuous_const
      refine hopen.mem_nhds ?_
      change ‖f ((1 : A)⁻¹ * x) - f x‖ < η / 2
      simp [half_pos hη]
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨W₁, hW₁, U₁, hU₁, hsub⟩ := hnhds
    obtain ⟨Wx, hWx_sub, hWx_open, h1Wx⟩ := mem_nhds_iff.mp hW₁
    obtain ⟨Ux, hUx_sub, hUx_open, hxUx⟩ := mem_nhds_iff.mp hU₁
    refine ⟨Wx, Ux, hWx_open, h1Wx, hUx_open, hxUx, fun h hh y hy => ?_⟩
    have h1 : ‖f (h⁻¹ * y) - f x‖ < η / 2 := hsub (a := (h, y)) ⟨hWx_sub hh, hUx_sub hy⟩
    have h2 : ‖f y - f x‖ < η / 2 := by
      have := hsub (a := ((1 : A), y)) ⟨mem_of_mem_nhds hW₁, hUx_sub hy⟩
      change ‖f ((1 : A)⁻¹ * y) - f x‖ < η / 2 at this
      simpa using this
    calc ‖f (h⁻¹ * y) - f y‖
        = ‖(f (h⁻¹ * y) - f x) - (f y - f x)‖ := by abel_nf
      _ ≤ ‖f (h⁻¹ * y) - f x‖ + ‖f y - f x‖ := norm_sub_le _ _
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  choose Wx Ux hWx_open h1Wx hUx_open hxUx hbound using hpt
  obtain ⟨T, hTcov⟩ := hVS.elim_finite_subcover
    (fun x : ↥(V₀ * S) => Ux x.1 x.2)
    (fun x => hUx_open x.1 x.2)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxUx x hx⟩)
  obtain ⟨W₀, hW₀_sub, hW₀_open, h1W₀⟩ := mem_nhds_iff.mp hV₀n
  let W : Set A := W₀ ∩ ⋂ x ∈ T, Wx x.1 x.2
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · exact hW₀_open.inter (isOpen_biInter_finset fun x _ => hWx_open x.1 x.2)
  · exact ⟨h1W₀, Set.mem_iInter₂.mpr fun x _ => h1Wx x.1 x.2⟩
  · exact fun h hh => hW₀_sub hh.1
  · intro h hh x
    by_cases hx : x ∈ V₀ * S
    · obtain ⟨y, hyT, hxy⟩ := Set.mem_iUnion₂.mp (hTcov hx)
      exact hbound y.1 y.2 h (Set.mem_iInter₂.mp hh.2 y hyT) x hxy
    · have hfx : f x = 0 := by
        by_contra hne
        have hxS : x ∈ S := subset_tsupport f hne
        exact hx ⟨1, mem_of_mem_nhds hV₀n, x, hxS, one_mul x⟩
      have hfhx : f (h⁻¹ * x) = 0 := by
        by_contra hne
        have hhxS : h⁻¹ * x ∈ S := subset_tsupport f hne
        exact hx ⟨h, hW₀_sub hh.1, h⁻¹ * x, hhxS, mul_inv_cancel_left h x⟩
      simp [hfx, hfhx, hη]
  · intro h hh x hx
    have hfx : f x = 0 := by
      by_contra hne
      exact hx ⟨1, mem_of_mem_nhds hV₀n, x, subset_tsupport f hne, one_mul x⟩
    have hfhx : f (h⁻¹ * x) = 0 := by
      by_contra hne
      exact hx ⟨h, hW₀_sub hh.1, h⁻¹ * x, subset_tsupport f hne, mul_inv_cancel_left h x⟩
    simp [hfx, hfhx]

-- The left regular representation of `A` on `L²(A, μ)` for a left-invariant measure `μ`.
private noncomputable def regRep [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsMulLeftInvariant μ] : Representation ℂ A (Lp ℂ 2 μ) where
  toFun g :=
    (Lp.compMeasurePreservingₗᵢ ℂ (fun x : A => g⁻¹ * x)
      (measurePreserving_mul_left μ g⁻¹)).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Lp.ext
    have h := Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ (1 : A)⁻¹)
    filter_upwards [h] with x hx
    simpa using hx
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ (g * h)⁻¹)
    have h2 := Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ h⁻¹)
    have h3 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun x : A => h⁻¹ * x) (measurePreserving_mul_left μ h⁻¹) f)
      (measurePreserving_mul_left μ g⁻¹)
    have h2' := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae h2
    filter_upwards [h1, h2', h3] with x hx1 hx2 hx3
    change (Lp.compMeasurePreserving (fun x : A => (g * h)⁻¹ * x)
      (measurePreserving_mul_left μ (g * h)⁻¹) f) x =
      (Lp.compMeasurePreserving (fun x : A => g⁻¹ * x)
        (measurePreserving_mul_left μ g⁻¹)
        (Lp.compMeasurePreserving (fun x : A => h⁻¹ * x)
          (measurePreserving_mul_left μ h⁻¹) f)) x
    rw [hx1, hx3]
    change (f : A → ℂ) ((g * h)⁻¹ * x) =
      (Lp.compMeasurePreserving (fun x : A => h⁻¹ * x)
        (measurePreserving_mul_left μ h⁻¹) f) (g⁻¹ * x)
    rw [hx2]
    simp [mul_inv_rev, mul_assoc]

omit [T2Space A] [LocallyCompactSpace A] in
private theorem norm_regRep [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsMulLeftInvariant μ] (g : A) (f : Lp ℂ 2 μ) :
    ‖regRep μ g f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : A => g⁻¹ * x)
    (measurePreserving_mul_left μ g⁻¹)).norm_map f

omit [T2Space A] [LocallyCompactSpace A] in
private theorem coeFn_regRep [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsMulLeftInvariant μ] (g : A) (f : Lp ℂ 2 μ) :
    (regRep μ g f : A → ℂ) =ᵐ[μ] fun x => (f : A → ℂ) (g⁻¹ * x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ g⁻¹)

-- In a locally compact Hausdorff group with a regular Borel measure, every `f ∈ L²(A, μ)`
-- can be approximated in `L²` by a compactly supported continuous function.
private theorem exists_cc_approx [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [μ.Regular]
    {f : A → ℂ} (hf : MemLp f 2 μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : A → ℂ, HasCompactSupport g ∧ eLpNorm (f - g) 2 μ ≤ ε ∧
      Continuous g ∧ MemLp g 2 μ := by
  suffices H : ∃ g : A → ℂ, eLpNorm (f - g) 2 μ ≤ ε ∧ Continuous g ∧ MemLp g 2 μ ∧
      HasCompactSupport g by
    obtain ⟨g, h1, h2, h3, h4⟩ := H
    exact ⟨g, h4, h1, h2, h3⟩
  apply hf.induction_dense (by norm_num) _ _ _ hε
  · intro c t ht htμ δ hδ
    let η : ℝ≥0∞ := (δ / (‖c‖ₑ + 1)) ^ 2
    have hη_pos : 0 < η := by
      have h1 : 0 < δ / (‖c‖ₑ + 1) :=
        ENNReal.div_pos hδ (ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, by norm_num⟩)
      exact ENNReal.pow_pos h1 2
    have hη2 : (0 : ℝ≥0∞) < η / 2 := ENNReal.div_pos hη_pos.ne' (by norm_num)
    obtain ⟨K, hKt, hKc, _, hμK⟩ := ht.exists_isCompact_isClosed_sdiff_lt htμ.ne hη2.ne'
    obtain ⟨U, htU, hUo, _, hμU⟩ := ht.exists_isOpen_sdiff_lt htμ.ne hη2.ne'
    obtain ⟨V, hVc, _, hKV, hVU⟩ :=
      exists_compact_closed_between hKc hUo (hKt.trans htU)
    let W : Set A := interior V
    have hWo : IsOpen W := isOpen_interior
    obtain ⟨χ, hχ1, hχ0, hχcs, hχIcc⟩ :=
      exists_continuous_one_zero_of_isCompact hKc hWo.isClosed_compl
        (Set.disjoint_compl_right_iff_subset.mpr hKV)
    let g : A → ℂ := fun x => (χ x : ℂ) * c
    have hg_cont : Continuous g :=
      (Complex.continuous_ofReal.comp χ.continuous).mul continuous_const
    have hg_cs : HasCompactSupport g :=
      HasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ) * c) hχcs (by simp)
    have hg_mem : MemLp g 2 μ := hg_cont.memLp_of_hasCompactSupport hg_cs
    have hdiff_le : eLpNorm (g - t.indicator fun _ => c) 2 μ ≤
        eLpNorm ((U \ K).indicator fun _ => c) 2 μ := by
      have hmeas : AEStronglyMeasurable (g - t.indicator fun _ => c) μ :=
        hg_mem.aestronglyMeasurable.sub (aestronglyMeasurable_const.indicator ht)
      refine eLpNorm_mono_eNorm hmeas fun x => ?_
      change ‖(χ x : ℂ) * c - t.indicator (fun _ => c) x‖ₑ ≤
        ‖(U \ K).indicator (fun _ => c) x‖ₑ
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hxK : x ∈ K
      · simp [hxK, hKt hxK, hχ1 hxK]
      · by_cases hxU : x ∈ U
        · have hxUK : x ∈ U \ K := ⟨hxU, hxK⟩
          simp only [Set.indicator_of_mem hxUK]
          by_cases hxt : x ∈ t
          · simp only [Set.indicator_of_mem hxt]
            have : (χ x : ℂ) * c - c = ((χ x - 1 : ℝ) : ℂ) * c := by push_cast; ring
            rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have habs : |χ x - 1| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [(hχIcc x).1, (hχIcc x).2]
            exact mul_le_of_le_one_left (norm_nonneg c) habs
          · simp only [Set.indicator_of_notMem hxt, sub_zero, norm_mul, Complex.norm_real,
              Real.norm_eq_abs]
            have habs : |χ x| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [(hχIcc x).1, (hχIcc x).2]
            exact mul_le_of_le_one_left (norm_nonneg c) habs
        · have hxW : x ∉ W := fun h => hxU (hVU (interior_subset h))
          have hxt : x ∉ t := fun h => hxU (htU h)
          simp [hxK, hxU, hxt, hχ0 hxW]
    have hμUK : μ (U \ K) ≤ η := by
      have hsub : U \ K ⊆ (U \ t) ∪ (t \ K) := fun x ⟨hxU, hxK⟩ => by
        by_cases hxt : x ∈ t
        · exact Or.inr ⟨hxt, hxK⟩
        · exact Or.inl ⟨hxU, hxt⟩
      calc μ (U \ K) ≤ μ ((U \ t) ∪ (t \ K)) := measure_mono hsub
        _ ≤ μ (U \ t) + μ (t \ K) := measure_union_le _ _
        _ ≤ η / 2 + η / 2 := add_le_add hμU.le hμK.le
        _ = η := ENNReal.add_halves η
    have hbound : eLpNorm ((U \ K).indicator fun _ => c) 2 μ ≤ δ := by
      rw [eLpNorm_indicator_const
        (hUo.measurableSet.diff hKc.isClosed.measurableSet).nullMeasurableSet
        (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      calc ‖c‖ₑ * μ (U \ K) ^ (1 / (2 : ℝ))
          ≤ ‖c‖ₑ * η ^ (1 / (2 : ℝ)) := by gcongr
        _ = ‖c‖ₑ * (δ / (‖c‖ₑ + 1)) := by
            congr 1
            dsimp [η]
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
        _ ≤ (‖c‖ₑ + 1) * (δ / (‖c‖ₑ + 1)) := by
            gcongr; exact le_self_add
        _ = δ := ENNReal.mul_div_cancel (by positivity)
            (ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, by norm_num⟩)
    exact ⟨g, hdiff_le.trans hbound, hg_cont, hg_mem, hg_cs⟩
  · rintro g₁ g₂ ⟨h1c, h1m, h1cs⟩ ⟨h2c, h2m, h2cs⟩
    exact ⟨h1c.add h2c, h1m.add h2m, h1cs.add h2cs⟩

-- Strong continuity of the left regular representation on `L²(A, μ)`.
private theorem continuous_regRep [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsHaarMeasure μ] [μ.Regular] (f : Lp ℂ 2 μ) :
    Continuous fun g : A => regRep μ g f := by
  have hcont1 : Tendsto (fun g : A => regRep μ g f) (𝓝 (1 : A)) (𝓝 f) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    have hf_mem : MemLp (f : A → ℂ) 2 μ := Lp.memLp f
    obtain ⟨φ, hφc, hφ_sub, hφ_cont, hφ_mem⟩ :=
      exists_cc_approx μ hf_mem (ENNReal.ofReal_pos.mpr hε3).ne'
    let φLp : Lp ℂ 2 μ := hφ_mem.toLp φ
    have hdist_fφ : ‖f - φLp‖ ≤ ε / 3 := by
      rw [Lp.norm_def]
      have hsub_ae : ((f - φLp : Lp ℂ 2 μ) : A → ℂ) =ᵐ[μ] (f : A → ℂ) - φ := by
        filter_upwards [Lp.coeFn_sub f φLp, hφ_mem.coeFn_toLp] with x hx1 hx2
        rw [hx1, Pi.sub_apply, Pi.sub_apply, hx2]
      rw [eLpNorm_congr_ae hsub_ae]
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_sub
      rwa [ENNReal.toReal_ofReal hε3.le] at hle
    obtain ⟨V₀, hV₀c, hV₀n⟩ := exists_compact_mem_nhds (1 : A)
    have hVS_lt : μ (V₀ * tsupport φ) < ∞ := (hV₀c.mul hφc).measure_lt_top
    let C : ℝ := (μ (V₀ * tsupport φ)).toReal
    have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
    let η : ℝ := ε / (6 * (1 + Real.sqrt C))
    have hη : 0 < η := by positivity
    obtain ⟨W, hW_open, h1W, _, hW_lt, hW_zero⟩ :=
      exists_nhds_one_translate_sub_lt φ hφ_cont hφc hV₀c hV₀n hη
    filter_upwards [hW_open.mem_nhds h1W] with h hh
    rw [dist_eq_norm]
    have htri : ‖regRep μ h f - f‖ ≤
        ‖regRep μ h (f - φLp)‖ + ‖regRep μ h φLp - φLp‖ + ‖φLp - f‖ := by
      calc ‖regRep μ h f - f‖
          = ‖(regRep μ h f - regRep μ h φLp) + (regRep μ h φLp - φLp) + (φLp - f)‖ := by
            abel_nf
        _ ≤ ‖regRep μ h f - regRep μ h φLp‖ + ‖regRep μ h φLp - φLp‖ +
              ‖φLp - f‖ :=
            norm_add₃_le
        _ = ‖regRep μ h (f - φLp)‖ + ‖regRep μ h φLp - φLp‖ + ‖φLp - f‖ := by
            rw [map_sub]
    have hterm1 : ‖regRep μ h (f - φLp)‖ ≤ ε / 3 := by
      rw [norm_regRep]; exact hdist_fφ
    have hterm3 : ‖φLp - f‖ ≤ ε / 3 := by
      rw [norm_sub_rev]; exact hdist_fφ
    have hterm2 : ‖regRep μ h φLp - φLp‖ < ε / 3 := by
      let S' : Set A := V₀ * tsupport φ
      have hS'_meas : MeasurableSet S' := (hV₀c.mul hφc).isClosed.measurableSet
      have hdiff_ae : ((regRep μ h φLp - φLp : Lp ℂ 2 μ) : A → ℂ) =ᵐ[μ]
          fun x => φ (h⁻¹ * x) - φ x := by
        have h2 := (measurePreserving_mul_left μ h⁻¹).quasiMeasurePreserving.ae
          hφ_mem.coeFn_toLp
        filter_upwards [Lp.coeFn_sub (regRep μ h φLp) φLp,
          coeFn_regRep μ h φLp, h2, hφ_mem.coeFn_toLp] with x hx1 hx2 hx3 hx4
        rw [hx1, Pi.sub_apply, hx2, hx3, hx4]
      have hbound_ae : ∀ᵐ x ∂μ,
          ‖((regRep μ h φLp - φLp : Lp ℂ 2 μ) : A → ℂ) x‖ ≤
          S'.indicator (fun _ => η) x := by
        filter_upwards [hdiff_ae] with x hx
        rw [hx]
        by_cases hxS : x ∈ S'
        · simp [hxS, (hW_lt h hh x).le]
        · simp [hxS, hW_zero h hh x hxS]
      have hnorm_le : ‖regRep μ h φLp - φLp‖ ≤ η * Real.sqrt C := by
        rw [Lp.norm_def]
        have h1 : eLpNorm ((regRep μ h φLp - φLp : Lp ℂ 2 μ) : A → ℂ) 2 μ ≤
            eLpNorm (S'.indicator (fun _ => η)) 2 μ :=
          eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hbound_ae
        have h2 : eLpNorm (S'.indicator (fun _ => η)) 2 μ =
            ENNReal.ofReal η * μ S' ^ (1 / (2 : ℝ)) := by
          rw [eLpNorm_indicator_const hS'_meas.nullMeasurableSet (by norm_num) (by norm_num)]
          simp only [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal hη.le]
        rw [h2] at h1
        have hfin : ENNReal.ofReal η * μ S' ^ (1 / (2 : ℝ)) ≠ ∞ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVS_lt.ne)
        have htr := ENNReal.toReal_mono hfin h1
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le, ← ENNReal.toReal_rpow,
          ← Real.sqrt_eq_rpow] at htr
        exact htr
      have hstrict : η * Real.sqrt C < ε / 3 := by
        dsimp [η]
        have hpos : 0 < 1 + Real.sqrt C := by positivity
        have hlt1 : Real.sqrt C < 1 + Real.sqrt C := by linarith
        calc ε / (6 * (1 + Real.sqrt C)) * Real.sqrt C
            < ε / (6 * (1 + Real.sqrt C)) * (1 + Real.sqrt C) := by
              gcongr
          _ = ε / 6 := by field_simp [hpos.ne']
          _ < ε / 3 := by linarith
      exact lt_of_le_of_lt hnorm_le hstrict
    linarith
  rw [continuous_iff_continuousAt]
  intro g₀
  have hcomp : Tendsto (fun g : A => g₀⁻¹ * g) (𝓝 g₀) (𝓝 (1 : A)) := by
    have : Tendsto (fun g : A => g₀⁻¹ * g) (𝓝 g₀) (𝓝 (g₀⁻¹ * g₀)) :=
      (continuous_const_mul g₀⁻¹).continuousAt
    simpa using this
  have h2 := hcont1.comp hcomp
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h2 ε hε] with g hg
  rw [dist_eq_norm] at hg ⊢
  have heq : regRep μ g f - regRep μ g₀ f =
      regRep μ g₀ (regRep μ (g₀⁻¹ * g) f - f) := by
    rw [map_sub, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  rw [heq, norm_regRep]
  exact hg

-- When `A` is non-compact, the left regular representation on `L²(A, μ)` has no nonzero
-- invariant vector.
private theorem no_invariant_regRep [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsHaarMeasure μ] [μ.Regular]
    (hnc : ¬ CompactSpace A) :
    ¬ HasNonzeroInvariantVector (regRep μ) := by
  rintro ⟨f, hf0, hinv⟩
  classical
  have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  have hf_mem : MemLp (f : A → ℂ) 2 μ := Lp.memLp f
  obtain ⟨φ, hφc, hφ_sub, _, hφ_mem⟩ :=
    exists_cc_approx μ hf_mem (ENNReal.ofReal_pos.mpr (half_pos hfpos)).ne'
  let C : Set A := tsupport φ
  have hC_comp : IsCompact C := hφc
  have hC_meas : MeasurableSet C := hC_comp.isClosed.measurableSet
  -- Show `∫⁻_C ‖f x‖ₑ ^ 2 dμ > 0`, since `‖f‖₂ > 0` and
  -- `‖f - φ‖₂ ≤ ‖f‖₂ / 2`.
  have hint_pos : 0 < ∫⁻ x in C, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ := by
    by_contra h0
    have hzero : ∫⁻ x in C, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ = 0 :=
      le_antisymm (not_lt.mp h0) (bot_le)
    have htotal : ∫⁻ x, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ =
        ∫⁻ x in Cᶜ, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ := by
      have hsplit := lintegral_add_compl (μ := μ)
        (fun x => ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ)) hC_meas
      rw [← hsplit, hzero, zero_add]
    have hcc_le : ∫⁻ x in Cᶜ, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ ≤
        ∫⁻ x, ‖(f : A → ℂ) x - φ x‖ₑ ^ (2 : ℝ) ∂μ := by
      calc ∫⁻ x in Cᶜ, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ
          = ∫⁻ x in Cᶜ, ‖(f : A → ℂ) x - φ x‖ₑ ^ (2 : ℝ) ∂μ := by
            refine setLIntegral_congr_fun hC_meas.compl fun x hx => ?_
            have hφ0 : φ x = 0 := by
              by_contra hne
              exact hx (subset_tsupport φ hne)
            simp [hφ0]
        _ ≤ ∫⁻ x, ‖(f : A → ℂ) x - φ x‖ₑ ^ (2 : ℝ) ∂μ :=
            setLIntegral_le_lintegral _ _
    have hpow_le : eLpNorm (f : A → ℂ) 2 μ ≤ eLpNorm ((f : A → ℂ) - φ) 2 μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable f),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          ((Lp.aestronglyMeasurable f).sub hφ_mem.aestronglyMeasurable)]
      simp only [ENNReal.toReal_ofNat]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [htotal]
      exact hcc_le
    have hle_half : ‖f‖ ≤ ‖f‖ / 2 := by
      rw [Lp.norm_def]
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpow_le.trans hφ_sub)
      rwa [ENNReal.toReal_ofReal (half_pos hfpos).le] at htr
    linarith
  -- Construct a sequence `a : ℕ → A` with pairwise disjoint translates `a n • C`.
  have hCC : IsCompact (C * C⁻¹) := hC_comp.mul hC_comp.inv
  have hnext : ∀ s : Finset A, ∃ b : A, ∀ a ∈ s, b ∉ a • (C * C⁻¹) := by
    intro s
    have hcomp_union : IsCompact (⋃ a ∈ s, a • (C * C⁻¹)) :=
      s.isCompact_biUnion fun a _ => hCC.image (continuous_const_mul a)
    have hne : (⋃ a ∈ s, a • (C * C⁻¹)) ≠ Set.univ := fun heq =>
      hnc (isCompact_univ_iff.mp (heq ▸ hcomp_union))
    obtain ⟨b, hb⟩ : ∃ b : A, b ∉ ⋃ a ∈ s, a • (C * C⁻¹) := by
      by_contra hall
      push Not at hall
      exact hne (Set.eq_univ_iff_forall.mpr hall)
    exact ⟨b, fun a ha hba => hb (Set.mem_biUnion ha hba)⟩
  have hseq : ∀ n : ℕ, ∃ s : Finset A, s.card = n ∧
      (s : Set A).Pairwise fun x y => Disjoint (x • C) (y • C) := by
    intro n
    induction n with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨s, hs_card, hs_disj⟩ := ih
      obtain ⟨b, hb⟩ := hnext s
      have hb_not_mem : b ∉ s := by
        intro hbm
        have hCne : C.Nonempty := by
          by_contra hCempty
          rw [Set.not_nonempty_iff_eq_empty] at hCempty
          simp [hCempty] at hint_pos
        obtain ⟨c, hc⟩ := hCne
        exact hb b hbm
          ⟨1, ⟨c, hc, c⁻¹, Set.inv_mem_inv.mpr hc, mul_inv_cancel c⟩, mul_one b⟩
      refine ⟨insert b s, by simp [Finset.card_insert_of_notMem hb_not_mem, hs_card], ?_⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      have hdisj_b : ∀ a ∈ s, Disjoint (b • C) (a • C) := by
        intro a ha
        rw [Set.disjoint_left]
        rintro _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, heq⟩
        refine hb a ha
          ⟨c₂ * c₁⁻¹, ⟨c₂, hc₂, c₁⁻¹, Set.inv_mem_inv.mpr hc₁, rfl⟩, ?_⟩
        change a * (c₂ * c₁⁻¹) = b
        have : a * c₂ = b * c₁ := heq
        calc a * (c₂ * c₁⁻¹) = (a * c₂) * c₁⁻¹ := (mul_assoc _ _ _).symm
          _ = (b * c₁) * c₁⁻¹ := by rw [this]
          _ = b := mul_inv_cancel_right b c₁
      rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
      · exact (hxy rfl).elim
      · exact hdisj_b y hy'
      · exact (hdisj_b x hx').symm
      · exact hs_disj hx' hy' hxy
  -- Each translate `a • C` carries the same positive `L²`-mass `δ`.
  let δ : ℝ≥0∞ := ∫⁻ x in C, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ
  have hmass_eq : ∀ a : A,
      ∫⁻ x in a • C, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ = δ := by
    intro a
    have hae : (f : A → ℂ) =ᵐ[μ] fun x => (f : A → ℂ) (a⁻¹ * x) := by
      have h := coeFn_regRep μ a f
      rw [hinv a] at h
      exact h
    have h1 : ∫⁻ x in a • C, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ =
        ∫⁻ x in a • C, ‖(f : A → ℂ) (a⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂μ :=
      lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun x hx => by dsimp only; rw [hx]))
    rw [h1]
    have hmp := measurePreserving_mul_left μ a
    have hpre : (a * ·) ⁻¹' (a • C) = C := by
      ext y
      constructor
      · rintro ⟨c, hc, heq⟩
        have : c = y := mul_left_cancel heq
        rwa [← this]
      · intro hy; exact ⟨y, hy, rfl⟩
    have hme : MeasurableEmbedding (a * ·) := (MeasurableEquiv.mulLeft a).measurableEmbedding
    have hset := hmp.setLIntegral_comp_preimage_emb hme
      (fun x => ‖(f : A → ℂ) (a⁻¹ * x)‖ₑ ^ (2 : ℝ)) (a • C)
    rw [hpre] at hset
    rw [← hset]
    simp [δ]
  -- Compare `N * δ` with the finite total `L²`-integral for every `N`.
  have hfin : ∫⁻ x, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by
    have he := hf_mem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f)] at he
    simp only [ENNReal.toReal_ofNat] at he
    by_contra hinf
    rw [not_lt, top_le_iff] at hinf
    rw [hinf, ENNReal.top_rpow_of_pos (by norm_num)] at he
    exact lt_irrefl ∞ he
  have hbound : ∀ N : ℕ,
      (N : ℝ≥0∞) * δ ≤ ∫⁻ x, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ := by
    intro N
    obtain ⟨s, hs_card, hs_disj⟩ := hseq N
    have hmeas_a : ∀ a ∈ s, MeasurableSet (a • C) := fun a _ =>
      (hC_comp.image (continuous_const_mul a)).isClosed.measurableSet
    calc (N : ℝ≥0∞) * δ
        = ∑ a ∈ s, ∫⁻ x in a • C, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ := by
          simp_rw [hmass_eq, Finset.sum_const, nsmul_eq_mul, hs_card]
      _ = ∫⁻ x in ⋃ a ∈ s, a • C, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ :=
          (lintegral_biUnion_finset hs_disj hmeas_a _).symm
      _ ≤ ∫⁻ x, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ := setLIntegral_le_lintegral _ _
  have hδ_pos : 0 < δ.toReal := by
    have hδ_lt : δ < ∞ := lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hfin
    exact ENNReal.toReal_pos hint_pos.ne' hδ_lt.ne
  obtain ⟨N, hN⟩ :=
    exists_nat_gt ((∫⁻ x, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ).toReal / δ.toReal)
  have hle := ENNReal.toReal_mono hfin.ne (hbound N)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
  have hgt :
      (∫⁻ x, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ).toReal < (N : ℝ) * δ.toReal := by
    rwa [div_lt_iff₀ hδ_pos] at hN
  linarith

-- For `f ∈ L²(A, μ)` agreeing a.e. with a function `g`, `‖f‖² = ∫ ‖g x‖² dμ`.
omit [Group A] [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A] in
private theorem l2_norm_sq_eq_integral [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) (f : Lp ℂ 2 μ) {g : A → ℂ} (hfg : (f : A → ℂ) =ᵐ[μ] g)
    (hg_aesm : AEStronglyMeasurable g μ) :
    ‖f‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def]
  have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (f := (f : A → ℂ)) (p := 2)
    (by norm_num) (by norm_num) (Lp.aestronglyMeasurable f)
  simp only [ENNReal.toReal_ofNat] at h
  have hcongr : ∫⁻ x, ‖(f : A → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ =
      ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ :=
    lintegral_congr_ae (hfg.mono fun x hx => by dsimp only; rw [hx])
  have hcongr2 : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ =
      ∫⁻ x, ‖(‖g x‖ ^ 2 : ℝ)‖ₑ ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    norm_num
  have hsq : ((∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)).toReal ^ 2 =
      (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ).toReal := by
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  rw [h, hcongr, hsq, hcongr2,
    ← integral_norm_eq_lintegral_eNorm (f := fun x => ‖g x‖ ^ 2) (hg_aesm.norm.pow 2)]
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  dsimp only
  exact Real.norm_of_nonneg (sq_nonneg _)

-- Given a nonnegative `φ ∈ C_c(A, ℝ)` with `∫ φ = 1` and `∫ |L_q φ - φ| < ε²`
-- for all `q ∈ Q`, `ψ = √φ` is a `(Q, ε)`-invariant unit vector in `L²(A, μ)`.
omit [T2Space A] [LocallyCompactSpace A] in
private theorem isQEInvariant_sqrt [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsHaarMeasure μ]
    {Q : Set A} {ε : ℝ} (hε : 0 < ε)
    {φ : A → ℝ} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_int : Integrable φ μ) (hφ_one : ∫ x, φ x ∂μ = 1)
    (hφ_inv : ∀ q ∈ Q, ∫ x, |φ (q⁻¹ * x) - φ x| ∂μ < ε ^ 2) :
    ∃ ξ : Lp ℂ 2 μ, IsQEInvariantVector (regRep μ) Q ε ξ := by
  let ψ : A → ℂ := fun x => (Real.sqrt (φ x) : ℂ)
  have hψ_cont : Continuous ψ :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hφ_cont)
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.comp_left (g := fun r : ℝ => (Real.sqrt r : ℂ)) hφ_cs (by simp)
  have hψ_mem : MemLp ψ 2 μ := hψ_cont.memLp_of_hasCompactSupport hψ_cs
  let ψLp : Lp ℂ 2 μ := hψ_mem.toLp ψ
  have hψ_norm_sq : ‖ψLp‖ ^ 2 = 1 := by
    rw [l2_norm_sq_eq_integral μ ψLp hψ_mem.coeFn_toLp hψ_cont.aestronglyMeasurable,
      ← hφ_one]
    refine integral_congr_ae (ae_of_all μ fun x => ?_)
    simp [ψ, Real.sq_sqrt (hφ_nn x)]
  have hψ_norm : ‖ψLp‖ = 1 := by nlinarith [norm_nonneg ψLp]
  refine ⟨ψLp, by rw [← norm_ne_zero_iff, hψ_norm]; norm_num, fun q hq => ?_⟩
  rw [hψ_norm, mul_one]
  have hdiff_ae : ((regRep μ q ψLp - ψLp : Lp ℂ 2 μ) : A → ℂ) =ᵐ[μ]
      fun x => ψ (q⁻¹ * x) - ψ x := by
    have h2 := (measurePreserving_mul_left μ q⁻¹).quasiMeasurePreserving.ae hψ_mem.coeFn_toLp
    filter_upwards [Lp.coeFn_sub (regRep μ q ψLp) ψLp,
      coeFn_regRep μ q ψLp, h2, hψ_mem.coeFn_toLp] with x hx1 hx2 hx3 hx4
    rw [hx1, Pi.sub_apply, hx2, hx3, hx4]
  have hdiff_cont : Continuous fun x => ψ (q⁻¹ * x) - ψ x :=
    (hψ_cont.comp (continuous_const_mul q⁻¹)).sub hψ_cont
  have hdiff_cs : HasCompactSupport fun x => ψ (q⁻¹ * x) - ψ x :=
    (hψ_cs.comp_homeomorph (Homeomorph.mulLeft q⁻¹)).sub hψ_cs
  have hdiff_cs_sq : HasCompactSupport fun x => ‖ψ (q⁻¹ * x) - ψ x‖ ^ 2 := by
    exact HasCompactSupport.comp_left (g := fun r : ℝ => r ^ 2) hdiff_cs.norm (by norm_num)
  have hint_sq : Integrable (fun x => ‖ψ (q⁻¹ * x) - ψ x‖ ^ 2) μ :=
    (hdiff_cont.norm.pow 2).integrable_of_hasCompactSupport hdiff_cs_sq
  have hdiff_sq : ‖regRep μ q ψLp - ψLp‖ ^ 2 ≤ ∫ x, |φ (q⁻¹ * x) - φ x| ∂μ := by
    rw [l2_norm_sq_eq_integral μ (regRep μ q ψLp - ψLp) hdiff_ae
      hdiff_cont.aestronglyMeasurable]
    refine integral_mono hint_sq ((hφ_int.comp_mul_left q⁻¹).sub hφ_int).abs fun x => ?_
    dsimp [ψ]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have ha : 0 ≤ φ (q⁻¹ * x) := hφ_nn _
    have hb : 0 ≤ φ x := hφ_nn _
    have hsum : |Real.sqrt (φ (q⁻¹ * x)) - Real.sqrt (φ x)| ≤
        Real.sqrt (φ (q⁻¹ * x)) + Real.sqrt (φ x) := by
      rw [abs_le]
      constructor <;> linarith [Real.sqrt_nonneg (φ (q⁻¹ * x)), Real.sqrt_nonneg (φ x)]
    calc |Real.sqrt (φ (q⁻¹ * x)) - Real.sqrt (φ x)| ^ 2
        = |Real.sqrt (φ (q⁻¹ * x)) - Real.sqrt (φ x)| *
            |Real.sqrt (φ (q⁻¹ * x)) - Real.sqrt (φ x)| := sq _
      _ ≤ |Real.sqrt (φ (q⁻¹ * x)) - Real.sqrt (φ x)| *
            (Real.sqrt (φ (q⁻¹ * x)) + Real.sqrt (φ x)) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = |(Real.sqrt (φ (q⁻¹ * x)) - Real.sqrt (φ x)) *
            (Real.sqrt (φ (q⁻¹ * x)) + Real.sqrt (φ x))| := by
          rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      _ = |φ (q⁻¹ * x) - φ x| := by
          congr 1
          nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hsq_lt : ‖regRep μ q ψLp - ψLp‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt hdiff_sq (hφ_inv q hq)
  nlinarith [norm_nonneg (regRep μ q ψLp - ψLp), hε]

-- Helper for the abelian grid average: given a normalized `f₀ ∈ C_c(A, ℝ≥0)`, a finite
-- family `g : Fin r → A`, and `N = N₀ + 1`, the grid average `φ` is `L¹`-almost-invariant
-- under each `g i` (with error `≤ 2 / N`) and preserves any `L¹`-almost-invariance under `h`.
private theorem abelian_grid_almostInvariant
    {B : Type u} [TopologicalSpace B] [CommGroup B] [IsTopologicalGroup B]
    [T2Space B] [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure B) [IsHaarMeasure μ]
    {f₀ : B → ℝ} (hf₀_cont : Continuous f₀) (hf₀_cs : HasCompactSupport f₀)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₀_int : Integrable f₀ μ)
    (hf₀_one : ∫ x, f₀ x ∂μ = 1)
    {r N₀ : ℕ} (g : Fin r → B) :
    let N : ℕ := N₀ + 1
    let p : (Fin r → Fin N) → B := fun k => ∏ i : Fin r, g i ^ (k i).val
    let φ : B → ℝ :=
      fun x => ((N : ℝ) ^ r)⁻¹ * ∑ k : Fin r → Fin N, f₀ ((p k)⁻¹ * x)
    Continuous φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧ Integrable φ μ ∧
      (∫ x, φ x ∂μ = 1) ∧
      (∀ h : B,
        ∫ x, |φ (h⁻¹ * x) - φ x| ∂μ ≤ ∫ x, |f₀ (h⁻¹ * x) - f₀ x| ∂μ) ∧
      (∀ i : Fin r, ∫ x, |φ ((g i)⁻¹ * x) - φ x| ∂μ ≤ 2 / (N : ℝ)) := by
  intro N p φ
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hN_pow_pos : (0 : ℝ) < (N : ℝ) ^ r := by positivity
  have hφ_cont : Continuous φ :=
    continuous_const.mul (continuous_finsetSum _ fun k _ =>
      hf₀_cont.comp (continuous_const_mul (p k)⁻¹))
  have hφ_cs : HasCompactSupport φ := by
    have hsum : HasCompactSupport (∑ k : Fin r → Fin N, fun x => f₀ ((p k)⁻¹ * x)) :=
      HasCompactSupport.finset_sum fun k _ =>
        hf₀_cs.comp_homeomorph (Homeomorph.mulLeft (p k)⁻¹)
    have hsum' : HasCompactSupport (fun x => ∑ k : Fin r → Fin N, f₀ ((p k)⁻¹ * x)) := by
      convert hsum using 1; ext x; simp
    exact HasCompactSupport.comp_left
      (g := fun y : ℝ => ((N : ℝ) ^ r)⁻¹ * y) hsum' (mul_zero _)
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x =>
    mul_nonneg (inv_nonneg.mpr hN_pow_pos.le) (Finset.sum_nonneg fun k _ => hf₀_nn _)
  have hφ_int : Integrable φ μ :=
    (integrable_finsetSum _ fun k _ => hf₀_int.comp_mul_left (p k)⁻¹).const_mul _
  have hφ_one : ∫ x, φ x ∂μ = 1 := by
    dsimp [φ]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => hf₀_int.comp_mul_left (p k)⁻¹]
    have hterm : ∀ k : Fin r → Fin N, ∫ x, f₀ ((p k)⁻¹ * x) ∂μ = 1 := fun k => by
      rw [integral_mul_left_eq_self f₀ (p k)⁻¹, hf₀_one]
    simp_rw [hterm]
    simp [hN_pow_pos.ne']
  have hφ_W : ∀ h : B,
      ∫ x, |φ (h⁻¹ * x) - φ x| ∂μ ≤ ∫ x, |f₀ (h⁻¹ * x) - f₀ x| ∂μ := by
    intro h
    have hpt : ∀ x : B, |φ (h⁻¹ * x) - φ x| ≤
        ((N : ℝ) ^ r)⁻¹ * ∑ k : Fin r → Fin N,
          |f₀ (h⁻¹ * ((p k)⁻¹ * x)) - f₀ ((p k)⁻¹ * x)| := by
      intro x
      dsimp [φ]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hN_pow_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pow_pos.le)
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      have harg : (p k)⁻¹ * (h⁻¹ * x) = h⁻¹ * ((p k)⁻¹ * x) :=
        mul_left_comm (p k)⁻¹ h⁻¹ x
      rw [harg]
    have hterm_int : ∀ k : Fin r → Fin N,
        Integrable (fun x =>
          |f₀ (h⁻¹ * ((p k)⁻¹ * x)) - f₀ ((p k)⁻¹ * x)|) μ := fun k =>
      (((hf₀_int.comp_mul_left h⁻¹).comp_mul_left (p k)⁻¹).sub
        (hf₀_int.comp_mul_left (p k)⁻¹)).abs
    have hint1 : Integrable (fun x => |φ (h⁻¹ * x) - φ x|) μ :=
      ((hφ_int.comp_mul_left h⁻¹).sub hφ_int).abs
    have hint2 : Integrable (fun x => ((N : ℝ) ^ r)⁻¹ *
        ∑ k : Fin r → Fin N, |f₀ (h⁻¹ * ((p k)⁻¹ * x)) - f₀ ((p k)⁻¹ * x)|) μ :=
      (integrable_finsetSum _ fun k _ => hterm_int k).const_mul _
    calc ∫ x, |φ (h⁻¹ * x) - φ x| ∂μ
        ≤ ((N : ℝ) ^ r)⁻¹ * ∑ k : Fin r → Fin N,
            ∫ x, |f₀ (h⁻¹ * ((p k)⁻¹ * x)) - f₀ ((p k)⁻¹ * x)| ∂μ := by
          refine (integral_mono hint1 hint2 hpt).trans_eq ?_
          rw [integral_const_mul, integral_finsetSum _ fun k _ => hterm_int k]
      _ = ((N : ℝ) ^ r)⁻¹ *
            ∑ _k : Fin r → Fin N, ∫ x, |f₀ (h⁻¹ * x) - f₀ x| ∂μ := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          exact integral_mul_left_eq_self (fun y => |f₀ (h⁻¹ * y) - f₀ y|) (p k)⁻¹
      _ = ∫ x, |f₀ (h⁻¹ * x) - f₀ x| ∂μ := by
          simp [hN_pow_pos.ne']
  have hφ_g : ∀ i : Fin r, ∫ x, |φ ((g i)⁻¹ * x) - φ x| ∂μ ≤ 2 / (N : ℝ) := by
    intro i
    let shiftEquiv : Equiv.Perm (Fin r → Fin N) :=
      Equiv.piCongrRight fun j => if j = i then Equiv.addRight (1 : Fin N) else Equiv.refl _
    have hshift_eq : ∀ k : Fin r → Fin N, ∀ j : Fin r,
        shiftEquiv k j = if j = i then k j + 1 else k j := by
      intro k j; by_cases hj : j = i <;> simp [shiftEquiv, hj]
    have hshift_prod : ∀ k : Fin r → Fin N, k i ≠ Fin.last N₀ →
        p (shiftEquiv k) = g i * p k := by
      intro k hk
      have hval : (k i + 1).val = (k i).val + 1 := by
        have hlt : (k i).val < N₀ := by
          by_contra hge
          have h1 : (k i).val = N₀ := by have := (k i).isLt; omega
          exact hk (Fin.ext h1)
        exact Fin.val_add_one_of_lt (by simpa [Fin.lt_def, N] using hlt)
      dsimp [p]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => g j ^ (k j).val) (Finset.mem_univ i)]
      have hrest : ∏ j ∈ Finset.univ.erase i, g j ^ (shiftEquiv k j).val =
          ∏ j ∈ Finset.univ.erase i, g j ^ (k j).val :=
        Finset.prod_congr rfl fun j hj => by
          rw [hshift_eq k j, ite_eq_right (Finset.mem_erase.mp hj).1]
      rw [hrest, hshift_eq k i, ite_eq_left rfl, hval, pow_succ', mul_assoc]
    have hpt : ∀ x : B, |φ ((g i)⁻¹ * x) - φ x| ≤
        ((N : ℝ) ^ r)⁻¹ * ∑ k : Fin r → Fin N,
          if k i = Fin.last N₀ then
            f₀ ((g i)⁻¹ * ((p k)⁻¹ * x)) + f₀ ((p (shiftEquiv k))⁻¹ * x)
          else 0 := by
      intro x
      dsimp [φ]
      rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pow_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pow_pos.le)
      have hreindex : ∑ k : Fin r → Fin N, f₀ ((p k)⁻¹ * x) =
          ∑ k : Fin r → Fin N, f₀ ((p (shiftEquiv k))⁻¹ * x) :=
        (Equiv.sum_comp shiftEquiv (fun k => f₀ ((p k)⁻¹ * x))).symm
      rw [hreindex, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hlast : k i = Fin.last N₀
      · rw [ite_eq_left hlast, mul_left_comm (p k)⁻¹ (g i)⁻¹ x]
        have htri := abs_sub
          (f₀ ((g i)⁻¹ * ((p k)⁻¹ * x))) (f₀ ((p (shiftEquiv k))⁻¹ * x))
        simpa [abs_of_nonneg (hf₀_nn _)] using htri
      · rw [ite_eq_right hlast]
        have heq_arg : (p k)⁻¹ * ((g i)⁻¹ * x) = (p (shiftEquiv k))⁻¹ * x := by
          rw [hshift_prod k hlast, mul_inv_rev, mul_assoc]
        simp [heq_arg]
    have hint1 : Integrable (fun x => |φ ((g i)⁻¹ * x) - φ x|) μ :=
      ((hφ_int.comp_mul_left (g i)⁻¹).sub hφ_int).abs
    have hterm_int : ∀ k : Fin r → Fin N, Integrable (fun x =>
        if k i = Fin.last N₀ then
          f₀ ((g i)⁻¹ * ((p k)⁻¹ * x)) + f₀ ((p (shiftEquiv k))⁻¹ * x)
        else 0) μ := by
      intro k
      split_ifs
      · exact ((hf₀_int.comp_mul_left (g i)⁻¹).comp_mul_left (p k)⁻¹).add
          (hf₀_int.comp_mul_left (p (shiftEquiv k))⁻¹)
      · exact integrable_zero _ _ _
    have hint2 : Integrable (fun x => ((N : ℝ) ^ r)⁻¹ * ∑ k : Fin r → Fin N,
        if k i = Fin.last N₀ then
          f₀ ((g i)⁻¹ * ((p k)⁻¹ * x)) + f₀ ((p (shiftEquiv k))⁻¹ * x)
        else 0) μ := (integrable_finsetSum _ fun k _ => hterm_int k).const_mul _
    calc ∫ x, |φ ((g i)⁻¹ * x) - φ x| ∂μ
        ≤ ((N : ℝ) ^ r)⁻¹ * ∑ k : Fin r → Fin N,
            ∫ x, (if k i = Fin.last N₀ then
              f₀ ((g i)⁻¹ * ((p k)⁻¹ * x)) + f₀ ((p (shiftEquiv k))⁻¹ * x)
            else 0) ∂μ := by
          refine (integral_mono hint1 hint2 hpt).trans_eq ?_
          rw [integral_const_mul, integral_finsetSum _ fun k _ => hterm_int k]
      _ = ((N : ℝ) ^ r)⁻¹ *
            ∑ k : Fin r → Fin N, if k i = Fin.last N₀ then (2 : ℝ) else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs
          · rw [integral_add ((hf₀_int.comp_mul_left (g i)⁻¹).comp_mul_left (p k)⁻¹)
              (hf₀_int.comp_mul_left (p (shiftEquiv k))⁻¹)]
            have h1 : ∫ x, f₀ ((g i)⁻¹ * ((p k)⁻¹ * x)) ∂μ = 1 := by
              rw [show (fun x => f₀ ((g i)⁻¹ * ((p k)⁻¹ * x))) =
                fun x => f₀ (((g i)⁻¹ * (p k)⁻¹) * x) by ext x; rw [mul_assoc]]
              rw [integral_mul_left_eq_self f₀ ((g i)⁻¹ * (p k)⁻¹), hf₀_one]
            have h2 : ∫ x, f₀ ((p (shiftEquiv k))⁻¹ * x) ∂μ = 1 := by
              rw [integral_mul_left_eq_self f₀ (p (shiftEquiv k))⁻¹, hf₀_one]
            linarith
          · simp
      _ = ((N : ℝ) ^ r)⁻¹ *
            ((Finset.univ.filter fun k : Fin r → Fin N =>
              k i = Fin.last N₀).card * (2 : ℝ)) := by
          simp [Finset.sum_ite]
      _ = 2 / (N : ℝ) := by
          have hcard :
              (Finset.univ.filter fun k : Fin r → Fin N =>
                k i = Fin.last N₀).card * N =
              N ^ r := by
            let e : { k : Fin r → Fin N // k i = Fin.last N₀ } ≃
                ({ j : Fin r // j ≠ i } → Fin N) :=
              { toFun := fun ⟨k, _⟩ j => k j.1
                invFun := fun f =>
                  ⟨fun j => if hj : j = i then Fin.last N₀ else f ⟨j, hj⟩, by simp⟩
                left_inv := fun ⟨k, hk⟩ => by
                  apply Subtype.ext; funext j
                  by_cases hj : j = i
                  · subst hj; simp [hk]
                  · simp [hj]
                right_inv := fun f => by
                  funext ⟨j, hj⟩; simp [hj] }
            rw [← Fintype.card_subtype, Fintype.card_congr e]
            simp only [Fintype.card_fun, Fintype.card_fin]
            have hcard_ne : Fintype.card { j : Fin r // j ≠ i } = r - 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
            rw [hcard_ne, ← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)]
          have hcardR : ((Finset.univ.filter fun k : Fin r → Fin N =>
              k i = Fin.last N₀).card : ℝ) * (N : ℝ) = (N : ℝ) ^ r := by
            exact_mod_cast hcard
          field_simp [hN_pow_pos.ne', (Nat.cast_pos.mpr hN_pos).ne']
          linarith
  exact ⟨hφ_cont, hφ_cs, hφ_nn, hφ_int, hφ_one, hφ_W, hφ_g⟩

-- For a commutative locally compact Hausdorff group `A`, the left regular representation on
-- `L²(A, μ)` almost has invariant vectors.
private theorem almostHasInvariantVectors_regRep [MeasurableSpace A] [BorelSpace A]
    (hcomm : ∀ a b : A, a * b = b * a)
    (μ : Measure A) [IsHaarMeasure μ] [μ.Regular] :
    AlmostHasInvariantVectors (regRep μ) := by
  intro Q ε hQ hε
  let δ : ℝ := ε ^ 2 / 4
  have hδ : 0 < δ := by positivity
  -- Build a normalized nonnegative `f₀ ∈ C_c(A, ℝ)` with `∫ f₀ dμ = 1`.
  obtain ⟨K₁, hK₁c, hK₁n⟩ := exists_compact_mem_nhds (1 : A)
  obtain ⟨u, hu1, _, huc, hu_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact hK₁c isClosed_empty (Set.disjoint_empty _)
  have hu_nn : ∀ x : A, 0 ≤ u x := fun x => (hu_Icc x).1
  have hu_int : Integrable u μ := u.continuous.integrable_of_hasCompactSupport huc
  have hu_pos : 0 < ∫ x, u x ∂μ := by
    have hK₁_pos : 0 < (μ K₁).toReal :=
      ENNReal.toReal_pos (measure_pos_of_mem_nhds μ hK₁n).ne' hK₁c.measure_lt_top.ne
    have h1 : (μ K₁).toReal ≤ ∫ x in K₁, u x ∂μ := by
      refine le_of_eq ?_
      calc (μ K₁).toReal
          = ∫ _ in K₁, (1 : ℝ) ∂μ := by simp [Measure.real]
        _ = ∫ x in K₁, u x ∂μ :=
            setIntegral_congr_fun hK₁c.isClosed.measurableSet fun x hx => (hu1 hx).symm
    have h2 : ∫ x in K₁, u x ∂μ ≤ ∫ x, u x ∂μ :=
      setIntegral_le_integral hu_int (ae_of_all μ hu_nn)
    linarith
  let f₀ : A → ℝ := fun x => (∫ y, u y ∂μ)⁻¹ * u x
  have hf₀_cont : Continuous f₀ := continuous_const.mul u.continuous
  have hf₀_cs : HasCompactSupport f₀ := huc.comp_left (mul_zero _)
  have hf₀_nn : ∀ x : A, 0 ≤ f₀ x := fun x =>
    mul_nonneg (inv_nonneg.mpr hu_pos.le) (hu_nn x)
  have hf₀_int : Integrable f₀ μ := hu_int.const_mul _
  have hf₀_integral : ∫ x, f₀ x ∂μ = 1 := by
    simp [f₀, integral_const_mul, inv_mul_cancel₀ hu_pos.ne']
  -- Choose an open neighborhood `W` of `1` where `∫ |f₀ (h⁻¹ x) - f₀ x| dμ < δ`.
  obtain ⟨V₀, hV₀c, hV₀n⟩ := exists_compact_mem_nhds (1 : A)
  let S₀ : Set A := V₀ * tsupport f₀
  have hS₀_comp : IsCompact S₀ := hV₀c.mul hf₀_cs
  have hS₀_meas : MeasurableSet S₀ := hS₀_comp.isClosed.measurableSet
  have hS₀_lt : μ S₀ < ∞ := hS₀_comp.measure_lt_top
  let η : ℝ := δ / (2 * (1 + (μ S₀).toReal))
  have hη : 0 < η := by positivity
  obtain ⟨W, hW_open, h1W, _, hW_lt, hW_zero⟩ :=
    exists_nhds_one_translate_sub_lt f₀ hf₀_cont hf₀_cs hV₀c hV₀n hη
  have hW_L1 : ∀ h ∈ W, ∫ x, |f₀ (h⁻¹ * x) - f₀ x| ∂μ < δ := by
    intro h hh
    have hint_diff : Integrable (fun x => |f₀ (h⁻¹ * x) - f₀ x|) μ :=
      ((hf₀_int.comp_mul_left h⁻¹).sub hf₀_int).abs
    have hle : ∫ x, |f₀ (h⁻¹ * x) - f₀ x| ∂μ ≤ η * (μ S₀).toReal := by
      calc ∫ x, |f₀ (h⁻¹ * x) - f₀ x| ∂μ
          ≤ ∫ x, S₀.indicator (fun _ => η) x ∂μ := by
            refine integral_mono hint_diff
              ((integrableOn_const (hs := hS₀_lt.ne)).integrable_indicator hS₀_meas) fun x => ?_
            by_cases hx : x ∈ S₀
            · rw [Set.indicator_of_mem hx]
              exact (hW_lt h hh x).le
            · rw [Set.indicator_of_notMem hx, hW_zero h hh x hx, abs_zero]
        _ = η * (μ S₀).toReal := by
            rw [integral_indicator_const η hS₀_meas]
            simp [Measure.real, mul_comm]
    have hlt : η * (μ S₀).toReal < δ := by
      dsimp [η]
      have hpos : 0 < 1 + (μ S₀).toReal := by positivity
      have hlt1 : (μ S₀).toReal < 1 + (μ S₀).toReal := by linarith
      calc δ / (2 * (1 + (μ S₀).toReal)) * (μ S₀).toReal
          < δ / (2 * (1 + (μ S₀).toReal)) * (1 + (μ S₀).toReal) := by gcongr
        _ = δ / 2 := by field_simp [hpos.ne']
        _ < δ := half_lt_self hδ
    exact lt_of_le_of_lt hle hlt
  -- Cover `Q` by finitely many translates `g_1 • W, ..., g_r • W`.
  obtain ⟨F, hFcov⟩ := hQ.elim_finite_subcover
    (fun g : Q => (fun x : A => g.1⁻¹ * x) ⁻¹' W)
    (fun g => hW_open.preimage (continuous_const_mul g.1⁻¹))
    (fun g hg => Set.mem_iUnion.mpr ⟨⟨g, hg⟩, by simpa using h1W⟩)
  let r : ℕ := F.card
  let g : Fin r → A := fun i => (F.equivFin.symm i).1.1
  have hcover : ∀ q ∈ Q, ∃ i : Fin r, ∃ h ∈ W, q = g i * h := by
    intro q hq
    obtain ⟨a, haF, ha⟩ := Set.mem_iUnion₂.mp (hFcov hq)
    refine ⟨F.equivFin ⟨a, haF⟩, a.1⁻¹ * q, ha, ?_⟩
    have hga : g (F.equivFin ⟨a, haF⟩) = a.1 := by simp [g]
    rw [hga, mul_inv_cancel_left]
  -- Pick `N = N₀ + 1` with `2 / N < δ`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
  have hN_lt : (2 : ℝ) / (N₀ + 1 : ℕ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N₀))]
    have h1 : (2 : ℝ) < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₀
    have h2 : (N₀ : ℝ) < ((N₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  -- Apply the abelian grid average and take square roots.
  let cgrp : CommGroup A := { ‹Group A› with mul_comm := hcomm }
  obtain ⟨hφ_cont, hφ_cs, hφ_nn, hφ_int, hφ_one, hφ_W, hφ_g⟩ :=
    @abelian_grid_almostInvariant A _ cgrp _ _ _ _ _ μ _ _ hf₀_cont hf₀_cs hf₀_nn hf₀_int
      hf₀_integral r N₀ g
  refine isQEInvariant_sqrt μ hε hφ_cont hφ_cs hφ_nn hφ_int hφ_one fun q hq => ?_
  obtain ⟨i, h, hhW, rfl⟩ := hcover q hq
  set φ : A → ℝ := fun x => (((N₀ + 1 : ℕ) : ℝ) ^ r)⁻¹ *
    ∑ k : Fin r → Fin (N₀ + 1), f₀ ((∏ j : Fin r, g j ^ (k j).val)⁻¹ * x)
  have hle_tri : ∀ x : A, |φ ((g i * h)⁻¹ * x) - φ x| ≤
      |φ ((g i)⁻¹ * (h⁻¹ * x)) - φ ((g i)⁻¹ * x)| + |φ ((g i)⁻¹ * x) - φ x| := by
    intro x
    have harg : (g i * h)⁻¹ * x = (g i)⁻¹ * (h⁻¹ * x) := by
      rw [mul_inv_rev, hcomm h⁻¹ (g i)⁻¹, mul_assoc]
    rw [harg]
    exact abs_sub_le _ _ _
  have hint_lhs : Integrable (fun x => |φ ((g i * h)⁻¹ * x) - φ x|) μ :=
    ((hφ_int.comp_mul_left (g i * h)⁻¹).sub hφ_int).abs
  have hint_t1 : Integrable (fun x => |φ ((g i)⁻¹ * (h⁻¹ * x)) - φ ((g i)⁻¹ * x)|) μ :=
    (((hφ_int.comp_mul_left (g i)⁻¹).comp_mul_left h⁻¹).sub
      (hφ_int.comp_mul_left (g i)⁻¹)).abs
  have hint_t2 : Integrable (fun x => |φ ((g i)⁻¹ * x) - φ x|) μ :=
    ((hφ_int.comp_mul_left (g i)⁻¹).sub hφ_int).abs
  have hle : ∫ x, |φ ((g i * h)⁻¹ * x) - φ x| ∂μ ≤
      ∫ x, |φ (h⁻¹ * x) - φ x| ∂μ + ∫ x, |φ ((g i)⁻¹ * x) - φ x| ∂μ := by
    calc ∫ x, |φ ((g i * h)⁻¹ * x) - φ x| ∂μ
        ≤ ∫ x, |φ ((g i)⁻¹ * (h⁻¹ * x)) - φ ((g i)⁻¹ * x)| ∂μ +
            ∫ x, |φ ((g i)⁻¹ * x) - φ x| ∂μ := by
          rw [← integral_add hint_t1 hint_t2]
          exact integral_mono hint_lhs (hint_t1.add hint_t2) hle_tri
      _ = ∫ x, |φ (h⁻¹ * x) - φ x| ∂μ + ∫ x, |φ ((g i)⁻¹ * x) - φ x| ∂μ := by
          congr 1
          have heq_fn : (fun x => |φ ((g i)⁻¹ * (h⁻¹ * x)) - φ ((g i)⁻¹ * x)|) =
              fun x => |φ (h⁻¹ * ((g i)⁻¹ * x)) - φ ((g i)⁻¹ * x)| := by
            ext x
            congr 3
            have harg : (g i)⁻¹ * (h⁻¹ * x) = h⁻¹ * ((g i)⁻¹ * x) :=
              mul_left_comm (g i)⁻¹ h⁻¹ x
            exact harg
          rw [heq_fn]
          exact integral_mul_left_eq_self (fun y => |φ (h⁻¹ * y) - φ y|) (g i)⁻¹
  have h1 : ∫ x, |φ (h⁻¹ * x) - φ x| ∂μ < δ := lt_of_le_of_lt (hφ_W h) (hW_L1 h hhW)
  have h2 : ∫ x, |φ ((g i)⁻¹ * x) - φ x| ∂μ < δ := lt_of_le_of_lt (hφ_g i) hN_lt
  have h3 : 2 * δ < ε ^ 2 := by dsimp [δ]; nlinarith
  linarith

end RegularRep

/-- **Groups with property (T) have compact abelianization.** The page credits the following
statement to B. Bekka, P. de la Harpe and A. Valette (*Kazhdan's Property (T)*, Chapter 1,
Corollary 1.3.6). Let $G$ be a locally compact Hausdorff group with Kazhdan's property (T). Then
$G / \overline{[G, G]}$ is compact. In particular, if $G$ is discrete, then $G / [G, G]$ is
finite.

Here property (T) is `HasPropertyT`, the existence of a Kazhdan pair, tested on complex Hilbert
spaces in the universe of $G$. The commutator subgroup $[G, G]$ is `commutator G`, its closure
$\overline{[G, G]}$ is `Subgroup.topologicalClosure`, and the quotient $G / \overline{[G, G]}$
carries the quotient topology.

Source: [B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)* (Chapter 1,
Corollary 1.3.6)][bekka2008kazhdan] (not read; unverified). -/
public theorem compactSpace_quotient_closure_commutator_of_hasPropertyT (G : Type u)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hG : HasPropertyT G) :
    CompactSpace (G ⧸ (commutator G).topologicalClosure) ∧
      (DiscreteTopology G → Finite (G ⧸ commutator G)) := by
  let N : Subgroup G := (commutator G).topologicalClosure
  have : N.Normal := Subgroup.is_normal_topologicalClosure (commutator G)
  have : IsClosed (N : Set G) := (commutator G).isClosed_topologicalClosure
  have hA : HasPropertyT (G ⧸ N) := hasPropertyT_quotient hG N
  have hcomm : ∀ a b : G ⧸ N, a * b = b * a := by
    intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    have hmem : ⁅x, y⁆ ∈ N :=
      Subgroup.le_topologicalClosure (commutator G) (Subgroup.commutator_mem_commutator
        (Subgroup.mem_top x) (Subgroup.mem_top y))
    have hq : QuotientGroup.mk (s := N) (x * y * x⁻¹ * y⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem
    change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
    have h2 : QuotientGroup.mk (s := N) (x * y) * (QuotientGroup.mk (y * x))⁻¹ = 1 := by
      simpa [mul_assoc, mul_inv_rev] using hq
    exact eq_of_mul_inv_eq_one h2
  have hcompact : CompactSpace (G ⧸ N) := by
    by_contra hnc
    let _ : MeasurableSpace (G ⧸ N) := borel (G ⧸ N)
    have _ : BorelSpace (G ⧸ N) := ⟨rfl⟩
    obtain ⟨K₀, hK₀c, hK₀n⟩ := exists_compact_mem_nhds (1 : G ⧸ N)
    let P : PositiveCompacts (G ⧸ N) :=
      ⟨⟨K₀, hK₀c⟩, ⟨1, mem_interior_iff_mem_nhds.mpr hK₀n⟩⟩
    let μ : Measure (G ⧸ N) := Measure.haarMeasure P
    have hspec := (hasPropertyT_spec (G ⧸ N)).2.mp hA
    exact no_invariant_regRep μ hnc
      (hspec (Lp ℂ 2 μ) (regRep μ) (norm_regRep μ) (continuous_regRep μ)
        (almostHasInvariantVectors_regRep hcomm μ))
  refine ⟨hcompact, fun hdisc => ?_⟩
  have hclosed : IsClosed (commutator G : Set G) := isClosed_discrete _
  have heq : N = commutator G := by
    apply SetLike.ext'
    exact hclosed.closure_eq
  have hcomp_c : CompactSpace (G ⧸ commutator G) := by
    let e := QuotientGroup.quotientMulEquivOfEq heq
    have hcont : Continuous e := by
      change Continuous (QuotientGroup.map N (commutator G) (MonoidHom.id G) (le_of_eq heq))
      exact continuous_quot_lift _ (QuotientGroup.continuous_mk.comp continuous_id)
    have hsurj : Function.Surjective e := e.surjective
    have himg : IsCompact (e '' (Set.univ : Set (G ⧸ N))) := isCompact_univ.image hcont
    rw [Set.image_univ, hsurj.range_eq] at himg
    exact isCompact_univ_iff.mp himg
  have hdisc_q : DiscreteTopology (G ⧸ commutator G) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  exact finite_of_compact_of_discrete

end WantedExt.GroupTheory.PropertyTCompactAbelianizationWanted
