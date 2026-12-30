/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Limit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Probability.Moments.CorrelationCauchySchwarz

/-!
# Limits of the discrete fields on a finite cylinder

The three right fields and the two lagged fields have a common subsequence converging in `L¹`
on each finite cylinder in dimensions at most three. We develop the convergence estimates
needed after a further extraction on a fixed cylinder, retaining the global representatives.
-/

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

@[expose] public section

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

section Convergence

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- Convergence in the integral of the absolute difference, with integrability on both sides. -/
structure StrongOne (μ : Measure X) (u : ℕ → X → ℝ) (v : X → ℝ) : Prop where
  terms : ∀ i, Integrable (u i) μ
  limit : Integrable v μ
  tends : Tendsto (fun i => ∫ x, |u i x - v x| ∂μ) atTop (𝓝 0)

variable {u : ℕ → X → ℝ} {v : X → ℝ}

/-- `L¹` convergence is inherited by every subsequence. -/
lemma StrongOne.subseq (h : StrongOne μ u v) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    StrongOne μ (u ∘ σ) v :=
  ⟨fun i => h.terms (σ i), h.limit, h.tends.comp hσ.tendsto_atTop⟩

/-- `L¹` convergence gives convergence in measure by `tendstoInMeasure_of_tendsto_eLpNorm`. -/
lemma StrongOne.inMeasure (h : StrongOne μ u v) : TendstoInMeasure μ u atTop v := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have he (i) : eLpNorm (u i - v) 1 μ = ENNReal.ofReal (∫ x, |u i x - v x| ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((h.terms i).sub h.limit).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm ((h.terms i).sub h.limit)]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  simp_rw [he]
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h.tends

/-- All members of a finite family of sequences converging in `L¹` converge almost
everywhere to their respective limits along one common subsequence. -/
theorem simultaneous_ae {ι : Type} [Finite ι] {f : ι → ℕ → X → ℝ} {g : ι → X → ℝ}
    (hf : ∀ j, StrongOne μ (f j) (g j)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, ∀ j,
      Tendsto (fun i => f j (σ i) x) atTop (𝓝 (g j x)) := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, ∀ j ∈ s,
      Tendsto (fun i => f j (σ i) x) atTop (𝓝 (g j x)) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, ae_of_all _ fun _ j hj => False.elim (by simp at hj)⟩
  | @insert j s _ ih =>
    obtain ⟨σ, hσ, h⟩ := ih
    obtain ⟨τ, hτ, h'⟩ := ((hf j).subseq hσ).inMeasure.exists_seq_tendsto_ae
    refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
    filter_upwards [h, h'] with x hx hy
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hy
    · exact (hx _ hk).comp hτ.tendsto_atTop

/-- Multiplying a sequence converging in `L¹` by uniformly essentially bounded factors that
converge almost everywhere gives `L¹` convergence to the product of the limits. The factors
and their limit are almost everywhere strongly measurable. -/
theorem StrongOne.mul_bounded (h : StrongOne μ u v) {f : ℕ → X → ℝ} {g : X → ℝ} {B : ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hg : AEStronglyMeasurable g μ)
    (hB : ∀ i, ∀ᵐ x ∂μ, |f i x| ≤ B) (ht : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x))) :
    StrongOne μ (fun i x => u i x * f i x) (fun x => v x * g x) := by
  have h₀ : ∀ᵐ x ∂μ, |g x| ≤ B := by
    filter_upwards [ht, ae_all_iff.mpr hB] with x hx hBx
    exact le_of_tendsto hx.abs (Eventually.of_forall hBx)
  have hi (i) := (h.terms i).mul_bdd (hf i) (c := B) (hB i)
  have hj := h.limit.mul_bdd hg (c := B) h₀
  refine ⟨hi, hj, ?_⟩
  let d (i) (x) := |v x * f i x - v x * g x|
  have hd (i) : Integrable (d i) μ := ((h.limit.mul_bdd (hf i) (c := B) (hB i)).sub hj).abs
  have hl : Tendsto (fun i => ∫ x, d i x ∂μ) atTop (𝓝 0) := by
    have he := tendsto_integral_of_dominated_convergence (μ := μ) (F := d) (f := fun _ => (0 : ℝ))
      (fun x => |v x| * (B + B)) (fun i => (hd i).aestronglyMeasurable)
      (h.limit.abs.mul_const _) (fun i => ?_) ?_
    · simpa only [integral_zero] using he
    · filter_upwards [hB i, h₀] with x hx hy
      unfold d
      rw [Real.norm_eq_abs, abs_abs, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hx hy)) (abs_nonneg _)
    · filter_upwards [ht] with x hx
      simpa [d] using ((hx.const_mul (v x)).sub_const (v x * g x)).abs
  have hlim := (h.tends.mul_const B).add hl
  rw [zero_mul, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro i
  have haux : Integrable (fun x => |u i x - v x|) μ := ((h.terms i).sub h.limit).abs
  change (∫ x, |u i x * f i x - v x * g x| ∂μ) ≤ (∫ x, |u i x - v x| ∂μ) * B + ∫ x, d i x ∂μ
  rw [← integral_mul_const, ← integral_add (haux.mul_const B) (hd i)]
  apply integral_mono_ae ((hi i).sub hj).abs ((haux.mul_const B).add (hd i))
  filter_upwards [hB i] with x hx
  apply (abs_sub_le (u i x * f i x) (v x * f i x) (v x * g x)).trans
  rw [← sub_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) le_rfl

/-- Convergence in the integral of the square of the difference, with square integrability
of the terms and the limit. -/
structure StrongTwo (μ : Measure X) (u : ℕ → X → ℝ) (v : X → ℝ) : Prop where
  terms : ∀ i, MemLp (u i) 2 μ
  limit : MemLp v 2 μ
  tends : Tendsto (fun i => ∫ x, (u i x - v x) ^ 2 ∂μ) atTop (𝓝 0)

/-- For `L¹` convergence of almost everywhere nonnegative terms to an almost everywhere
nonnegative limit, the square roots converge strongly in `L²`. -/
theorem StrongOne.sqrt (h : StrongOne μ u v) (hu : ∀ i, ∀ᵐ x ∂μ, 0 ≤ u i x)
    (hv : ∀ᵐ x ∂μ, 0 ≤ v x) : StrongTwo μ (fun i x => √(u i x)) (fun x => √(v x)) := by
  have hm {a : X → ℝ} (ha : Integrable a μ) (hp : ∀ᵐ x ∂μ, 0 ≤ a x) :
      MemLp (fun x => √(a x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable)).mpr
    exact ha.congr (hp.mono fun _ hx => (sq_sqrt hx).symm)
  refine ⟨fun i => hm (h.terms i) (hu i), hm h.limit hv, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tends
    (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  intro i
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((h.terms i).sub h.limit).abs
  filter_upwards [hu i, hv] with x hx hy
  change (√(u i x) - √(v x)) ^ 2 ≤ |u i x - v x|
  rcases le_total (u i x) (v x) with hl | hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    nlinarith only [sq_sqrt hx, sq_sqrt hy, mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl)
      (sqrt_nonneg (u i x))]
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    nlinarith only [sq_sqrt hx, sq_sqrt hy, mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl)
      (sqrt_nonneg (v x))]

/-- Multiplying a sequence converging in `L²` by uniformly essentially bounded factors that
converge almost everywhere gives `L²` convergence to the product of the limits. The factors
and their limit are almost everywhere strongly measurable. -/
theorem StrongTwo.mul_bounded (h : StrongTwo μ u v) {f : ℕ → X → ℝ} {g : X → ℝ} {B : ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hg : AEStronglyMeasurable g μ)
    (hB : ∀ i, ∀ᵐ x ∂μ, |f i x| ≤ B) (ht : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x))) :
    StrongTwo μ (fun i x => u i x * f i x) (fun x => v x * g x) := by
  have h₀ : ∀ᵐ x ∂μ, |g x| ≤ B := by
    filter_upwards [ht, ae_all_iff.mpr hB] with x hx hBx
    exact le_of_tendsto hx.abs (Eventually.of_forall hBx)
  refine ⟨fun i => (h.terms i).mul (memLp_top_of_bound (hf i) B (hB i)),
    h.limit.mul (memLp_top_of_bound hg B h₀), ?_⟩
  let d (i) (x) := (v x * (f i x - g x)) ^ 2
  have hbound (i) : ∀ᵐ x ∂μ, ‖d i x‖ ≤ v x ^ 2 * (B + B) ^ 2 := by
    filter_upwards [hB i, h₀] with x hx hy
    unfold d
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hx hy)) 2
  have hmeas (i) : AEStronglyMeasurable (d i) μ := by
    have hx := h.limit.aestronglyMeasurable.mul ((hf i).sub hg)
    exact (continuous_pow 2).comp_aestronglyMeasurable hx
  have hi := h.limit.integrable_sq.mul_const ((B + B) ^ 2)
  have hd (i) : Integrable (d i) μ := hi.mono' (hmeas i) (hbound i)
  have hl : Tendsto (fun i => ∫ x, d i x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    apply tendsto_integral_of_dominated_convergence _ hmeas hi hbound
    filter_upwards [ht] with x hx
    simpa [d] using (((hx.sub_const (g x)).const_mul (v x)).pow 2)
  have hlim := ((h.tends.mul_const (B ^ 2)).add hl).const_mul 2
  rw [zero_mul, add_zero, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  intro i
  have hu : Integrable (fun x => (u i x - v x) ^ 2) μ := ((h.terms i).sub h.limit).integrable_sq
  have hs : Integrable (fun x => (u i x - v x) ^ 2 * B ^ 2 + d i x) μ :=
    (hu.mul_const _).add (hd i)
  apply le_trans (b := ∫ x, 2 * ((u i x - v x) ^ 2 * B ^ 2 + d i x) ∂μ)
  · apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hs.const_mul _)
    filter_upwards [hB i] with x hx
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hsq
    unfold d
    linarith only [sq_nonneg ((u i x - v x) * f i x - v x * (f i x - g x)),
      mul_le_mul_of_nonneg_left hsq (sq_nonneg (u i x - v x))]
  · rw [integral_const_mul, integral_add (hu.mul_const _) (hd i), integral_mul_const]

/-- Weak convergence of a sequence of real `L²` representatives with a uniform bound on
second moments. -/
structure WeakTwo (μ : Measure X) (u : ℕ → X → ℝ) (v : X → ℝ) : Prop where
  terms : ∀ i, MemLp (u i) 2 μ
  limit : MemLp v 2 μ
  bounded : ∃ B : ℝ, ∀ i, (∫ x, u i x ^ 2 ∂μ) ≤ B
  test : ∀ g : X → ℝ, MemLp g 2 μ →
    Tendsto (fun i => ∫ x, u i x * g x ∂μ) atTop (𝓝 (∫ x, v x * g x ∂μ))

/-- A weakly converging `L²` sequence paired with a strongly converging `L²` sequence has
converging product integrals. -/
theorem WeakTwo.pair (h : WeakTwo μ u v) {f : ℕ → X → ℝ} {g : X → ℝ} (hf : StrongTwo μ f g) :
    Tendsto (fun i => ∫ x, u i x * f i x ∂μ) atTop (𝓝 (∫ x, v x * g x ∂μ)) := by
  obtain ⟨B, hb⟩ := h.bounded
  have he : Tendsto (fun i => ∫ x, u i x * (f i x - g x) ∂μ) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hl := hf.tends.sqrt.const_mul (√B)
    rw [sqrt_zero, mul_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => dist_nonneg) ?_
    intro i
    have hu := h.terms i
    have hg := (hf.terms i).sub hf.limit
    have hbound := abs_real_inner_le_norm (hu.toLp _) (hg.toLp _)
    rw [CDIS.inner_toLp_two] at hbound
    simp only [dist_zero_right, Real.norm_eq_abs]
    apply hbound.trans
    exact mul_le_mul ((CDIS.norm_toLp_two hu).trans_le (sqrt_le_sqrt (hb i)))
      (CDIS.norm_toLp_two hg).le (norm_nonneg _) (sqrt_nonneg _)
  have hl := he.add (h.test g hf.limit)
  rw [zero_add] at hl
  apply hl.congr'
  refine Eventually.of_forall fun i => ?_
  have hi : Integrable (fun x => u i x * (f i x - g x)) μ :=
    (h.terms i).integrable_mul ((hf.terms i).sub hf.limit)
  have hj : Integrable (fun x => u i x * g x) μ := (h.terms i).integrable_mul hf.limit
  dsimp only
  rw [← integral_add hi hj]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- Weak convergence with a uniform second moment bound persists along a subsequence. -/
lemma WeakTwo.subseq (h : WeakTwo μ u v) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    WeakTwo μ (u ∘ σ) v := by
  obtain ⟨B, hb⟩ := h.bounded
  exact ⟨fun i => h.terms _, h.limit, ⟨B, fun _ => hb _⟩,
    fun g hg => (h.test g hg).comp hσ.tendsto_atTop⟩

/-- A finite family of sequences in real `L²`, each bounded in `L²`, has a common weakly
convergent subsequence, by `weak_integrals` applied to each label. -/
theorem simultaneous_weak
    {ι : Type} [Finite ι] {f : ι → ℕ → X → ℝ} (hf : ∀ j i, MemLp (f j i) 2 μ)
    (hb : ∀ j, ∃ B : ℝ, ∀ i, (∫ x, f j i x ^ 2 ∂μ) ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, ∃ g : X → ℝ, WeakTwo μ (f j ∘ σ) g := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j ∈ s, ∃ g : X → ℝ,
      WeakTwo μ (f j ∘ σ) g by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨σ, hσ, hs⟩ := ih
    obtain ⟨B, hB⟩ := hb j
    obtain ⟨g, hg, τ, hτ, ht⟩ := weak_integrals (u := f j ∘ σ)
      (fun i => hf j (σ i)) (B := B) (fun i => hB (σ i))
    refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨g, fun _ => hf _ _, hg, ⟨B, fun _ => hB _⟩, ht⟩
    obtain ⟨v, hv⟩ := hs _ hk
    exact ⟨v, hv.subseq hτ⟩

/-- On a finite measure space, if a weakly converging sequence is multiplied by a strongly
converging one and the products themselves converge weakly in `L²`, then the pointwise product
of the two limits is an `L²` representative of this weak limit. -/
theorem WeakTwo.identify [IsFiniteMeasure μ] (h : WeakTwo μ u v)
    {f : ℕ → X → ℝ} {g w : X → ℝ} (hf : StrongTwo μ f g)
    (hw : WeakTwo μ (fun i x => f i x * u i x) w) :
    WeakTwo μ (fun i x => f i x * u i x) (fun x => g x * v x) := by
  have he : w =ᵐ[μ] (fun x => g x * v x) := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hw.limit.integrable (by norm_num))
      (hf.limit.integrable_mul h.limit)
    intro s hs hfin
    let χ := s.indicator (fun _ => (1 : ℝ))
    have hχ : MemLp χ 2 μ := memLp_indicator_const _ hs.nullMeasurableSet _ (.inr hfin.ne)
    have hχ' : ∀ᵐ x ∂μ, |χ x| ≤ 1 := ae_of_all _ fun x => by
      by_cases hx : x ∈ s <;> simp [χ, hx]
    have hlim := h.pair (hf.mul_bounded (f := fun _ => χ) (g := χ)
      (fun _ => hχ.aestronglyMeasurable) hχ.aestronglyMeasurable (fun _ => hχ')
      (ae_of_all _ fun _ => tendsto_const_nhds))
    have h₁ := hw.test χ hχ
    have hid (a : X → ℝ) : (∫ x, a x * χ x ∂μ) = ∫ x in s, a x ∂μ := by
      rw [← integral_indicator hs]
      exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ s <;> simp [χ, hx])
    rw [← hid, ← hid]
    apply tendsto_nhds_unique h₁
    have hmul (a b : X → ℝ) : (∫ x, b x * (a x * χ x) ∂μ) = ∫ x, a x * b x * χ x ∂μ := by
      exact integral_congr_ae (ae_of_all _ fun _ => by ring)
    simp_rw [hmul] at hlim
    exact hlim
  refine ⟨hw.terms, hw.limit.ae_eq he, hw.bounded, ?_⟩
  intro ψ hψ
  have htest := hw.test ψ hψ
  have heq : (∫ x, w x * ψ x ∂μ) = ∫ x, g x * v x * ψ x ∂μ :=
    integral_congr_ae (he.mono fun x hx => congrArg (· * ψ x) hx)
  rwa [heq] at htest

/-- On a finite measure space a uniformly essentially bounded sequence converging almost
everywhere converges in `L²`, by `StrongTwo.mul_bounded` with the constant sequence one.
The terms and the limit are almost everywhere strongly measurable. -/
theorem bounded_strong_two [IsFiniteMeasure μ] {B : ℝ}
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) (hv : AEStronglyMeasurable v μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, |u i x| ≤ B) (ht : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) atTop (𝓝 (v x))) :
    StrongTwo μ u v := by
  have h : StrongTwo μ (fun _ _ => 1) (fun _ => 1) :=
    ⟨fun _ => memLp_const _, memLp_const _, by simp⟩
  simpa only [one_mul] using h.mul_bounded hu hv hb ht

/-- Integrals converge under `StrongOne`, by `MeasureTheory.tendsto_integral_of_L1`. -/
lemma StrongOne.integral (h : StrongOne μ u v) :
    Tendsto (fun i => ∫ x, u i x ∂μ) atTop (𝓝 (∫ x, v x ∂μ)) := by
  apply tendsto_integral_of_L1 v h.limit.aestronglyMeasurable (Eventually.of_forall h.terms)
  have ht := ENNReal.tendsto_ofReal h.tends
  rw [ENNReal.ofReal_zero] at ht
  apply ht.congr' (Eventually.of_forall fun i => ?_)
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    ofReal_integral_norm_eq_lintegral_eNorm ((h.terms i).sub h.limit)

end Convergence

section Slice

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- For two s-finite measures, an almost everywhere property on the product holds almost
everywhere on almost every slice with the second variable fixed, by swapping the factors
before `Measure.ae_ae_of_ae_prod`. -/
lemma ae_slices {p : X × Y → Prop} (h : ∀ᵐ z ∂μ.prod ν, p z) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, p (x, t) := by
  exact Measure.ae_ae_of_ae_prod (p := fun z => p z.swap)
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

/-- For two s-finite measures, a square-integrable real field on the product has
square-integrable spatial slices at almost every time by `Integrable.prod_left_ae` applied
to its square. -/
lemma memLp_slices {f : X × Y → ℝ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ t ∂ν, MemLp (fun x => f (x, t)) 2 μ := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_right, hf.integrable_sq.prod_left_ae] with t ht hi
  exact (memLp_two_iff_integrable_sq ht).mpr hi

private lemma slice_meas {f : X × Y → ℝ} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    AEMeasurable (fun t => eLpNorm (fun x => f (x, t)) 2 μ) ν := by
  have h := (hf.eNorm.pow_const (2 : ℝ)).lintegral_prod_left'.pow_const (1 / 2 : ℝ)
  apply h.congr
  filter_upwards [hf.prodMk_right] with t ht
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) ht, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofNat]

private lemma norm_fatou {u : ℕ → X × Y → ℝ} {v : X × Y → ℝ}
    (hu : ∀ i, AEStronglyMeasurable (u i) (μ.prod ν)) (hv : AEStronglyMeasurable v (μ.prod ν))
    (ht : ∀ᵐ z ∂μ.prod ν, Tendsto (fun i => u i z) atTop (𝓝 (v z)))
    {B : ENNReal} (hb : ∀ i, (∫⁻ t, eLpNorm (fun x => u i (x, t)) 2 μ ∂ν) ≤ B) :
    (∫⁻ t, eLpNorm (fun x => v (x, t)) 2 μ ∂ν) ≤ B := by
  let G := fun i t => eLpNorm (fun x => u i (x, t)) 2 μ
  have h : (∫⁻ t, eLpNorm (fun x => v (x, t)) 2 μ ∂ν) ≤
      ∫⁻ t, liminf (fun i => G i t) atTop ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [ae_all_iff.mpr (fun i => (hu i).prodMk_right), hv.prodMk_right, ae_slices ht]
      with t hm hv' ht'
    exact Lp.eLpNorm_lim_le_liminf_eLpNorm hm _ hv' ht'
  exact h.trans ((lintegral_liminf_le' (f := G) (fun i => slice_meas (hu i))).trans
    (liminf_le_of_frequently_le (Eventually.of_forall hb).frequently))

/-- Let the two measures be s-finite. Suppose a sequence of real fields converges almost
everywhere, with both terms and limit almost everywhere strongly measurable on the product.
If the terms have square-integrable spatial slices almost everywhere and the slice norms are
integrable in time with uniformly bounded integrals, the limit also has almost everywhere
square-integrable slices with integrable norms. -/
theorem slice_limit {u : ℕ → X × Y → ℝ} {v : X × Y → ℝ}
    (hu : ∀ i, AEStronglyMeasurable (u i) (μ.prod ν)) (hv : AEStronglyMeasurable v (μ.prod ν))
    (ht : ∀ᵐ z ∂μ.prod ν, Tendsto (fun i => u i z) atTop (𝓝 (v z)))
    (hm : ∀ i, ∀ᵐ t ∂ν, MemLp (fun x => u i (x, t)) 2 μ)
    (hi : ∀ i, Integrable (fun t => (eLpNorm (fun x => u i (x, t)) 2 μ).toReal) ν)
    {B : ℝ} (hb : ∀ i, (∫ t, (eLpNorm (fun x => u i (x, t)) 2 μ).toReal ∂ν) ≤ B) :
    (∀ᵐ t ∂ν, MemLp (fun x => v (x, t)) 2 μ) ∧
      Integrable (fun t => (eLpNorm (fun x => v (x, t)) 2 μ).toReal) ν := by
  have h₁ (i) : (∫⁻ t, eLpNorm (fun x => u i (x, t)) 2 μ ∂ν) ≤ ENNReal.ofReal B := by
    have he := ENNReal.ofReal_le_ofReal (hb i)
    rw [ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
      at he
    apply le_trans _ he
    exact lintegral_mono_ae ((hm i).mono fun _ hx =>
      (ENNReal.ofReal_toReal hx.eLpNorm_ne_top).symm.le)
  have h₂ := (norm_fatou hu hv ht h₁).trans_lt ENNReal.ofReal_lt_top
  refine ⟨?_, integrable_toReal_of_lintegral_ne_top (slice_meas hv) h₂.ne⟩
  exact ae_lt_top' (slice_meas hv) h₂.ne

end Slice

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel
