/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Finance.VolatilityUncertainty

/-!
# Tests for volatility uncertainty and stability under pasting

A single probability measure `{P}` is the simplest generic family of probability laws. It is stable
under pasting (the pasted measure of `P` with itself is `P`) and time consistent on every set of
claims (the condition reduces to the tower property of conditional expectation). Quasi-sure equality
of representatives of `L¹_𝒫` under `{P}` is almost-sure equality, and under two Dirac measures it is
equality at the two points.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Finance.VolatilityUncertainty

/-- The conditional expectations of the truncations `g ∧ n` of an integrable function increase to
the conditional expectation of `g`, almost surely. -/
theorem iSup_condExp_min {Ω : Type*} {m m0 : MeasurableSpace Ω} (P : Measure Ω) [IsFiniteMeasure P]
    (hm : m ≤ m0) {g : Ω → ℝ} (hg : Integrable g P) :
    (fun ω ↦ ⨆ n : ℕ, ((condExp m P (fun ω' ↦ min (g ω') (n : ℝ)) ω : ℝ) : EReal)) =ᵐ[P]
      fun ω ↦ ((condExp m P g ω : ℝ) : EReal) := by
  set a : ℕ → Ω → ℝ := fun n ↦ condExp m P (fun ω' ↦ min (g ω') (n : ℝ)) with ha
  have hint : ∀ n : ℕ, Integrable (fun ω' ↦ min (g ω') (n : ℝ)) P := fun n ↦
    hg.inf (integrable_const (n : ℝ))
  -- monotone and bounded above, almost surely
  have hmono : ∀ᵐ ω ∂P, ∀ n, a n ω ≤ a (n + 1) ω := by
    refine ae_all_iff.2 fun n ↦ ?_
    refine condExp_mono (hint n) (hint (n + 1)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact min_le_min le_rfl (by exact_mod_cast Nat.le_succ n)
  -- convergence in `L¹`, hence in measure, hence along a subsequence almost surely
  have hL1 : Filter.Tendsto (fun n : ℕ ↦ condExpL1 hm P (fun ω' ↦ min (g ω') (n : ℝ)))
      Filter.atTop (nhds (condExpL1 hm P g)) := by
    refine tendsto_condExpL1_of_dominated_convergence hm (fun ω ↦ |g ω|)
      (fun n ↦ (hint n).1) hg.abs (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_) ?_
    · simp only [Real.norm_eq_abs]
      rcases le_total (g ω) (n : ℝ) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, abs_of_nonneg (Nat.cast_nonneg n)]
        exact h.trans (le_abs_self _)
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈g ω⌉₊) fun n hn ↦ ?_
      exact min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL1).exists_seq_tendsto_ae
  have hcoe : ∀ n : ℕ, (condExpL1 hm P (fun ω' ↦ min (g ω') (n : ℝ)) : Ω → ℝ) =ᵐ[P] a n :=
    fun n ↦ (condExp_ae_eq_condExpL1 hm _).symm
  have hcoe' : (condExpL1 hm P g : Ω → ℝ) =ᵐ[P] condExp m P g :=
    (condExp_ae_eq_condExpL1 hm _).symm
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, (condExpL1 hm P (fun ω' ↦ min (g ω') (n : ℝ)) : Ω → ℝ) ω = a n ω :=
    ae_all_iff.2 hcoe
  filter_upwards [hmono, hae, hall, hcoe'] with ω h1 h2 h3 h4
  have hmon : Monotone fun n ↦ a n ω := monotone_nat_of_le_succ h1
  have h2' : Filter.Tendsto (fun i ↦ a (ns i) ω) Filter.atTop (nhds (condExp m P g ω)) := by
    have := h2
    simp only [h3, h4] at this
    exact this
  have hE' : Filter.Tendsto (fun i ↦ ((a (ns i) ω : ℝ) : EReal)) Filter.atTop
      (nhds ((condExp m P g ω : ℝ) : EReal)) :=
    ((EReal.continuous_coe_iff.2 continuous_id).tendsto _).comp h2'
  refine le_antisymm (iSup_le fun n ↦ ?_)
    (le_of_tendsto' hE' fun i ↦ le_iSup (fun n ↦ ((a n ω : ℝ) : EReal)) (ns i))
  have hev : ∀ᶠ i in Filter.atTop, a n ω ≤ a (ns i) ω :=
    (hns.tendsto_atTop.eventually_ge_atTop n).mono fun i hi ↦ hmon hi
  exact_mod_cast ge_of_tendsto h2' hev

section Singleton

variable {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω)

/-- Quasi-sure equality of representatives of `L¹_{{P}}` is almost-sure equality. -/
example (X Y : L1Rep m0 {P}) : (quasiSureSetoid m0 {P}).r X Y ↔ X.1 =ᵐ[P] Y.1 := by
  change (∀ P' ∈ ({P} : Set (Measure Ω)), P' {ω | X.1 ω ≠ Y.1 ω} = 0) ↔ _
  simp only [Set.mem_singleton_iff, forall_eq]
  exact ae_iff.symm

/-- Agreeing with `P` on the whole σ-algebra leaves only `P` in `𝒫(m₀, P)`. -/
example {𝔓 : Set (Measure Ω)} (hP : P ∈ 𝔓) : pastingSet m0 𝔓 P = {P} := by
  ext P'
  refine ⟨fun h ↦ Measure.ext h.2, ?_⟩
  rintro rfl
  exact mem_pastingSet_self hP

variable [IsProbabilityMeasure P]

/-- A single probability measure is stable under pasting. -/
theorem isStableUnderPasting_singleton (F : Filtration ℝ≥0 m0) (T : ℝ≥0) :
    IsStableUnderPasting F T {P} := by
  intro P' hP' τ Λ hΛ P₁ hP₁ P₂ hP₂ Pbar hPbar
  have h1 : P₁ = P := hP₁.1
  have h2 : P₂ = P := hP₂.1
  have h0 : P' = P := hP'
  rw [h1, h2, h0] at hPbar
  have hle : τ.sigma ≤ m0 := τ.isStoppingTime.measurableSpace_le
  have key : Pbar = P := by
    refine Measure.ext fun A hA ↦ ?_
    rw [hPbar A hA]
    have hsum : ∀ ω, condProb τ.sigma P A ω * Λ.indicator (fun _ ↦ (1 : ℝ)) ω +
        condProb τ.sigma P A ω * Λᶜ.indicator (fun _ ↦ (1 : ℝ)) ω =
        condProb τ.sigma P A ω := by
      intro ω
      by_cases hω : ω ∈ Λ <;> simp [hω]
    simp_rw [hsum]
    rw [condProb, integral_condExp hle, integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one,
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact key

omit [IsProbabilityMeasure P] in
/-- The essential supremum of a one-element family with a `P`-almost everywhere measurable member
is that member, almost surely. -/
theorem essSupFamily_unique {ι : Type*} [Unique ι] (Y : ι → Ω → EReal)
    (hY : AEMeasurable (Y default) P) : essSupFamily P Y =ᵐ[P] Y default := by
  classical
  have hmax : IsEssSup P Y (Y default) := by
    refine ⟨hY, fun i ↦ ?_, fun Z' _ h ↦ h default⟩
    rw [Unique.eq_default i]
  have hex : ∃ Z, IsEssSup P Y Z := ⟨_, hmax⟩
  have hspec := hex.choose_spec
  have hchoose : essSupFamily P Y = hex.choose := by
    unfold essSupFamily
    simp only [hex, ↓reduceDIte]
  rw [hchoose]
  exact (hspec.2.2 _ hY hmax.2.1).antisymm (hmax.2.2 _ hspec.1 hspec.2.1)

/-- A single probability measure is time consistent on every set of claims: the condition
reduces to the tower property of conditional expectation. -/
theorem isTimeConsistent_singleton (F : Filtration ℝ≥0 m0) (T : ℝ≥0)
    (𝓗 : Set (L1Class (F T) {P})) : IsTimeConsistent F T {P} 𝓗 := by
  intro P' hP' X _ σ τ hστ
  have h0 : P' = P := hP'
  subst h0
  have hσ : σ.sigma ≤ m0 := σ.isStoppingTime.measurableSpace_le
  have hτ : τ.sigma ≤ m0 := τ.isStoppingTime.measurableSpace_le
  have hmono : σ.sigma ≤ τ.sigma :=
    IsStoppingTime.measurableSpace_mono σ.isStoppingTime τ.isStoppingTime hστ
  -- the pasting sets reduce to the single measure
  have hpaste : ∀ m : MeasurableSpace Ω, ∀ P'' ∈ pastingSet m {P'} P', P'' = P' :=
    fun m P'' h ↦ h.1
  have hmeas : ∀ m : MeasurableSpace Ω, m ≤ m0 → ∀ f : Ω → ℝ,
      Measurable[m0] fun ω ↦ ((condExp m P' f ω : ℝ) : EReal) := fun m hm f ↦
    measurable_coe_real_ereal.comp ((stronglyMeasurable_condExp (m := m)).mono hm).measurable
  have hup : ∀ m : MeasurableSpace Ω, m ≤ m0 → ∀ f : Ω → ℝ,
      upperExpectation m {P'} P' f =ᵐ[P'] fun ω ↦ ((condExp m P' f ω : ℝ) : EReal) := by
    intro m hm f
    have hU : Unique (pastingSet m {P'} P') :=
      ⟨⟨⟨P', mem_pastingSet_self rfl⟩⟩, fun a ↦ Subtype.ext (hpaste m a.1 a.2)⟩
    have hd : (default : pastingSet m {P'} P').1 = P' :=
      hpaste m _ (default : pastingSet m {P'} P').2
    have := essSupFamily_unique P' (fun P'' : pastingSet m {P'} P' ↦
      fun ω ↦ ((condExp m P''.1 f ω : ℝ) : EReal))
      (by simpa [hd] using (hmeas m hm f).aemeasurable)
    simpa [upperExpectation, hd] using this
  -- the outer essential supremum
  have hU : Unique (pastingSet σ.sigma {P'} P') :=
    ⟨⟨⟨P', mem_pastingSet_self rfl⟩⟩, fun a ↦ Subtype.ext (hpaste _ a.1 a.2)⟩
  have hd : (default : pastingSet σ.sigma {P'} P').1 = P' :=
    hpaste _ _ (default : pastingSet σ.sigma {P'} P').2
  have hL := essSupFamily_unique P' (fun P'' : pastingSet σ.sigma {P'} P' ↦ fun ω ↦
    ⨆ n : ℕ, ((condExp σ.sigma P''.1
      (fun ω' ↦ (min (upperExpectation τ.sigma {P'} P''.1 X.1 ω') (n : EReal)).toReal) ω : ℝ) :
        EReal))
    (by
      simp only [hd]
      exact (Measurable.iSup fun n ↦ measurable_coe_real_ereal.comp
        ((stronglyMeasurable_condExp (m := σ.sigma)).mono hσ).measurable).aemeasurable)
  simp only [hd] at hL
  -- the inner supremum is the conditional expectation `E[X | F_τ]`
  set E : Ω → ℝ := condExp τ.sigma P' X.1 with hE
  have hEint : Integrable E P' := integrable_condExp
  have hinner : ∀ n : ℕ,
      condExp σ.sigma P'
          (fun ω' ↦ (min (upperExpectation τ.sigma {P'} P' X.1 ω') (n : EReal)).toReal)
        =ᵐ[P'] condExp σ.sigma P' (fun ω' ↦ min (E ω') (n : ℝ)) := by
    intro n
    refine condExp_congr_ae ?_
    filter_upwards [hup τ.sigma hτ X.1] with ω hω
    rw [hω, ← EReal.coe_natCast]
    rcases le_total (E ω) (n : ℝ) with h | h
    · rw [min_eq_left (EReal.coe_le_coe_iff.2 h), min_eq_left h, EReal.toReal_coe]
    · rw [min_eq_right (EReal.coe_le_coe_iff.2 h), min_eq_right h, EReal.toReal_coe]
  have hinner' : ∀ᵐ ω ∂P', ∀ n : ℕ,
      condExp σ.sigma P'
          (fun ω' ↦ (min (upperExpectation τ.sigma {P'} P' X.1 ω') (n : EReal)).toReal) ω
        = condExp σ.sigma P' (fun ω' ↦ min (E ω') (n : ℝ)) ω := ae_all_iff.2 hinner
  have h3 := iSup_condExp_min P' hσ hEint
  have h4 : condExp σ.sigma P' E =ᵐ[P'] condExp σ.sigma P' X.1 := condExp_condExp_of_le hmono hτ
  refine hL.trans (Filter.EventuallyEq.trans ?_ (hup σ.sigma hσ X.1).symm)
  filter_upwards [hinner', h3, h4] with ω h5 h6 h7
  simp only [h5]
  rw [h6, h7]

end Singleton

section Dirac

/-- Under two Dirac scenarios, two representatives are identified exactly when they agree at the
two points. -/
example (a b : ℝ)
    (X Y : L1Rep (inferInstance : MeasurableSpace ℝ) ({Measure.dirac a, Measure.dirac b} :
      Set (Measure ℝ))) :
    (quasiSureSetoid _ _).r X Y ↔ X.1 a = Y.1 a ∧ X.1 b = Y.1 b := by
  have hX : Measurable X.1 := X.2.1
  have hY : Measurable Y.1 := Y.2.1
  have hs : MeasurableSet {ω | X.1 ω ≠ Y.1 ω} := (measurableSet_eq_fun hX hY).compl
  change (∀ P' ∈ ({Measure.dirac a, Measure.dirac b} : Set (Measure ℝ)),
    P' {ω | X.1 ω ≠ Y.1 ω} = 0) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Measure.dirac_apply' _ hs, Set.indicator_apply]
  simp

end Dirac

