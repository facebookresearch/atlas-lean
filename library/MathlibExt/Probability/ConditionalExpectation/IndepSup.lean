/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Integration

/-!
# Conditional expectations of independent products given a join

Given the join of two σ-algebras, each below one of two independent σ-algebras, the conditional
expectation of a product of factors measurable for the independent σ-algebras is the product of
the factors' conditional expectations.

## Main results

* `ProbabilityTheory.condExp_mul_sup_ae_eq_of_indep`: $E[XY \mid \mathcal A \vee \mathcal B] =
  E[X \mid \mathcal A] \, E[Y \mid \mathcal B]$ almost surely, for real random variables $X$
  measurable for a σ-algebra $\mathcal F$ and $Y$ measurable for a σ-algebra $\mathcal M$, and for
  $\mathcal A \subseteq \mathcal F$, $\mathcal B \subseteq \mathcal M$ with $\mathcal F$,
  $\mathcal M$ independent.
-/

namespace ProbabilityTheory

open MeasureTheory

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- **Conditional expectation of an independent product given a join.** Let $Q$ be a probability
measure on a measurable space $(\Omega, \mathcal F_0)$, and let $\mathcal F$ and $\mathcal M$ be
σ-algebras contained in $\mathcal F_0$ that are independent under $Q$. Let
$\mathcal A \subseteq \mathcal F$ and $\mathcal B \subseteq \mathcal M$ be σ-algebras and
$\mathcal A \vee \mathcal B$ the smallest σ-algebra containing both. If the real random variable
$X$ is $\mathcal F$-measurable and $Y$ is $\mathcal M$-measurable, then

$$E_Q[XY \mid \mathcal A \vee \mathcal B] = E_Q[X \mid \mathcal A] \, E_Q[Y \mid \mathcal B]$$

holds $Q$-almost surely.

No integrability is assumed: the conditional expectation of a non-integrable random variable is
taken to be $0$, and the identity holds in that case too.

Source: Derived here; it generalises the result of the
[Longevity bond price under independent interest and mortality](https://github.com/facebookresearch/atlas-lean/blob/f1298ca5179986123bb3caa7a376fb2369518357/graph/roadmap/Economics/actuarial-mathematics/reserving-and-mortality-models/stochastic-mortality-and-longevity-pricing/longevity-bond-price-under-independent-interest-and-mortality.md)
by allowing any factors measurable for two independent σ-algebras, in place of the discount factor
and the survivor index, and any σ-algebras below them, in place of the information at time $t$. -/
public theorem condExp_mul_sup_ae_eq_of_indep {Q : Measure Ω} [IsProbabilityMeasure Q]
    {mF mM mA mB : MeasurableSpace Ω} (hF : mF ≤ m₀) (hM : mM ≤ m₀) (hA : mA ≤ mF)
    (hB : mB ≤ mM) (hind : Indep mF mM Q) {X Y : Ω → ℝ} (hX : Measurable[mF] X)
    (hY : Measurable[mM] Y) :
    Q[X * Y | mA ⊔ mB] =ᵐ[Q] Q[X | mA] * Q[Y | mB] := by
  have hAB : mA ⊔ mB ≤ m₀ := sup_le (hA.trans hF) (hB.trans hM)
  -- Functions measurable for the two independent σ-algebras are independent.
  have hIF : ∀ {f g : Ω → ℝ}, Measurable[mF] f → Measurable[mM] g → IndepFun f g Q :=
    fun hf hg => indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hg.comap_le)
      hf.comap_le
  -- If a product of independent factors is integrable and one factor is not, the other factor
  -- vanishes almost everywhere.
  have hzero : ∀ {f g : Ω → ℝ}, IndepFun f g Q → Measurable[m₀] f → Measurable[m₀] g →
      Integrable (f * g) Q → ¬ Integrable f Q → g =ᵐ[Q] 0 := by
    intro f g hfg hf hg hint hnf
    have hlf : ∫⁻ ω, ‖f ω‖ₑ ∂Q = ⊤ := by
      by_contra h
      exact hnf ⟨hf.aestronglyMeasurable, lt_top_iff_ne_top.mpr h⟩
    have hprod : ∫⁻ ω, ‖(f * g) ω‖ₑ ∂Q = (∫⁻ ω, ‖f ω‖ₑ ∂Q) * ∫⁻ ω, ‖g ω‖ₑ ∂Q := by
      have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (measurable_eNorm.comp hf) (measurable_eNorm.comp hg)
        (hfg.comp measurable_eNorm measurable_eNorm)
      simpa only [Pi.mul_apply, Function.comp_apply, eNorm_mul] using this
    have hfin : ∫⁻ ω, ‖(f * g) ω‖ₑ ∂Q < ⊤ := hint.2
    rw [hprod, hlf] at hfin
    have hg0 : ∫⁻ ω, ‖g ω‖ₑ ∂Q = 0 := by
      by_contra h
      rw [ENNReal.top_mul h] at hfin
      exact lt_irrefl _ hfin
    filter_upwards [(lintegral_eq_zero_iff (measurable_eNorm.comp hg)).mp hg0] with ω hω
    simpa using hω
  by_cases hXi : Integrable X Q
  swap
  · rw [condExp_of_not_integrable hXi, zero_mul]
    by_cases hXYi : Integrable (X * Y) Q
    · have hXY0 : X * Y =ᵐ[Q] 0 :=
        (hzero (hIF hX hY) (hX.mono hF le_rfl) (hY.mono hM le_rfl) hXYi hXi).mono
          fun ω hω => by simp [hω]
      exact (condExp_congr_ae hXY0).trans (by rw [condExp_zero])
    · filter_upwards with ω
      simp [condExp_of_not_integrable hXYi]
  by_cases hYi : Integrable Y Q
  swap
  · rw [condExp_of_not_integrable hYi, mul_zero]
    by_cases hXYi : Integrable (X * Y) Q
    · have hYX : Integrable (Y * X) Q := by rwa [mul_comm] at hXYi
      have hXY0 : X * Y =ᵐ[Q] 0 :=
        (hzero (hIF hX hY).symm (hY.mono hM le_rfl) (hX.mono hF le_rfl) hYX hYi).mono
          fun ω hω => by simp [hω]
      exact (condExp_congr_ae hXY0).trans (by rw [condExp_zero])
    · filter_upwards with ω
      simp [condExp_of_not_integrable hXYi]
  have hXY : Integrable (X * Y) Q := (hIF hX hY).integrable_mul hXi hYi
  have hgX : StronglyMeasurable[mA] (Q[X | mA]) := stronglyMeasurable_condExp
  have hgY : StronglyMeasurable[mB] (Q[Y | mB]) := stronglyMeasurable_condExp
  have hgXF : Measurable[mF] (Q[X | mA]) := hgX.measurable.mono hA le_rfl
  have hgYM : Measurable[mM] (Q[Y | mB]) := hgY.measurable.mono hB le_rfl
  have hg : Integrable (Q[X | mA] * Q[Y | mB]) Q :=
    (hIF hgXF hgYM).integrable_mul integrable_condExp integrable_condExp
  -- Over `a ∩ b`, the integral of a product of independent factors splits.
  have hsplit : ∀ {f g : Ω → ℝ}, Measurable[mF] f → Measurable[mM] g → ∀ {a b : Set Ω},
      MeasurableSet[mF] a → MeasurableSet[mM] b →
      ∫ ω in a ∩ b, (f * g) ω ∂Q = (∫ ω in a, f ω ∂Q) * ∫ ω in b, g ω ∂Q := by
    intro f g hf hg a b ha hb
    have hfa : Measurable[mF] (a.indicator f) := hf.indicator ha
    have hgb : Measurable[mM] (b.indicator g) := hg.indicator hb
    rw [← integral_indicator ((hF a ha).inter (hM b hb)), ← integral_indicator (hF a ha),
      ← integral_indicator (hM b hb), ← (hIF hfa hgb).integral_mul_eq_mul_integral
        (hfa.mono hF le_rfl).aestronglyMeasurable (hgb.mono hM le_rfl).aestronglyMeasurable]
    congr 1
    ext ω
    by_cases h1 : ω ∈ a <;> by_cases h2 : ω ∈ b <;> simp [h1, h2]
  have hbasic : ∀ a b, MeasurableSet[mA] a → MeasurableSet[mB] b →
      ∫ ω in a ∩ b, (Q[X | mA] * Q[Y | mB]) ω ∂Q = ∫ ω in a ∩ b, (X * Y) ω ∂Q := by
    intro a b ha hb
    rw [hsplit hgXF hgYM (hA a ha) (hB b hb), hsplit hX hY (hA a ha) (hB b hb),
      setIntegral_condExp (hA.trans hF) hXi ha, setIntegral_condExp (hB.trans hM) hYi hb]
  have htot : ∫ ω, (Q[X | mA] * Q[Y | mB]) ω ∂Q = ∫ ω, (X * Y) ω ∂Q := by
    simpa only [Set.inter_univ, setIntegral_univ] using
      hbasic Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  have h_eq : mA ⊔ mB = MeasurableSpace.generateFrom
      (Set.image2 (· ∩ ·) {a | MeasurableSet[mA] a} {b | MeasurableSet[mB] b}) := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro a ha
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨a, ha, Set.univ, MeasurableSet.univ, Set.inter_univ a⟩
    · intro b hb
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, MeasurableSet.univ, b, hb, Set.univ_inter b⟩
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact MeasurableSet.inter ((le_sup_left : mA ≤ mA ⊔ mB) a ha)
        ((le_sup_right : mB ≤ mA ⊔ mB) b hb)
  have h_pi : IsPiSystem
      (Set.image2 (· ∩ ·) {a | MeasurableSet[mA] a} {b | MeasurableSet[mB] b}) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨a', ha', b', hb', rfl⟩ _
    refine ⟨a ∩ a', MeasurableSet.inter ha ha', b ∩ b', MeasurableSet.inter hb hb', ?_⟩
    ext ω
    simp only [Set.mem_inter_iff]
    tauto
  have hkey : ∀ s, MeasurableSet[mA ⊔ mB] s →
      ∫ ω in s, (Q[X | mA] * Q[Y | mB]) ω ∂Q = ∫ ω in s, (X * Y) ω ∂Q := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter h_eq h_pi with
    | empty => simp
    | basic t ht =>
      obtain ⟨a, ha, b, hb, rfl⟩ := ht
      exact hbasic a b ha hb
    | compl t htm iht =>
      have h1 := integral_add_compl (hAB t htm) hg
      have h2 := integral_add_compl (hAB t htm) hXY
      linarith
    | iUnion f hfd hfm ihf =>
      rw [integral_iUnion (fun i => hAB _ (hfm i)) hfd hg.integrableOn,
        integral_iUnion (fun i => hAB _ (hfm i)) hfd hXY.integrableOn]
      exact tsum_congr ihf
  exact (ae_eq_condExp_of_forall_setIntegral_eq hAB hXY (fun s _ _ => hg.integrableOn)
    (fun s hs _ => hkey s hs)
    ((hgX.mono (le_sup_left : mA ≤ mA ⊔ mB)).mul
      (hgY.mono (le_sup_right : mB ≤ mA ⊔ mB))).aestronglyMeasurable).symm

end ProbabilityTheory
