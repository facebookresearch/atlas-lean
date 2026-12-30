/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.TwoTypeBirthDeath
public import Mathlib.Probability.HasLaw
import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Immigration
import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Events
import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Crossing
import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Clock

/-!
# Growth and hitting times in the two-type population

Separate the real-time limits and the discrete crossing property. Once both hold on a path,
the deterministic hitting-time results in `TwoTypeBirthDeath` apply.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace WantedExt.Biology.CancerGenomics.TwoTypeBirthDeathWanted

open Domains.Biology.CancerGenomics
open Domains.Biology.CancerGenomics.TwoTypeBirthDeath
open Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

private theorem wildGrowth {A₀ : ℕ} {αA βA : ℝ} (hαA : 0 ≤ αA) (hβA : 0 ≤ βA)
    (hlA : 0 < αA - βA) :
    (∀ᵐ ω ∂noiseLaw, Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * wildSize A₀ αA βA t ω)
        atTop (𝓝 (wildLimit A₀ αA βA ω))) ∧
      HasLaw (wildLimit A₀ αA βA) (wildLimitLaw ((αA - βA) / αA) A₀) noiseLaw ∧
      {ω | wildLimit A₀ αA βA ω = 0} =ᵐ[noiseLaw]
        {ω | ∃ t, 0 ≤ t ∧ wildSize A₀ αA βA t ω = 0} := by
  have hp : MeasurePreserving (fun ω : Noise ↦ ω.1) noiseLaw (BirthDeathTumourTree.noiseLaw 0) :=
    measurePreserving_fst
  have h := hp.quasiMeasurePreserving.ae (initial_limit A₀ hαA hβA hlA)
  have he : wildLimit A₀ αA βA =ᵐ[noiseLaw] (value A₀ αA βA ∘ Prod.fst) :=
    h.mono fun _ hw ↦ hw.2.2.1.limUnder_eq
  obtain ⟨hl, hz⟩ := initial_law A₀ hαA hβA hlA
  refine ⟨?_, (hl.comp hp.hasLaw).congr he, ?_⟩
  · filter_upwards [h, he] with ω hw hw'
    rw [hw']
    exact hw.2.2.1
  · filter_upwards [h, he, hp.quasiMeasurePreserving.ae hz] with ω hw hw' hz'
    simp only [hw', Function.comp_apply]
    exact hz'.trans (extinct_iff hw.1)

private theorem scheduled {n : ℕ} {a e b d ν : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hr : 0 < a - e) (hν : 0 < ν) :
    ∀ᵐ ω ∂noiseLaw, ClockGood n a e ν (ω.1, ω.2.1) ∧
      (0 < b + d → let r := max (a - e) (b - d)
        Good b d (3 * r / 2) r (schedule n a e ν (ω.1, ω.2.1)) (rows ω.2.2)) := by
  have hc := clock_good n ha he hr hν
  refine (environment_preserving.quasiMeasurePreserving.ae hc).and ?_
  by_cases hg : 0 < b + d
  · let r := max (a - e) (b - d)
    have h₁ : a - e ≤ r := le_max_left _ _
    have h₂ : b - d ≤ r := le_max_right _ _
    have hq : r < 3 * r / 2 := by linarith
    have h := good_schedule hb hd hg (hr.trans (h₁.trans_lt hq)) (h₂.trans_lt hq)
      (show 3 * r / 2 < 2 * r by linarith)
      (hc.mono fun _ h ↦ h.discounted _ (h₁.trans_lt hq))
    exact h.mono fun _ hw _ ↦ hw
  · exact Eventually.of_forall fun _ h ↦ (hg h).elim

private theorem root_count {n : ℕ} {a e ν : ℝ} {ω : Noise}
    (h : ClockGood n a e ν (ω.1, ω.2.1)) {t : ℝ} (ht : 0 ≤ t) :
    (roots (schedule n a e ν (ω.1, ω.2.1)) t).ncard = mutationCount n a e ν t ω := by
  rw [h.counts ω.2.2 t ht, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]

private theorem mutantGrowth {A₀ : ℕ} {αA βA αB βB ν : ℝ} (hαA : 0 ≤ αA)
    (hβA : 0 ≤ βA) (hαB : 0 ≤ αB) (hβB : 0 ≤ βB) (hlA : 0 < αA - βA) (hν : 0 < ν) :
    ∀ᵐ ω ∂noiseLaw,
      (αB - βB < αA - βA →
        Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * mutantSize A₀ αA βA αB βB ν t ω) atTop
          (𝓝 (ν / ((αA - βA) - (αB - βB)) * wildLimit A₀ αA βA ω))) ∧
      (αB - βB = αA - βA →
        Tendsto (fun t ↦ t⁻¹ * Real.exp (-(αA - βA) * t) * mutantSize A₀ αA βA αB βB ν t ω)
          atTop (𝓝 (ν * wildLimit A₀ αA βA ω))) ∧
      (αA - βA < αB - βB →
        Tendsto (fun t ↦ Real.exp (-(αB - βB) * t) * mutantSize A₀ αA βA αB βB ν t ω) atTop
          (𝓝 (mutantLimit A₀ αA βA αB βB ν ω)) ∧
        (0 < wildLimit A₀ αA βA ω → 0 < mutantLimit A₀ αA βA αB βB ν ω)) := by
  have hp : MeasurePreserving (fun ω : Noise ↦ ω.1) noiseLaw (BirthDeathTumourTree.noiseLaw 0) :=
    measurePreserving_fst
  have hs := scheduled (n := A₀) hαA hβA hαB hβB hlA hν
  have hv : ∀ᵐ ω ∂noiseLaw, αA - βA < αB - βB → ∃ i : ℕ,
      0 < i ∧ 0 < value 1 αB βB (ω.2.2 i) ∧
      Tendsto (fun t ↦ Real.exp (-(αB - βB) * t) *
        BirthDeathTumourTree.popSize 1 αB βB t (ω.2.2 i)) atTop (𝓝 (value 1 αB βB (ω.2.2 i))) := by
    by_cases hh : αA - βA < αB - βB
    · exact (clones_preserving.quasiMeasurePreserving.ae
        (positive_row hαB hβB (hlA.trans hh))).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hh h).elim
  filter_upwards [hs, hp.quasiMeasurePreserving.ae (initial_limit A₀ hαA hβA hlA), hv]
    with ω h hw hx
  obtain ⟨hc, hgood⟩ := h
  have he : wildLimit A₀ αA βA ω = value A₀ αA βA ω.1 := hw.2.2.1.limUnder_eq
  rw [he]
  let s := schedule A₀ αA βA ν (ω.1, ω.2.1)
  let y := rows ω.2.2
  rcases (add_nonneg hαB hβB).eq_or_lt with h₀ | hg
  · have hb : αB - βB = 0 := by linarith
    refine ⟨fun _ ↦ ?_, fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hb, sub_zero, div_mul_eq_mul_div]
    apply hc.growth.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [constant_clones A₀ αA βA ν t ω h₀.symm, root_count hc ht]
  let r := max (αA - βA) (αB - βB)
  have hq : 0 < 3 * r / 2 := by have := hlA.trans_le (le_max_left _ (αB - βB)); unfold r; positivity
  have h : Good αB βB (3 * r / 2) r s y := hgood hg
  have hf : LocallyFinite s αB βB y := h.finite hq
  have hm (t : ℝ) (ht : 0 ≤ t) :
      (mutantSize A₀ αA βA αB βB ν t ω : ℝ) = size s αB βB y t := by
    exact congrArg Nat.cast (mutant_rows (ω := ω) hg hf (hc.counts ω.2.2 t ht) (hc.times ω.2.2))
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have h' : Good αB βB (3 * r / 2) (αA - βA) s y := by
      simpa only [r, max_eq_left hlt.le] using h
    have ha := h'.slower hg hq hlA hlt hc.growth
    rw [mul_div_cancel₀ _ hlA.ne', ← div_mul_eq_mul_div] at ha
    apply ha.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hm t ht]
  · have h' : Good αB βB (3 * r / 2) (αA - βA) s y := by
      simpa only [r, max_eq_left heq.le] using h
    have ha := h'.equal hg hq hlA heq hc.growth
    rw [mul_div_cancel₀ _ hlA.ne'] at ha
    apply ha.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hm t ht]
  · have h' : Good αB βB (3 * r / 2) (αB - βB) s y := by
      simpa only [r, max_eq_right hgt.le] using h
    have ha := h'.faster hg hq hlA hgt hc.growth
    have ht : Tendsto (fun t ↦ Real.exp (-(αB - βB) * t) * mutantSize A₀ αA βA αB βB ν t ω)
        atTop (𝓝 ((αB - βB) * mass s αB βB y)) := by
      apply ha.congr'
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [hm t ht]
    rw [mutantLimit, ht.limUnder_eq]
    refine ⟨ht, fun hw' ↦ ?_⟩
    obtain ⟨i, hi, hp', hi'⟩ := hx hgt
    exact positive_limit (y := ω.2.2) hg hf ha (hc.active hw' i hi) hp' hi'

private theorem crossings {A₀ : ℕ} {αA βA αB βB ν : ℝ} (hαA : 0 ≤ αA)
    (hβA : 0 ≤ βA) (hαB : 0 ≤ αB) (hβB : 0 ≤ βB) (hlA : 0 < αA - βA) (hν : 0 < ν) :
    ∀ᵐ ω ∂noiseLaw, 0 < wildLimit A₀ αA βA ω →
      Tendsto (fun n ↦ wildHittingTime A₀ αA βA n ω) atTop atTop ∧
      (∀ᶠ n in atTop, wildSize A₀ αA βA (wildHittingTime A₀ αA βA n ω) ω = n) ∧
      Tendsto (fun n ↦ totalHittingTime A₀ αA βA αB βB ν n ω) atTop atTop ∧
      (∀ᶠ n in atTop, wildSize A₀ αA βA (totalHittingTime A₀ αA βA αB βB ν n ω) ω +
        mutantSize A₀ αA βA αB βB ν (totalHittingTime A₀ αA βA αB βB ν n ω) ω = n) := by
  have hp : MeasurePreserving (fun ω : Noise ↦ ω.1) noiseLaw (BirthDeathTumourTree.noiseLaw 0) :=
    measurePreserving_fst
  have hs := scheduled (n := A₀) hαA hβA hαB hβB hlA hν
  have hgA : 0 < αA + βA := by linarith
  have ha := hp.quasiMeasurePreserving.ae (finish_injective (initial A₀) hgA)
  have hb := ae_all_iff.mpr (fun hg : 0 < αB + βB ↦ endpoints_ae A₀ αA βA ν hg)
  filter_upwards [hs, hp.quasiMeasurePreserving.ae (initial_limit A₀ hαA hβA hlA), ha, hb]
    with ω h hw hA hB hW
  obtain ⟨hc, hgood⟩ := h
  let A := fun t ↦ wildSize A₀ αA βA t ω
  let B := fun t ↦ mutantSize A₀ αA βA αB βB ν t ω
  let s := schedule A₀ αA βA ν (ω.1, ω.2.1)
  let J := entries (initial A₀) ∪ Set.range (finish (initial A₀) αA βA ω.1)
  have hz (i : ℕ) : (initial A₀ i).toReal = 0 := by
    by_cases hi : i < A₀ <;> simp [initial, hi]
  have hsteps : StepCount A J := by
    apply (living_steps hw.1 hgA hA ?_ ?_).congr
    · intro t _; rw [living_initial]; rfl
    · intro i j _ _ hi; rw [hz] at hi; exact (lt_irrefl _ hi).elim
    · rintro t ht ⟨i, _, rfl⟩; exact (ht.ne' (hz i)).elim
  have hdiv : Tendsto A atTop atTop := by
    have he : 0 < value A₀ αA βA ω.1 := by rw [← hw.2.2.1.limUnder_eq]; exact hW
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    have h₁ := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlA)
    apply (h₁.atTop_mul_pos he hw.2.2.1).congr
    intro t
    simp only [Function.comp_apply, A, wildSize, ← mul_assoc, ← Real.exp_add, neg_mul,
      add_neg_cancel, Real.exp_zero, one_mul, id_eq]
  have hdiv' : Tendsto (fun t ↦ A t + B t) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Nat.le_add_right (A t) (B t)) hdiv
  have he (i : ℕ) (hi : s i ≠ ⊤) : (s i).toReal ∉ J := by
    rintro (⟨j, _, hj⟩ | ⟨c, hc'⟩)
    · exact (hc.positive i hi).ne' (hj.symm.trans (hz j))
    · exact hc.avoids i hi c hc'.symm
  have hr : ∀ i j, s i ≠ ⊤ → s j ≠ ⊤ → 0 < (s i).toReal → (s i).toReal = (s j).toReal → i = j :=
    fun i j hi hj _ ↦ hc.distinct i j hi hj
  obtain ⟨hτ, hn⟩ := hsteps.hits hdiv
  refine ⟨hτ, hn, ?_⟩
  rcases (add_nonneg hαB hβB).eq_or_lt with h₀ | hg
  · have hfin (t : ℝ) : (roots s t).Finite := by
      by_cases ht : 0 ≤ t
      · rw [show roots s t = _ from hc.counts ω.2.2 t ht]; exact Finset.finite_toSet _
      · exact Set.finite_empty.subset fun i hi ↦ (ht (ENNReal.toReal_nonneg.trans hi.2)).elim
    have h₁ : StepCount B (entries s) := by
      apply (root_steps hfin hr).congr
      intro t ht
      exact (root_count (ω := ω) hc ht).trans
        (constant_clones A₀ αA βA ν t ω h₀.symm).symm
    exact (hsteps.add h₁ (by rintro _ _ hj ⟨i, hi, rfl⟩; exact he i hi hj)).hits hdiv'
  · obtain ⟨hinj, hroot, hav⟩ := hB hg
    let F := finish s αB βB (rows ω.2.2)
    have hf : LocallyFinite s αB βB (rows ω.2.2) :=
      (hgood hg).finite (by have := hlA.trans_le (le_max_left _ (αB - βB)); positivity)
    have h₁ : StepCount B (entries s ∪ Set.range F) := by
      have hd : ∀ t, 0 < t → t ∈ entries s → t ∉ Set.range F := by
        rintro _ _ ⟨i, _, rfl⟩ ⟨c, he'⟩
        exact hroot c i he'
      apply (living_steps hf hg hinj hr hd).congr
      intro t ht
      exact (mutant_rows (ω := ω) hg hf (hc.counts ω.2.2 t ht) (hc.times ω.2.2)).symm
    refine (hsteps.add h₁ ?_).hits hdiv'
    rintro t ht hj (⟨i, hi, rfl⟩ | ⟨c, rfl⟩)
    · exact he i hi hj
    · rcases hj with ⟨j, _, hj⟩ | ⟨j, hj⟩
      · exact ht.ne' (hj.symm.trans (hz j))
      · exact hav c j hj.symm

/-- **Growth-rate trichotomy for mutants in the two-type birth–death model.** Let `A₀ ∈ ℕ`, let
the rates `αA, βA, αB, βB` be nonnegative with `λA = αA - βA > 0` and `λB = αB - βB`, and let
`ν > 0`. For the two-type model driven by `noiseLaw`, with wildtype population `A(t)`
(`wildSize`), mutant population `B(t)` (`mutantSize`), hitting times `τ_n` (`wildHittingTime`) and
`σ_n` (`totalHittingTime`), `W` the limit of `e^{-λA t} A(t)` (`wildLimit`) and `V` the limit of
`e^{-λB t} B(t)` (`mutantLimit`):

1. almost surely `e^{-λA t} A(t) → W`; `W` has the law of `∑_{i=1}^{A₀} χ_i ψ_i` with
   independent `χ_i ~ Bernoulli(λA/αA)` and `ψ_i ~ Exp(λA/αA)`, the `A₀`-fold convolution
   `wildLimitLaw` of the law of `χ_i ψ_i`; and `{W = 0}` agrees almost surely with the extinction
   event `{A(t) = 0 for some t ≥ 0}`;
2. almost surely: if `λA > λB`, `e^{-λA t} B(t) → ν W / (λA - λB)`; if `λA = λB`,
   `t⁻¹ e^{-λA t} B(t) → ν W`; and if `λA < λB`, `e^{-λB t} B(t) → V`;
3. almost surely on `{W > 0}`: if `λA > λB`, `n⁻¹ B(τ_n) → ν / (λA - λB)`; if `λA = λB`,
   `(n log n)⁻¹ B(τ_n) → ν / λA`; and if `λA < λB`, `n^{-λB/λA} B(τ_n) → V W^{-λB/λA}`;
4. almost surely on `{W > 0}`: if `λA > λB`, `n⁻¹ B(σ_n) → ν / (λA - λB + ν)`; if `λA = λB`,
   `n⁻¹ log(n) (n - B(σ_n)) → λA / ν`; and if `λA < λB`,
   `n^{-λA/λB} (n - B(σ_n)) → V^{-λA/λB} W`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2, and Section 3, Eq. (1), Remark 3.1, Theorem 3.2, Corollaries 3.3
and 3.4; Ann. Appl. Probab. 28 (2018), 3922–3947. -/
public theorem growthRateTrichotomy {A₀ : ℕ} {αA βA αB βB ν : ℝ} (hαA : 0 ≤ αA)
    (hβA : 0 ≤ βA) (hαB : 0 ≤ αB) (hβB : 0 ≤ βB) (hlA : 0 < αA - βA) (hν : 0 < ν) :
    ((∀ᵐ ω ∂noiseLaw, Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * wildSize A₀ αA βA t ω)
        atTop (𝓝 (wildLimit A₀ αA βA ω))) ∧
      HasLaw (wildLimit A₀ αA βA) (wildLimitLaw ((αA - βA) / αA) A₀) noiseLaw ∧
      {ω | wildLimit A₀ αA βA ω = 0} =ᵐ[noiseLaw]
        {ω | ∃ t, 0 ≤ t ∧ wildSize A₀ αA βA t ω = 0}) ∧
    ((αB - βB < αA - βA → ∀ᵐ ω ∂noiseLaw,
        Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * mutantSize A₀ αA βA αB βB ν t ω) atTop
          (𝓝 (ν / ((αA - βA) - (αB - βB)) * wildLimit A₀ αA βA ω))) ∧
      (αB - βB = αA - βA → ∀ᵐ ω ∂noiseLaw,
        Tendsto (fun t ↦ t⁻¹ * Real.exp (-(αA - βA) * t) * mutantSize A₀ αA βA αB βB ν t ω)
          atTop (𝓝 (ν * wildLimit A₀ αA βA ω))) ∧
      (αA - βA < αB - βB → ∀ᵐ ω ∂noiseLaw,
        Tendsto (fun t ↦ Real.exp (-(αB - βB) * t) * mutantSize A₀ αA βA αB βB ν t ω) atTop
          (𝓝 (mutantLimit A₀ αA βA αB βB ν ω)))) ∧
    ((αB - βB < αA - βA → ∀ᵐ ω ∂noiseLaw, 0 < wildLimit A₀ αA βA ω →
        Tendsto (fun n : ℕ ↦
            (n : ℝ)⁻¹ * mutantSize A₀ αA βA αB βB ν (wildHittingTime A₀ αA βA n ω) ω)
          atTop (𝓝 (ν / ((αA - βA) - (αB - βB))))) ∧
      (αB - βB = αA - βA → ∀ᵐ ω ∂noiseLaw, 0 < wildLimit A₀ αA βA ω →
        Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log n)⁻¹ *
            mutantSize A₀ αA βA αB βB ν (wildHittingTime A₀ αA βA n ω) ω)
          atTop (𝓝 (ν / (αA - βA)))) ∧
      (αA - βA < αB - βB → ∀ᵐ ω ∂noiseLaw, 0 < wildLimit A₀ αA βA ω →
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((αB - βB) / (αA - βA))) *
            mutantSize A₀ αA βA αB βB ν (wildHittingTime A₀ αA βA n ω) ω)
          atTop (𝓝 (mutantLimit A₀ αA βA αB βB ν ω *
            wildLimit A₀ αA βA ω ^ (-((αB - βB) / (αA - βA))))))) ∧
    ((αB - βB < αA - βA → ∀ᵐ ω ∂noiseLaw, 0 < wildLimit A₀ αA βA ω →
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
            mutantSize A₀ αA βA αB βB ν (totalHittingTime A₀ αA βA αB βB ν n ω) ω)
          atTop (𝓝 (ν / ((αA - βA) - (αB - βB) + ν)))) ∧
      (αB - βB = αA - βA → ∀ᵐ ω ∂noiseLaw, 0 < wildLimit A₀ αA βA ω →
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log n *
            (n - mutantSize A₀ αA βA αB βB ν (totalHittingTime A₀ αA βA αB βB ν n ω) ω))
          atTop (𝓝 ((αA - βA) / ν))) ∧
      (αA - βA < αB - βB → ∀ᵐ ω ∂noiseLaw, 0 < wildLimit A₀ αA βA ω →
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((αA - βA) / (αB - βB))) *
            (n - mutantSize A₀ αA βA αB βB ν (totalHittingTime A₀ αA βA αB βB ν n ω) ω))
          atTop (𝓝 (mutantLimit A₀ αA βA αB βB ν ω ^ (-((αA - βA) / (αB - βB))) *
            wildLimit A₀ αA βA ω)))) := by
  have A := wildGrowth (A₀ := A₀) hαA hβA hlA
  have B := mutantGrowth (A₀ := A₀) hαA hβA hαB hβB hlA hν
  have C := crossings (A₀ := A₀) hαA hβA hαB hβB hlA hν
  refine ⟨A, ⟨fun h ↦ B.mono fun _ b ↦ b.1 h, fun h ↦ B.mono fun _ b ↦ b.2.1 h,
    fun h ↦ B.mono fun _ b ↦ (b.2.2 h).1⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    intro h
    filter_upwards [A.1, B, C] with ω a b c hw
    obtain ⟨ht, hn, hs, hm⟩ := c hw
  · exact tendsto_inv_mul_mutantSize_wildHittingTime hw a ht hn (b.1 h)
  · exact tendsto_inv_mul_log_mul_mutantSize_wildHittingTime hlA hw a ht hn (b.2.1 h)
  · exact tendsto_rpow_mul_mutantSize_wildHittingTime hlA hw a ht hn (b.2.2 h).1
  · exact tendsto_inv_mul_mutantSize_totalHittingTime h hν hw a hs hm (b.1 h)
  · exact tendsto_log_mul_sub_mutantSize_totalHittingTime hν hw a hs hm (b.2.1 h)
  · exact tendsto_rpow_mul_sub_mutantSize_totalHittingTime hlA h ((b.2.2 h).2 hw) a hs hm
      (b.2.2 h).1

end WantedExt.Biology.CancerGenomics.TwoTypeBirthDeathWanted
