/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TumorBirthDeathMutations
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Exponential
import MathlibExt.Probability.Distributions.GammaConvolution
import Mathlib.Probability.CDF
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Expected fixed-time site frequency spectrum of the tumour skeleton

In the supercritical binary birth–death tree, daughter mutation counts are mutually independent,
share a common law of finite mean, and are independent of the genealogy. For every `N, j ≥ 1`,
we compute the expected skeleton spectrum at time `log N / (r₀ - d₀)` conditional on non-extinction.

## References

* [E. B. Gunnarsson, K. Leder and J. Foo, *Exact site frequency spectra of neutrally evolving
  tumors: a transition between power laws reveals a signature of cell viability* (Proposition 1(1),
  eq. (12), and Appendix A)][gunnarsson2021skeleton-arxiv].
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval
open Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
open Domains.Biology.CancerGenomics.BirthDeathTumourTree hiding noiseLaw

namespace WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted

private noncomputable abbrev finish (P : BirthDeathParams) (ω : Noise) (c : Cell) :=
  birthTime P.divisionRate P.deathRate ω c.1 c.2 + lifetime P.divisionRate P.deathRate ω c

-- If a descendant ends after s, follow its ancestors until one straddles s.
private theorem covers_time (P : BirthDeathParams) (ω : Noise) (s : ℝ) (i : ℕ) (p : List Bool)
    (hs : birthTime P.divisionRate P.deathRate ω i p ≤ s) (q : List Bool)
    (hb : IsBorn 1 P.divisionRate P.deathRate ω i (q ++ p))
    (he : s < finish P ω (i, q ++ p)) :
    ∃ c, IsDescendant (i, p) c ∧ IsAlive 1 P.divisionRate P.deathRate ω s c := by
  induction q with
  | nil => exact ⟨(i, p), ⟨rfl, [], rfl⟩, ⟨hb, hs⟩, he⟩
  | cons x q ih =>
    by_cases h : birthTime P.divisionRate P.deathRate ω i ((x :: q) ++ p) ≤ s
    · exact ⟨(i, (x :: q) ++ p), ⟨rfl, x :: q, rfl⟩, ⟨hb, h⟩, he⟩
    · exact ih hb.1 (lt_of_not_ge h)

-- Unbounded descendant end times require only a countable test, even on exceptional paths.
private def enduring (P : BirthDeathParams) (ω : Noise) (c : Cell) : Prop :=
  ∀ n : ℕ, ∃ q : List Bool, IsBorn 1 P.divisionRate P.deathRate ω c.1 (q ++ c.2) ∧
    n < finish P ω (c.1, q ++ c.2)

private theorem skeleton_iff (P : BirthDeathParams) (ω : Noise) (t : ℝ) (c : Cell) :
    P.IsSkeleton ω t c ↔ IsAlive 1 P.divisionRate P.deathRate ω t c ∧ enduring P ω c := by
  obtain ⟨i, p⟩ := c
  refine and_congr_right fun ha ↦ ⟨?_, ?_⟩
  · intro h n
    obtain ⟨⟨i', p'⟩, ⟨hi, q, hq⟩, hv⟩ := h (max t n) (le_max_left ..)
    change i' = i at hi
    change q ++ p = p' at hq
    subst i' p'
    exact ⟨q, hv.1.1, (le_max_right ..).trans_lt hv.2⟩
  · intro h s hts
    obtain ⟨n, hn⟩ := exists_nat_ge s
    obtain ⟨q, hb, he⟩ := h n
    exact covers_time P ω s i p (ha.1.2.trans hts) q hb (hn.trans_lt he)

-- Check non-extinction at countably many horizons; the cell can depend on the horizon.
private theorem survival_iff (P : BirthDeathParams) (ω : Noise) :
    ω ∈ P.survivalEvent ↔ ∀ n : ℕ, ∃ c : Cell,
      IsBorn 1 P.divisionRate P.deathRate ω c.1 c.2 ∧ n < finish P ω c := by
  constructor
  · intro h n
    obtain ⟨c, hc⟩ := h n (Nat.cast_nonneg n)
    exact ⟨c, hc.1.1, hc.2⟩
  · intro h s hs
    obtain ⟨n, hn⟩ := exists_nat_ge s
    obtain ⟨⟨i, q⟩, hb, he⟩ := h n
    obtain ⟨c, _, hc⟩ := covers_time P ω s i [] hs q (by simpa using hb)
      (by simpa using hn.trans_lt he)
    exact ⟨c, hc⟩

private theorem spectrum_off_survival (P : BirthDeathParams) {ω : Noise} (t : ℝ) {j : ℕ}
    (hj : 1 ≤ j) (hs : ω ∉ P.survivalEvent) : P.skeletonSiteFrequencySpectrum ω t j = 0 := by
  have none (c : Cell) : ¬ P.IsSkeleton ω t c := by
    intro hc
    apply hs
    rw [survival_iff]
    intro n
    obtain ⟨q, hq⟩ := ((skeleton_iff ..).1 hc).2 n
    exact ⟨(c.1, q ++ c.2), hq⟩
  have hempty (c : Cell) : P.skeletonCloneSize ω t c = 0 := by
    simp [BirthDeathParams.skeletonCloneSize, none]
  have hj' : (0 : ℕ∞) ≠ (j : ℕ∞) := by exact_mod_cast (show 0 ≠ j by omega)
  simp [BirthDeathParams.skeletonSiteFrequencySpectrum, hempty, hj']

-- Genealogical observables only require measurability of the clock and fate coordinates.
private theorem life_data {X : Type*} [MeasurableSpace X] (W : X → Noise)
    (hu : ∀ c, Measurable fun x ↦ (W x c).1) (hv : ∀ c, Measurable fun x ↦ (W x c).2.1)
    (P : BirthDeathParams) (i : ℕ) (p : List Bool) :
    (Measurable fun x ↦ IsBorn 1 P.divisionRate P.deathRate (W x) i p) ∧
    (Measurable fun x ↦ birthTime P.divisionRate P.deathRate (W x) i p) ∧
    Measurable fun x ↦ finish P (W x) (i, p) := by
  have clock (q : List Bool) : Measurable fun x ↦ lifetime P.divisionRate P.deathRate (W x) (i,
    q) :=
    (measurable_negLog _).comp (hu _)
  induction p with
  | nil => exact ⟨measurable_const, measurable_const, measurable_const.add (clock [])⟩
  | cons v p ih =>
    exact ⟨ih.1.and (measurableSet_setOfPred.1
      (measurableSet_lt (measurable_subtype_coe.comp (hv _)) measurable_const)),
      ih.2.2, ih.2.2.add (clock _)⟩

private theorem measurable_survival (P : BirthDeathParams) : MeasurableSet P.survivalEvent := by
  rw [← measurable_mem]
  simp_rw [survival_iff]
  refine .forall fun n ↦ .exists fun c ↦ ?_
  have h := life_data id (by fun_prop) (by fun_prop) P c.1 c.2
  exact h.1.and (measurableSet_setOfPred.1 (measurableSet_lt measurable_const h.2.2))

private theorem conditioned_spectrum (P : BirthDeathParams) (μ : Measure ℕ) (t : ℝ) {j : ℕ}
    (hj : 1 ≤ j) :
    ∫⁻ ω, P.skeletonSiteFrequencySpectrum ω t j ∂(noiseLaw μ)[|P.survivalEvent] =
      ((noiseLaw μ) P.survivalEvent)⁻¹ * ∫⁻ ω, P.skeletonSiteFrequencySpectrum ω t j
        ∂noiseLaw μ := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure, ← lintegral_indicator (measurable_survival P)]
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  by_cases h : ω ∈ P.survivalEvent
  · simp [h]
  · simp [h, spectrum_off_survival P t hj h]

private theorem measurable_width (P : BirthDeathParams) (t : ℝ) (c : Cell) :
    Measurable fun ω ↦ P.skeletonCloneSize ω t c := by
  refine measurable_encard.comp (measurable_set_iff.2 fun v ↦ ?_)
  change Measurable fun ω ↦ P.IsSkeleton ω t v ∧ IsDescendant c v
  simp_rw [skeleton_iff]
  refine .and (.and ?_ ?_) measurable_const
  · have h := life_data id (by fun_prop) (by fun_prop) P v.1 v.2
    exact (h.1.and (measurableSet_setOfPred.1 (measurableSet_le h.2.1 measurable_const))).and
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const h.2.2))
  · apply Measurable.forall
    intro n
    refine .exists fun q ↦ ?_
    have h := life_data id (by fun_prop) (by fun_prop) P v.1 (q ++ v.2)
    exact h.1.and (measurableSet_setOfPred.1 (measurableSet_lt measurable_const h.2.2))

private theorem measurable_term (P : BirthDeathParams) (t : ℝ) (j : ℕ) (c : Cell) :
    Measurable fun ω ↦ if c.2 ≠ [] ∧ P.skeletonCloneSize ω t c = j
      then (newMutations ω c : ℝ≥0∞) else 0 := by
  apply Measurable.ite (measurable_const.and ((measurable_width P t c).eq_const _)).setOf
  · unfold newMutations
    fun_prop
  · exact measurable_const

open Domains.Biology.CancerGenomics

private theorem zip_law {ι A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (a : Measure A) (b : Measure B) [IsProbabilityMeasure a] [IsProbabilityMeasure b] :
    MeasurePreserving (fun x : (ι → A) × (ι → B) ↦ fun i ↦ (x.1 i, x.2 i))
      ((Measure.infinitePi fun _ : ι ↦ a).prod (Measure.infinitePi fun _ : ι ↦ b))
      (Measure.infinitePi fun _ : ι ↦ a.prod b) := by
  refine ⟨by fun_prop, (Measure.isProjectiveLimit_infinitePi _).unique ?_ |>.symm⟩
  intro s
  have ha : MeasurePreserving (s.restrict (π := fun _ ↦ A))
      (Measure.infinitePi fun _ : ι ↦ a) (Measure.pi fun _ : s ↦ a) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
  have hb : MeasurePreserving (s.restrict (π := fun _ ↦ B))
      (Measure.infinitePi fun _ : ι ↦ b) (Measure.pi fun _ : s ↦ b) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
  have hzip := (measurePreserving_arrowProdEquivProdArrow A B s (fun _ ↦ a) (fun _ ↦ b)).symm
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact (hzip.comp (ha.prod hb)).map_eq

private abbrev Genealogy := Cell → I × I
private abbrev Marks := Cell → ℕ
private abbrev join (γ : Genealogy) (k : Marks) : Noise := fun c ↦ ((γ c).1, (γ c).2, k c)
private noncomputable abbrev treeLaw : Measure Genealogy :=
  Measure.infinitePi fun _ ↦ (volume : Measure I).prod (volume : Measure I)
private noncomputable abbrev markLaw (μ : Measure ℕ) : Measure Marks := Measure.infinitePi fun _ ↦ μ

private theorem join_law (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : Genealogy × Marks ↦ join x.1 x.2) (treeLaw.prod (markLaw μ))
      (noiseLaw μ) := by
  let a := (volume : Measure I).prod (volume : Measure I)
  let e := (MeasurableEquiv.prodAssoc : (I × I) × ℕ ≃ᵐ I × I × ℕ)
  have h : MeasurePreserving (fun (x : Cell → (I × I) × ℕ) i ↦ e (x i))
      (Measure.infinitePi fun _ ↦ a.prod μ) (noiseLaw μ) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ e.measurable)]
    simp only [e, a, (measurePreserving_prodAssoc (volume : Measure I) volume μ).map_eq, noiseLaw]
  exact h.comp (zip_law a μ)

-- Genealogy uses no coordinate of the mark sequence.
private theorem genealogy_eq (P : BirthDeathParams) (γ : Genealogy) (k m : Marks) (i : ℕ)
    (p : List Bool) :
    (BirthDeathTumourTree.IsBorn 1 P.divisionRate P.deathRate (join γ k) i p ↔
      BirthDeathTumourTree.IsBorn 1 P.divisionRate P.deathRate (join γ m) i p) ∧
    BirthDeathTumourTree.birthTime P.divisionRate P.deathRate (join γ k) i p =
      BirthDeathTumourTree.birthTime P.divisionRate P.deathRate (join γ m) i p := by
  induction p with
  | nil => exact ⟨Iff.rfl, rfl⟩
  | cons v p ih => exact ⟨and_congr ih.1 Iff.rfl, congrArg (· + _) ih.2⟩

private theorem width_eq (P : BirthDeathParams) (γ : Genealogy) (k : Marks) (t : ℝ) (c : Cell) :
    P.skeletonCloneSize (join γ k) t c = P.skeletonCloneSize (join γ 0) t c := by
  unfold BirthDeathParams.skeletonCloneSize
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, BirthDeathParams.IsSkeleton, IsAlive, BornBy,
    fun i p ↦ (genealogy_eq P γ k 0 i p).1, fun i p ↦ (genealogy_eq P γ k 0 i p).2]
  rfl

private theorem survival_join (P : BirthDeathParams) (γ : Genealogy) (k : Marks) :
    join γ k ∈ P.survivalEvent ↔ join γ 0 ∈ P.survivalEvent := by
  simp only [survival_iff, finish, fun i p ↦ (genealogy_eq P γ k 0 i p).1,
    fun i p ↦ (genealogy_eq P γ k 0 i p).2]
  rfl

private theorem survival_measure (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    noiseLaw μ P.survivalEvent = treeLaw {γ | join γ 0 ∈ P.survivalEvent} := by
  rw [← (join_law μ).measure_preimage (measurable_survival P).nullMeasurableSet]
  have he : (fun x : Genealogy × Marks ↦ join x.1 x.2) ⁻¹' P.survivalEvent =
      {γ | join γ 0 ∈ P.survivalEvent} ×ˢ Set.univ := by
    ext x
    simpa only [mem_preimage, mem_prod, mem_ofPred_eq, mem_univ, and_true] using
      survival_join P x.1 x.2
  rw [he, Measure.prod_prod, measure_univ, mul_one]

private def eligible (P : BirthDeathParams) (t : ℝ) (j : ℕ) (c : Cell) : Set Genealogy :=
  {γ | c.2 ≠ [] ∧ P.skeletonCloneSize (join γ 0) t c = j}

private theorem marked_birth (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (t : ℝ) (j : ℕ) (c : Cell) :
    (∫⁻ ω, (if c.2 ≠ [] ∧ P.skeletonCloneSize ω t c = j then (newMutations ω c : ℝ≥0∞) else 0)
      ∂noiseLaw μ) = (∫⁻ n, (n : ℝ≥0∞) ∂μ) * treeLaw (eligible P t j c) := by
  have hm := measurable_term P t j c
  have he : MeasurableSet (eligible P t j c) :=
    (measurable_const.and (((measurable_width P t c).comp
      (show Measurable (fun γ : Genealogy ↦ join γ 0) by fun_prop)).eq_const _)).setOf
  rw [← (join_law μ).lintegral_comp hm, ← lintegral_indicator_const he]
  exact (lintegral_prod _ (hm.comp (join_law μ).measurable).aemeasurable).trans (by
    apply lintegral_congr
    intro γ
    dsimp only [Function.comp_apply]
    simp_rw [width_eq P γ _ t c]
    by_cases h : c.2 ≠ [] ∧ P.skeletonCloneSize (join γ 0) t c = j
    · rw [Set.indicator_of_mem (show γ ∈ eligible P t j c from h)]
      simp only [ite_eq_left h]
      exact (measurePreserving_eval_infinitePi (fun _ : Cell ↦ μ) c).lintegral_comp
        (show Measurable fun n : ℕ ↦ (n : ℝ≥0∞) by fun_prop)
    · simp [Set.indicator, eligible, h])

-- Separate the mutation mean and survival normalization from the unmarked sum of branch widths.
private theorem reduce_spectrum (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (t : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ∫⁻ ω, P.skeletonSiteFrequencySpectrum ω t j ∂(noiseLaw μ)[|P.survivalEvent] =
      (treeLaw {γ | join γ 0 ∈ P.survivalEvent})⁻¹ * (∫⁻ n, (n : ℝ≥0∞) ∂μ) *
        ∑' c, treeLaw (eligible P t j c) := by
  rw [conditioned_spectrum P μ t hj, survival_measure]
  simp only [BirthDeathParams.skeletonSiteFrequencySpectrum]
  rw [lintegral_tsum (fun c ↦ (measurable_term P t j c).aemeasurable)]
  simp_rw [marked_birth P μ t j]
  rw [ENNReal.tsum_mul_left, mul_assoc]

-- For arbitrary mutation laws it suffices to solve the case of one mark per daughter.
private theorem unit_marks_suffice (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (w : ℝ) (hμ : ∫⁻ n, (n : ℝ≥0∞) ∂μ = ENNReal.ofReal (w / 2)) {N j : ℕ} (hN : 1 ≤ N)
    (hj : 1 ≤ j)
    (hunit : ∫⁻ ω, P.skeletonSiteFrequencySpectrum ω (P.skeletonFixedTime N) j
        ∂(noiseLaw (Measure.dirac 1))[|P.survivalEvent] =
      ENNReal.ofReal (2 / P.survivalProb * N * skeletonSpectrumIntegral N j)) :
    ∫⁻ ω, P.skeletonSiteFrequencySpectrum ω (P.skeletonFixedTime N) j
        ∂(noiseLaw μ)[|P.survivalEvent] =
      ENNReal.ofReal (w / P.survivalProb * N * skeletonSpectrumIntegral N j) := by
  rw [reduce_spectrum P _ _ hj, lintegral_dirac, Nat.cast_one, mul_one] at hunit
  rw [reduce_spectrum P μ _ hj, hμ, mul_right_comm, hunit, mul_comm]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hi : 0 ≤ skeletonSpectrumIntegral N j := by
    rw [skeletonSpectrumIntegral_eq N hj]
    have hy : 0 ≤ 1 - 1 / (N : ℝ) := sub_nonneg.2
      (one_div_le_one_div_of_le zero_lt_one hN' |>.trans (by norm_num))
    positivity
  rw [← ENNReal.ofReal_mul' (by positivity [P.survivalProb_mem_Ioc.1] :
    0 ≤ 2 / P.survivalProb * N * skeletonSpectrumIntegral N j)]
  congr 1
  ring


-- Descendant subtrees and birth times.
private abbrev below (p : List Bool) (ω : Noise) : Noise := fun c ↦ ω (c.1, c.2 ++ p)
private abbrev born (P : BirthDeathParams) (ω : Noise) (p : List Bool) :=
  IsBorn 1 P.divisionRate P.deathRate ω 0 p
private noncomputable abbrev start (P : BirthDeathParams) (ω : Noise) (p : List Bool) :=
  birthTime P.divisionRate P.deathRate ω 0 p

private theorem graft (P : BirthDeathParams) (ω : Noise) (p q : List Bool) :
    (born P ω (q ++ p) ↔ born P ω p ∧ born P (below p ω) q) ∧
    start P ω (q ++ p) = start P ω p + start P (below p ω) q := by
  induction q with
  | nil => simp [born, IsBorn, start, birthTime]
  | cons b q ih =>
    refine ⟨?_, ?_⟩
    · change (born P ω (q ++ p) ∧ _) ↔ (born P ω p ∧ born P (below p ω) q ∧ _)
      rw [ih.1, and_assoc]
      rfl
    · change start P ω (q ++ p) + _ = start P ω p + (start P (below p ω) q + _)
      rw [ih.2, add_assoc]
      rfl

private theorem alive_graft (P : BirthDeathParams) (ω : Noise) (p q : List Bool) (t : ℝ) :
    IsAlive 1 P.divisionRate P.deathRate ω t (0, q ++ p) ↔ born P ω p ∧
      IsAlive 1 P.divisionRate P.deathRate (below p ω) (t - start P ω p) (0, q) := by
  change ((born P ω (q ++ p) ∧ start P ω (q ++ p) ≤ t) ∧ t < start P ω (q ++ p) + _) ↔
    born P ω p ∧ (born P (below p ω) q ∧ start P (below p ω) q ≤ _) ∧ _ < start P (below p ω) q + _
  rw [(graft P ω p q).1, (graft P ω p q).2]
  change _ ↔ born P ω p ∧ (born P (below p ω) q ∧ _) ∧ _ < start P (below p ω) q +
    lifetime P.divisionRate P.deathRate ω (0, q ++ p)
  grind

private theorem desc_alive (P : BirthDeathParams) (ω : Noise) (s : ℝ) (p : List Bool) :
    (∃ c, IsDescendant (0, p) c ∧ IsAlive 1 P.divisionRate P.deathRate ω s c) ↔
    ∃ r : List Bool, IsAlive 1 P.divisionRate P.deathRate ω s (0, r ++ p) := by
  constructor
  · rintro ⟨⟨i, v⟩, ⟨hi, r, hv⟩, ha⟩
    change i = 0 at hi
    change r ++ p = v at hv
    subst i v
    exact ⟨r, ha⟩
  · rintro ⟨r, ha⟩
    exact ⟨(0, r ++ p), ⟨rfl, r, rfl⟩, ha⟩

private theorem skeleton_graft (P : BirthDeathParams) (ω : Noise) (p q : List Bool) (t : ℝ) :
    P.IsSkeleton ω t (0, q ++ p) ↔ born P ω p ∧
      P.IsSkeleton (below p ω) (t - start P ω p) (0, q) := by
  simp only [BirthDeathParams.IsSkeleton, desc_alive, ← List.append_assoc, alive_graft P ω p]
  constructor
  · rintro ⟨⟨hb, ha⟩, hd⟩
    refine ⟨hb, ha, fun s hs ↦ ?_⟩
    obtain ⟨r, _, hr⟩ := hd (s + start P ω p) (by linarith)
    exact ⟨r, by simpa using hr⟩
  · rintro ⟨hb, ha, hd⟩
    refine ⟨⟨hb, ha⟩, fun s hs ↦ ?_⟩
    obtain ⟨r, hr⟩ := hd (s - start P ω p) (by linarith)
    exact ⟨r, hb, hr⟩

private abbrev rootCell : Cell := (0, [])
private noncomputable abbrev rootWidth (P : BirthDeathParams) (ω : Noise) (t : ℝ) :=
  P.skeletonCloneSize ω t rootCell

private theorem width_paths (P : BirthDeathParams) (ω : Noise) (t : ℝ) (p : List Bool) :
    P.skeletonCloneSize ω t (0, p) = {q : List Bool | P.IsSkeleton ω t (0, q ++ p)}.encard := by
  let f : List Bool → Cell := fun q ↦ (0, q ++ p)
  have hinj : Function.Injective f := fun x y h ↦ List.append_cancel_right (congrArg Prod.snd h)
  have he : {c | P.IsSkeleton ω t c ∧ IsDescendant (0, p) c} =
      f '' {q : List Bool | P.IsSkeleton ω t (0, q ++ p)} := by
    ext ⟨i, v⟩
    constructor
    · rintro ⟨hs, hi, q, hv⟩
      change i = 0 at hi
      change q ++ p = v at hv
      subst i v
      exact ⟨q, hs, rfl⟩
    · rintro ⟨q, hq, he⟩
      cases he
      exact ⟨hq, rfl, q, rfl⟩
  rw [BirthDeathParams.skeletonCloneSize, he, hinj.encard_image]

open scoped Classical in
private theorem width_graft (P : BirthDeathParams) (ω : Noise) (p : List Bool) (t : ℝ) :
    P.skeletonCloneSize ω t (0, p) = if born P ω p then
      rootWidth P (below p ω) (t - start P ω p) else 0 := by
  classical
  rw [width_paths]
  simp only [skeleton_graft]
  split_ifs with h
  · simp [h, rootWidth, rootCell, width_paths]
  · simp [h]

private noncomputable abbrev vertexLaw (μ : Measure ℕ) :=
    (volume : Measure I).prod ((volume : Measure I).prod μ)
private noncomputable abbrev birthData (P : BirthDeathParams) (p : List Bool) (ω : Noise) :=
  (born P ω p, start P ω p)

private theorem mbd (P : BirthDeathParams) (p : List Bool) : Measurable (birthData P p) := by
  have h := life_data id (by fun_prop) (by fun_prop) P 0 p
  exact h.1.prodMk h.2.1

private theorem birthData_congr (P : BirthDeathParams) (ω η : Noise) (p : List Bool)
    (h : ∀ c : Cell, c.2.length < p.length → ω c = η c) : birthData P p ω = birthData P p η := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    have hm := ih (fun c hc ↦ h c (by simp; omega))
    have hc := h (0, p) (by simp)
    have h1 : born P ω p = born P η p := congrArg Prod.fst hm
    have h2 : start P ω p = start P η p := congrArg Prod.snd hm
    change (born P ω p ∧ _, start P ω p + _) = (born P η p ∧ _, start P η p + _)
    simp only [Divides, lifetime, hc, h1, h2]

private theorem below_law (μ : Measure ℕ) [IsProbabilityMeasure μ] (p : List Bool) :
    MeasurePreserving (below p) (noiseLaw μ) (noiseLaw μ) := by
  refine ⟨by unfold below; fun_prop, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Cell ↦ vertexLaw μ) (f := fun c : Cell ↦ (c.1, c.2 ++ p)) ?_⟩
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain ⟨rfl, he⟩ := Prod.mk.inj h
  exact Prod.ext rfl (List.append_cancel_right he)

private theorem independent_future (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p : List Bool) : IndepFun (birthData P p) (below p) (noiseLaw μ) := by
  let A : Set Cell := {c | c.2.length < p.length}
  let B : Set Cell := Aᶜ
  let extend (x : A → CellNoise) (c : Cell) : CellNoise := if h : c ∈ A then x ⟨c, h⟩ else 0
  let fut (x : B → CellNoise) (c : Cell) : CellNoise := x ⟨(c.1, c.2 ++ p), by simp [B, A]⟩
  have he : Measurable extend := by
    apply Measurable.of_eval
    intro c
    dsimp [extend]
    split_ifs <;> fun_prop
  have h := iIndepFun_infinitePi (P := fun _ : Cell ↦ vertexLaw μ) (X := fun _ x ↦ x)
    (fun _ ↦ measurable_id) |>.indepFun_set A B disjoint_compl_right (fun c ↦ measurable_pi_apply c)
  have hh := h.comp ((mbd P p).comp he) (show Measurable fut by dsimp [fut]; fun_prop)
  have eq : (birthData P p ∘ extend) ∘ (fun (ω : Noise) (i : A) ↦ ω i) = birthData P p := by
    funext ω
    apply birthData_congr
    exact fun c hc ↦ dite_eq_left hc
  rw [eq] at hh
  exact hh

private theorem joint_width (P : BirthDeathParams) (c : Cell) :
    Measurable fun z : ℝ × Noise ↦ P.skeletonCloneSize z.2 z.1 c := by
  refine measurable_encard.comp (measurable_set_iff.2 fun v ↦ ?_)
  change Measurable fun z : ℝ × Noise ↦ P.IsSkeleton z.2 z.1 v ∧ IsDescendant c v
  simp_rw [skeleton_iff]
  refine .and (.and ?_ ?_) measurable_const
  · have h := life_data (X := ℝ × Noise) Prod.snd (by fun_prop) (by fun_prop) P v.1 v.2
    exact (h.1.and (measurableSet_setOfPred.1 (measurableSet_le h.2.1 measurable_fst))).and
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_fst h.2.2))
  · refine Measurable.forall fun n ↦ .exists fun q ↦ ?_
    have h := life_data (X := ℝ × Noise) Prod.snd (by fun_prop) (by fun_prop) P v.1 (q ++ v.2)
    exact h.1.and (measurableSet_setOfPred.1 (measurableSet_lt measurable_const h.2.2))

private noncomputable abbrev cloneMass (P : BirthDeathParams) (μ : Measure ℕ) (j : ℕ) (s : ℝ) :=
  noiseLaw μ {ω | rootWidth P ω s = j}

open scoped Classical in
private theorem one_path_probability (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (t : ℝ) {j : ℕ} (hj : 1 ≤ j) (p : List Bool) :
    noiseLaw μ {ω | P.skeletonCloneSize ω t (0, p) = j} =
      ∫⁻ x : Prop × ℝ, (if x.1 then cloneMass P μ j (t - x.2) else 0)
        ∂(noiseLaw μ).map (birthData P p) := by
  let A : Set ((Prop × ℝ) × Noise) := {x | x.1.1 ∧ rootWidth P x.2 (t - x.1.2) = j}
  have mA : MeasurableSet A := (measurable_fst.comp measurable_fst |>.and
    (((joint_width P rootCell).comp (show Measurable
      (fun x : (Prop × ℝ) × Noise ↦ (t - x.1.2, x.2)) by fun_prop)).eq_const (j : ℕ∞))).setOf
  have mdata := mbd P p
  have hj' : (0 : ℕ∞) ≠ (j : ℕ∞) := by exact_mod_cast (show 0 ≠ j by omega)
  have he : {ω | P.skeletonCloneSize ω t (0, p) = j} =
      (fun ω ↦ (birthData P p ω, below p ω)) ⁻¹' A := by
    ext ω
    change P.skeletonCloneSize ω t (0, p) = j ↔ born P ω p ∧ _
    rw [width_graft]
    split_ifs with h <;> simp [h, hj']
  rw [he, ← Measure.map_apply (mdata.prodMk (below_law μ p).measurable) mA,
    (independent_future P μ p).map_prod_eq_prod_map_map mdata.aemeasurable
      (below_law μ p).aemeasurable, (below_law μ p).map_eq, Measure.prod_apply mA]
  apply lintegral_congr
  intro x
  by_cases h : x.1
  · simp [A, h, cloneMass]
  · simp [A, h]

-- Splitting at the founder.
private abbrev daughter (b : Bool) (c : Cell) : Cell := (c.1, c.2 ++ [b])
private abbrev child {A : Type*} (b : Bool) (x : Cell → A) (c : Cell) := x (daughter b c)
private noncomputable abbrev forest {A : Type*} [MeasurableSpace A] (a : Measure A) :=
  Measure.infinitePi fun _ : Cell ↦ a

-- A product forest splits at the founder into its own noise and two independent fresh forests.
private theorem fork_law {A : Type*} [MeasurableSpace A] (a : Measure A) [IsProbabilityMeasure a] :
    MeasurePreserving (fun x : Cell → A ↦ (x rootCell, child false x, child true x))
      (forest a) (a.prod ((forest a).prod (forest a))) := by
  have indep := iIndepFun_infinitePi (P := fun _ : Cell ↦ a) (X :=
    fun _ x ↦ x) (fun _ ↦ measurable_id)
  have mc (b : Bool) : MeasurePreserving (child (A := A) b) (forest a) (forest a) := by
    refine ⟨by fun_prop,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Cell ↦ a) (f := daughter b) ?_⟩
    rintro ⟨i, p⟩ ⟨k, q⟩ h
    obtain ⟨hi, hpq⟩ := Prod.mk.inj h
    exact Prod.ext hi (List.append_cancel_right hpq)
  have dis : Disjoint (Set.range (daughter false)) (Set.range (daughter true)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨c, rfl⟩ ⟨v, h⟩
    have he := congrArg (fun c : Cell ↦ c.2.getLast?) h
    simp at he
  have ic := indep.indepFun_set _ _ dis (fun c ↦ measurable_pi_apply c)
  let pick (b : Bool) (x : Set.range (daughter b) → A) (c : Cell) := x ⟨_, ⟨c, rfl⟩⟩
  have ic' : IndepFun (child (A := A) false) (child true) (forest a) :=
    ic.comp (show Measurable (pick false) by dsimp only [pick]; fun_prop)
      (show Measurable (pick true) by dsimp only [pick]; fun_prop)
  have pair : MeasurePreserving (fun x : Cell → A ↦ (child false x, child true x))
      (forest a) ((forest a).prod (forest a)) := by
    refine ⟨(mc false).measurable.prodMk (mc true).measurable, ?_⟩
    rw [ic'.map_prod_eq_prod_map_map (mc false).aemeasurable (mc true).aemeasurable,
      (mc false).map_eq, (mc true).map_eq]
  let S : Set Cell := {rootCell}
  let both (x : (Sᶜ : Set Cell) → A) : (Cell → A) × (Cell → A) :=
    (fun c : Cell ↦ x ⟨daughter false c, by simp [S, rootCell, daughter]⟩,
     fun c : Cell ↦ x ⟨daughter true c, by simp [S, rootCell, daughter]⟩)
  have ir := indep.indepFun_set S Sᶜ disjoint_compl_right (fun c ↦ measurable_pi_apply c)
  have ir' : IndepFun (Function.eval rootCell) (fun x : Cell → A ↦ (child false x, child true x))
      (forest a) := ir.comp (measurable_pi_apply (⟨rootCell, rfl⟩ : S))
        (show Measurable both by dsimp [both]; fun_prop)
  have mr := measurePreserving_eval_infinitePi (fun _ : Cell ↦ a) rootCell
  refine ⟨mr.measurable.prodMk pair.measurable, ?_⟩
  exact (ir'.map_prod_eq_prod_map_map mr.aemeasurable pair.aemeasurable).trans
    (congrArg₂ Measure.prod mr.map_eq pair.map_eq)

-- Positive probability of survival.
private def pathOK {A : Type*} (G : Set A) (x : Cell → A) : List Bool → Prop
  | [] => True
  | _ :: p => pathOK G x p ∧ x (0, p) ∈ G

private def gen {A : Type*} (G : Set A) (n : ℕ) : Set (Cell → A) :=
  {x | ∃ p : List Bool, p.length = n ∧ pathOK G x p}

private theorem pathOK_shift {A : Type*} (G : Set A) (x : Cell → A) (b : Bool) (p : List Bool) :
    pathOK G x (p ++ [b]) ↔ x rootCell ∈ G ∧ pathOK G (child b x) p := by
  induction p with
  | nil => simp [pathOK, rootCell]
  | cons v p ih =>
    change pathOK G x (p ++ [b]) ∧ _ ↔ _ ∧ pathOK G (child b x) p ∧ _
    rw [ih, and_assoc]
    rfl

private theorem gen_succ {A : Type*} (G : Set A) (n : ℕ) (x : Cell → A) :
    x ∈ gen G (n + 1) ↔ x rootCell ∈ G ∧ (child false x ∈ gen G n ∨ child true x ∈ gen G n) := by
  constructor
  · rintro ⟨p, hlen, hp⟩
    induction p using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton p b _ =>
      have ⟨h, h'⟩ := (pathOK_shift G x b p).1 hp
      have hc : child b x ∈ gen G n := ⟨p, by simpa using hlen, h'⟩
      exact ⟨h, by cases b with | false => exact Or.inl hc | true => exact Or.inr hc⟩
  · rintro ⟨h, hc⟩
    have aux (b : Bool) (h' : child b x ∈ gen G n) : x ∈ gen G (n + 1) := by
      obtain ⟨p, hl, hp⟩ := h'
      exact ⟨p ++ [b], by simp [hl], (pathOK_shift ..).2 ⟨h, hp⟩⟩
    exact hc.elim (aux false) (aux true)

private theorem meas_gen {A : Type*} [MeasurableSpace A] {G : Set A} (hG : MeasurableSet G)
    (n : ℕ) : MeasurableSet (gen G n) := by
  have m (p : List Bool) : Measurable fun x : Cell → A ↦ pathOK G x p := by
    induction p with
    | nil => exact measurable_const
    | cons b p ih => exact ih.and (hG.mem.comp (measurable_pi_apply _))
  exact (Measurable.exists fun p ↦ measurable_const.and (m p)).setOf

private theorem gen_decreases {A : Type*} (G : Set A) : Antitone (gen G) := by
  apply antitone_nat_of_succ_le
  rintro n x ⟨p, hl, hp⟩
  cases p with
  | nil => simp at hl
  | cons b p => exact ⟨p, by simpa using hl, hp.1⟩

-- Combine the root coin with the union of two independent daughter events.
private theorem fork_probability {A : Type*} [MeasurableSpace A] (a : Measure A)
    [IsProbabilityMeasure a] {G : Set A} {E H : Set (Cell → A)} (mG : MeasurableSet G)
    (mH : MeasurableSet H)
    (h : ∀ x, x ∈ E ↔ x rootCell ∈ G ∧ (child false x ∈ H ∨ child true x ∈ H)) :
    (forest a).real E = a.real G * (1 - (1 - (forest a).real H) ^ 2) := by
  have hs : E = (fun x : Cell → A ↦ (x rootCell, child false x, child true x)) ⁻¹'
      (G ×ˢ (Hᶜ ×ˢ Hᶜ)ᶜ) := by
    ext x
    simp only [h, mem_preimage, mem_prod, mem_compl_iff]
    tauto
  have hp := (fork_law a).measure_preimage (mG.prod
    (mH.compl.prod mH.compl).compl).nullMeasurableSet
  rw [hs, Measure.real, hp, ← Measure.real, measureReal_prod_prod,
    measureReal_compl (mH.compl.prod mH.compl), measureReal_prod_prod, measureReal_compl mH]
  simp [pow_two]

-- A strictly supercritical thinning reaches every generation with positive probability.
private theorem positive_infinite_gen {A : Type*} [MeasurableSpace A] (a : Measure A)
    [IsProbabilityMeasure a] {G : Set A} (mG : MeasurableSet G) (ha : 1 / 2 < a.real G) :
    0 < forest a (⋂ n : ℕ, gen G n) := by
  let v := a.real G
  have hv : 0 < v := by dsimp [v]; linarith
  have hv1 : v ≤ 1 := measureReal_le_one
  let q := 2 - 1 / v
  have hq : 0 < q := by dsimp [q]; rw [sub_pos, div_lt_iff₀ hv]; dsimp [v]; linarith
  have hq1 : q ≤ 1 := by
    have h : 1 ≤ 1 / v := (le_div_iff₀ hv).2 (by simpa using hv1)
    dsimp [q]
    linarith
  have hfix : v * (1 - (1 - q) ^ 2) = q := by dsimp [q]; field_simp; ring
  have lower (n : ℕ) : q ≤ (forest a).real (gen G n) := by
    induction n with
    | zero =>
      have h0 : gen G 0 = univ := Set.eq_univ_iff_forall.2 fun _ ↦ ⟨[], rfl, trivial⟩
      simpa [h0] using hq1
    | succ n ih =>
      rw [fork_probability a mG (meas_gen mG n) (gen_succ G n)]
      change q ≤ v * _
      conv_lhs => rw [← hfix]
      apply mul_le_mul_of_nonneg_left _ hv.le
      have h1 : (forest a).real (gen G n) ≤ 1 := measureReal_le_one
      exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.2 h1) (sub_le_sub_left ih _) _) _
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 hq) ?_
  rw [(gen_decreases G).measure_iInter (fun n ↦ (meas_gen mG n).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun n ↦ (ENNReal.ofReal_le_ofReal (lower n)).trans_eq
    (ofReal_measureReal (measure_ne_top _ _))

private noncomputable abbrev rate (P : BirthDeathParams) := P.divisionRate + P.deathRate
private noncomputable abbrev coin (P : BirthDeathParams) : ℝ := P.divisionRate / rate P
private theorem rate_pos (P : BirthDeathParams) : 0 < rate P :=
  add_pos_of_pos_of_nonneg P.divisionRate_pos P.deathRate_nonneg
private theorem coin_bounds (P : BirthDeathParams) : 1 / 2 < coin P ∧ coin P ≤ 1 := by
  constructor
  · apply (lt_div_iff₀ (rate_pos P)).2
    dsimp [rate]
    linarith [P.deathRate_lt_divisionRate]
  · apply (div_le_one (rate_pos P)).2
    linarith [P.deathRate_nonneg]

private noncomputable def coinPoint (P : BirthDeathParams) : I :=
  ⟨coin P, (by linarith [(coin_bounds P).1]), (coin_bounds P).2⟩
private noncomputable def dividesSet (P : BirthDeathParams) : Set CellNoise :=
    univ ×ˢ (Iio (coinPoint P) ×ˢ univ)
private theorem prob_divides (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (vertexLaw μ).real (dividesSet P) = coin P := by
  simp [vertexLaw, dividesSet, Measure.real, coinPoint, ENNReal.toReal_ofReal
    (by linarith [(coin_bounds P).1] : 0 ≤ coin P)]

private theorem survival_positive (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    0 < noiseLaw μ P.survivalEvent := by
  have hc : 0 < coin P := by linarith [(coin_bounds P).1]
  obtain ⟨a, hlo, ha⟩ := exists_between (show (1 / 2) / coin P < 1 from
    (div_lt_iff₀ hc).2 (by simpa only [one_mul] using (coin_bounds P).1))
  have hapos : 0 < a := (div_pos (by norm_num) hc).trans hlo
  let A : I := ⟨a, hapos.le, ha.le⟩
  let G : Set CellNoise := Ioc 0 A ×ˢ (Iio (coinPoint P) ×ˢ univ)
  have hG : MeasurableSet G := measurableSet_Ioc.prod (measurableSet_Iio.prod .univ)
  have hprob : (vertexLaw μ).real G = a * coin P := by
    simp [G, vertexLaw, Measure.real, A, coinPoint, ENNReal.toReal_ofReal hapos.le,
      ENNReal.toReal_ofReal hc.le]
  have hgen := positive_infinite_gen (vertexLaw μ) hG (hprob ▸ (div_lt_iff₀ hc).1 hlo)
  apply hgen.trans_le
  apply measure_mono
  intro ω hω
  rw [survival_iff]
  let δ := -Real.log a / rate P
  have hδ : 0 < δ := div_pos (neg_pos.2 (Real.log_neg hapos ha)) (rate_pos P)
  have bound (p : List Bool) (h : pathOK G ω p) : born P ω p ∧ p.length * δ ≤ start P ω p := by
    induction p with
    | nil => simp [start, born, IsBorn, birthTime]
    | cons b p ih =>
      obtain ⟨hb, ht⟩ := ih h.1
      have hU : 0 < ((ω (0, p)).1 : ℝ) ∧ ((ω (0, p)).1 : ℝ) ≤ a := h.2.1
      have hl : δ ≤ lifetime P.divisionRate P.deathRate ω (0, p) :=
        div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hU.1 hU.2)) (rate_pos P).le
      refine ⟨⟨hb, h.2.2.1⟩, ?_⟩
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add ht hl
  intro n
  obtain ⟨m, hm⟩ := exists_nat_gt (n / δ)
  obtain ⟨p, hp, hb⟩ := mem_iInter.1 hω m
  obtain ⟨hborn, ht⟩ := bound p hb
  refine ⟨(0, p), hborn, ?_⟩
  rw [hp] at ht
  exact ((div_lt_iff₀ hδ).1 hm).trans_le (ht.trans (le_add_of_nonneg_right
    (lifetime_nonneg (rate_pos P) ω _)))

-- Normalization by the probability of non-extinction.
private theorem survives_unbounded (P : BirthDeathParams) (ω : Noise) :
    ω ∈ P.survivalEvent ↔ ∀ s : ℝ, ∃ p, born P ω p ∧ s < finish P ω (0, p) := by
  rw [survival_iff]
  constructor
  · intro h s
    obtain ⟨n, hn⟩ := exists_nat_ge s
    obtain ⟨⟨i, p⟩, hb, ht⟩ := h n
    have hf : i = 0 := Nat.lt_one_iff.mp (isBorn_lt hb)
    subst i
    exact ⟨p, hb, hn.trans_lt ht⟩
  · intro h n
    obtain ⟨p, h⟩ := h n
    exact ⟨(0, p), h⟩

private theorem survives_fork (P : BirthDeathParams) (ω : Noise) :
    ω ∈ P.survivalEvent ↔ ω rootCell ∈ dividesSet P ∧
      (child false ω ∈ P.survivalEvent ∨ child true ω ∈ P.survivalEvent) := by
  let L := finish P ω rootCell
  have step (b : Bool) (p : List Bool) :
      (born P ω (p ++ [b]) ↔ ω rootCell ∈ dividesSet P ∧ born P (child b ω) p) ∧
      finish P ω (0, p ++ [b]) = L + finish P (child b ω) (0, p) := by
    have hg := graft P ω [b] p
    refine ⟨hg.1.trans (and_congr ?_ Iff.rfl), ?_⟩
    · change (0 < (1 : ℕ) ∧ _) ↔ (True ∧ _ ∧ True)
      simp
      rfl
    · change start P ω (p ++ [b]) + _ = _
      rw [hg.2, add_assoc]
      rfl
  constructor
  · intro hs
    have H := (survives_unbounded P ω).1 hs
    constructor
    · obtain ⟨p, hb, he⟩ := H L
      induction p using List.reverseRecOn with
      | nil => exact (lt_irrefl _ he).elim
      | append_singleton p b _ => exact ((step b p).1.1 hb).1
    · by_contra hn
      simp only [not_or, survives_unbounded, not_forall, not_exists, not_and, not_lt] at hn
      obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hn
      obtain ⟨p, hp, he⟩ := H (L + max 0 (max s t))
      induction p using List.reverseRecOn with
      | nil => change _ < L at he; linarith [le_max_left (0 : ℝ) (max s t)]
      | append_singleton p b _ =>
        rw [(step b p).2] at he
        have h := ((step b p).1.1 hp).2
        cases b
        · linarith [hs p h, le_max_right (0 : ℝ) (max s t), le_max_left s t]
        · linarith [ht p h, le_max_right (0 : ℝ) (max s t), le_max_right s t]
  · rintro ⟨hd, h⟩
    apply (survives_unbounded P ω).2
    intro t
    have aux (b : Bool) (hb : child b ω ∈ P.survivalEvent) :
        ∃ p, born P ω p ∧ t < finish P ω (0, p) := by
      obtain ⟨p, hp, he⟩ := (survives_unbounded ..).1 hb (t - L)
      exact ⟨p ++ [b], (step b p).1.2 ⟨hd, hp⟩, by rw [(step b p).2]; linarith⟩
    exact h.elim (aux false) (aux true)

private theorem survival_exact (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    noiseLaw μ P.survivalEvent = ENNReal.ofReal P.survivalProb := by
  have h := fork_probability (vertexLaw μ) (MeasurableSet.univ.prod (measurableSet_Iio.prod .univ))
    (measurable_survival P) (survives_fork P)
  change (noiseLaw μ).real P.survivalEvent = (vertexLaw μ).real (dividesSet P) * _ at h
  rw [prob_divides] at h
  let s := (noiseLaw μ).real P.survivalEvent
  change s = coin P * (1 - (1 - s) ^ 2) at h
  have hp : 0 < s := ENNReal.toReal_pos (survival_positive P μ).ne' (measure_ne_top _ _)
  have hs : coin P * s = 2 * coin P - 1 := by
    apply (mul_left_cancel₀ hp.ne' : s * _ = s * _ → _)
    linarith only [show s - (2 * coin P * s - coin P * s ^ 2) = 0 by linarith only [h]]
  have hrate := (rate_pos P).ne'
  have hdiv := P.divisionRate_pos.ne'
  have he : s = P.survivalProb := by
    unfold coin at hs
    field_simp [hrate] at hs
    dsimp [BirthDeathParams.survivalProb, BirthDeathParams.extinctionProb]
    field_simp
    linarith only [hs]
  exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans (congrArg ENNReal.ofReal he)

-- First-event equation for skeleton clones.
open scoped Classical in
private theorem encard_split (s : Set (List Bool)) :
    s.encard = (if [] ∈ s then 1 else 0) + {p | p ++ [false] ∈ s}.encard +
      {p | p ++ [true] ∈ s}.encard := by
  let B (b : Bool) : Set (List Bool) := (fun p ↦ p ++ [b]) '' {p | p ++ [b] ∈ s}
  let O : Set (List Bool) := if [] ∈ s then {[]} else ∅
  have hO : O.encard = (if [] ∈ s then 1 else 0) := by by_cases h : [] ∈ s <;> simp [O, h]
  have hB (b : Bool) : (B b).encard = {p | p ++ [b] ∈ s}.encard :=
    (show Function.Injective (fun p : List Bool ↦ p ++ [b]) from fun _ _ e ↦
      List.append_cancel_right e).encard_image _
  have ho (p : List Bool) : p ∈ O ↔ p = [] ∧ [] ∈ s := by by_cases h : [] ∈ s <;> simp [O, h]
  have he : s = O ∪ B false ∪ B true := by
    ext p
    induction p using List.reverseRecOn with
    | nil => simp [B, ho]
    | append_singleton p b _ =>
      constructor
      · intro h
        cases b with
        | false => exact Or.inl (Or.inr ⟨p, h, rfl⟩)
        | true => exact Or.inr ⟨p, h, rfl⟩
      · rintro ((h | ⟨q, hq, he⟩) | ⟨q, hq, he⟩)
        · simp [ho] at h
        · exact he ▸ hq
        · exact he ▸ hq
  have d (b : Bool) : Disjoint O (B b) := by
    rw [Set.disjoint_left]
    rintro _ ho' ⟨q, _, rfl⟩
    simp [ho] at ho'
  have dd : Disjoint (B false) (B true) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, _, rfl⟩ ⟨q, _, h⟩
    simpa using congrArg List.getLast? h
  rw [he, Set.encard_union_eq (disjoint_union_left.2 ⟨d true, dd⟩), Set.encard_union_eq (d false),
    hO, hB, hB, ← he]

private theorem negative_width (P : BirthDeathParams) (ω : Noise) {t : ℝ} (ht : t < 0) :
    rootWidth P ω t = 0 := by
  rw [rootWidth, rootCell, width_paths, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro p h
  exact ht.not_ge ((birthTime_nonneg (rate_pos P) ω 0 (p ++ [])).trans h.1.1.2)

open scoped Classical in
private theorem root_split (P : BirthDeathParams) (ω : Noise) {t : ℝ} (ht : 0 ≤ t) :
    rootWidth P ω t = if t < finish P ω rootCell then (if ω ∈ P.survivalEvent then 1 else 0)
      else if ω rootCell ∈ dividesSet P then
        rootWidth P (child false ω) (t - finish P ω rootCell) +
        rootWidth P (child true ω) (t - finish P ω rootCell) else 0 := by
  have hroot : P.IsSkeleton ω t rootCell ↔ t < finish P ω rootCell ∧ ω ∈ P.survivalEvent := by
    rw [skeleton_iff, survival_iff]
    have hend : enduring P ω rootCell ↔ ∀ n : ℕ, ∃ c : Cell,
        IsBorn 1 P.divisionRate P.deathRate ω c.1 c.2 ∧ n < finish P ω c := by
      rw [← survival_iff, survives_unbounded]
      simp only [enduring, List.append_nil]
      exact ⟨fun h t ↦ by obtain ⟨n, hn⟩ := exists_nat_ge t; obtain ⟨p, hb, he⟩ := h n;
                          exact ⟨p, hb, hn.trans_lt he⟩, fun h n ↦ h n⟩
    rw [hend]
    exact and_congr_left fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Nat.zero_lt_one, ht⟩, h⟩⟩
  have hh := encard_split {p | P.IsSkeleton ω t (0, p)}
  have hwidth (b : Bool) : {p | P.IsSkeleton ω t (0, p ++ [b])}.encard =
      if ω rootCell ∈ dividesSet P then rootWidth P (child b ω)
        (t - finish P ω rootCell) else 0 := by
    rw [← width_paths, width_graft]
    have hg : born P ω [b] ↔ ω rootCell ∈ dividesSet P := by
      change (0 < (1 : ℕ) ∧ _) ↔ (True ∧ _ ∧ True)
      simp
      rfl
    simp only [hg]
    rfl
  change _ = (if P.IsSkeleton ω t rootCell then 1 else 0) + _ + _ at hh
  simp only [Set.mem_ofPred_eq] at hh
  rw [hwidth, hwidth, hroot] at hh
  have he : rootWidth P ω t = {p | P.IsSkeleton ω t (0, p)}.encard := by
    simpa [rootWidth, rootCell] using width_paths P ω t []
  rw [he, hh]
  by_cases hl : t < finish P ω rootCell
  · simp [hl, negative_width _ _ (sub_neg.2 hl)]
  · by_cases hd : ω rootCell ∈ dividesSet P <;> simp [hl, hd]

private noncomputable abbrev clock (P : BirthDeathParams) (u : I) := -Real.log (u : ℝ) / rate P

private theorem first_clock (P : BirthDeathParams) :
    MeasurePreserving (clock P) volume (expMeasure (rate P)) :=
  (hasLaw_negLog (rate_pos P)).measurePreserving (measurable_negLog _)

private abbrev After := (I × ℕ) × Noise × Noise
private noncomputable abbrev afterLaw (μ : Measure ℕ) :=
  ((volume : Measure I).prod μ).prod ((noiseLaw μ).prod (noiseLaw μ))
private abbrev after (ω : Noise) : After := ((ω rootCell).2, child false ω, child true ω)

-- Identify the joint law of the first-event clock and the independent daughter subtrees.
private theorem first_event_law (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun ω : Noise ↦ (clock P (ω rootCell).1, after ω))
      (noiseLaw μ) ((expMeasure (rate P)).prod (afterLaw μ)) := by
  have h := (measurePreserving_prodAssoc (volume : Measure I) ((volume : Measure I).prod μ)
    ((noiseLaw μ).prod (noiseLaw μ))).comp (fork_law (vertexLaw μ))
  exact ((first_clock P).prod (MeasurePreserving.id _)).comp h

private theorem sum_eq_nat (a b : ℕ∞) (j : ℕ) :
    a + b = j ↔ ∃ k ≤ j, a = k ∧ b = ((j - k : ℕ) : ℕ∞) := by
  constructor
  · intro h
    have hn : a + b ≠ ⊤ := h ▸ ENat.natCast_ne_top j
    have hf := not_or.mp (mt ENat.add_eq_top.mpr hn)
    lift a to ℕ using hf.1
    lift b to ℕ using hf.2
    have hab : a + b = j := by exact_mod_cast h
    exact ⟨a, by omega, rfl, by exact_mod_cast (show b = j - a by omega)⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    exact_mod_cast (show k + (j - k) = j by omega)

private theorem sum_clone_mass (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (s : ℝ) (j : ℕ) :
    ((noiseLaw μ).prod (noiseLaw μ)) {x : Noise × Noise | rootWidth P x.1 s + rootWidth P x.2 s =
      j} =
        ∑ k ∈ Finset.range (j + 1), cloneMass P μ k s * cloneMass P μ (j - k) s := by
  let B (k : ℕ) : Set Noise := {ω | rootWidth P ω s = k}
  have m (k : ℕ) : MeasurableSet (B k) := ((measurable_width P s rootCell).eq_const _).setOf
  have he : {x : Noise × Noise | rootWidth P x.1 s + rootWidth P x.2 s = j} =
      ⋃ k ∈ Finset.range (j + 1), B k ×ˢ B (j - k) := by
    ext x
    simp only [mem_ofPred_eq, sum_eq_nat, mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, mem_prod, B]
    aesop
  have hd : Set.PairwiseDisjoint (↑(Finset.range (j + 1))) (fun k ↦ B k ×ˢ B (j - k)) := by
    intro k _ l _ h
    apply Set.disjoint_left.2
    intro x hk hl
    exact h (Nat.cast_injective (R := ℕ∞) (hk.1.symm.trans hl.1))
  rw [he, measure_biUnion_finset hd (fun k _ ↦ (m k).prod (m _))]
  simp [Measure.prod_prod, B, cloneMass]

private noncomputable def viable (P : BirthDeathParams) : Set After :=
  (Iio (coinPoint P) ×ˢ univ) ×ˢ (P.survivalEventᶜ ×ˢ P.survivalEventᶜ)ᶜ
private theorem viable_after (P : BirthDeathParams) (ω : Noise) :
    after ω ∈ viable P ↔ ω ∈ P.survivalEvent := by
  rw [survives_fork]
  simp [after, viable, dividesSet]
  tauto
private theorem mass_viable (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    afterLaw μ (viable P) = ENNReal.ofReal P.survivalProb := by
  let B := (viable P)
  have mB : MeasurableSet B := (measurableSet_Iio.prod .univ).prod
    ((measurable_survival P).compl.prod (measurable_survival P).compl).compl
  have h := (first_event_law P μ).measure_preimage (MeasurableSet.univ.prod mB).nullMeasurableSet
  have e : (fun ω : Noise ↦ (clock P (ω rootCell).1, after ω)) ⁻¹' (univ ×ˢ B) =
    P.survivalEvent := by
    ext ω
    simpa [B] using viable_after P ω
  have := isProbabilityMeasure_expMeasure (rate_pos P)
  rwa [e, Measure.prod_prod, measure_univ, one_mul, survival_exact, eq_comm] at h

private noncomputable abbrev fq (P : BirthDeathParams) := ENNReal.ofReal P.survivalProb
private noncomputable abbrev fb (P : BirthDeathParams) := ENNReal.ofReal (coin P)
private noncomputable def D (P : BirthDeathParams) : Set (I × ℕ) := Iio (coinPoint P) ×ˢ univ
private theorem mD (P : BirthDeathParams) : MeasurableSet (D P) := measurableSet_Iio.prod .univ
private theorem mV (P : BirthDeathParams) : MeasurableSet (viable P) := (mD P).prod
  ((measurable_survival P).compl.prod (measurable_survival P).compl).compl

open scoped Classical in
private noncomputable def observed (P : BirthDeathParams) (t : ℝ) (x : ℝ × After) : ℕ∞ :=
  if t < x.1 then (if x.2 ∈ viable P then 1 else 0) else
    if x.2.1 ∈ D P then rootWidth P x.2.2.1 (t - x.1) + rootWidth P x.2.2.2 (t - x.1) else 0

private theorem meas_observed (P : BirthDeathParams) (t : ℝ) : Measurable (observed P t) := by
  unfold observed
  apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
  · exact Measurable.ite (measurable_snd (mV P)) measurable_const measurable_const
  · apply Measurable.ite ((measurable_fst.comp measurable_snd) (mD P)) _ measurable_const
    exact ((joint_width P rootCell).comp (show Measurable (fun x : ℝ × After ↦
      (t - x.1, x.2.2.1)) by fun_prop)).add
      ((joint_width P rootCell).comp (show Measurable (fun x : ℝ × After ↦
        (t - x.1, x.2.2.2)) by fun_prop))

private theorem measured_observation (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) (j : ℕ) : cloneMass P μ j t =
    ∫⁻ l, afterLaw μ {w | observed P t (l, w) = j} ∂expMeasure (rate P) := by
  have he : {ω | rootWidth P ω t = j} = (fun ω : Noise ↦ (clock P (ω rootCell).1, after ω)) ⁻¹'
      {x | observed P t x = j} := by
    ext ω
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, root_split P ω ht]
    have hl : finish P ω rootCell = clock P (ω rootCell).1 := zero_add _
    have hd : ω rootCell ∈ dividesSet P ↔ (after ω).1 ∈ D P := ⟨And.right, fun h ↦ ⟨trivial, h⟩⟩
    simp only [observed, hl]
    have hv := viable_after P ω
    split_ifs <;> simp_all [after]
  change noiseLaw μ _ = _
  rw [he, (first_event_law P μ).measure_preimage ((meas_observed P t).eq_const
    _).setOf.nullMeasurableSet,
    Measure.prod_apply ((meas_observed P t).eq_const _).setOf]
  rfl

private noncomputable def initialMass (P : BirthDeathParams) (j : ℕ) :=
  if j = 0 then 1 - fq P else if j = 1 then fq P else 0

private theorem before_split (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {l t : ℝ} (ht : t < l) (j : ℕ) : afterLaw μ {w | observed P t (l, w) = j} =
      initialMass P j := by
  classical
  have e0 : {w | observed P t (l, w) = (0 : ℕ)} = (viable P)ᶜ := by
    ext w; by_cases h : w ∈ viable P <;> simp [observed, ht, h]
  have e1 : {w | observed P t (l, w) = (1 : ℕ)} = viable P := by
    ext w; by_cases h : w ∈ viable P <;> simp [observed, ht, h]
  rcases j with _ | _ | j
  · rw [e0, measure_compl (mV P) (measure_ne_top _ _), measure_univ, mass_viable]; rfl
  · rw [e1, mass_viable]; rfl
  · have e : {w | observed P t (l, w) = ((j + 2 : ℕ) : ℕ∞)} = ∅ := by
      have h1 : (1 : ℕ∞) ≠ ((j + 2 : ℕ) : ℕ∞) := by exact_mod_cast (show 1 ≠ j + 2 by omega)
      have h0 : (0 : ℕ∞) ≠ ((j + 2 : ℕ) : ℕ∞) := by exact_mod_cast (show 0 ≠ j + 2 by omega)
      ext w; by_cases h : w ∈ viable P <;> simp only [mem_ofPred_eq, observed, ite_eq_left ht,
        h, ↓reduceIte, h1, h0, notMem_empty]
    rw [e, measure_empty]; rfl

private noncomputable def convMass (P : BirthDeathParams) (μ : Measure ℕ) (j : ℕ) (s : ℝ) :=
  ∑ k ∈ Finset.range (j + 1), cloneMass P μ k s * cloneMass P μ (j - k) s

private theorem after_split (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {l t : ℝ} (ht : l ≤ t) (j : ℕ) : afterLaw μ {w | observed P t (l, w) = j} =
      fb P * convMass P μ j (t - l) + (if j = 0 then 1 - fb P else 0) := by
  classical
  let S : Set (Noise × Noise) := {x | rootWidth P x.1 (t - l) + rootWidth P x.2 (t - l) = j}
  have mc : ((noiseLaw μ).prod (noiseLaw μ)) S = convMass P μ j (t - l) := sum_clone_mass ..
  have md : ((volume : Measure I).prod μ) (D P) = fb P := by simp [D, coinPoint, fb]
  by_cases hj : j = 0
  · have he : {w | observed P t (l, w) = j} = (D P ×ˢ S) ∪ ((D P)ᶜ ×ˢ univ) := by
      ext w
      by_cases hd : w.1 ∈ D P <;> simp [observed, not_lt.2 ht, hd, S, hj]
    have dis : Disjoint (D P ×ˢ S) ((D P)ᶜ ×ˢ univ) :=
      Set.disjoint_left.2 fun _ h h' ↦ h'.1 h.1
    rw [he, measure_union dis ((mD P).compl.prod .univ), ite_eq_left hj,
      afterLaw, Measure.prod_prod, Measure.prod_prod, md, mc, measure_univ, mul_one,
      measure_compl (mD P) (measure_ne_top _ _), measure_univ, md]
  · have hj' : (0 : ℕ∞) ≠ (j : ℕ∞) := by exact_mod_cast (show 0 ≠ j by omega)
    have he : {w | observed P t (l, w) = j} = (D P ×ˢ S) := by
      ext w
      by_cases hd : w.1 ∈ D P <;> simp [observed, not_lt.2 ht, hd, hj', S]
    rw [he, afterLaw, Measure.prod_prod, md, mc, ite_eq_right hj, add_zero]

private noncomputable abbrev gm (P : BirthDeathParams) (μ : Measure ℕ) (j : ℕ) (t : ℝ) :=
  (cloneMass P μ j t).toReal
private theorem gm_meas (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] (j : ℕ) :
    Measurable (gm P μ j) :=
  (measurable_measure_prodMk_left (ν := noiseLaw μ) ((joint_width P rootCell).eq_const
    (j : ℕ∞)).setOf).ennreal_toReal
private theorem gm_bounds (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (j : ℕ) (t : ℝ) : gm P μ j t ∈ Icc (0 : ℝ) 1 := ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
private theorem mem_coin (P : BirthDeathParams) : coin P ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [(coin_bounds P).1], (coin_bounds P).2⟩
private theorem real_fb (P : BirthDeathParams) : (fb P).toReal = coin P :=
  ENNReal.toReal_ofReal (mem_coin P).1
private theorem real_fq (P : BirthDeathParams) : (fq P).toReal = P.survivalProb :=
  ENNReal.toReal_ofReal P.survivalProb_mem_Ioc.1.le
private theorem closed_zero (P : BirthDeathParams) : coin P * P.extinctionProb ^ 2 + (1 - coin P) =
    P.extinctionProb := by
  have h := (rate_pos P).ne'
  have h' := P.divisionRate_pos.ne'
  dsimp [coin, BirthDeathParams.extinctionProb, rate] at *
  field_simp
  ring

private theorem scalar_zero (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) : gm P μ 0 t = ∫ l, (if t < l then P.extinctionProb else
      coin P * (gm P μ 0 (t - l)) ^ 2 + (1 - coin P)) ∂expMeasure (rate P) := by
  let m := fun l : ℝ ↦ afterLaw μ {w | observed P t (l, w) = (0 : ℕ)}
  have mm : Measurable m := measurable_measure_prodMk_left ((meas_observed P t).eq_const
    (0 : ℕ∞)).setOf
  rw [gm, measured_observation P μ ht, ← integral_toReal (f := m) mm.aemeasurable (by simp [m])]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro l
  by_cases h : t < l
  · simp only [m, before_split P μ h 0, initialMass, ↓reduceIte, ite_eq_left h]
    rw [ENNReal.toReal_sub_of_le (by exact ENNReal.ofReal_le_one.mpr P.survivalProb_mem_Ioc.2)
      (by simp),
      ENNReal.toReal_one, real_fq]
    simp [BirthDeathParams.survivalProb]
  · have hc : convMass P μ 0 (t - l) = cloneMass P μ 0 (t - l) * cloneMass P μ 0 (t - l) := by
      simp [convMass]
    have hf : cloneMass P μ 0 (t - l) ≠ ⊤ := measure_ne_top _ _
    simp only [m, after_split P μ (le_of_not_gt h) 0, ↓reduceIte, ite_eq_right h, hc]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hf hf))
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
      ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr (mem_coin P).2) (by simp)]
    simp [ENNReal.toReal_mul, real_fb, gm, pow_two]

open scoped Classical in
-- Uniqueness of the clone probabilities on finite time intervals.
private theorem vanish_on_window (P : BirthDeathParams) (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (hf : ∀ t, |f t| ≤ 1) (hi : ∀ t, 0 ≤ t → f t = ∫ l, K t l ∂expMeasure (rate P))
    (hk : ∀ t l, 0 ≤ t → 0 ≤ l → |K t l| ≤ if l ≤ t then |f (t - l)| else 0)
    {T : ℝ} (hT : 0 ≤ T) : f T = 0 := by
  have hp := isProbabilityMeasure_expMeasure (rate_pos P)
  let S := (fun t ↦ |f t|) '' Icc 0 T
  have ne : S.Nonempty := ⟨_, 0, ⟨le_rfl, hT⟩, rfl⟩
  have bd : BddAbove S := ⟨1, fun _ ⟨t, _, h⟩ ↦ h ▸ hf t⟩
  have point {t : ℝ} (ht : t ∈ Icc 0 T) : |f t| ≤ sSup S := le_csSup bd ⟨t, ht, rfl⟩
  have nm : 0 ≤ sSup S := (abs_nonneg _).trans (point ⟨hT, le_rfl⟩)
  have aeL : ∀ᵐ l ∂expMeasure (rate P), 0 ≤ l := by
    rw [← (first_clock P).map_eq, ae_map_iff (first_clock P).aemeasurable (by measurability)]
    exact Filter.Eventually.of_forall fun u ↦ div_nonneg (neg_nonneg.2
      (Real.log_nonpos u.2.1 u.2.2))
      (rate_pos P).le
  have H : sSup S ≤ (expMeasure (rate P)).real (Iic T) * sSup S := by
    refine csSup_le ne ?_
    rintro _ ⟨t, ht, rfl⟩
    change |f t| ≤ _
    rw [hi t ht.1]
    refine abs_integral_le_integral_abs.trans ?_
    rw [← smul_eq_mul, ← integral_indicator_const _ measurableSet_Iic]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((integrable_const _).indicator measurableSet_Iic)
    filter_upwards [aeL] with l hl
    apply (hk t l ht.1 hl).trans
    by_cases h : l ≤ t
    · rw [ite_eq_left h, Set.indicator_of_mem (show l ∈ Iic T from h.trans ht.2)]
      exact point ⟨sub_nonneg.2 h, (sub_le_self _ hl).trans ht.2⟩
    · rw [ite_eq_right h]; exact Set.indicator_nonneg (fun _ _ ↦ nm) _
  have hr : (expMeasure (rate P)).real (Iic T) < 1 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq (rate_pos P), ite_eq_left hT]
    linarith [Real.exp_pos (-(rate P * T))]
  exact abs_nonpos_iff.1 ((point ⟨hT, le_rfl⟩).trans (by nlinarith))

private theorem zero_mass (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 ≤ T) : gm P μ 0 T = P.extinctionProb := by
  let p := P.extinctionProb
  let g := gm P μ 0
  let a := coin P
  have hb := mem_coin P
  have hp := P.extinctionProb_mem_Ico
  have mkp : a * (1 + p) = 1 := by
    dsimp [a, p, coin, BirthDeathParams.extinctionProb]
    have hr := (rate_pos P).ne'
    have hb' := P.divisionRate_pos.ne'
    field_simp
  have prod_le (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |a * (x + p)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hb.1 (add_nonneg hx.1 hp.1)), ← mkp]
    exact mul_le_mul_of_nonneg_left (by linarith only [hx.2] : x + p ≤ 1 + p) hb.1
  let K := fun t l : ℝ ↦ if t < l then 0 else a * (g (t - l) + p) * (g (t - l) - p)
  have hi (t : ℝ) (ht : 0 ≤ t) : g t - p = ∫ l, K t l ∂expMeasure (rate P) := by
    have := isProbabilityMeasure_expMeasure (rate_pos P)
    let H := fun l : ℝ ↦ if t < l then p else a * (g (t - l)) ^ 2 + (1 - a)
    have hm : Measurable H := Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const ((measurable_const.mul (((gm_meas P μ 0).comp
        (measurable_const.sub measurable_id)).pow_const 2)).add_const _)
    have hn (l : ℝ) : ‖H l‖ ≤ 1 := by
      have hx := gm_bounds P μ 0 (t - l)
      dsimp only [H]
      split_ifs
      · simpa [p, Real.norm_eq_abs, abs_of_nonneg hp.1] using hp.2.le
      · rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg hb.1
        (sq_nonneg _)) (sub_nonneg.2 hb.2))]
        have h : (g (t - l)) ^ 2 ≤ 1 :=
          (sq_le_one_iff_abs_le_one _).2 (by rw [abs_of_nonneg hx.1]; exact hx.2)
        linarith only [mul_le_mul_of_nonneg_left h hb.1]
    rw [show g t = ∫ l, H l ∂expMeasure (rate P) from scalar_zero P μ ht,
      show p = ∫ _ : ℝ, p ∂expMeasure (rate P) by simp,
        ← integral_sub (Integrable.of_bound hm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall hn)) (integrable_const _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun l ↦ ?_)
    dsimp [H, K]
    split_ifs
    · ring
    · have h : a * p ^ 2 + (1 - a) = p := closed_zero P
      linarith only [h]
  apply sub_eq_zero.1
  exact vanish_on_window P (fun t ↦ g t - p) K (fun t ↦ by
    have h := gm_bounds P μ 0 t
    rw [abs_le]; constructor <;> dsimp [p, g] at * <;> linarith [hp.1, hp.2, h.1, h.2]) hi
    (fun t l _ _ ↦ by
      dsimp only [K]; by_cases h : l ≤ t
      · rw [ite_eq_left h, ite_eq_right (not_lt.2 h), abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (prod_le _ (gm_bounds P μ 0 _))
      · simp [h, lt_of_not_ge h]) hT

private noncomputable abbrev decay (P : BirthDeathParams) (s : ℝ) :=
    Real.exp (-(P.netGrowthRate * s))
private noncomputable def geomMass (P : BirthDeathParams) : ℕ → ℝ → ℝ
  | 0, _ => P.extinctionProb
  | n + 1, s => P.survivalProb * decay P s * (1 - decay P s) ^ n

private theorem conv_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), f i * f (n + 1 - i) =
      2 * f 0 * f (n + 1) + ∑ i ∈ Finset.range n, f (i + 1) * f (n - i) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [tsub_zero, Nat.add_sub_add_right, tsub_self]
  ring

private theorem geom_convolution (P : BirthDeathParams) (n : ℕ) (s : ℝ) :
    (∑ i ∈ Finset.range (n + 2), geomMass P i s * geomMass P (n + 1 - i) s) =
      2 * P.extinctionProb * geomMass P (n + 1) s +
        n * (P.survivalProb * decay P s) ^ 2 * (1 - decay P s) ^ (n - 1) := by
  rw [conv_succ (fun i ↦ geomMass P i s)]
  congr 1
  calc ∑ i ∈ Finset.range n, geomMass P (i + 1) s * geomMass P (n - i) s =
        ∑ _i ∈ Finset.range n, (P.survivalProb * decay P s) ^ 2 * (1 - decay P s) ^ (n - 1) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have h := Finset.mem_range.1 hi
          have he : n - i = (n - i - 1) + 1 := by omega
          rw [he, geomMass, geomMass, show n - 1 = i + (n - i - 1) by omega, pow_add]
          ring
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem geom_ode (P : BirthDeathParams) (j : ℕ) (s : ℝ) :
    HasDerivAt (geomMass P j)
      (P.divisionRate * (∑ k ∈ Finset.range (j + 1), geomMass P k s * geomMass P (j - k) s) +
        (if j = 0 then P.deathRate else 0) - rate P * geomMass P j s) s := by
  have hp : P.divisionRate * P.extinctionProb = P.deathRate := by
    unfold BirthDeathParams.extinctionProb
    exact mul_div_cancel₀ _ P.divisionRate_pos.ne'
  have hq : P.divisionRate * P.survivalProb = P.netGrowthRate := by
    rw [P.survivalProb_eq, mul_div_cancel₀ _ P.divisionRate_pos.ne']
  cases j with
  | zero =>
    convert hasDerivAt_const s P.extinctionProb using 1
    · rfl
    · simp only [geomMass, zero_add, Finset.sum_range_one, tsub_zero, ↓reduceIte]
      unfold rate
      linear_combination P.extinctionProb * hp - hp
  | succ n =>
    have h : HasDerivAt (decay P) (-P.netGrowthRate * decay P s) s := by
      change HasDerivAt (fun x : ℝ ↦ Real.exp (-(P.netGrowthRate * x))) _ s
      simpa [decay, mul_comm] using ((hasDerivAt_id s).const_mul P.netGrowthRate).neg.exp
    have hd := (h.const_mul P.survivalProb).mul ((h.const_sub 1).pow n)
    convert hd using 1
    · rfl
    · rw [geom_convolution P n s]
      simp only [geomMass, Nat.succ_ne_zero, ↓reduceIte, add_zero, Pi.pow_apply, mul_neg]
      unfold rate
      have hnet : P.netGrowthRate = P.divisionRate - P.deathRate := rfl
      linear_combination (2 * P.survivalProb * decay P s * (1 - decay P s) ^ n) * hp +
        (n * P.survivalProb * decay P s ^ 2 * (1 - decay P s) ^ (n - 1)) * hq +
        (P.survivalProb * decay P s * (1 - decay P s) ^ n) * hnet

private theorem exp_renewal_of_ode {r : ℝ} (hr : 0 < r) {f K : ℝ → ℝ}
    (hc : Continuous K) (hD : ∀ x, HasDerivAt f (r * (K x - f x)) x) {t : ℝ} (ht : 0 ≤ t) :
    f t = ∫ l, (if t < l then f 0 else K (t - l)) ∂expMeasure r := by
  have := isProbabilityMeasure_expMeasure hr
  have ha : ∀ᵐ l ∂expMeasure r, 0 ≤ l := by
    rw [ae_iff]
    simpa only [not_le, ← Set.Iio_def] using (show expMeasure r (Iio 0) = 0 by
      change (volume.withDensity (exponentialPDF r)) (Iio 0) = 0
      rw [MeasureTheory.withDensity_apply _ measurableSet_Iio]
      exact lintegral_exponentialPDF_of_nonpos le_rfl)
  have hint : IntegrableOn (fun l ↦ K (t - l)) (Ioi t)ᶜ (expMeasure r) := by
    rw [compl_Ioi]
    have he : Iic t =ᵐ[expMeasure r] Icc 0 t := ha.mono fun l hl ↦ by simp [hl]
    exact (((hc.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      (μ := expMeasure r) isCompact_Icc)).congr_set_ae he
  change f t = ∫ l, (Ioi t).piecewise (fun _ ↦ f 0) (fun l ↦ K (t - l)) l ∂expMeasure r
  rw [integral_piecewise measurableSet_Ioi (integrableOn_const (measure_ne_top _ _)) hint,
    compl_Ioi, setIntegral_const, smul_eq_mul, ← compl_Iic, measureReal_compl measurableSet_Iic,
    probReal_univ, ← cdf_eq_real, cdf_expMeasure_eq hr, ite_eq_left ht, sub_sub_cancel,
    ← integral_indicator measurableSet_Iic, integral_expMeasure_eq_setIntegral hr]
  have hind : (fun l ↦ r * Real.exp (-(r * l)) * (Iic t).indicator (fun l ↦ K (t - l)) l) =
      (Iic t).indicator (fun l ↦ r * Real.exp (-(r * l)) * K (t - l)) := by
    funext l; by_cases h : l ∈ Iic t <;> simp [h]
  rw [hind, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le ht]
  let F := fun x ↦ -Real.exp (-(r * x)) * f (t - x)
  have hd (x : ℝ) : HasDerivAt F (r * Real.exp (-(r * x)) * K (t - x)) x := by
    convert ((((hasDerivAt_id x).const_mul r).neg.exp.neg).mul
      ((hD (t - x)).comp x ((hasDerivAt_id x).const_sub t))) using 1
    · rfl
    · dsimp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((show Continuous (fun x ↦ r * Real.exp (-(r * x)) * K
      (t - x)) by fun_prop).intervalIntegrable ..)]
  simp [F]

private noncomputable abbrev rConv (f : ℕ → ℝ → ℝ) (j : ℕ) (s : ℝ) :=
  ∑ i ∈ Finset.range (j + 1), f i s * f (j - i) s
private theorem geom_bounds (P : BirthDeathParams) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    geomMass P j s ∈ Icc (0 : ℝ) 1 := by
  have e0 : 0 < decay P s := Real.exp_pos _
  have e1 : decay P s ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2
    (mul_nonneg P.netGrowthRate_pos.le hs))
  cases j with
  | zero => exact ⟨P.extinctionProb_mem_Ico.1, P.extinctionProb_mem_Ico.2.le⟩
  | succ n =>
    change _ ≤ P.survivalProb * decay P s * (1 - decay P s) ^ n ∧ _
    exact ⟨mul_nonneg (mul_nonneg P.survivalProb_mem_Ioc.1.le e0.le) (pow_nonneg (by linarith) _),
      (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.2 e1) _)
        ((mul_le_of_le_one_left e0.le P.survivalProb_mem_Ioc.2).trans e1)).trans
        (pow_le_one₀ (by linarith) (by linarith))⟩
private theorem continuous_geom (P : BirthDeathParams) (j : ℕ) : Continuous (geomMass P j) :=
  continuous_iff_continuousAt.2 fun s ↦ (geom_ode P j s).continuousAt

private noncomputable def posK (P : BirthDeathParams) (f : ℕ → ℝ → ℝ) (n : ℕ) (t l : ℝ) :=
  if t < l then geomMass P (n + 1) 0 else coin P * rConv f (n + 1) (t - l)
private theorem posK_integrable (P : BirthDeathParams) (f : ℕ → ℝ → ℝ) (m : ∀ j, Measurable (f j))
    (b : ∀ j s, 0 ≤ s → f j s ∈ Icc (0 : ℝ) 1) (n : ℕ) (t : ℝ) :
    Integrable (posK P f n t) (expMeasure (rate P)) := by
  have := isProbabilityMeasure_expMeasure (rate_pos P)
  have hconv : Measurable (fun l ↦ rConv f (n + 1) (t - l)) := Finset.measurable_sum _ fun i _ ↦
    ((m i).comp (measurable_const.sub measurable_id)).mul ((m _).comp
      (measurable_const.sub measurable_id))
  apply Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const (measurable_const.mul hconv)).aestronglyMeasurable ((n : ℝ) + 2)
  refine Filter.Eventually.of_forall fun l ↦ ?_
  change ‖posK P f n t l‖ ≤ _
  by_cases hl : t < l
  · rw [posK, ite_eq_left hl, Real.norm_eq_abs, abs_of_nonneg (geom_bounds P (n + 1) le_rfl).1]
    linarith [(geom_bounds P (n + 1) le_rfl).2, Nat.cast_nonneg (α := ℝ) n]
  · have h := fun i ↦ b i (t - l) (sub_nonneg.2 (le_of_not_gt hl))
    have hc : 0 ≤ rConv f (n + 1) (t - l) := Finset.sum_nonneg fun k _ ↦ mul_nonneg (h k).1 (h _).1
    rw [posK, ite_eq_right hl, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mem_coin P).1 hc)]
    apply (mul_le_of_le_one_left hc (mem_coin P).2).trans
    calc _ ≤ ∑ _i ∈ Finset.range (n + 2), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦
            (mul_le_of_le_one_left (h _).1 (h k).2).trans (h _).2
         _ = _ := by simp

private theorem geom_integral (P : BirthDeathParams) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    geomMass P (n + 1) t = ∫ l, posK P (geomMass P) n t l ∂expMeasure (rate P) := by
  apply exp_renewal_of_ode (rate_pos P) (K := fun s ↦ coin P * rConv (geomMass P) (n + 1) s) _ _ ht
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    (continuous_geom P i).mul (continuous_geom P _))
  · intro s
    convert geom_ode P (n + 1) s using 1
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
    rw [mul_sub, ← mul_assoc, show rate P * coin P =
      P.divisionRate from mul_div_cancel₀ _ (rate_pos P).ne']

private theorem real_conv (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (j : ℕ) (s : ℝ) :
    (convMass P μ j s).toReal = rConv (gm P μ) j s := by
  unfold convMass
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_mul

private theorem pos_integral (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    gm P μ (n + 1) t = ∫ l, posK P (gm P μ) n t l ∂expMeasure (rate P) := by
  let m := fun l : ℝ ↦ afterLaw μ {w | observed P t (l, w) = ((n + 1 : ℕ) : ℕ∞)}
  have mm : Measurable m := measurable_measure_prodMk_left ((meas_observed P t).eq_const _).setOf
  rw [gm, measured_observation P μ ht, ← integral_toReal (f := m) mm.aemeasurable (by simp [m])]
  apply integral_congr_ae (Filter.Eventually.of_forall fun l ↦ ?_)
  by_cases hl : t < l
  · dsimp only [m]; rw [before_split P μ hl, posK, ite_eq_left hl]
    cases n <;> simp [initialMass, geomMass, decay, real_fq]
  · dsimp only [m]; rw [after_split P μ (le_of_not_gt hl), posK, ite_eq_right hl]
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, ENNReal.toReal_mul, real_fb, real_conv]

private theorem founder_clone_law (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (j : ℕ) : ∀ t, 0 ≤ t → gm P μ j t = geomMass P j t := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro t ht
    cases j with
    | zero => exact zero_mass P μ ht
    | succ n =>
      let g := gm P μ
      let y := geomMass P
      let f := fun s : ℝ ↦ if 0 ≤ s then g (n + 1) s - y (n + 1) s else 0
      let K := fun s l : ℝ ↦ posK P g n s l - posK P y n s l
      have hf (s : ℝ) : |f s| ≤ 1 := by
        dsimp only [f]; split_ifs with hs
        · have h₁ := gm_bounds P μ (n + 1) s
          have h₂ := geom_bounds P (n + 1) hs
          rw [abs_le]; constructor <;> dsimp [g, y] at * <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
        · norm_num
      have hi (s : ℝ) (hs : 0 ≤ s) : f s = ∫ l, K s l ∂expMeasure (rate P) := by
        rw [integral_sub (posK_integrable P g (gm_meas P μ) (fun k v _ ↦ gm_bounds P μ k v) n s)
          (posK_integrable P y (fun k ↦ (continuous_geom P k).measurable) (fun k _ hv ↦
            geom_bounds P k hv) n s)]
        simp only [f, ite_eq_left hs, g, y, ← pos_integral P μ hs n, ← geom_integral P n hs]
      have hcoeff : 0 ≤ 2 * coin P * P.extinctionProb := by
        have := (mem_coin P).1; have := P.extinctionProb_mem_Ico.1; positivity
      have hle : 2 * coin P * P.extinctionProb ≤ 1 := by
        have he : P.divisionRate * P.extinctionProb = P.deathRate :=
          mul_div_cancel₀ _ P.divisionRate_pos.ne'
        rw [show 2 * coin P * P.extinctionProb = 2 * P.deathRate / rate P by
          unfold coin; rw [← he]; ring, div_le_one (rate_pos P)]
        dsimp [rate]; linarith [P.deathRate_lt_divisionRate]
      have hK (s l : ℝ) (hs : 0 ≤ s) (hl : 0 ≤ l) : |K s l| ≤ if l ≤ s then |f (s - l)| else 0 := by
        by_cases hls : l ≤ s
        · have hu : 0 ≤ s - l := sub_nonneg.2 hls
          have hmem : (∑ k ∈ Finset.range n, g (k + 1) (s - l) * g (n - k) (s - l)) =
              ∑ k ∈ Finset.range n, y (k + 1) (s - l) * y (n - k) (s - l) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have h := Finset.mem_range.1 hk
            exact congrArg₂ (· * ·) (ih _ (by omega) _ hu) (ih _ (by omega) _ hu)
          have h0 : g 0 (s - l) = P.extinctionProb := zero_mass P μ hu
          have hK' : K s l = (2 * coin P * P.extinctionProb) * f (s - l) := by
            dsimp only [K, posK, f]; rw [ite_eq_right (not_lt.2 hls),
              ite_eq_right (not_lt.2 hls), ite_eq_left hu,
              rConv, rConv, conv_succ (fun i ↦ g i (s - l)), conv_succ (fun i ↦
                y i (s - l)), hmem, h0]
            have hy0 : y 0 (s - l) = P.extinctionProb := rfl
            rw [hy0]; ring
          rw [ite_eq_left hls, hK', abs_mul, abs_of_nonneg hcoeff]
          exact mul_le_of_le_one_left (abs_nonneg _) hle
        · simp [K, posK, lt_of_not_ge hls, hls]
      have hv := vanish_on_window P f K hf hi hK ht
      exact sub_eq_zero.1 (by simpa only [f, ite_eq_left ht] using hv)

-- The expected contribution from each generation.
private noncomputable abbrev births (P : BirthDeathParams) (μ : Measure ℕ) (p : List Bool) :=
  ((noiseLaw μ).restrict {ω | born P ω p}).map (fun ω ↦ start P ω p)

private theorem birth_and_vertex (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p : List Bool) : MeasurePreserving (fun ω : Noise ↦ (birthData P p ω, ω (0, p))) (noiseLaw μ)
      (((noiseLaw μ).map (birthData P p)).prod (vertexLaw μ)) := by
  have ind : IndepFun (birthData P p) (fun ω : Noise ↦ ω (0, p)) (noiseLaw μ) :=
    (independent_future P μ p).comp measurable_id (measurable_pi_apply rootCell)
  refine ⟨(mbd ..).prodMk (measurable_pi_apply _), ?_⟩
  exact (ind.map_prod_eq_prod_map_map (mbd ..).aemeasurable
    (measurable_pi_apply _).aemeasurable).trans
    (congrArg _ (measurePreserving_eval_infinitePi (fun _ : Cell ↦ vertexLaw μ) (0, p)).map_eq)

private abbrev yes : Set (Prop × ℝ) := {x | x.1}
private theorem myes : MeasurableSet yes :=
    (measurable_fst (β := ℝ) (measurableSet_singleton True)) |>.congr (by ext; simp [yes])
private theorem birth_map (P : BirthDeathParams) (μ : Measure ℕ) (p : List Bool) :
    (((noiseLaw μ).map (birthData P p)).restrict yes).map Prod.snd = births P μ p := by
  have h : MeasurePreserving (birthData P p) (noiseLaw μ) ((noiseLaw μ).map (birthData P p)) :=
    ⟨mbd .., rfl⟩
  rw [← (h.restrict_preimage myes).map_eq, Measure.map_map measurable_snd (mbd P p)]
  rfl
private theorem weighted_clock (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ((vertexLaw μ).restrict (dividesSet P)).map (fun u ↦ clock P u.1) =
      fb P • expMeasure (rate P) := by
  change (((volume : Measure I).prod ((volume : Measure I).prod μ)).restrict (univ ×ˢ D P)).map
    (clock P ∘ Prod.fst) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.map_map (first_clock P).measurable measurable_fst,
    Measure.map_fst_prod, Measure.restrict_apply_univ,
      Measure.map_smul _ (first_clock P).aemeasurable,
    (first_clock P).map_eq]
  simp [D, coinPoint, fb]

private theorem births_step (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (b : Bool) (p : List Bool) : births P μ (b :: p) =
      births P μ p ∗ (fb P • expMeasure (rate P)) := by
  have h := (birth_and_vertex P μ p).restrict_preimage (myes.prod (MeasurableSet.univ.prod (mD P)))
  let A : Set Noise := {ω | born P ω (b :: p)}
  have he : (fun ω : Noise ↦ (birthData P p ω, ω (0, p))) ⁻¹' (yes ×ˢ (univ ×ˢ D P)) = A := by
    ext ω
    change (_ ∧ True ∧ _ ∧ True) ↔ born P ω p ∧ _
    simp only [mem_ofPred_eq, mem_Iio, and_true, true_and, and_congr_right_iff]
    exact fun _ ↦ Iff.rfl
  rw [he, ← Measure.prod_restrict] at h
  have hc : Measurable (fun u : CellNoise ↦ clock P u.1) :=
    (first_clock P).measurable.comp measurable_fst
  rw [← weighted_clock P μ, ← birth_map P μ p, Measure.conv,
    Measure.map_prod_map _ _ measurable_snd hc,
    Measure.map_map measurable_add (measurable_snd.prodMap hc),
      show dividesSet P = univ ×ˢ D P from rfl, ← h.map_eq,
    Measure.map_map (measurable_add.comp (measurable_snd.prodMap hc)) h.measurable]
  rfl

private theorem births_nil (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    births P μ [] = Measure.dirac 0 := by simp [births, born, start, IsBorn, birthTime]

private theorem births_erlang (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (p : List Bool) (h : p.length = n + 1) : births P μ p =
      fb P ^ (n + 1) • gammaMeasure (n + 1) (rate P) := by
  have := isProbabilityMeasure_expMeasure (rate_pos P)
  induction n generalizing p with
  | zero =>
    rcases p with _ | ⟨b, _ | ⟨v, q⟩⟩
    · simp at h
    · rw [births_step, births_nil, Measure.dirac_zero_conv]
      simp [expMeasure]
    · simp at h
  | succ n ih =>
    rcases p with _ | ⟨b, q⟩
    · simp at h
    have := isProbabilityMeasure_gammaMeasure (show 0 < (n : ℝ) + 1 by positivity) (rate_pos P)
    rw [births_step, ih q (by simpa using h), Measure.conv_smul_right, Measure.conv_smul_left,
      gammaMeasure_natCast_add_one_conv_expMeasure n (rate_pos P), smul_smul,
        pow_succ', Nat.cast_succ]
    congr 2 <;> ring

private theorem meas_mass (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] (j : ℕ) :
    Measurable (cloneMass P μ j) :=
  measurable_measure_prodMk_left ((joint_width P rootCell).eq_const (j : ℕ∞)).setOf

private theorem path_integral (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (t : ℝ) {j : ℕ} (hj : 1 ≤ j) (p : List Bool) : noiseLaw μ {ω | P.skeletonCloneSize ω t (0,
      p) = j} =
      ∫⁻ s, cloneMass P μ j (t - s) ∂births P μ p := by
  have hm : Measurable (fun s : ℝ ↦ cloneMass P μ j (t - s)) :=
    (meas_mass P μ j).comp (measurable_const.sub measurable_id)
  rw [one_path_probability P μ t hj, ← birth_map, lintegral_map hm measurable_snd,
    ← lintegral_indicator myes]
  rfl

private theorem depth_sum (F : List Bool → ℝ≥0∞) (G : ℕ → ℝ≥0∞) (hnil : F [] = 0)
    (h : ∀ n p, p.length = n + 1 → F p = G n) :
    ∑' p, F p = ∑' n : ℕ, (2 : ℝ≥0∞) ^ (n + 1) * G n := by
  rw [← (List.equivSigmaTuple (α := Bool)).symm.tsum_eq F]
  change ∑' c : Σ n, Fin n → Bool, F (List.ofFn c.2) = _
  rw [tsum_sigma (fun (n : ℕ) (v : Fin n → Bool) ↦ F (List.ofFn v)),
    tsum_eq_zero_add' (f := fun n : ℕ ↦
      ∑' v : Fin n → Bool, F (List.ofFn v)) CompleteLattice.summable]
  simp only [List.ofFn_zero, hnil, tsum_zero, zero_add]
  apply tsum_congr
  intro n
  simp only [h n _ List.length_ofFn, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]

private noncomputable abbrev intensity (P : BirthDeathParams) (n : ℕ) (s : ℝ) :=
  ((2 : ℝ≥0∞) * fb P) ^ (n + 1) * gammaPDF (n + 1) (rate P) s
private theorem total_intensity (P : BirthDeathParams) (s : ℝ) :
    ∑' n, intensity P n s = if 0 ≤ s then ENNReal.ofReal (2 * P.divisionRate * Real.exp
      (P.netGrowthRate * s)) else 0 := by
  split_ifs with hs
  · let r := P.divisionRate
    let a := rate P
    have hr : 0 < r := P.divisionRate_pos
    have hc := (mem_coin P).1
    let l := P.netGrowthRate
    have term (n : ℕ) : intensity P n s = ENNReal.ofReal
        ((2 * r * Real.exp (-(a * s))) * ((2 * r * s) ^ n / n.factorial)) := by
      change (2 * fb P) ^ (n + 1) * gammaPDF (n + 1) a s = _
      rw [gammaPDF_natCast_add_one_of_nonneg n a hs,
        show (2 : ℝ≥0∞) * fb P = ENNReal.ofReal (2 * coin P) by simp [fb,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)],
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have he : (2 * coin P) * a = 2 * r := by
        dsimp [a, r, coin]; rw [mul_assoc, div_mul_cancel₀ _ (rate_pos P).ne']
      calc (2 * coin P) ^ (n + 1) * (a ^ (n + 1) / (n.factorial : ℝ) * s ^ n * Real.exp
        (-(a * s))) =
            ((2 * coin P) * a) ^ (n + 1) * s ^ n / (n.factorial : ℝ) * Real.exp
              (-(a * s)) := by rw [mul_pow (2 * coin P) a]; ring
        _ = _ := by rw [he, pow_succ, mul_pow (2 * r) s]; ring
    have H := (NormedSpace.expSeries_div_hasSum_exp (2 * r * s)).mul_left
      (2 * r * Real.exp (-(a * s)))
    simp_rw [term]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) H.summable, H.tsum_eq,
      ← Real.exp_eq_exp_ℝ,
      mul_assoc, ← Real.exp_add]
    congr 3
    dsimp [a, r, rate, BirthDeathParams.netGrowthRate]; ring
  · simp [intensity, gammaPDF_of_neg (lt_of_not_ge hs)]

private theorem sum_path_integrals (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (t : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (∑' p : List Bool, if p ≠ [] then noiseLaw μ {ω | P.skeletonCloneSize ω t (0, p) = j} else 0) =
      ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (2 * P.divisionRate * Real.exp (P.netGrowthRate * s)) *
        cloneMass P μ j (t - s) := by
  let f := fun s : ℝ ↦ cloneMass P μ j (t - s)
  have mf : Measurable f := (meas_mass P μ j).comp (measurable_const.sub measurable_id)
  let G := fun n : ℕ ↦ (fb P) ^ (n + 1) * ∫⁻ s, f s ∂gammaMeasure (n + 1) (rate P)
  rw [depth_sum (fun p ↦ if p ≠ [] then noiseLaw μ {ω | P.skeletonCloneSize ω t (0,
    p) = j} else 0) G (by simp) (by
    intro n p h
    rw [ite_eq_left (show p ≠ [] by rintro rfl; simp at h), path_integral P μ t hj,
      births_erlang P μ n p h,
      lintegral_smul_measure]; rfl)]
  have hterm (n : ℕ) : (2 : ℝ≥0∞) ^ (n + 1) * G n = ∫⁻ s, intensity P n s * f s := by
    change _ * (fb P ^ (n + 1) * ∫⁻ s, f s ∂volume.withDensity (gammaPDF (n + 1) (rate P))) = _
    rw [lintegral_withDensity_eq_lintegral_mul volume (by unfold gammaPDF; fun_prop) mf,
      ← mul_assoc, ← mul_pow, ← lintegral_const_mul _ (by unfold gammaPDF; fun_prop)]
    exact lintegral_congr fun _ ↦ (mul_assoc ..).symm
  simp_rw [hterm]
  rw [← lintegral_tsum (fun n ↦ (show Measurable (fun s ↦ intensity P n s * f s) by
    dsimp [intensity, gammaPDF]; fun_prop).aemeasurable), ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun s ↦ ?_
  rw [ENNReal.tsum_mul_right, total_intensity]
  by_cases hs : 0 ≤ s <;> simp [Set.indicator, hs, f]

private theorem path_sum_is_total (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (t : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ∑' c, treeLaw (eligible P t j c) =
      ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (2 * P.divisionRate * Real.exp
        (P.netGrowthRate * s)) * cloneMass P μ j (t - s) := by
  have elem (p : List Bool) : treeLaw (eligible P t j (0, p)) = if p ≠ [] then
      noiseLaw μ {ω | P.skeletonCloneSize ω t (0, p) = j} else 0 := by
    classical
    by_cases hp : p = []
    · subst p; simp [eligible]
    · rw [ite_eq_left hp, ← (join_law μ).measure_preimage
        ((measurable_width P t (0, p)).eq_const (j : ℕ∞)).setOf.nullMeasurableSet]
      have he : (fun x : Genealogy × Marks ↦ join x.1 x.2) ⁻¹' {ω | P.skeletonCloneSize ω t (0,
        p) = j} =
          eligible P t j (0, p) ×ˢ univ := by
        ext x; simp only [mem_preimage, mem_ofPred_eq, width_eq P x.1 x.2, mem_prod, mem_univ,
          and_true, eligible]
        exact (and_iff_right hp).symm
      rw [he, Measure.prod_prod, measure_univ, mul_one]
  have bad (i : ℕ) (hi : i ≠ 0) (p : List Bool) : eligible P t j (i, p) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro γ ⟨_, h⟩
    have hz : P.skeletonCloneSize (join γ 0) t (i, p) = 0 := by
      rw [BirthDeathParams.skeletonCloneSize, encard_eq_zero, Set.eq_empty_iff_forall_notMem]
      rintro ⟨v, q⟩ ⟨hs, he, _⟩
      change v = i at he; subst v
      exact hi (Nat.lt_one_iff.mp (isBorn_lt hs.1.1.1))
    have h0 : (0 : ℕ∞) ≠ (j : ℕ∞) := by exact_mod_cast (show 0 ≠ j by omega)
    exact h0 (hz.symm.trans h)
  rw [tsum_prod', tsum_eq_single (0 : ℕ) (fun i hi ↦ by simp [bad i hi]),
    tsum_congr elem, sum_path_integrals P μ t hj]

private theorem mass_formula (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (s : ℝ) : cloneMass P μ (n + 1) s = if 0 ≤ s then ENNReal.ofReal
      (P.survivalProb * decay P s *
      (1 - decay P s) ^ n) else 0 := by
  split_ifs with hs
  · exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans (congrArg ENNReal.ofReal
    (founder_clone_law P μ _ s hs))
  · have h0 : (0 : ℕ∞) ≠ ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast (show 0 ≠ n + 1 by omega)
    simp only [cloneMass, negative_width _ _ (lt_of_not_ge hs), h0, Set.ofPred_false, measure_empty]

private theorem sum_at_skeletonFixedTime (P : BirthDeathParams)
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {N j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j) :
    ∑' c, treeLaw (eligible P (P.skeletonFixedTime N) j c) =
      ENNReal.ofReal (P.survivalProb * (∫ u in (0 : ℝ)..P.skeletonFixedTime N,
        2 * P.divisionRate * Real.exp (P.netGrowthRate * (P.skeletonFixedTime N - u)) *
        decay P u * (1 - decay P u) ^ (j - 1))) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  let T := P.skeletonFixedTime N
  have hT : 0 ≤ T := div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) P.netGrowthRate_pos.le
  let F := fun u : ℝ ↦ 2 * P.divisionRate * Real.exp (P.netGrowthRate *
    (T - u)) * decay P u * (1 - decay P u) ^ n
  have hF : Continuous F := by dsimp [F, decay]; fun_prop
  have hn (u : ℝ) (hu : 0 ≤ u) : 0 ≤ F u := by
    have h : 0 ≤ 1 - decay P u := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2
      (mul_nonneg P.netGrowthRate_pos.le hu)))
    dsimp only [F]; have := P.divisionRate_pos; have : 0 < decay P u := Real.exp_pos _; positivity
  have hsg (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ P.survivalProb * F (T - s) :=
    mul_nonneg P.survivalProb_mem_Ioc.1.le (hn _ (sub_nonneg.2 hs.2))
  have hrew : (∫ s in (0 : ℝ)..T, F (T - s)) = ∫ u in (0 : ℝ)..T, F u := by
    simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left (a :=
      0) (b := T) F T
  rw [path_sum_is_total P μ _ hj]
  change _ = ENNReal.ofReal (P.survivalProb * ∫ u in (0 : ℝ)..T, F u)
  rw [← hrew, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal (f :=
      fun s ↦ P.survivalProb * F (T - s))
      (μ := volume.restrict (Icc 0 T)) ((continuous_const.mul (hF.comp
        (continuous_const.sub continuous_id))).integrableOn_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono hsg), ← lintegral_indicator measurableSet_Ici,
    ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun s ↦ ?_
  change (Ici (0 : ℝ)).indicator (fun s ↦ _ * cloneMass P μ (n + 1) (T - s)) s = _
  by_cases hs : 0 ≤ s
  · rw [indicator_of_mem (show s ∈ Ici (0 : ℝ) from hs), mass_formula]
    by_cases ht : s ≤ T
    · rw [ite_eq_left (sub_nonneg.2 ht), indicator_of_mem (show s ∈ Icc 0 T from ⟨hs, ht⟩),
        ← ENNReal.ofReal_mul (by have := P.divisionRate_pos; positivity)]
      congr 1; dsimp [F]; rw [sub_sub_cancel]; ring
    · simp [ht, hs, Set.indicator, not_le.2 (sub_neg.2 (lt_of_not_ge ht))]
  · simp [Set.indicator, hs]

-- Integrate the Yule clone-size kernel against the expected rate of marked births.
open Real in
private theorem integrate_age_kernel (P : BirthDeathParams) (w : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    (∫ s in (0 : ℝ)..P.skeletonFixedTime N,
      w * P.divisionRate * exp (P.netGrowthRate * (P.skeletonFixedTime N - s)) *
        exp (-(P.netGrowthRate * s)) * (1 - exp (-(P.netGrowthRate * s))) ^ (j - 1)) =
      w / P.survivalProb * N * skeletonSpectrumIntegral N j := by
  let l := P.netGrowthRate
  let T := P.skeletonFixedTime N
  let y := fun s : ℝ ↦ 1 - exp (-(l * s))
  let g := fun z : ℝ ↦ (1 - z) * z ^ (j - 1)
  have hder (s : ℝ) : HasDerivAt y (l * exp (-(l * s))) s := by
    simpa [y, mul_comm] using
      (((hasDerivAt_id s).const_mul l).neg.exp.const_sub 1)
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := T)
    (g := g) (fun s _ ↦ hder s) (by fun_prop) (by dsimp [g]; fun_prop)
  have hy0 : y 0 = 0 := by simp [y]
  have hyT : y T = 1 - 1 / (N : ℝ) := by
    simp [y, exp_neg, T, l, P.skeletonFixedTime_spec hN, one_div]
  rw [hy0, hyT] at hsub
  change _ = _ * (∫ z in 0..(1 - 1 / (N : ℝ)), g z)
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have he : exp (l * (T - s)) = N * exp (-(l * s)) := by
    rw [mul_sub, sub_eq_add_neg, exp_add, P.skeletonFixedTime_spec hN]
  change w * P.divisionRate * exp (l * (T - s)) * _ * _ = _
  rw [he, P.survivalProb_eq]
  dsimp [y, g, l]
  field_simp [P.netGrowthRate_pos.ne', P.divisionRate_pos.ne']
  ring

/-- **The expected fixed-time skeleton spectrum** (Gunnarsson–Leder–Foo, Proposition 1(1),
eq. (12)). Let `P` be birth–death parameters (`0 ≤ d₀ < r₀`, `λ₀ = r₀ - d₀`, `q₀ = λ₀ / r₀`), let
`μ` be a probability law on `ℕ` for the number of new mutations of each daughter cell, with mean
`∫ n dμ = w / 2`, and let `t̃_N = log N / λ₀`. For all `N, j ≥ 1`, the expected number of
mutations carried by exactly `j` skeleton cells (cells whose clone never dies out) at time `t̃_N`,
conditioned on the non-extinction event `Ω∞`, is
`E[S̃_j(t̃_N) | Ω∞] = (w / q₀) N ∫₀^{1-1/N} (1 - y) y^{j-1} dy`, which equals
`(w / q₀) N (1 - 1/N)^j (1 / (j (j+1)) + (1/N) (1 / (j+1)))` (`skeletonSpectrumIntegral_eq`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 1(1), eq. (12),
and Appendix A. -/
public theorem lintegral_skeletonSiteFrequencySpectrum_skeletonFixedTime
    (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] (w : ℝ)
    (hμ : ∫⁻ n, (n : ℝ≥0∞) ∂μ = ENNReal.ofReal (w / 2)) {N j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j) :
    ∫⁻ ω, P.skeletonSiteFrequencySpectrum ω (P.skeletonFixedTime N) j
        ∂(noiseLaw μ)[|P.survivalEvent] =
      ENNReal.ofReal (w / P.survivalProb * N * skeletonSpectrumIntegral N j) := by
  apply unit_marks_suffice P μ w hμ hN hj
  rw [reduce_spectrum _ _ _ hj, ← survival_measure P (Measure.dirac 1), survival_exact,
    lintegral_dirac, Nat.cast_one, mul_one, sum_at_skeletonFixedTime P (Measure.dirac 1) hN hj]
  rw [integrate_age_kernel P 2 hN j, ENNReal.ofReal_mul P.survivalProb_mem_Ioc.1.le,
    ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.2 P.survivalProb_mem_Ioc.1)
      ENNReal.ofReal_ne_top, one_mul]

end WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted
