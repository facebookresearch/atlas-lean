/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.GeometricIntergapLengths
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Probability.Distributions.NegativeBinomialTrials

/-!
# Neutral overhang and bounds on indel-purified DNA

For independent measurable indels of common rate `0 < ρ < 1`, measurable retention between zero and
the opposite waiting distance almost surely gives mean overhang in `[K, 2K]` for `K = 1/ρ`; dense
clustering gives `K` when `T, N > 0`, `0 < q < 1`, `T = N * L` and `N = ρ * (1 - q) * T`.
For nonnegative summable histograms with summable length-weighted counts, positive masses and
scales, repeat rate in `(0, 1)` and cutoff at least one, the tail inequalities `0 ≤ A ≤ E` and
`E - A ≤ F ≤ E` give sharp purified-mass bounds when the observed excess `E`, mass-normalized
repeat excess `A` and attributed counts `F` vanish on tail lengths below `2K`.

## References

* [G. Lunter, C. P. Ponting and J. Hein, *Genome-Wide Identification of Human Functional DNA
  Using a Neutral Indel Model* (Results, “Bounds on Selection”; Materials and Methods,
  “Contribution of neutral sites to long IGS”)][lunter2006neutral]
-/

@[expose] public section

namespace WantedExt.Biology.NeutralOverhangBoundsWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.GeometricIntergapLengthsWanted

/-- **Number of sites up to and including the first indel**
`neutralDistance X ω = intergapLength X 0 ω + 1`: the number of sites from
site `0` up to and including the first indel. On paths with no indel its value is
`1`, since `intergapLength` defaults to `0`; `geometric_intergap_lengths` states that
such paths have probability zero under its hypotheses. -/
noncomputable def neutralDistance {Ω : Type*} (X : ℕ → Ω → Bool) (ω : Ω) : ℝ :=
  (intergapLength X 0 ω : ℝ) + 1

/-- **Neutral overhang after boundary sharing**
`allocatedOverhang X Z ω = neutralDistance X ω + Z ω` for an arbitrary
real-valued function `Z`. It represents neutral overhang after boundary sharing
when `0 ≤ Z ω ≤` the other side's neutral distance, as assumed almost everywhere
in `neutral_overhang_bounds`. -/
noncomputable def allocatedOverhang {Ω : Type*} (X : ℕ → Ω → Bool)
    (Z : Ω → ℝ) (ω : Ω) : ℝ :=
  neutralDistance X ω + Z ω

/-- **Signed excess of observed counts over the neutral prediction**
`excessCount H C ρ ℓmin = Σ_{ℓ ≥ ℓmin} (H ℓ - C * (1 - ρ) ^ ℓ)`:
the signed excess of observed counts over the neutral prediction
`neutralHistogram C ρ ℓ = C * (1 - ρ) ^ ℓ`. This is a `tsum` over all lengths,
with summands `0` below `ℓmin` and value `0` when the series is not summable. -/
noncomputable def excessCount (H : ℕ → ℝ) (C : ℝ) (ρ : unitInterval)
    (ℓmin : ℕ) : ℝ :=
  ∑' ℓ : ℕ, if ℓmin ≤ ℓ then H ℓ - neutralHistogram C ρ ℓ else 0

/-- **Indel-purified material in the tail**
`purifiedMass F c ℓmin = Σ_{ℓ ≥ ℓmin} F ℓ * (ℓ - c ℓ)`, a `tsum`
over the tail `ℓ ≥ ℓmin`, with summands `0` below the cutoff and value `0` when
the series is not summable. In `neutral_overhang_bounds` it represents
indel-purified material when `F` counts selection-attributed segments and `c`
is their mean neutral overhang. -/
noncomputable def purifiedMass (F c : ℕ → ℝ) (ℓmin : ℕ) : ℝ :=
  ∑' ℓ : ℕ, if ℓmin ≤ ℓ then F ℓ * ((ℓ : ℝ) - c ℓ) else 0

private def firstHit {Ω : Type*} (X : ℕ → Ω → Bool) (k : ℕ) : Set Ω :=
  ⋂ j ∈ Finset.range (k + 1), X j ⁻¹' {decide (j = k)}

private lemma gap_of_firstHit {Ω : Type*} {X : ℕ → Ω → Bool} {k : ℕ} {ω : Ω}
    (h : ω ∈ firstHit X k) : intergapLength X 0 ω = k := by
  simp only [firstHit, Set.mem_iInter, Finset.mem_range, Set.mem_preimage,
    Set.mem_singleton_iff] at h
  have heq : hittingAfter X {true} 0 ω = k := by
    apply le_antisymm (hittingAfter_le_of_mem (Nat.zero_le k) (by simpa using h k (by omega)))
    apply le_of_not_gt
    rw [hittingAfter_lt_iff]
    rintro ⟨j, hj, hit⟩
    have hj' : j < k := hj.2
    have miss : X j ω = false := by simpa [hj'.ne] using h j (by omega)
    simp [miss] at hit
  simp only [intergapLength, Nat.zero_add, heq]
  exact WithTop.untopD_coe 0 k

private lemma firstHit_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} {r : ℝ} (hm : ∀ n, Measurable (X n))
    (hi : iIndepFun X P) (hp : ∀ n, P.real {ω | X n ω = true} = r) (k : ℕ) :
    P.real (firstHit X k) = (1 - r) ^ k * r := by
  have hfalse (j : ℕ) : P.real (X j ⁻¹' {false}) = 1 - r := by
    have hset : X j ⁻¹' {false} = {ω | X j ω = true}ᶜ := by ext ω; simp
    have hm' : MeasurableSet {ω | X j ω = true} := hm j (measurableSet_singleton true)
    rw [hset, probReal_compl_eq_one_sub hm', hp]
  rw [firstHit, measureReal_def, hi.measure_inter_preimage_eq_mul _
    (fun j _ => measurableSet_singleton (decide (j = k))), ENNReal.toReal_prod,
    Finset.prod_range_succ]
  change (∏ j ∈ Finset.range k, P.real (X j ⁻¹' {decide (j = k)})) *
    P.real (X k ⁻¹' {decide (k = k)}) = _
  simp only [decide_true, show P.real (X k ⁻¹' {true}) = r from hp k]
  congr 1
  calc
    _ = ∏ _j ∈ Finset.range k, (1 - r) := Finset.prod_congr rfl fun j hj => by
      simpa [(Finset.mem_range.mp hj).ne] using hfalse j
    _ = _ := by simp

private lemma firstHit_disjoint {Ω : Type*} (X : ℕ → Ω → Bool) :
    Pairwise (Function.onFun Disjoint (firstHit X)) :=
  fun _ _ hij => Set.disjoint_left.mpr fun _ hi hj =>
    hij ((gap_of_firstHit hi).symm.trans (gap_of_firstHit hj))

private lemma restrict_firstHit_union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} {ρ : unitInterval} (hρ : 0 < (ρ : ℝ))
    (hm : ∀ k, MeasurableSet (firstHit X k))
    (hp : ∀ k, P.real (firstHit X k) = (1 - (ρ : ℝ)) ^ k * ρ) :
    P.restrict (⋃ k, firstHit X k) = P := by
  have hne : ρ ≠ 0 := fun h => by simp [h] at hρ
  have hs : HasSum (fun k => P.real (firstHit X k)) 1 :=
    (hasSum_one_geometricMeasure hne).congr_fun hp
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_mem_iff_measure_eq (MeasurableSet.iUnion hm).nullMeasurableSet, measure_univ,
    measure_iUnion (firstHit_disjoint X) hm, ← ENNReal.ofReal_one, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs.summable]
  simp [ofReal_measureReal]

private lemma firstHit_moment {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    HasSum (fun k : ℕ => ((1 - r) ^ k * r) * ((k : ℝ) + 1)) (1 / r) := by
  simpa [geometricTrialsPMF, mul_comm, mul_left_comm, mul_assoc] using
    (hasSum_nat_add_iff' 1).2 (hasSum_mul_geometricTrialsPMF hr hr₁.le)

private lemma neutralDistance_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} {ρ : unitInterval} (hρ : 0 < (ρ : ℝ))
    (hρ₁ : (ρ : ℝ) < 1) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (hp : ∀ n, P.real {ω | X n ω = true} = ρ) :
    Integrable (neutralDistance X) P ∧ (∫ ω, neutralDistance X ω ∂P) = 1 / (ρ : ℝ) := by
  have hset (k : ℕ) : MeasurableSet (firstHit X k) :=
    .iInter fun j => .iInter fun _ => hm j (measurableSet_singleton _)
  have hprob := firstHit_prob hm hi hp
  have hcover := restrict_firstHit_union hρ hset hprob
  have heq (k : ℕ) : neutralDistance X =ᵐ[P.restrict (firstHit X k)] fun _ => (k : ℝ) + 1 := by
    filter_upwards [ae_restrict_mem (μ := P) (hset k)] with ω hω
    simp [neutralDistance, gap_of_firstHit hω]
  have hsum : HasSum (fun k => P.real (firstHit X k) * ((k : ℝ) + 1)) (1 / (ρ : ℝ)) :=
    (firstHit_moment hρ hρ₁).congr_fun fun k => by rw [hprob]
  have hint : IntegrableOn (neutralDistance X) (⋃ k, firstHit X k) P := by
    apply integrableOn_iUnion_of_summable_integral_norm (s := firstHit X)
      (fun k => (integrable_const ((k : ℝ) + 1)).congr (heq k).symm)
    apply hsum.summable.congr fun k => ?_
    have hnorm : (fun ω => ‖neutralDistance X ω‖) =ᵐ[P.restrict (firstHit X k)]
        fun _ => (k : ℝ) + 1 := by
      filter_upwards [heq k] with ω hω
      rw [hω, Real.norm_of_nonneg (by positivity)]
    rw [integral_congr_ae hnorm, setIntegral_const, smul_eq_mul]
  refine ⟨hcover ▸ hint, ?_⟩
  calc
    _ = ∫ ω in ⋃ k, firstHit X k, neutralDistance X ω ∂P := by rw [hcover]
    _ = _ := integral_iUnion hset (firstHit_disjoint X) hint
    _ = _ := (hsum.congr_fun fun k => by rw [integral_congr_ae (heq k), setIntegral_const,
      smul_eq_mul]).tsum_eq

private lemma dense_identities {r T N L q : ℝ} (hr : 0 < r) (hN : 0 < N)
    (hq : 0 < q) (hq₁ : q < 1) (hc : T = N * L) (hn : N = r * (1 - q) * T) :
    L = (1 / r) / (1 - q) ∧ 1 / r < L ∧ q * T = N * (L - 1 / r) ∧
      (1 - q) * T / N = 1 / r := by
  have hshare : (1 - q) * T = N * (1 / r) := by rw [hn]; field_simp
  have hL : L * (1 - q) = 1 / r := by
    apply mul_left_cancel₀ hN.ne'
    rw [← hshare, hc]; ring
  refine ⟨(eq_div_iff (sub_pos.mpr hq₁).ne').2 hL, ?_, ?_, ?_⟩
  · have hLpos : 0 < L := pos_of_mul_pos_left (hL ▸ one_div_pos.mpr hr) (by linarith : 0 ≤ 1 - q)
    nlinarith [mul_pos hLpos hq]
  · rw [mul_sub, ← hc, ← hshare]; ring
  · exact (div_eq_iff hN.ne').2 (hshare.trans (mul_comm ..))

private lemma allocated_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → Bool} {Z : Ω → ℝ} {K : ℝ}
    (hx : Integrable (neutralDistance X) P) (hy : Integrable (neutralDistance Y) P)
    (ex : (∫ ω, neutralDistance X ω ∂P) = K) (ey : (∫ ω, neutralDistance Y ω ∂P) = K)
    (hm : Measurable Z) (hz : ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ neutralDistance Y ω) :
    Integrable (allocatedOverhang X Z) P ∧ K ≤ (∫ ω, allocatedOverhang X Z ω ∂P) ∧
      (∫ ω, allocatedOverhang X Z ω ∂P) ≤ 2 * K := by
  have hZ : Integrable Z P := hy.mono' hm.aestronglyMeasurable <|
    hz.mono fun ω h => by simpa [Real.norm_of_nonneg h.1] using h.2
  refine ⟨hx.add hZ, ?_⟩
  simp only [allocatedOverhang, integral_add hx hZ, ex]
  have h₀ := integral_nonneg_of_ae (hz.mono fun _ h => h.1)
  have h₁ := integral_mono_ae hZ hy (hz.mono fun _ h => h.2)
  rw [ey] at h₁
  constructor <;> linarith

private def binMass (F c : ℕ → ℝ) (m n : ℕ) : ℝ :=
  if m ≤ n then F n * ((n : ℝ) - c n) else 0

private lemma corrected_sum {H : ℕ → ℝ} (C : ℝ) {ρ : unitInterval} (m : ℕ) (b : ℝ)
    (hr : 0 < (ρ : ℝ)) (hH : Summable H) (hwH : Summable (fun n : ℕ => (n : ℝ) * H n))
    (hM : 0 < ungappedMass H) :
    HasSum (binMass (fun n => H n - neutralHistogram C ρ n) (fun _ => b) m)
      (ungappedMass H * intergapExcess H C ρ m - b * excessCount H C ρ m) := by
  have hp : 0 ≤ 1 - (ρ : ℝ) := sub_nonneg.mpr ρ.2.2
  have hp₁ : 1 - (ρ : ℝ) < 1 := by linarith
  have hg := (summable_geometric_of_lt_one hp hp₁).mul_left C
  have hwg := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_of_nonneg hp] : ‖1 - (ρ : ℝ)‖ < 1)).summable.mul_left C
  have hc : HasSum (fun n => if m ≤ n then H n - neutralHistogram C ρ n else 0)
      (excessCount H C ρ m) := by
    apply Summable.hasSum
    exact ((hH.sub hg).indicator (Set.Ici m)).congr fun n => by
      simp [Set.indicator_apply, neutralHistogram]
  have hw : HasSum (weightedExcess H C ρ m) (∑' n, weightedExcess H C ρ m n) := by
    apply Summable.hasSum
    apply ((hwH.sub hwg).indicator (Set.Ici m)).congr fun n => ?_
    simp [weightedExcess, Set.indicator_apply, neutralHistogram, mul_sub, mul_left_comm]
  convert hw.sub (hc.mul_left b) using 1
  · ext n
    by_cases h : m ≤ n <;> simp [binMass, weightedExcess, h]
    ring
  · unfold intergapExcess
    field_simp [hM.ne']

private lemma bin_bounds {E A F c : ℕ → ℝ} {m n : ℕ} {K : ℝ}
    (hc : K ≤ c n ∧ c n ≤ 2 * K)
    (hz : m ≤ n → (n : ℝ) < 2 * K → E n = 0 ∧ A n = 0 ∧ F n = 0)
    (ha : m ≤ n → 0 ≤ A n ∧ A n ≤ E n)
    (hf : m ≤ n → E n - A n ≤ F n ∧ F n ≤ E n) :
    0 ≤ binMass F c m n ∧
      binMass (fun l => E l - A l) (fun _ => 2 * K) m n ≤ binMass F c m n ∧
      binMass F c m n ≤ binMass E (fun _ => K) m n := by
  by_cases h : m ≤ n
  · simp only [binMass, ite_eq_left h]
    by_cases hshort : (n : ℝ) < 2 * K
    · obtain ⟨hE, hA, hF⟩ := hz h hshort
      simp [hE, hA, hF]
    · have h₁ := ha h
      have h₂ := hf h
      have hF : 0 ≤ F n := le_trans (sub_nonneg.mpr h₁.2) h₂.1
      have hlen : 0 ≤ (n : ℝ) - 2 * K := sub_nonneg.mpr (le_of_not_gt hshort)
      have hret : 0 ≤ (n : ℝ) - c n := by linarith [hc.2]
      exact ⟨mul_nonneg hF hret, mul_le_mul h₂.1 (sub_le_sub_left hc.2 _) hlen hF,
        mul_le_mul h₂.2 (sub_le_sub_left hc.1 _) hret (h₁.1.trans h₁.2)⟩
  · simp [binMass, h]

private lemma endpoint_mass {F E c : ℕ → ℝ} {m : ℕ} {b M u : ℝ} (hM : 0 < M)
    (hs : HasSum (binMass E (fun _ => b) m) (u * M))
    (hF : ∀ n, m ≤ n → F n = E n) (hc : ∀ n, m ≤ n → c n = b) :
    purifiedMass F c m / M = u := by
  apply (div_eq_iff hM.ne').2
  apply (hs.congr_fun (g := binMass F c m) _).tsum_eq
  intro n
  by_cases h : m ≤ n
  · simp [binMass, h, hF n h, hc n h]
  · simp [binMass, h]

/-- Neutral overhang and bounds on indel-purified DNA, with `K = 1 / ρ`.
Independent per-site neutral indels give mean waiting distance `K` on each side
of an isolated functional segment, hence total overhang `2K`.

For dense clustering, `T`, `N` and `L` are real-valued mean quantities. The
boundary-free large-region idealization of `T ≫ K` is expressed by coverage
`T = N * L` and mean indel count `N = ρ * (1 - q) * T`, rather than an exact
identity for a finite random region. These give `L = K / (1 - q)`,
`q * T = N * (L - K)` and exactly `K` neutral sites per segment on average.

General clustering is modelled as
one full neutral waiting distance plus a measurable retained part of the other,
lying between zero and that other distance. The retained part may be random and
correlated with the waiting distances. Its mean overhang lies between `K` and
`2K`; zero retention gives dense sharing and full retention gives isolation.
All distances use the indel-inclusive convention, not the prerequisite's
failure count, whose mean is `(1 - ρ) / ρ`.

For the selection bounds, `F` counts selection-attributed long segments.
The attribution assumptions bracket `F` between the observed excess and that
excess minus the ancestral-repeat excess, after normalizing repeats to the
observed ungapped mass. Tail excesses are nonnegative and the repeat excess is
no larger than the observed excess, pointwise. The statistic's cutoff `ℓmin`
is independent of `2K` and may be `20`, as in the source's definition of `σ`.
Instead, the statement assumes the fit-supported condition that observed
excess `E`, normalized ancestral-repeat excess `A` and selection-attributed
counts `F` vanish whenever `ℓmin ≤ ℓ` and `(ℓ : ℝ) < 2 * K`. Thus removing
the isolated overhang leaves nonnegative lengths wherever excess contributes,
while both bounds use `intergapExcess` at the same cutoff `ℓmin`.
Counts and length-weighted counts are summable, and both ungapped masses are
positive. The conclusions bound actual `purifiedMass F c`, not just the two
excess statistics. The upper estimate attributes all excess to selection and
subtracts `K` per excess segment. The lower estimate subtracts the normalized
repeat excess and `2K` per remaining excess segment. Both estimates are attained
by the respective attribution and boundary-sharing extremes. These are bounds
within the stated idealized attribution model, not unconditional bounds on
arbitrary observed histograms.

Source: G. Lunter, C. P. Ponting and J. Hein, "Genome-wide identification of human
functional DNA using a neutral indel model" (2006), Results, "Bounds on Selection",
and Materials and Methods, "Contribution of neutral sites to long IGS",
https://doi.org/10.1371/journal.pcbi.0020005. -/
theorem neutral_overhang_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin 2 → ℕ → Ω → Bool)
    (ρ : unitInterval) (hρ : 0 < (ρ : ℝ)) (hρ₁ : (ρ : ℝ) < 1)
    (hmeas : ∀ (i : Fin 2) (n : ℕ), Measurable (X i n))
    (hindep : iIndepFun (fun j : Fin 2 × ℕ => X j.1 j.2) P)
    (hrate : ∀ (i : Fin 2) (n : ℕ), P.real {ω | X i n ω = true} = (ρ : ℝ)) :
    let K : ℝ := 1 / (ρ : ℝ)
    (∀ i : Fin 2, Integrable (neutralDistance (X i)) P ∧
      (∫ ω, neutralDistance (X i) ω ∂P) = K) ∧
    (Integrable (fun ω => neutralDistance (X 0) ω + neutralDistance (X 1) ω) P ∧
      (∫ ω, neutralDistance (X 0) ω + neutralDistance (X 1) ω ∂P) = 2 * K) ∧
    (∀ (T N L : ℝ) (q : unitInterval), 0 < T → 0 < N →
      0 < (q : ℝ) → (q : ℝ) < 1 → T = N * L →
      N = (ρ : ℝ) * (1 - (q : ℝ)) * T →
      L = K / (1 - (q : ℝ)) ∧ K < L ∧
      (q : ℝ) * T = N * (L - K) ∧ ((1 - (q : ℝ)) * T) / N = K) ∧
    (∀ (Z : Ω → ℝ), Measurable Z →
      (∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ neutralDistance (X 1) ω) →
      Integrable (allocatedOverhang (X 0) Z) P ∧
      K ≤ (∫ ω, allocatedOverhang (X 0) Z ω ∂P) ∧
      (∫ ω, allocatedOverhang (X 0) Z ω ∂P) ≤ 2 * K) ∧
    (∀ (H H_AR F : ℕ → ℝ) (C C_AR : ℝ) (ρ_AR : unitInterval)
      (ℓmin : ℕ) (Z : ℕ → Ω → ℝ),
      0 < C → 0 < C_AR → 0 < (ρ_AR : ℝ) → (ρ_AR : ℝ) < 1 →
      (∀ ℓ : ℕ, 0 ≤ H ℓ ∧ 0 ≤ H_AR ℓ) →
      Summable H → Summable H_AR →
      Summable (fun ℓ : ℕ => (ℓ : ℝ) * H ℓ) →
      Summable (fun ℓ : ℕ => (ℓ : ℝ) * H_AR ℓ) →
      0 < ungappedMass H → 0 < ungappedMass H_AR →
      1 ≤ ℓmin →
      (∀ ℓ : ℕ, Measurable (Z ℓ)) →
      (∀ ℓ : ℕ, ∀ᵐ ω ∂P, 0 ≤ Z ℓ ω ∧ Z ℓ ω ≤ neutralDistance (X 1) ω) →
      let M := ungappedMass H
      let M_AR := ungappedMass H_AR
      let E : ℕ → ℝ := fun ℓ => H ℓ - neutralHistogram C ρ ℓ
      let A : ℕ → ℝ := fun ℓ =>
        (M / M_AR) * (H_AR ℓ - neutralHistogram C_AR ρ_AR ℓ)
      let c : ℕ → ℝ := fun ℓ => ∫ ω, allocatedOverhang (X 0) (Z ℓ) ω ∂P
      (∀ ℓ : ℕ, ℓmin ≤ ℓ → (ℓ : ℝ) < 2 * K →
        E ℓ = 0 ∧ A ℓ = 0 ∧ F ℓ = 0) →
      (∀ ℓ : ℕ, ℓmin ≤ ℓ → 0 ≤ A ℓ ∧ A ℓ ≤ E ℓ) →
      (∀ ℓ : ℕ, ℓmin ≤ ℓ → E ℓ - A ℓ ≤ F ℓ ∧ F ℓ ≤ E ℓ) →
      let upper := intergapExcess H C ρ ℓmin - K * excessCount H C ρ ℓmin / M
      let lower := intergapExcess H C ρ ℓmin - intergapExcess H_AR C_AR ρ_AR ℓmin -
        2 * K * (excessCount H C ρ ℓmin / M - excessCount H_AR C_AR ρ_AR ℓmin / M_AR)
      Summable (fun ℓ : ℕ => if ℓmin ≤ ℓ then F ℓ * ((ℓ : ℝ) - c ℓ) else 0) ∧
      0 ≤ purifiedMass F c ℓmin ∧
      lower ≤ purifiedMass F c ℓmin / M ∧ purifiedMass F c ℓmin / M ≤ upper ∧
      ((∀ ℓ : ℕ, ℓmin ≤ ℓ → F ℓ = E ℓ) →
        (∀ ℓ : ℕ, ℓmin ≤ ℓ → Z ℓ =ᵐ[P] (fun _ => 0)) →
        purifiedMass F c ℓmin / M = upper) ∧
      ((∀ ℓ : ℕ, ℓmin ≤ ℓ → F ℓ = E ℓ - A ℓ) →
        (∀ ℓ : ℕ, ℓmin ≤ ℓ → Z ℓ =ᵐ[P] neutralDistance (X 1)) →
        purifiedMass F c ℓmin / M = lower)) := by
  intro K
  have side (i : Fin 2) : Integrable (neutralDistance (X i)) P ∧
      (∫ ω, neutralDistance (X i) ω ∂P) = K := by
    apply neutralDistance_mean hρ hρ₁ (hmeas i) _ (hrate i)
    exact iIndepFun.precomp (g := fun n : ℕ => (i, n)) (fun _ _ h => congrArg Prod.snd h) hindep
  have isolated : (∫ ω, neutralDistance (X 0) ω + neutralDistance (X 1) ω ∂P) = 2 * K := by
    rw [integral_add (side 0).1 (side 1).1, (side 0).2, (side 1).2, two_mul]
  have allocated (Z : Ω → ℝ) := allocated_bounds (Z := Z)
    (side 0).1 (side 1).1 (side 0).2 (side 1).2
  refine ⟨side, ⟨(side 0).1.add (side 1).1, isolated⟩, ?_, allocated, ?_⟩
  · intro T N L q _ hN hq hq₁ hcov hcount
    exact dense_identities hρ hN hq hq₁ hcov hcount
  intro H R F C D σ m Z _ _ hσ _ _ hH hR hwH hwR hM hRmass _ hmZ hZ
    M M_R E A c hshort hA hF upper lower
  have hpos : 0 < M := hM
  have upper_sum : HasSum (binMass E (fun _ => K) m) (upper * M) := by
    convert corrected_sum C m K hρ hH hwH hM using 1
    dsimp only [upper, M]
    field_simp
  have lower_sum : HasSum (binMass (fun n => E n - A n) (fun _ => 2 * K) m) (lower * M) := by
    have obs := corrected_sum C m (2 * K) hρ hH hwH hM
    have ar := corrected_sum D m (2 * K) hσ hR hwR hRmass
    convert obs.sub (ar.mul_left (M / M_R)) using 1
    · ext n
      by_cases hn : m ≤ n <;> simp [binMass, E, A, hn]
      ring
    · dsimp only [lower, M, M_R]
      field_simp
      ring
  have bounds n := bin_bounds (c := c) (allocated (Z n) (hmZ n) (hZ n)).2
    (hshort n) (hA n) (hF n)
  have hs : Summable (binMass F c m) :=
    .of_nonneg_of_le (fun n => (bounds n).1) (fun n => (bounds n).2.2) upper_sum.summable
  refine ⟨hs, tsum_nonneg (fun n => (bounds n).1), (le_div_iff₀ hpos).2 ?_,
    (div_le_iff₀ hpos).2 ?_, ?_, ?_⟩
  · rw [← lower_sum.tsum_eq]
    exact lower_sum.summable.tsum_le_tsum (fun n => (bounds n).2.1) hs
  · rw [← upper_sum.tsum_eq]
    exact hs.tsum_le_tsum (fun n => (bounds n).2.2) upper_sum.summable
  · intro hcounts hz
    apply endpoint_mass hpos upper_sum hcounts
    intro n hn
    refine (integral_congr_ae ?_).trans (side 0).2
    filter_upwards [hz n hn] with ω hω
    simp [allocatedOverhang, hω]
  · intro hcounts hz
    apply endpoint_mass hpos lower_sum hcounts
    intro n hn
    refine (integral_congr_ae ?_).trans isolated
    filter_upwards [hz n hn] with ω hω
    simp [allocatedOverhang, hω]

end WantedExt.Biology.NeutralOverhangBoundsWanted
