/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MathlibExt.Probability.Copula.SklarFlashlight

/-!
# Discrete copula models of spike counts

Draw a dependent vector of uniform ranks from a copula law, then apply each neuron's discrete
quantile. The resulting probability mass function has the prescribed count margins, even when
some counts have probability zero. Its mass at a vector of counts is an alternating sum over
rectangle corners; the lower face before count zero is zero rather than the CDF at zero.

Sources: A. Onken, S. Grünewälder, M. H. J. Munk and K. Obermayer, PLoS Comput. Biol. 5 (2009),
e1000577, Methods, Eqs. (1)–(2), <https://doi.org/10.1371/journal.pcbi.1000577>.
-/

@[expose] public section

namespace SpikeCount

open MeasureTheory Set MathlibExt.Probability MathlibExt.Probability.CopulaLaw
open scoped unitInterval ENNReal

variable {ι : Type*}

/-- A count margin is given by its inclusive CDF values `F(n)` in `[0,1]`, nondecreasing in the
natural count `n` and approaching one: every `u < 1` is below some `F(n)`. Neither strictly
positive point masses nor bounded support are required.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, “Multivariate Spike-Count
Distributions Based on Copulas”, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
structure CountMargin where
  value : ℕ → I
  mono : Monotone value
  cofinal : ∀ u : I, u < 1 → ∃ n, u ≤ value n

/-- For any nondecreasing count CDF cofinal below one, each unit input either equals the top
endpoint or is reached by a finite count threshold.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, inversion following Theorem 1;
endpoint convention chosen here, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem reaches (F : CountMargin) (u : I) : ∃ n, u = 1 ∨ u ≤ F.value n := by
  by_cases h : u = 1
  · exact ⟨0, Or.inl h⟩
  · obtain ⟨n, hn⟩ := F.cofinal u (lt_of_le_of_ne unitInterval.le_one' h)
    exact ⟨n, Or.inr hn⟩

/-- The count produced from a uniform input `u` by a count margin `F` is the least `n` with
`u ≤ F(n)` when `u < 1`. The null endpoint `u = 1` is sent to zero, including when `F` never
attains one. The margin is nondecreasing and cofinal below one.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, inversion following Theorem 1;
endpoint convention chosen here, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
noncomputable def CountMargin.quantile (F : CountMargin) (u : I) : ℕ := Nat.find (reaches F u)

private theorem quantile_measurable (F : CountMargin) : Measurable F.quantile :=
  measurable_find (reaches F) fun _ => (measurableSet_singleton (1 : I)).union measurableSet_Iic

private theorem quantile_le (F : CountMargin) {u : I} (hu : u ≠ 1) (n : ℕ) :
    F.quantile u ≤ n ↔ u ≤ F.value n := by
  constructor
  · intro h
    exact ((Nat.find_spec (reaches F u)).resolve_left hu).trans (F.mono h)
  · exact fun h => Nat.find_min' (reaches F u) (Or.inr h)

/-- The lower face for observing exactly `n` spikes is `F(n-1)` for positive counts and is
defined to be zero for `n = 0`, independently of `F(0)`. Here `F` is a nondecreasing count CDF
cofinal below one.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, “Model Fitting”, Eq. (2),
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
def CountMargin.lower (F : CountMargin) : ℕ → I
  | 0 => 0
  | n + 1 => F.value n

private theorem quantile_eq (F : CountMargin) {u : I} (h₀ : u ≠ 0) (h₁ : u ≠ 1) (n : ℕ) :
    F.quantile u = n ↔ F.lower n < u ∧ u ≤ F.value n := by
  cases n with
  | zero => simp [CountMargin.lower, unitInterval.pos_iff_ne_zero.2 h₀, ← quantile_le F h₁]
  | succ n =>
    rw [CountMargin.lower, ← not_le, ← quantile_le F h₁, ← quantile_le F h₁]
    omega

private theorem measurable_counts (F : ι → CountMargin) :
    Measurable (fun z : ι → I => fun i => (F i).quantile (z i)) :=
  Measurable.of_eval fun i => (quantile_measurable _).comp (measurable_pi_apply i)

/-- For finitely many neurons with nondecreasing, cofinal count CDFs `F i`, draw a uniform-margin
vector from `C` and apply each margin's generalized inverse to its own coordinate. The law of
the resulting natural count vector is the discrete copula model. Inputs equal to one have zero
marginal probability and are assigned count zero.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 1 and “Multivariate
Spike-Count Distributions Based on Copulas”, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
noncomputable def countPMF [Finite ι] (C : CopulaLaw ι) (F : ι → CountMargin) : PMF (ι → ℕ) :=
  (C.law.map (fun z : ι → I => fun i => (F i).quantile (z i))).toPMF

private theorem prob_counts [Finite ι] (C : CopulaLaw ι) (F : ι → CountMargin)
    {s : Set (ι → ℕ)} (hs : MeasurableSet s) :
    (countPMF C F).toMeasure s = C.law {z | (fun i => (F i).quantile (z i)) ∈ s} := by
  rw [countPMF, Measure.toPMF_toMeasure]
  exact Measure.map_apply (measurable_counts F) hs

/-- For finitely many neurons, a copula law `C` and count CDFs `F i`, the probability of
simultaneously observing counts at most `n i` is `C(F₁(n₁), …, Fd(nd))`. Each margin is
nondecreasing and cofinal below one. No continuity of a count CDF or independence is assumed.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 1 (converse),
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem countPMF_cdf [Finite ι] (C : CopulaLaw ι) (F : ι → CountMargin) (n : ι → ℕ) :
    (countPMF C F).toMeasure.real (Iic n) = C.cdf (fun i => (F i).value (n i)) := by
  rw [measureReal_def, prob_counts C F (Set.to_countable _).measurableSet, cdf, measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [ae_forall_coord_ne C (fun _ => 1)] with z hz
  exact forall_congr' fun i => quantile_le (F i) (hz i) (n i)

/-- For a finite family of nondecreasing count CDFs cofinal below one and a copula law `C`, the
one-neuron marginal CDF at each natural `n` equals its supplied `F i n`, even for dependent or
singular `C`.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 1 (converse),
<https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem countPMF_marginal [Finite ι] (C : CopulaLaw ι) (F : ι → CountMargin) (i : ι) (n : ℕ) :
    (countPMF C F).toMeasure.real {x | x i ≤ n} = ((F i).value n : ℝ) := by
  have hm : MeasurableSet {x : ι → ℕ | x i ≤ n} := measurable_pi_apply i measurableSet_Iic
  rw [measureReal_def, prob_counts C F hm]
  have he : C.law {z | (F i).quantile (z i) ≤ n} =
      C.law ((fun z => z i) ⁻¹' Iic ((F i).value n)) := by
    apply measure_congr
    filter_upwards [ae_forall_coord_ne C (fun _ => 1)] with z hz
    exact quantile_le _ (hz i) _
  change (C.law {z | (F i).quantile (z i) ≤ n}).toReal = _
  rw [he, (C.uniform i).measure_preimage measurableSet_Iic.nullMeasurableSet,
    unitInterval.volume_Iic,
    ENNReal.toReal_ofReal ((F i).value n).2.1]

/-- For finitely many neurons with nondecreasing count CDFs cofinal below one and any copula
law, projecting the joint PMF onto neuron `i` gives mass `Fᵢ(n)-Fᵢ(n-1)` at count `n`.
The predecessor CDF is zero when `n = 0`. Thus marginalization recovers the prescribed masses,
not just their cumulative sums.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorem 1 and Eq. (2); the
projection identity is derived here, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem countPMF_marginal_mass [Finite ι] (C : CopulaLaw ι) (F : ι → CountMargin) (i : ι) (n : ℕ) :
    (((countPMF C F).map (fun x => x i)) n).toReal = ((F i).value n : ℝ) - (F i).lower n := by
  let e := fun x : ι → ℕ => x i
  have hm : Measurable e := measurable_pi_apply i
  rw [← PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n),
    PMF.toMeasure_map_apply e _ {n} hm (measurableSet_singleton n),
    prob_counts C F (hm (measurableSet_singleton n))]
  change (C.law {z | (F i).quantile (z i) = n}).toReal = _
  have h : C.law {z | (F i).quantile (z i) = n} =
      C.law ((fun z => z i) ⁻¹' Ioc ((F i).lower n) ((F i).value n)) := by
    apply measure_congr
    filter_upwards [C.ae_forall_coord_ne (fun _ => 0), C.ae_forall_coord_ne (fun _ => 1)]
      with z h₀ h₁
    exact quantile_eq _ (h₀ i) (h₁ i) n
  have hle : (F i).lower n ≤ (F i).value n := by
    cases n with
    | zero => exact bot_le
    | succ k => exact (F i).mono (Nat.le_succ k)
  rw [h, (C.uniform i).measure_preimage measurableSet_Ioc.nullMeasurableSet,
    unitInterval.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hle)]

/-- For a copula law and finitely many nondecreasing, cofinal count CDFs, the mass at every
natural count vector `n` is the alternating sum over subsets of neurons. Coordinates in the
subset use the CDF one count earlier (zero before count zero), all others the CDF at `n`.
The sign is `(-1)` to the number of lower faces. This is a probability, not a density.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, “Model Fitting”, Eq. (2),
inclusion–exclusion for the spike-count PMF, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem countPMF_eq_sum [Fintype ι] [DecidableEq ι] (C : CopulaLaw ι) (F : ι → CountMargin)
    (n : ι → ℕ) :
    ((countPMF C F) n).toReal = ∑ T ∈ (Finset.univ : Finset ι).powerset,
      (-1 : ℝ) ^ T.card *
        C.cdf (fun i => if i ∈ T then (F i).lower (n i) else (F i).value (n i)) := by
  let lo := fun i => (F i).lower (n i)
  let hi := fun i => (F i).value (n i)
  have hle (i : ι) : lo i ≤ hi i := by
    dsimp [lo, hi]; cases n i with
    | zero => exact bot_le
    | succ k => exact (F i).mono (Nat.le_succ k)
  rw [← measureReal_slice C Finset.univ lo hi (fun i _ => hle i),
    ← PMF.toMeasure_apply_singleton _ n (measurableSet_singleton _),
    prob_counts C F (measurableSet_singleton _), measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [ae_forall_coord_ne C (fun _ => 0), ae_forall_coord_ne C (fun _ => 1)] with z h₀ h₁
  change ((fun i => (F i).quantile (z i)) = n) ↔ _
  simp only [Finset.mem_univ, forall_true_left, Pi.le_def]
  rw [funext_iff]
  constructor
  · intro h
    exact ⟨fun i => ((quantile_eq _ (h₀ i) (h₁ i) _).1 (h i)).2,
      fun i => ((quantile_eq _ (h₀ i) (h₁ i) _).1 (h i)).1⟩
  · rintro ⟨h, h'⟩ i
    exact (quantile_eq _ (h₀ i) (h₁ i) _).2 ⟨h' i, h i⟩

/-- For finitely many neurons, any copula law and any nondecreasing count CDFs cofinal below
one, the real alternating rectangle differences sum to one over all natural vectors,
including unbounded supports.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, “Model Fitting”; normalization
derived here for the discrete model, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem countPMF_normalized [Fintype ι] [DecidableEq ι] (C : CopulaLaw ι) (F : ι → CountMargin) :
    HasSum (fun n : ι → ℕ => ∑ T ∈ (Finset.univ : Finset ι).powerset,
      (-1 : ℝ) ^ T.card *
        C.cdf (fun i => if i ∈ T then (F i).lower (n i) else (F i).value (n i))) 1 := by
  let p := countPMF C F
  have h := ENNReal.hasSum_toReal p.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one] at h
  simpa only [p, countPMF_eq_sum] using h

/-- For finitely many neurons with nondecreasing count CDFs cofinal below one, reflect the latent
uniform coordinates in `S` before taking count quantiles. The joint CDF at counts `n` is the
alternating sum of the original copula CDF over `T ⊆ S`: use `1-Fᵢ(nᵢ)` on `T`, one on `S ∖ T`,
and `Fᵢ(nᵢ)` outside `S`. The observed counts themselves are not reflected.

Sources: Onken–Grünewälder–Munk–Obermayer (2009), Methods, Theorems 1 and 2, Eq. (1); the
count-CDF specialization is derived here, <https://doi.org/10.1371/journal.pcbi.1000577>. -/
theorem countPMF_flashlight_cdf [Finite ι] [DecidableEq ι] (C : CopulaLaw ι) (F : ι → CountMargin)
    (S : Finset ι) (n : ι → ℕ) :
    (countPMF (C.flashlight S) F).toMeasure.real (Iic n) = ∑ T ∈ S.powerset,
      (-1 : ℝ) ^ T.card * C.cdf (fun i => if i ∈ T then unitInterval.symm ((F i).value (n i))
        else if i ∈ S then 1 else (F i).value (n i)) := by
  rw [countPMF_cdf, flashlight_cdf]

end SpikeCount
