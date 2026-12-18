/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Pair-based spike-timing-dependent plasticity

For positive amplitudes, the asymmetric exponential learning window potentiates causal
pre-before-post spike pairs and depresses anticausal post-before-pre pairs, with no update
for simultaneous spikes. For positive time constants, its total integral over all
spike-time differences is `APlus * tauPlus - AMinus * tauMinus`. The all-to-all additive
update applies every presynaptic/postsynaptic pair's increment at the later of the two
spike times, in the schedule's list order, which the theorem assumes is chronological,
clipping the weight to `[0, wMax]` after each increment.

## Main results

* `WantedExt.Biology.PairBasedSTDPWanted.learningWindow`: the asymmetric exponential STDP
  window, zero for simultaneous spikes.
* `WantedExt.Biology.PairBasedSTDPWanted.applicationTime`: the later of a spike pair's two
  spike times.
* `WantedExt.Biology.PairBasedSTDPWanted.weightAfter`: the weight after the first `n`
  scheduled increments, clipped after each one.
* `WantedExt.Biology.PairBasedSTDPWanted.weightAt`: the weight at time `t`, including every
  pair whose later spike has occurred.
* `WantedExt.Biology.PairBasedSTDPWanted.pair_based_stdp_learning_window`: the window's
  cases, integrability and total integral, the all-to-all sum identity, and the clipped
  weight dynamics with chronological scheduling.

The integral is evaluated by splitting it over positive and negative spike-time differences
and applying the exponential integral lemmas `integrableOn_exp_mul_Ioi`,
`integrableOn_exp_mul_Iic`, `integral_exp_mul_Ioi` and `integral_exp_mul_Iic`. Private
helpers establish the double-sum identity over spike products, the clipping bounds for
iterated updates, and the `takeWhile` fact the scheduling argument needs: on chronological
schedules `takeWhile` equals `filter`. The `takeWhile` prefix identity follows from Lean
core's `List.takeWhile_prefix` and `List.prefix_iff_eq_take`.

## References

* S. Song, K. D. Miller and L. F. Abbott, "Competitive Hebbian learning through
  spike-timing-dependent synaptic plasticity", Nature Neuroscience 3(9) (2000), 919–926,
  https://doi.org/10.1038/78829.
* R. Kempter, W. Gerstner and J. L. van Hemmen, "Hebbian learning and spiking neurons",
  Physical Review E 59(4) (1999), 4498–4514, Eq. (1), https://doi.org/10.1103/PhysRevE.59.4498.
-/

@[expose] public section

namespace WantedExt.Biology.PairBasedSTDPWanted

open MeasureTheory

/-- The asymmetric exponential STDP window, with zero update for simultaneous spikes. -/
noncomputable def learningWindow (APlus AMinus tauPlus tauMinus s : ℝ) : ℝ :=
  if 0 < s then APlus * Real.exp (-s / tauPlus)
  else if s < 0 then -AMinus * Real.exp (s / tauMinus)
  else 0

/-- The application time of a spike pair, stored with the presynaptic time first and the
postsynaptic time second: the later of the two spike times, `max pair.1 pair.2`. -/
def applicationTime (pair : ℝ × ℝ) : ℝ :=
  max pair.1 pair.2

/-- Apply the first `n` pair increments in list order, clipping after each increment. -/
noncomputable def weightAfter (W : ℝ → ℝ) (wMax initial : ℝ)
    (pairs : List (ℝ × ℝ)) (n : ℕ) : ℝ :=
  (pairs.take n).foldl (fun w pair => min wMax (max 0 (w + W (pair.2 - pair.1)))) initial

/-- The weight at time `t`, including every pair whose later spike has occurred. -/
noncomputable def weightAt (W : ℝ → ℝ) (wMax initial : ℝ)
    (pairs : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  weightAfter W wMax initial
    (pairs.filter (fun pair => decide (applicationTime pair ≤ t))) pairs.length

/-- Summing the window over a spike product equals the all-to-all double sum. -/
private theorem sum_product_map (W : ℝ → ℝ) (pre post : List ℝ) :
    ((pre.product post).map fun pair => W (pair.2 - pair.1)).sum =
    (post.map fun tPost => (pre.map fun tPre => W (tPost - tPre)).sum).sum := by
  induction pre with
  | nil =>
    have hnil : List.product ([] : List ℝ) post = [] := rfl
    simp [hnil, List.map_nil, List.sum_nil]
  | cons a as ih =>
    have hprod : List.product (a :: as) post =
        post.map (fun b => (a, b)) ++ List.product as post := rfl
    rw [hprod, List.map_append, List.sum_append, ih]
    have hcons : ∀ tPost : ℝ, ((a :: as).map fun tPre => W (tPost - tPre)).sum =
        W (tPost - a) + (as.map fun tPre => W (tPost - tPre)).sum := by
      intro tPost
      rw [List.map_cons, List.sum_cons]
    simp_rw [hcons, List.sum_map_add]
    rw [List.map_map]
    congr 1

/-- One clipped increment lands in `[0, wMax]`. -/
private theorem clip_mem_Icc (wMax x : ℝ) (hw : 0 ≤ wMax) :
    min wMax (max 0 x) ∈ Set.Icc 0 wMax :=
  Set.mem_Icc.mpr ⟨le_min_iff.mpr ⟨hw, le_max_left 0 x⟩, min_le_left wMax (max 0 x)⟩

/-- Iterated clipped increments stay in `[0, wMax]` from any start in that interval. -/
private theorem foldl_weight_mem (W : ℝ → ℝ) (wMax : ℝ) (hw : 0 ≤ wMax) (w₀ : ℝ)
    (hw₀ : w₀ ∈ Set.Icc 0 wMax) (l : List (ℝ × ℝ)) :
    l.foldl (fun w pair => min wMax (max 0 (w + W (pair.2 - pair.1)))) w₀ ∈
      Set.Icc 0 wMax := by
  induction l generalizing w₀ with
  | nil => simpa using hw₀
  | cons a l ih => rw [List.foldl_cons]; exact ih _ (clip_mem_Icc wMax _ hw)

/-- On a list with nondecreasing keys, `takeWhile` takes exactly the `filter` when the
predicate can only flip from true to false as keys grow. -/
private theorem takeWhile_eq_filter_of_monotone {α : Type*} (l : List α) (p : α → Bool)
    (key : α → ℝ) (h : l.Pairwise fun a b => key a ≤ key b)
    (hmono : ∀ a b, key a ≤ key b → p a = false → p b = false) :
    l.takeWhile p = l.filter p := by
  induction l with
  | nil => rw [List.takeWhile_nil, List.filter_nil]
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨hall, htail⟩ := h
    by_cases hpa : p a = true
    · rw [List.takeWhile_cons, List.filter_cons, ite_eq_left hpa, ite_eq_left hpa, ih htail]
    · have hfa : p a = false := by cases h : p a <;> simp_all
      rw [List.takeWhile_cons, ite_eq_right hpa, List.filter_cons, ite_eq_right hpa, eq_comm,
        List.filter_eq_nil_iff]
      intro b hb
      have hfb : p b = false := hmono a b (hall b hb) hfa
      simp [hfb]

/-- **All-to-all additive pair-based STDP.** For positive amplitudes, time constants and
weight cap, the exponential learning window is integrable with total integral
`APlus * tauPlus - AMinus * tauMinus`. Every presynaptic/postsynaptic spike pair contributes
`W (tPost - tPre)` at the later spike time. The schedule contains all pairs with multiplicity
and is chronological. Equal-time ties are processed in the supplied schedule's list order;
no independence of that choice is asserted. The raw increments sum over all pairs, while
weights are clipped to `[0, wMax]` after each increment. Spike lists may be empty. The initial
weight is assumed to be in this interval so that the bounds also cover the initial state.

Sources: S. Song, K. D. Miller and L. F. Abbott, "Competitive Hebbian learning through
spike-timing-dependent synaptic plasticity", Nature Neuroscience 3(9) (2000), 919–926,
https://doi.org/10.1038/78829; R. Kempter, W. Gerstner and J. L. van Hemmen, "Hebbian learning
and spiking neurons", Physical Review E 59(4) (1999), 4498–4514, Eq. (1),
https://doi.org/10.1103/PhysRevE.59.4498. -/
public theorem pair_based_stdp_learning_window
    (APlus AMinus tauPlus tauMinus wMax : ℝ)
    (hAPlus : 0 < APlus) (hAMinus : 0 < AMinus)
    (hTauPlus : 0 < tauPlus) (hTauMinus : 0 < tauMinus) (hWMax : 0 < wMax)
    (pre post : List ℝ) (schedule : List (ℝ × ℝ))
    (hPairs : schedule.Perm (pre.product post))
    (hChronological : schedule.Pairwise (fun p q => applicationTime p ≤ applicationTime q))
    (initial : ℝ) (hInitial : initial ∈ Set.Icc 0 wMax) :
    let W := learningWindow APlus AMinus tauPlus tauMinus
    (∀ s : ℝ, 0 < s → W s = APlus * Real.exp (-s / tauPlus)) ∧
    (∀ s : ℝ, s < 0 → W s = -AMinus * Real.exp (s / tauMinus)) ∧
    W 0 = 0 ∧
    Integrable W ∧
    (∫ s : ℝ, W s) = APlus * tauPlus - AMinus * tauMinus ∧
    (schedule.map (fun pair => W (pair.2 - pair.1))).sum =
      (post.map (fun tPost => (pre.map (fun tPre => W (tPost - tPre))).sum)).sum ∧
    weightAfter W wMax initial schedule 0 = initial ∧
    (∀ i : Fin schedule.length,
      weightAfter W wMax initial schedule (i.val + 1) =
        min wMax (max 0 (weightAfter W wMax initial schedule i.val +
          W ((schedule[i.val]'i.isLt).2 - (schedule[i.val]'i.isLt).1)))) ∧
    (∀ n : ℕ, n ≤ schedule.length →
      weightAfter W wMax initial schedule n ∈ Set.Icc 0 wMax) ∧
    (∀ t : ℝ, weightAt W wMax initial schedule t =
      weightAfter W wMax initial schedule
        (schedule.takeWhile (fun pair => decide (applicationTime pair ≤ t))).length)
    := by
  intro W
  have hWdef : W = learningWindow APlus AMinus tauPlus tauMinus := rfl
  -- The pinned interface assumes positive amplitudes; the proofs below use only the
  -- time-constant and cap positivity, so anchor the amplitude hypotheses here.
  have _ := hAPlus
  have _ := hAMinus
  have hexp1 : ∀ x : ℝ, Real.exp (-x / tauPlus) = Real.exp (-tauPlus⁻¹ * x) :=
    fun x => by congr 1; ring
  have hexp2 : ∀ x : ℝ, Real.exp (x / tauMinus) = Real.exp (tauMinus⁻¹ * x) :=
    fun x => by congr 1; ring
  have hInvPlus : -tauPlus⁻¹ < (0 : ℝ) := neg_lt_zero.mpr (inv_pos.mpr hTauPlus)
  have hInvMinus : (0 : ℝ) < tauMinus⁻¹ := inv_pos.mpr hTauMinus
  have hInt1 : IntegrableOn (fun x : ℝ => Real.exp (-x / tauPlus)) (Set.Ioi 0) := by
    simp_rw [hexp1]
    exact integrableOn_exp_mul_Ioi hInvPlus 0
  have hInt2 : IntegrableOn (fun x : ℝ => Real.exp (x / tauMinus)) (Set.Iio 0) := by
    have h := (integrableOn_exp_mul_Iic hInvMinus (0 : ℝ)).mono_set
      Set.Iio_subset_Iic_self
    simpa [hexp2] using h
  have hW : W = fun s : ℝ =>
      APlus * (Set.Ioi 0).indicator (fun s => Real.exp (-s / tauPlus)) s +
      (-AMinus) * (Set.Iio 0).indicator (fun s => Real.exp (s / tauMinus)) s := by
    funext s
    rw [hWdef]
    simp only [learningWindow]
    by_cases hs : 0 < s
    · rw [ite_eq_left hs, Set.indicator_of_mem (Set.mem_Ioi.mpr hs),
        Set.indicator_of_notMem (fun h => not_lt.mpr hs.le (Set.mem_Iio.mp h))]
      simp
    · by_cases hs' : s < 0
      · rw [ite_eq_right hs, ite_eq_left hs',
          Set.indicator_of_notMem (fun h => hs (Set.mem_Ioi.mp h)),
          Set.indicator_of_mem (Set.mem_Iio.mpr hs')]
        simp
      · rw [ite_eq_right hs, ite_eq_right hs',
          Set.indicator_of_notMem (fun h => hs (Set.mem_Ioi.mp h)),
          Set.indicator_of_notMem (fun h => hs' (Set.mem_Iio.mp h))]
        simp
  have hInt : Integrable W := by
    rw [hW]
    apply Integrable.add
    · exact ((integrable_indicator_iff measurableSet_Ioi).mpr hInt1).const_mul APlus
    · exact ((integrable_indicator_iff measurableSet_Iio).mpr hInt2).const_mul (-AMinus)
  have hcongrIoi : ∀ᵐ s : ℝ ∂volume, s ∈ Set.Ioi 0 → W s = APlus * Real.exp (-s / tauPlus) := by
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.mem_Ioi] at hs
    rw [hWdef]
    simp only [learningWindow, ite_eq_left hs]
  have hcongrIic : ∀ᵐ s : ℝ ∂volume, s ∈ Set.Iic 0 → W s = -AMinus * Real.exp (s / tauMinus) := by
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
      rw [ae_iff]
      have hset : {s : ℝ | ¬ s ≠ 0} = {0} := by ext s; simp
      rw [hset]
      exact Real.volume_singleton
    have hall : ∀ s : ℝ, s ≠ 0 → s ∈ Set.Iic 0 → W s = -AMinus * Real.exp (s / tauMinus) := by
      intro s hs hs0
      have hs0' : s ≤ 0 := Set.mem_Iic.mp hs0
      have hslt : s < 0 := lt_of_le_of_ne hs0' hs
      rw [hWdef]
      simp only [learningWindow, ite_eq_right (not_lt.mpr hslt.le), ite_eq_left hslt]
    filter_upwards [hne] with s hs
    exact hall s hs
  have hIoi : ∫ s : ℝ in Set.Ioi 0, W s = APlus * tauPlus := by
    have hfun : (∫ s : ℝ in Set.Ioi 0, Real.exp (-s / tauPlus)) = tauPlus := by
      simp_rw [hexp1]
      rw [integral_exp_mul_Ioi hInvPlus 0, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div,
        inv_inv]
    calc ∫ s : ℝ in Set.Ioi 0, W s
        = ∫ s : ℝ in Set.Ioi 0, APlus * Real.exp (-s / tauPlus) :=
          setIntegral_congr_ae measurableSet_Ioi hcongrIoi
      _ = APlus * ∫ s : ℝ in Set.Ioi 0, Real.exp (-s / tauPlus) :=
          integral_const_mul APlus _
      _ = APlus * tauPlus := by rw [hfun]
  have hIic : ∫ s : ℝ in Set.Iic 0, W s = -AMinus * tauMinus := by
    have hfun : (∫ s : ℝ in Set.Iic 0, Real.exp (s / tauMinus)) = tauMinus := by
      simp_rw [hexp2]
      rw [integral_exp_mul_Iic hInvMinus 0, mul_zero, Real.exp_zero, one_div, inv_inv]
    calc ∫ s : ℝ in Set.Iic 0, W s
        = ∫ s : ℝ in Set.Iic 0, -AMinus * Real.exp (s / tauMinus) :=
          setIntegral_congr_ae measurableSet_Iic hcongrIic
      _ = -AMinus * ∫ s : ℝ in Set.Iic 0, Real.exp (s / tauMinus) :=
          integral_const_mul (-AMinus) _
      _ = -AMinus * tauMinus := by rw [hfun]
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hInt
  rw [Set.compl_Ioi] at hsplit
  have hval : (∫ s : ℝ, W s) = APlus * tauPlus - AMinus * tauMinus := by
    rw [← hsplit, hIoi, hIic, neg_mul, sub_eq_add_neg]
  have hpos : ∀ s : ℝ, 0 < s → W s = APlus * Real.exp (-s / tauPlus) := by
    intro s hs
    rw [hWdef]
    simp only [learningWindow, ite_eq_left hs]
  have hneg : ∀ s : ℝ, s < 0 → W s = -AMinus * Real.exp (s / tauMinus) := by
    intro s hs
    rw [hWdef]
    simp only [learningWindow, ite_eq_right (not_lt.mpr hs.le), ite_eq_left hs]
  have hzero : W 0 = 0 := by
    rw [hWdef]
    simp only [learningWindow, ite_eq_right (lt_irrefl (0 : ℝ))]
  have hsum : (schedule.map fun pair => W (pair.2 - pair.1)).sum =
      (post.map fun tPost => (pre.map fun tPre => W (tPost - tPre)).sum).sum := by
    have hperm := List.Perm.map (fun pair : ℝ × ℝ => W (pair.2 - pair.1)) hPairs
    rw [hperm.sum_eq]
    exact sum_product_map W pre post
  have h0 : weightAfter W wMax initial schedule 0 = initial := by
    simp only [weightAfter, List.take_zero, List.foldl_nil]
  have hstep : ∀ i : Fin schedule.length,
      weightAfter W wMax initial schedule (i.val + 1) =
        min wMax (max 0 (weightAfter W wMax initial schedule i.val +
          W ((schedule[i.val]'i.isLt).2 - (schedule[i.val]'i.isLt).1))) := by
    intro i
    simp only [weightAfter, List.take_succ_eq_append_getElem i.isLt, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  have hbound : ∀ n : ℕ, n ≤ schedule.length →
      weightAfter W wMax initial schedule n ∈ Set.Icc 0 wMax := by
    intro n _
    simp only [weightAfter]
    exact foldl_weight_mem W wMax hWMax.le initial hInitial _
  have htime : ∀ t : ℝ, weightAt W wMax initial schedule t =
      weightAfter W wMax initial schedule
        ((schedule.takeWhile fun pair => decide (applicationTime pair ≤ t))).length := by
    intro t
    have hmono : ∀ a b : ℝ × ℝ, applicationTime a ≤ applicationTime b →
        decide (applicationTime a ≤ t) = false → decide (applicationTime b ≤ t) = false := by
      intro a b hab ha
      exact decide_eq_false fun hle => of_decide_eq_false ha (le_trans hab hle)
    have htf := takeWhile_eq_filter_of_monotone schedule
      (fun pair : ℝ × ℝ => decide (applicationTime pair ≤ t)) applicationTime hChronological
      hmono
    have htk : schedule.take
          ((schedule.takeWhile fun pair => decide (applicationTime pair ≤ t))).length =
        schedule.filter fun pair => decide (applicationTime pair ≤ t) := by
      rw [(List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm, htf]
    simp only [weightAt, weightAfter]
    rw [(List.take_eq_self_iff _).mpr (List.length_filter_le _ _), htk]
  exact ⟨hpos, hneg, hzero, hInt, hval, hsum, h0, hstep, hbound, htime⟩

end WantedExt.Biology.PairBasedSTDPWanted
