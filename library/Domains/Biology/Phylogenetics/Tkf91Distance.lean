/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distance estimation from TKF91 sequence lengths

A single pair of leaf lengths does not reliably distinguish two fixed positive cherry heights.
We construct a common submeasure of the two observation laws whose mass stays bounded away
from zero as the insertion rate tends to the deletion rate.

For a fixed root length `M`, condition on the number `j` of mortal links with positive progeny.
This count is binomial. The `j` positive families and the immortal link contribute `j + 1`
geometric counts, so the mass at leaf length `k` is a sum of products of two binomial masses.
Stirling's bounds give a lower bound of order `1 / √M` on the same window of leaf lengths
for both heights. Taking two independent draws on this window and averaging over a range of
root lengths of positive stationary mass yields the common submeasure. For any estimator, the
sum of its error probabilities conditional on the two distinct heights is at least the common
mass. At one of the heights, the error probability is therefore at least half that mass.

## References

* [W.-T. L. Fan, B. Legried and S. Roch, *Impossibility of consistent distance estimation from
  sequence lengths under the TKF91 model* (arXiv v1, §2, Definitions 1–2 and (2); §3, Theorem 1
  and the unnumbered paragraph on two-law testing after (3); §4, Lemma 4 and
  Step 3)][fan2020lengths].
  We derive the corollary here for any prior on positive heights with at least two distinct atoms.
* [J. L. Thorne, H. Kishino and J. Felsenstein, *An evolutionary model for maximum likelihood
  alignment of DNA sequences* (equations (8)–(10))][thorne1991alignment].
-/

namespace WantedExt.Biology.Tkf91DistanceWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

@[expose] public section

/-- The TKF91 parameter β(t) = (1 - e^{-(μ - λ) t}) / (μ - λ e^{-(μ - λ) t}),
written `tkfBeta lam μ t` and defined for all real arguments. -/
noncomputable def tkfBeta (lam μ t : ℝ) : ℝ :=
  (1 - Real.exp (-(μ - lam) * t)) / (μ - lam * Real.exp (-(μ - lam) * t))

/-- Descendants of one mortal link, including itself if it survives, in the
linear birth–death process with birth rate `lam` and death rate `μ` per link.
For `0 < lam < μ` and `t ≥ 0`, the mass at zero is `μ * tkfBeta lam μ t`;
conditional on a positive count, the count is one plus a geometric random count
with success probability `1 - lam * tkfBeta lam μ t`. The interval projection
only totalizes the formula outside this parameter domain. -/
noncomputable def mortalDescendantLaw (lam μ t : ℝ) : Measure ℕ :=
  let β := tkfBeta lam μ t
  ENNReal.ofReal (μ * β) • Measure.dirac 0 +
    ENNReal.ofReal (1 - μ * β) •
      Measure.map Nat.succ
        (geometricMeasure (Set.projIcc 0 1 zero_le_one (1 - lam * β)))

/-- TKF91 length at time `t`, conditional on root length `M`. For
`0 < lam < μ` and `t ≥ 0`, sum the independent descendants of the `M` mortal
links and an independent geometric count for the immortal link: the number of failures before
the first success, with success probability `1 - lam * tkfBeta lam μ t`. This is
birth–death with immigration: rates `lam * (M + 1)` and `μ * M` from state `M`.
Substitutions and alphabet states do not affect this length law. -/
noncomputable def lengthTransition (lam μ t : ℝ) (M : ℕ) : Measure ℕ :=
  Measure.map (fun x : ℕ × (Fin M → ℕ) => x.1 + ∑ i, x.2 i)
    ((geometricMeasure
      (Set.projIcc 0 1 zero_le_one (1 - lam * tkfBeta lam μ t))).prod
      (Measure.pi fun _ : Fin M => mortalDescendantLaw lam μ t))

/-- Joint leaf-length law of a cherry of height `h`. For `0 < lam < μ`
and `h ≥ 0`, the root has stationary mass `(1 - lam / μ) * (lam / μ)^M`. Both branches
start from that same root length
and evolve independently conditional on it. The leaf-to-leaf distance is `2 * h`.
The interval projection totalizes the root parameter outside the stated domain. -/
noncomputable def cherryLengthLaw (lam μ h : ℝ) : Measure (ℕ × ℕ) :=
  Measure.sum fun M : ℕ =>
    (geometricMeasure (Set.projIcc 0 1 zero_le_one (1 - lam / μ)) {M}) •
      (lengthTransition lam μ h M).prod (lengthTransition lam μ h M)

/-- Probability that the length-only estimator `f` returns the true height,
averaged over the height prior. The conditional observation law is
`cherryLengthLaw lam μ h`. Every function on `ℕ × ℕ` is measurable. -/
noncomputable def lengthEstimationSuccess (lam μ : ℝ) (prior : Measure ℝ)
    (f : ℕ × ℕ → ℝ) : ℝ :=
  ∫ h : ℝ, (cherryLengthLaw lam μ h).real {y | f y = h} ∂prior

end

open Real PowerSeries Finset Filter Topology
open scoped ENNReal

-- A uniform logarithmic form of the two-sided factorial estimate.
private lemma factorial_error : ∃ K : ℝ, ∀ n : ℕ, 0 < n →
    |Real.log n.factorial - ((n : ℝ) * Real.log n - n + Real.log n / 2)| ≤ K := by
  let K := |Real.log (Stirling.stirlingSeq 1)| + |Real.log (Real.sqrt Real.pi)| + |Real.log 2|
  refine ⟨K, ?_⟩
  rintro (_ | n) hn
  · omega
  have hu : Stirling.stirlingSeq (n + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  have hl := Stirling.sqrt_pi_le_stirlingSeq (Nat.succ_ne_zero n)
  have hu' := Real.log_le_log (Stirling.stirlingSeq'_pos n) hu
  have hl' := Real.log_le_log (Real.sqrt_pos.2 Real.pi_pos) hl
  rw [Stirling.log_stirlingSeq_formula, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (by positivity)] at hu' hl'
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp] at hu' hl'
  dsimp only [K]
  rw [abs_le]
  constructor <;> linarith [le_abs_self (Real.log (Stirling.stirlingSeq 1)),
    neg_abs_le (Real.log (Real.sqrt Real.pi)), abs_nonneg (Real.log (Real.sqrt Real.pi)),
    abs_nonneg (Real.log (Stirling.stirlingSeq 1)), le_abs_self (Real.log 2),
    neg_abs_le (Real.log 2)]

private noncomputable def binWeight (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

-- log x ≤ x - 1 bounds the binary relative entropy by its chi-square analogue.
private lemma entropy_bound {x y n p : ℝ} (hx : 0 < x) (hy : 0 < y) (hn : x + y = n)
    (hp : 0 < p) (hq : p < 1) :
    x * Real.log (x / (n * p)) + y * Real.log (y / (n * (1 - p))) ≤
      (x - n * p) ^ 2 / (n * p * (1 - p)) := by
  have hn' : 0 < n := by linarith
  have hq' : 0 < 1 - p := by linarith
  calc
    _ ≤ x * (x / (n * p) - 1) + y * (y / (n * (1 - p)) - 1) := by
      gcongr <;> exact Real.log_le_sub_one_of_pos (by positivity)
    _ = _ := by
      rw [show y = n - x by linarith]
      field_simp
      ring

-- Uniform pointwise lower bound on any fixed central window, including varying bias.
private lemma central_binomial {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ) (p : ℝ), 0 < k → k < n → δ ≤ p → δ ≤ 1 - p →
      |(k : ℝ) - n * p| ≤ 4 * Real.sqrt n → c / Real.sqrt n ≤ binWeight n k p := by
  obtain ⟨K, hfac⟩ := factorial_error
  refine ⟨Real.exp (-3 * K - 16 / δ ^ 2), Real.exp_pos _, ?_⟩
  intro n k p hk hkn hp hq hdev
  let m := n - k
  have hm : 0 < m := Nat.sub_pos_of_lt hkn
  have hn : 0 < n := hk.trans hkn
  have hkm : (k : ℝ) + m = n := by
    dsimp [m]
    rw [Nat.cast_sub hkn.le]
    ring
  have hp' : 0 < p := hδ.trans_le hp
  have hq' : 0 < 1 - p := hδ.trans_le hq
  have hnr : 0 < (n : ℝ) := by positivity
  have hkr : 0 < (k : ℝ) := by positivity
  have hmr : 0 < (m : ℝ) := by positivity
  have hdiv := entropy_bound hkr hmr hkm hp' (by linarith : p < 1)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hp'.ne',
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hq'.ne'] at hdiv
  have hsquare : ((k : ℝ) - n * p) ^ 2 ≤ 16 * n := by
    nlinarith [sq_le_sq₀ (abs_nonneg ((k : ℝ) - n * p)) (by positivity) |>.2 hdev,
      sq_abs ((k : ℝ) - n * p), Real.sq_sqrt hnr.le]
  have hratio : ((k : ℝ) - n * p) ^ 2 / (n * p * (1 - p)) ≤ 16 / δ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (16 * n) * δ ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hp hq hδ.le hp'.le) hnr.le]
  have hf : (n.choose k : ℝ) * k.factorial * m.factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn.le
  have hC : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hlog := congrArg Real.log hf
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' (by positivity)] at hlog
  have hlogk := Real.log_le_log hkr (le_of_lt (by exact_mod_cast hkn : (k : ℝ) < n))
  have hlogm := Real.log_le_log hmr (by linarith : (m : ℝ) ≤ n)
  change _ ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ m
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_sqrt hnr.le,
    Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' (by positivity),
    Real.log_pow, Real.log_pow]
  nlinarith only [hlog, hdiv, hratio, hlogk, hlogm, (abs_le.mp (hfac n hn)).1,
    (abs_le.mp (hfac k hk)).2, (abs_le.mp (hfac m hm)).2,
    congrArg (fun u : ℝ => u * Real.log n) hkm, hkm]

-- Sum over a window of about √M possible positive family counts just above M * s.
-- Both binomials are central there when k is within √M of M.
private lemma central_branch {δ : ℝ} (hδ : 0 < δ) : ∃ d : ℝ, 0 < d ∧
    ∀ (M k : ℕ) (s p : ℝ), 1 ≤ Real.sqrt M → 4 ≤ δ * Real.sqrt M →
      δ ≤ s → s ≤ p → δ ≤ 1 - p → (M : ℝ) * (p - s) ≤ 1 → M ≤ k →
      (k : ℝ) ≤ M + Real.sqrt M → d / Real.sqrt M ≤
        p * ∑ j ∈ range (M + 1), binWeight M j s * binWeight k j p := by
  obtain ⟨c, hc, H⟩ := central_binomial hδ
  refine ⟨δ * c * c / 2, by positivity, ?_⟩
  intro M k s p h1 h4 hs hsp hp hdiff hMk hk
  let R := Real.sqrt (M : ℝ)
  have hR : 1 ≤ R := h1
  have hR0 : 0 < R := by linarith
  have hR2 : R ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg M)
  have hδM : 4 * R ≤ δ * M := by nlinarith [mul_le_mul_of_nonneg_right h4 hR0.le]
  have hM : 0 < (M : ℝ) := by nlinarith [sq_pos_of_pos hR0]
  have hmk : (M : ℝ) ≤ k := by exact_mod_cast hMk
  have hrootk : R ≤ Real.sqrt k := Real.sqrt_le_sqrt hmk
  have hrootk' : Real.sqrt k ≤ 2 * R := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hs0 : 0 < s := hδ.trans_le hs
  have hp0 := hs0.trans_le hsp
  let a := ⌊M * s⌋₊ + 1
  let w := ⌊R⌋₊ + 1
  let J := Ico a (a + w)
  have ha : M * s < (a : ℝ) := by simpa [a] using Nat.lt_floor_add_one (M * s)
  have ha' : (a : ℝ) ≤ M * s + 1 := by
    dsimp [a]
    push_cast
    linarith [Nat.floor_le (mul_nonneg hM.le hs0.le)]
  have hw : R < (w : ℝ) := by simpa [w] using Nat.lt_floor_add_one R
  have hw' : (w : ℝ) ≤ R + 1 := by
    dsimp [w]
    push_cast
    linarith [Nat.floor_le hR0.le]
  have hj (j : ℕ) (h : j ∈ J) : 0 < j ∧ j < M ∧ |(j : ℝ) - M * s| ≤ 4 * R ∧
      |(j : ℝ) - k * p| ≤ 4 * Real.sqrt k := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp h
    have lo' : (a : ℝ) ≤ j := by exact_mod_cast lo
    have hi' : (j : ℝ) < a + (w : ℝ) := by exact_mod_cast hi
    have hjs : (M : ℝ) * s < j := by linarith
    have hj' : (j : ℝ) < M := by nlinarith [mul_nonneg hM.le (show 0 ≤ 1 - s - δ by linarith)]
    refine ⟨by exact_mod_cast ((mul_pos hM hs0).trans hjs), by exact_mod_cast hj',
      abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hmk) (show 0 ≤ 1 - p by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hmk) hp0.le, mul_nonneg hM.le (sub_nonneg.mpr hsp)]
  have hsum : (w : ℝ) * ((c / R) * (c / (2 * R))) ≤
      ∑ j ∈ range (M + 1), binWeight M j s * binWeight k j p := by
    calc
      _ = ∑ _j ∈ J, (c / R) * (c / (2 * R)) := by simp [J]
      _ ≤ ∑ j ∈ J, binWeight M j s * binWeight k j p := by
         apply sum_le_sum
         intro j hjJ
         obtain ⟨hj0, hjM, hjs, hjp⟩ := hj j hjJ
         have hleft := H M j s hj0 hjM hs (by linarith) hjs
         have hright := H k j p hj0 (hjM.trans_le hMk) (hs.trans hsp) hp hjp
         exact mul_le_mul hleft
           ((div_le_div_of_nonneg_left hc.le (hR0.trans_le hrootk) hrootk').trans hright)
           (by positivity) ((div_nonneg hc.le hR0.le).trans hleft)
      _ ≤ _ := by
         apply sum_le_sum_of_subset_of_nonneg (fun j h =>
           mem_range.mpr ((hj j h).2.1.trans (Nat.lt_succ_self M)))
         intro j _ _
         unfold binWeight
         have : 0 ≤ 1 - s := by linarith
         have : 0 ≤ 1 - p := by linarith
         positivity
  calc
    δ * c * c / 2 / R = δ * (R * ((c / R) * (c / (2 * R)))) := by field_simp
    _ ≤ p * ((w : ℝ) * ((c / R) * (c / (2 * R)))) := by gcongr; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hp0.le

-- Probability normalization uses only the physical parameter domain.
private lemma death_mem {l μ t : ℝ} (hl : 0 < l) (hlt : l < μ) (ht : 0 ≤ t) :
    μ * tkfBeta l μ t ∈ Set.Ico 0 1 := by
  let E := Real.exp (-(μ - l) * t)
  have hE : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have hd : 0 < μ - l * E := by nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hE1)]
  change 0 ≤ μ * ((1 - E) / (μ - l * E)) ∧ μ * ((1 - E) / (μ - l * E)) < 1
  rw [← mul_div_assoc]
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le, (div_lt_one hd).mpr ?_⟩
  nlinarith [mul_pos (sub_pos.mpr hlt) hE]

private lemma mortal_prob {l μ t : ℝ} (hl : 0 < l) (hlt : l < μ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (mortalDescendantLaw l μ t) := by
  have h := death_mem hl hlt ht
  refine ⟨?_⟩
  simp only [mortalDescendantLaw, add_apply, smul_apply, measure_univ,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h.1 (sub_nonneg.mpr h.2.le), add_sub_cancel, ENNReal.ofReal_one]

private lemma transition_prob {l μ t : ℝ} (hl : 0 < l) (hlt : l < μ) (ht : 0 ≤ t) (M : ℕ) :
    IsProbabilityMeasure (lengthTransition l μ t M) := by
  have := mortal_prob hl hlt ht
  unfold lengthTransition
  infer_instance

private lemma cherry_prob {l μ t : ℝ} (hl : 0 < l) (hlt : l < μ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (cherryLengthLaw l μ t) := by
  have := transition_prob hl hlt ht
  refine ⟨?_⟩
  simp only [cherryLengthLaw, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← measure_iUnion (fun _ _ h => Set.disjoint_singleton.mpr h)
    (fun n : ℕ => measurableSet_singleton n)]
  rw [show (⋃ i : ℕ, {i}) = Set.univ by ext; simp, measure_univ]

-- Both binomial biases stay inside a compact subinterval of (0, 1). Their difference
-- is at most the success probability of the stationary root law.
private lemma bias_bounds {μ t : ℝ} (hμ : 0 < μ) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ l in nhdsWithin μ (Set.Ioo 0 μ),
      let s := 1 - μ * tkfBeta l μ t
      let p := 1 - l * tkfBeta l μ t
      δ ≤ s ∧ s ≤ p ∧ δ ≤ 1 - p ∧ p - s ≤ 1 - l / μ := by
  let D := 1 + 2 * μ * t
  have hD : 0 < D := by
    dsimp [D]
    positivity
  refine ⟨min (1 / D) ((μ * t / 2) / D), lt_min (by positivity) (by positivity), ?_⟩
  have near : ∀ᶠ l in nhdsWithin μ (Set.Ioo 0 μ), μ / 2 < l ∧ μ - 1 / t < l :=
    ((lt_mem_nhds (by linarith : μ / 2 < μ)).and
      (lt_mem_nhds (by linarith [one_div_pos.mpr ht] : μ - 1 / t < μ))).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, near] with l hl hnear
  rcases hl with ⟨hl, hlt⟩
  rcases hnear with ⟨hlhalf, hltime⟩
  let d := μ - l
  have hd : 0 < d := sub_pos.mpr hlt
  let u := (Real.exp (d * t) - 1) / d
  have hdt : d * t ≤ 1 := by
    have h : d < 1 / t := by
      dsimp [d]
      linarith
    exact ((lt_div_iff₀ ht).mp h).le
  have hu : t ≤ u := (le_div_iff₀ hd).mpr (by linarith [Real.add_one_le_exp (d * t), mul_comm d t])
  have hu' : u ≤ 2 * t := by
    apply (div_le_iff₀ hd).mpr
    have habs := Real.abs_exp_sub_one_le (x := d * t) (by rwa [abs_of_pos (mul_pos hd ht)])
    rw [abs_of_pos (mul_pos hd ht)] at habs
    linarith [le_abs_self (Real.exp (d * t) - 1), mul_comm d t]
  have hu0 := ht.trans_le hu
  have hden : 0 < 1 + μ * u := by positivity
  have hden' : 1 + μ * u ≤ D := by
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left hu' hμ.le]
  have hβ : tkfBeta l μ t = u / (1 + μ * u) := by
    have hlt' : 0 < μ * Real.exp (d * t) - l := by
      have := Real.one_le_exp (mul_nonneg hd.le ht.le)
      nlinarith [mul_nonneg hμ.le (show 0 ≤ Real.exp (d * t) - 1 by linarith)]
    unfold tkfBeta
    change (1 - Real.exp (-d * t)) / (μ - l * Real.exp (-d * t)) = _
    rw [neg_mul, Real.exp_neg]
    dsimp [u]
    field_simp [hd.ne', hμ.ne', (Real.exp_pos (d * t)).ne']
    dsimp [d]
    ring
  dsimp only
  rw [hβ, show 1 - μ * (u / (1 + μ * u)) = 1 / (1 + μ * u) by field_simp; ring]
  have hsl : 1 / D ≤ 1 / (1 + μ * u) := one_div_le_one_div_of_le hden hden'
  have hpq : (μ * t / 2) / D ≤ l * (u / (1 + μ * u)) := by
    rw [← mul_div_assoc]
    apply div_le_div₀ (by positivity) _ hden hden'
    nlinarith [mul_le_mul (le_of_lt hlhalf) hu ht.le hl.le]
  have hlow := (min_le_right (1 / D) ((μ * t / 2) / D)).trans hpq
  refine ⟨(min_le_left _ _).trans hsl, ?_, by linarith, ?_⟩
  · rw [le_sub_iff_add_le, show l * (u / (1 + μ * u)) = (l * u) / (1 + μ * u) by ring,
      ← add_div, div_le_one hden]
    nlinarith [mul_le_mul_of_nonneg_right hlt.le hu0.le]
  · rw [← mul_div_assoc]
    field_simp [hden.ne', hμ.ne']
    nlinarith

-- The geometric generating series without its constant normalization factor p.
private noncomputable def geomSeries (p : ℝ) : PowerSeries ℝ :=
  rescale (1 - p) ((invOneSubPow ℝ 1).val)

private lemma geomSeries_pow (p : ℝ) (j n : ℕ) :
    coeff n (geomSeries p ^ (j + 1)) = (1 - p) ^ n * ((j + n).choose j : ℝ) := by
  have h (m : ℕ) : invOneSubPow ℝ 1 ^ m = invOneSubPow ℝ m := by
    induction m with
    | zero => simp [invOneSubPow_zero]
    | succ m ih => rw [pow_succ, ih, ← invOneSubPow_add]
  rw [geomSeries, ← map_pow]
  change coeff n (rescale (1 - p) ((invOneSubPow ℝ 1 ^ (j + 1)).val)) = _
  rw [h, coeff_rescale, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]

private lemma geomSeries_coeff (p : ℝ) (n : ℕ) : coeff n (geomSeries p) = (1 - p) ^ n := by
  simpa using geomSeries_pow p 0 n

-- Extract the coefficient of X^k after expanding the M mortal families by the binomial theorem.
private lemma branch_series_coeff (s p : ℝ) (M k : ℕ) :
    coeff k (C p * geomSeries p * (C (s * p) * geomSeries p * X + C (1 - s)) ^ M) =
      p * ∑ j ∈ range (M + 1), binWeight M j s * binWeight k j p := by
  rw [add_pow, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hterm : C p * geomSeries p *
      ((C (s * p) * geomSeries p * X) ^ j * C (1 - s) ^ (M - j) * (M.choose j : PowerSeries ℝ)) =
      C (p * (s * p) ^ j * (1 - s) ^ (M - j) * (M.choose j : ℝ)) *
      (geomSeries p ^ (j + 1) * X ^ j) := by
    simp only [map_mul, map_pow, map_natCast, mul_pow, pow_succ]
    ring
  rw [hterm, coeff_C_mul, coeff_mul_X_pow']
  by_cases hj : j ≤ k
  · rw [ite_eq_left hj, geomSeries_pow, Nat.add_sub_of_le hj]
    simp only [binWeight, mul_pow]
    ring
  · simp [hj, binWeight, Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]

-- Taking coefficients of a product amounts to summing singleton masses over the fiber.
private lemma coeff_branch (G D : Measure ℕ) [IsProbabilityMeasure G] [IsProbabilityMeasure D]
    (A B : PowerSeries ℝ) (hA : ∀ i, coeff i A = G.real {i})
    (hB : ∀ i, coeff i B = D.real {i}) (M k : ℕ) :
    (Measure.map (fun x : ℕ × (Fin M → ℕ) => x.1 + ∑ i, x.2 i)
      (G.prod (Measure.pi fun _ : Fin M => D))).real {k} = coeff k (A * B ^ M) := by
  classical
  let e : (Fin (M + 1) →₀ ℕ) ≃ (ℕ × (Fin M → ℕ)) := Finsupp.equivFunOnFinite.trans
    (Fin.consEquiv fun _ => ℕ).symm
  let S := (Finset.univ : Finset (Fin (M + 1))).finsuppAntidiag k
  have hfiber : (fun x : ℕ × (Fin M → ℕ) => x.1 + ∑ i, x.2 i) ⁻¹' {k} =
      ↑(S.map e.toEmbedding) := by
    ext x
    rw [Finset.mem_coe, Finset.mem_map_equiv]
    change (x.1 + ∑ i, x.2 i = k) ↔ _
    simp only [S, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
    rw [Fin.sum_univ_succ]
    rfl
  let P : Fin (M + 1) → PowerSeries ℝ := Fin.cons A (fun _ => B)
  have hprod : (∏ i, P i) = A * B ^ M := by simp [P, Fin.prod_univ_succ]
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton k),
    hfiber, ← sum_measureReal_singleton, Finset.sum_map, ← hprod, PowerSeries.coeff_prod]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (G.prod (Measure.pi _)).real {(j 0, fun i : Fin M => j i.succ)} = _
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod, measureReal_def, measureReal_def,
    Measure.pi_singleton, ENNReal.toReal_prod, Fin.prod_univ_succ]
  simp only [P, Fin.cons_zero, Fin.cons_succ, hA, hB]
  rfl

-- The survival count is binomial. Conditional on it, the extra geometric counts give the
-- second binomial coefficient, including the contribution of the immortal link.
private lemma branch_formula {l μ t : ℝ} (hl : 0 < l) (hlt : l < μ) (ht : 0 ≤ t)
    (M k : ℕ) {s p : ℝ} (hs : s = 1 - μ * tkfBeta l μ t) (hp : p = 1 - l * tkfBeta l μ t)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (lengthTransition l μ t M).real {k} = p * ∑ j ∈ Finset.range (M + 1),
      binWeight M j s * binWeight k j p := by
  have hd := death_mem hl hlt ht
  have hs0 : 0 ≤ s := by linarith [hd.2]
  have hd0 : 0 ≤ 1 - s := by linarith [hd.1]
  have he : μ * tkfBeta l μ t = 1 - s := by linarith
  let u : Set.Icc (0 : ℝ) 1 := ⟨p, hp0.le, hp1⟩
  have hproj : Set.projIcc 0 1 zero_le_one (1 - l * tkfBeta l μ t) = u := by
    rw [← hp, Set.projIcc_of_mem zero_le_one ⟨hp0.le, hp1⟩]
  have hne : u ≠ 0 := fun h => hp0.ne' (congrArg Subtype.val h)
  have := mortal_prob hl hlt ht
  rw [← branch_series_coeff, lengthTransition, hproj]
  apply coeff_branch
  · intro i
    rw [coeff_C_mul, geomSeries_coeff, geometricMeasure_real_singleton hne]
    exact mul_comm _ _
  · intro i
    have hM : mortalDescendantLaw l μ t = ENNReal.ofReal (1 - s) • Measure.dirac 0 +
        ENNReal.ofReal s • Measure.map Nat.succ (geometricMeasure u) := by
      simp only [mortalDescendantLaw, he, sub_sub_cancel, hproj]
    rw [hM, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hs0, ENNReal.toReal_ofReal hd0,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), map_add, coeff_C]
    cases i with
    | zero => simp [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator, Set.preimage]
    | succ i =>
      rw [← pow_one (X : PowerSeries ℝ), coeff_mul_X_pow, coeff_C_mul, geomSeries_coeff]
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
      rw [show Nat.succ ⁻¹' {i + 1} = {i} by ext x; simp,
        ← measureReal_def (μ := geometricMeasure u), geometricMeasure_real_singleton hne]
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator, u]
      ring

private lemma partial_measure_sum {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (f g : ι → Measure α) (h : ∀ i ∈ S, f i ≤ g i) : ∑ i ∈ S, f i ≤ Measure.sum g := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [_root_.sum_apply, Measure.sum_apply _ hA]
  exact (Finset.sum_le_sum (fun i hi => h i hi A)).trans (sum_le_tsum _)

-- A constant mass on each integral length from M through M + ⌊√M⌋.
private noncomputable def flat (d : ℝ) (M : ℕ) : Measure ℕ :=
  ∑ j ∈ Icc M (M + ⌊Real.sqrt M⌋₊), ENNReal.ofReal (d / Real.sqrt M) • Measure.dirac j

private lemma flat_le {d : ℝ} {M : ℕ} (P : Measure ℕ) [IsFiniteMeasure P]
    (h : ∀ k, M ≤ k → (k : ℝ) ≤ M + Real.sqrt M → d / Real.sqrt M ≤ P.real {k}) :
    flat d M ≤ P := by
  conv_rhs => rw [← P.sum_smul_dirac]
  apply partial_measure_sum
  intro j hj
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hj
  have hhi' : (j : ℝ) ≤ M + (⌊Real.sqrt M⌋₊ : ℕ) := by exact_mod_cast hhi
  have hmass := h j hlo (by linarith [Nat.floor_le (Real.sqrt_nonneg (M : ℝ))])
  intro A
  exact mul_le_mul_left ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mpr hmass) _

private lemma flat_mass {d : ℝ} (hd : 0 ≤ d) {M : ℕ} (hM : 0 < Real.sqrt M) :
    ENNReal.ofReal d ≤ flat d M Set.univ := by
  simp only [flat, _root_.sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    sum_const, Nat.card_Icc, show M + ⌊Real.sqrt M⌋₊ + 1 - M = ⌊Real.sqrt M⌋₊ + 1 by omega,
    nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := Nat.lt_floor_add_one (Real.sqrt M)
  push_cast
  calc
    _ = Real.sqrt M * (d / Real.sqrt M) := by field_simp
    _ ≤ _ := by gcongr

-- A window of N root lengths, each with probability at least r/2. The upper endpoint
-- remains below 1/(2r), where Bernoulli's inequality suffices for this lower bound.
private lemma root_window {μ K : ℝ} (hμ : 0 < μ) (hK : 0 ≤ K) :
    ∀ᶠ l in nhdsWithin μ (Set.Ioo 0 μ), let r := 1 - l / μ
      ∃ N : ℕ, K ≤ N ∧ (1 / 8 : ℝ) ≤ N * r ∧ (2 * N : ℕ) * r ≤ 1 / 2 := by
  let b := 1 / (8 * (K + 1))
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have near : ∀ᶠ l in nhdsWithin μ (Set.Ioo 0 μ), μ * (1 - b) < l :=
    (lt_mem_nhds (by nlinarith [mul_pos hμ hb] : μ * (1 - b) < μ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, near] with l hl hnear
  let r := 1 - l / μ
  have hr : 0 < r := sub_pos.mpr ((div_lt_one hμ).mpr hl.2)
  have hrb : r ≤ b := by
    dsimp [r]
    rw [sub_le_comm, le_div_iff₀ hμ]
    linarith [mul_comm μ (1 - b)]
  have hsmall : r * (8 * (K + 1)) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 8 * (K + 1))).mp hrb
  have hr8 : r ≤ 1 / 8 := by nlinarith [mul_nonneg hr.le hK]
  let N := ⌊1 / (4 * r)⌋₊
  have hlo : 1 / (4 * r) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhi : (N : ℝ) ≤ 1 / (4 * r) := Nat.floor_le (by positivity)
  have hx := (div_lt_iff₀ (by positivity : 0 < 4 * r)).mp hlo
  have hy := (le_div_iff₀ (by positivity : 0 < 4 * r)).mp hhi
  refine ⟨N, ?_, by change _ ≤ (N : ℝ) * r; nlinarith, ?_⟩
  · by_contra! h
    nlinarith [mul_lt_mul_of_pos_right h hr]
  · change ((2 * N : ℕ) : ℝ) * r ≤ _
    push_cast; linarith

private lemma root_weight {l μ : ℝ} (hl : 0 < l) (hlt : l < μ) (M : ℕ) {r : ℝ}
    (hr : r = 1 - l / μ) (hMr : (M : ℝ) * r ≤ 1 / 2) :
    ENNReal.ofReal (r / 2) ≤ geometricMeasure (Set.projIcc 0 1 zero_le_one (1 - l / μ)) {M} := by
  have hμ := hl.trans hlt
  have hr0 : 0 < r := by
    rw [hr]
    exact sub_pos.mpr ((div_lt_one hμ).mpr hlt)
  have hr1 : r ≤ 1 := by
    rw [hr]
    linarith [div_nonneg hl.le hμ.le]
  let u : Set.Icc (0 : ℝ) 1 := ⟨r, hr0.le, hr1⟩
  have hu : u ≠ 0 := fun h => hr0.ne' (congrArg Subtype.val h)
  rw [← hr, Set.projIcc_of_mem zero_le_one u.property, geometricMeasure_singleton hu]
  apply ENNReal.ofReal_le_ofReal
  change r / 2 ≤ (1 - r) ^ M * r
  have h := one_add_mul_sub_le_pow (by linarith : -1 ≤ 1 - r) M
  have : 1 / 2 ≤ (1 - r) ^ M := by linarith only [hMr, h]
  nlinarith [mul_le_mul_of_nonneg_right this hr0.le]

private lemma joint_minorant {μ a b : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ l in nhdsWithin μ (Set.Ioo 0 μ), ∃ m : Measure (ℕ × ℕ),
      m ≤ cherryLengthLaw l μ a ∧ m ≤ cherryLengthLaw l μ b ∧ ε ≤ m.real Set.univ := by
  obtain ⟨δa, hδa, hA⟩ := bias_bounds hμ ha
  obtain ⟨δb, hδb, hB⟩ := bias_bounds hμ hb
  let δ := min δa δb
  have hδ : 0 < δ := lt_min hδa hδb
  obtain ⟨d, hd, H⟩ := central_branch hδ
  refine ⟨d * d / 16, by positivity, ?_⟩
  filter_upwards [hA, hB, root_window hμ (sq_nonneg (4 / δ + 1)), self_mem_nhdsWithin]
    with l hA hB hn hl
  obtain ⟨N, hN, hlo, hhi⟩ := hn
  let r := 1 - l / μ
  have hr : 0 < r := sub_pos.mpr ((div_lt_one hμ).mpr hl.2)
  let S := Ico N (2 * N)
  -- The same uniform measure on the leaf window works at either height.
  let m : Measure (ℕ × ℕ) := ∑ M ∈ S, ENNReal.ofReal (r / 2) • (flat d M).prod (flat d M)
  have hroot {M} (h : M ∈ S) : 1 ≤ Real.sqrt M ∧ 4 ≤ δ * Real.sqrt M ∧ (M : ℝ) * r ≤ 1 / 2 := by
    obtain ⟨hlo', hhi'⟩ := mem_Ico.mp h
    have hM : (4 / δ + 1) ^ 2 ≤ M := hN.trans (by exact_mod_cast hlo')
    have hx := Real.sqrt_le_sqrt hM
    rw [Real.sqrt_sq (by positivity)] at hx
    have hth : 4 / δ ≤ Real.sqrt M := by linarith
    exact ⟨by linarith [div_pos (by norm_num : 0 < (4 : ℝ)) hδ],
      by simpa only [mul_comm δ] using (div_le_iff₀ hδ).mp hth,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hhi'.le) hr.le).trans hhi⟩
  have bound (t : ℝ) (ht : 0 < t)
      (hs : δ ≤ 1 - μ * tkfBeta l μ t) (hsp : 1 - μ * tkfBeta l μ t ≤ 1 - l * tkfBeta l μ t)
      (hp : δ ≤ 1 - (1 - l * tkfBeta l μ t))
      (hdiff : (1 - l * tkfBeta l μ t) - (1 - μ * tkfBeta l μ t) ≤ r) :
      m ≤ cherryLengthLaw l μ t := by
    apply partial_measure_sum
    intro M hMS
    obtain ⟨h1, h4, hMr⟩ := hroot hMS
    have := transition_prob hl.1 hl.2 ht.le M
    have hflat : flat d M ≤ lengthTransition l μ t M := by
      apply flat_le
      intro k hMk hk
      rw [branch_formula hl.1 hl.2 ht.le M k rfl rfl (by linarith) (by linarith)]
      apply H M k _ _ h1 h4 hs hsp hp _ hMk hk
      exact (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg M)).trans (by linarith)
    intro A
    exact mul_le_mul' (root_weight hl.1 hl.2 M rfl hMr) ((Measure.prod_mono hflat hflat) A)
  obtain ⟨hsa, hspa, hpa, hda⟩ := hA
  obtain ⟨hsb, hspb, hpb, hdb⟩ := hB
  have hma := bound a ha ((min_le_left _ _).trans hsa) hspa ((min_le_left _ _).trans hpa) hda
  have hmb := bound b hb ((min_le_right _ _).trans hsb) hspb ((min_le_right _ _).trans hpb) hdb
  have := cherry_prob hl.1 hl.2 ha.le
  have := isFiniteMeasure_of_le _ hma
  refine ⟨m, hma, hmb, (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top m _)).mp ?_⟩
  rw [show m Set.univ = ∑ M ∈ S, ENNReal.ofReal (r / 2) * ((flat d M).prod (flat d M)) Set.univ by
    simp only [m, _root_.sum_apply, smul_apply, smul_eq_mul]]
  calc
    ENNReal.ofReal (d * d / 16) ≤ ENNReal.ofReal ((N : ℝ) * (r / 2) * (d * d)) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_le_mul_of_nonneg_right hlo (sq_nonneg d)]
    _ = ∑ _M ∈ S, ENNReal.ofReal (r / 2) * (ENNReal.ofReal d * ENNReal.ofReal d) := by
      have hn : 0 ≤ r / 2 := by positivity
      simp [S, ENNReal.ofReal_mul, hd.le, hn, nsmul_eq_mul, mul_assoc, two_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro M hMS
      have hmass := flat_mass hd.le (lt_of_lt_of_le zero_lt_one (hroot hMS).1)
      have : IsFiniteMeasure (flat d M) := by
        constructor
        simp only [flat, _root_.sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
          sum_const, nsmul_eq_mul]
        finiteness
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      gcongr

private lemma sum_atoms (P : Measure (ℕ × ℕ)) [IsFiniteMeasure P] :
    HasSum (fun y : ℕ × ℕ => P.real {y}) (P.real Set.univ) := by
  have h : ∑' y : ℕ × ℕ, P {y} = P Set.univ := by
    rw [← measure_iUnion (fun _ _ h => Set.disjoint_singleton.mpr h)
      (fun y : ℕ × ℕ => measurableSet_singleton y), show (⋃ i : ℕ × ℕ, {i}) = Set.univ by ext; simp]
  have hs := ENNReal.summable_toReal (h ▸ measure_ne_top P Set.univ)
  refine hs.hasSum_iff.mpr ?_
  rw [← ENNReal.tsum_toReal_eq (fun y => measure_ne_top P {y}), h]
  rfl

private lemma tv_le (P Q m : Measure (ℕ × ℕ)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : m ≤ P) (hQ : m ≤ Q) :
    (1 / 2 : ℝ) * ∑' y : ℕ × ℕ, |P.real {y} - Q.real {y}| ≤ 1 - m.real Set.univ := by
  have := isFiniteMeasure_of_le P hP
  have h (y : ℕ × ℕ) : |P.real {y} - Q.real {y}| ≤ P.real {y} + Q.real {y} - 2 * m.real {y} := by
    have hp := ENNReal.toReal_mono (measure_ne_top P {y}) (hP {y})
    have hq := ENNReal.toReal_mono (measure_ne_top Q {y}) (hQ {y})
    change m.real {y} ≤ P.real {y} at hp
    change m.real {y} ≤ Q.real {y} at hq
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have H := ((sum_atoms P).add (sum_atoms Q)).sub ((sum_atoms m).mul_left 2)
  have hu := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h H.summable
  have hc := hu.tsum_le_tsum h H.summable
  rw [H.tsum_eq, probReal_univ, probReal_univ] at hc
  linarith

private lemma success_le_atom {l μ : ℝ} (hl : 0 < l) (hlt : l < μ) {prior : Measure ℝ}
    [IsProbabilityMeasure prior] (hpos : prior (Set.Ioi 0)ᶜ = 0) (f : ℕ × ℕ → ℝ) (a : ℝ) :
    lengthEstimationSuccess l μ prior f ≤ 1 - prior.real {a} *
      (1 - (cherryLengthLaw l μ a).real {y | f y = a}) := by
  let g (h : ℝ) := (cherryLengthLaw l μ h).real {y | f y = h}
  let D := ({a} : Set ℝ).indicator (fun _ : ℝ => 1 - g a)
  have hi : Integrable D prior := (integrable_const (1 - g a)).indicator (measurableSet_singleton a)
  have hbound : g ≤ᵐ[prior] fun x => 1 - D x := by
    filter_upwards [show Set.Ioi 0 ∈ ae prior from mem_ae_iff.mpr hpos] with x hx
    by_cases ha : x = a
    · subst x; simp [D]
    · have := cherry_prob hl hlt (le_of_lt hx)
      simp [D, g, ha]
  have h := integral_mono_of_nonneg (μ := prior) (f := g) (.of_forall fun _ => measureReal_nonneg)
    ((integrable_const (1 : ℝ)).sub hi) hbound
  change _ ≤ ∫ x, (1 : ℝ) - D x ∂prior at h
  rw [integral_sub (integrable_const (1 : ℝ)) hi, integral_const] at h
  simpa only [lengthEstimationSuccess, D, integral_indicator_const _ (measurableSet_singleton a),
    probReal_univ, smul_eq_mul, one_mul, g] using h

-- At least one of the atoms loses half the mass of the common submeasure, independently of f.
private lemma estimate_le {l μ a b : ℝ} (hl : 0 < l) (hlt : l < μ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) {prior : Measure ℝ} [IsProbabilityMeasure prior] (hpos : prior (Set.Ioi 0)ᶜ = 0)
    (m : Measure (ℕ × ℕ)) (hP : m ≤ cherryLengthLaw l μ a) (hQ : m ≤ cherryLengthLaw l μ b)
    (f : ℕ × ℕ → ℝ) : lengthEstimationSuccess l μ prior f ≤
      1 - min (prior.real {a}) (prior.real {b}) * (m.real Set.univ / 2) := by
  let P := cherryLengthLaw l μ a
  let Q := cherryLengthLaw l μ b
  have : IsProbabilityMeasure P := cherry_prob hl hlt ha.le
  have : IsProbabilityMeasure Q := cherry_prob hl hlt hb.le
  have := isFiniteMeasure_of_le P hP
  let A := {y | f y = a}
  let B := {y | f y = b}
  have hsub : A ⊆ Bᶜ := fun y hy hy' => hab (hy.symm.trans hy')
  have h1 : m.real Aᶜ ≤ P.real Aᶜ := ENNReal.toReal_mono (measure_ne_top P _) (hP _)
  have h2 : m.real A ≤ Q.real Bᶜ := (measureReal_mono hsub).trans
    (ENNReal.toReal_mono (measure_ne_top Q _) (hQ _))
  simp only [measureReal_compl A.to_countable.measurableSet, probReal_univ (μ := P)] at h1
  rw [measureReal_compl B.to_countable.measurableSet, probReal_univ] at h2
  have H : m.real Set.univ / 2 ≤ 1 - P.real A ∨ m.real Set.univ / 2 ≤ 1 - Q.real B := by
    by_contra! h; linarith
  rcases H with H | H
  · refine (success_le_atom hl hlt hpos f a).trans (sub_le_sub_left ?_ _)
    exact mul_le_mul (min_le_left _ _) H (by positivity) measureReal_nonneg
  · refine (success_le_atom hl hlt hpos f b).trans (sub_le_sub_left ?_ _)
    exact mul_le_mul (min_le_right _ _) H (by positivity) measureReal_nonneg

public section

/-- **Impossibility of consistent distance estimation from TKF91 sequence lengths.**
For every fixed deletion rate `μ > 0` and two cherry heights `h₁ > h₂ > 0`,
the limsup of the total variation distance between their stationary joint
leaf-length laws, as `lam` approaches `μ` through `0 < lam < μ`, is strictly below one.
Total variation uses the source's normalization: half the sum of the absolute
differences of real singleton masses.

For every probability prior concentrated on positive heights and assigning
positive mass to two distinct heights, the limsup of the optimal length-only
estimator's success probability is also strictly below one. The prior may have
additional atoms or a nonatomic part. The supremum over all `f : ℕ × ℕ → ℝ`
is inside the limsup, so the estimator may depend on `lam`. Success is averaged
over the prior using the conditional law `cherryLengthLaw lam μ h`.
Since pairwise distance is `2 * h`, this also obstructs exact distance estimation as `lam`
tends to `μ`.
The Berry–Esseen prerequisite is
`MathlibExt.Probability.BerryEsseenWanted.berry_esseen`.

Source: Wai-Tong Louis Fan, Brandon Legried and Sebastien Roch,
"Impossibility of consistent distance estimation from sequence lengths under the
TKF91 model", arXiv:2005.11625 (2020), Definitions 1–2, Theorem 1 and Remark 1,
https://doi.org/10.48550/arXiv.2005.11625.
The branch laws use J. L. Thorne, H. Kishino and J. Felsenstein,
"An evolutionary model for maximum likelihood alignment of DNA sequences",
Journal of Molecular Evolution 33 (1991), 114–124, equations (8)–(10). -/
theorem tkf91_length_distance_impossibility (μ h₁ h₂ : ℝ)
    (hμ : 0 < μ) (hh₂ : 0 < h₂) (hh₁₂ : h₂ < h₁) :
    (Filter.limsup
      (fun lam : ℝ =>
        (1 / 2 : ℝ) * ∑' y : ℕ × ℕ,
          |(cherryLengthLaw lam μ h₁).real {y} -
            (cherryLengthLaw lam μ h₂).real {y}|)
      (nhdsWithin μ (Set.Ioo 0 μ)) < 1) ∧
    (∀ (prior : Measure ℝ), IsProbabilityMeasure prior →
      prior (Set.Ioi 0)ᶜ = 0 →
      ∀ (a b : ℝ), a ≠ b → 0 < prior {a} → 0 < prior {b} →
        Filter.limsup
          (fun lam : ℝ => ⨆ f : ℕ × ℕ → ℝ, lengthEstimationSuccess lam μ prior f)
          (nhdsWithin μ (Set.Ioo 0 μ)) < 1) := by
  have := right_nhdsWithin_Ioo_neBot hμ
  constructor
  · obtain ⟨ε, hε, H⟩ := joint_minorant hμ (hh₂.trans hh₁₂) hh₂
    refine lt_of_le_of_lt (b := 1 - ε) (Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_le _ (x := 0) (fun _ => by positivity)) ?_) (by linarith)
    filter_upwards [self_mem_nhdsWithin, H] with l hl hm
    obtain ⟨m, hP, hQ, hmass⟩ := hm
    have := cherry_prob hl.1 hl.2 (hh₂.trans hh₁₂).le
    have := cherry_prob hl.1 hl.2 hh₂.le
    exact (tv_le _ _ m hP hQ).trans (sub_le_sub_left hmass _)
  · intro prior hprior hpos a b hab hpa hpb
    have hatom (x : ℝ) (hx : 0 < prior {x}) : 0 < x := by
      by_contra h
      exact hx.ne' (measure_mono_null (Set.singleton_subset_iff.mpr h) hpos)
    obtain ⟨ε, hε, H⟩ := joint_minorant hμ (hatom a hpa) (hatom b hpb)
    have hp : 0 < min (prior.real {a}) (prior.real {b}) := lt_min
      (ENNReal.toReal_pos hpa.ne' (measure_ne_top _ _))
      (ENNReal.toReal_pos hpb.ne' (measure_ne_top _ _))
    refine lt_of_le_of_lt (b := 1 - min (prior.real {a}) (prior.real {b}) * (ε / 2))
      (Filter.limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) (fun l =>
        Real.iSup_nonneg fun f => integral_nonneg fun _ => measureReal_nonneg)) ?_)
      (sub_lt_self _ (mul_pos hp (half_pos hε)))
    filter_upwards [self_mem_nhdsWithin, H] with l hl hm
    obtain ⟨m, hP, hQ, hmass⟩ := hm
    apply ciSup_le
    intro f
    refine (estimate_le hl.1 hl.2 (hatom a hpa) (hatom b hpb) hab hpos m hP hQ f).trans ?_
    gcongr

end

end WantedExt.Biology.Tkf91DistanceWanted
