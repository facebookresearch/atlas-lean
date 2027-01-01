/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.GronwallIntegral

/-!
# Rates for higher-level birth–death skyline phylogenies

The clock uses total hazard, whereas survival uses net growth. All primitives below are
absolutely continuous on bounded time intervals. Their almost-everywhere equations therefore
integrate across rate changes and also apply to measurable tests on individual depths.
-/

@[expose] public section

namespace WantedExt.Biology.HigherLevelPhylogenyRichnessWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval BigOperators

/-- Change times `t₀, …, tₖ` with a birth rate and a death rate for each interval; the last
interval ends at the stem age. -/
structure Skyline (k : ℕ) where
  times : Fin (k + 1) → ℝ
  birth : Fin (k + 1) → ℝ
  death : Fin (k + 1) → ℝ

/-- A finite skyline starting at the present, with arbitrary positive birth rates and
nonnegative death rates on its strictly ordered intervals, with all change times below the stem
age `x₀`. -/
def ValidSkyline {k : ℕ} (S : Skyline k) (x₀ : ℝ) : Prop :=
  S.times 0 = 0 ∧ StrictMono S.times ∧
    (∀ i, S.times i < x₀) ∧ (∀ i, 0 < S.birth i) ∧ (∀ i, 0 ≤ S.death i)

/-- Step-function evaluation, right-continuous in age at each rate-change time: the value `v i`
on `[tᵢ, tᵢ₊₁)`, `v 0` before `t₁` and `v k` from `tₖ` on. -/
noncomputable def rateAt {k : ℕ} (S : Skyline k) (v : Fin (k + 1) → ℝ) (t : ℝ) : ℝ :=
  v 0 + ∑ i : Fin k, if S.times i.succ ≤ t then v i.succ - v i.castSucc else 0

/-- Cumulative event hazard along one lineage as age decreases from `h` to `s`. -/
noncomputable def eventHazard {k : ℕ} (S : Skyline k) (s h : ℝ) : ℝ :=
  ∫ t in s..h, rateAt S S.birth t + rateAt S S.death t

/-- Independent event-clock and birth/death uniforms, indexed by binary-heap vertices. -/
abbrev SkylineNoise := (ℕ × Fin 2) → unitInterval

noncomputable def noiseLaw : Measure SkylineNoise :=
  Measure.infinitePi (fun _ : ℕ × Fin 2 => (volume : Measure unitInterval))

/-- Inverse integrated hazard for the next event: with `e = -log u`, the largest age
`s ∈ [0, h]` whose hazard to `h` reaches `e`, if `e` is below the hazard to the present; `none`
means reaching the present. Endpoint uniforms and parameters outside the skyline domain are
totalized. -/
noncomputable def nextEventAge {k : ℕ} (S : Skyline k) (h : ℝ)
    (u : unitInterval) : Option ℝ := by
  classical
  let e := -Real.log (u : ℝ)
  exact if e < eventHazard S 0 h then
    some (sSup {s : ℝ | s ∈ Set.Icc 0 h ∧ e ≤ eventHazard S s h}) else none

/-- Prune extinct daughters and suppress unary vertices. A nonempty reconstructed planar
binary tree is represented by the divergence ages between consecutive extant leaves. -/
def pruneBirth (t : ℝ) : Option (List ℝ) → Option (List ℝ) → Option (List ℝ)
  | none, right => right
  | left, none => left
  | some left, some right => some (left ++ [t] ++ right)

/-- Generation-truncated reconstructed genealogy from one founding lineage of age `h`.
An event has the skyline's integrated clock, and is a birth with probability
`λ(t) / (λ(t) + μ(t))`; its daughters use disjoint independent noise coordinates. -/
noncomputable def truncatedTree {k : ℕ} (S : Skyline k) (u : SkylineNoise) :
    ℕ → ℕ → ℝ → Option (List ℝ)
  | 0, _, _ => none
  | d + 1, a, h =>
      match nextEventAge S h (u (a, 0)) with
      | none => some []
      | some t =>
          if (u (a, 1) : ℝ) < rateAt S S.birth t /
              (rateAt S S.birth t + rateAt S S.death t) then
            pruneBirth t (truncatedTree S u d (2 * a + 1) t)
              (truncatedTree S u d (2 * a + 2) t)
          else none

/-- The eventual generation-truncation limit of `truncatedTree S u d 0 h` as the depth `d`
grows. Noise for which the truncations never stabilize is assigned extinction. -/
noncomputable def reconstructedTree {k : ℕ} (S : Skyline k) (h : ℝ)
    (u : SkylineNoise) : Option (List ℝ) := by
  classical
  exact if hs : ∃ tree, ∃ d₀ : ℕ, ∀ d ≥ d₀, truncatedTree S u d 0 h = tree then
    hs.choose else none

def speciesCount : Option (List ℝ) → ℕ
  | none => 0
  | some tree => tree.length + 1

/-- Cut the consecutive-leaf depth representation. Above-cut depths retain the resolved
upper topology; runs joined by below-cut depths become positive descendant counts. -/
noncomputable def cutTree (xcut : ℝ) : List ℝ → List ℝ × List ℕ
  | [] => ([], [1])
  | t :: tree =>
      let (upper, counts) := cutTree xcut tree
      if xcut < t then (t :: upper, 1 :: counts)
      else (upper, match counts with | [] => [1] | c :: cs => (c + 1) :: cs)

/-- The observation at cut age `xcut` of the reconstructed tree of one lineage of stem age `x₀`:
`cutTree xcut` applied to `reconstructedTree S x₀ u`, giving the above-cut divergence ages and
the clade counts. Empty lists represent extinction; every surviving cut observation has at least
one clade. -/
noncomputable def cutObservation {k : ℕ} (S : Skyline k) (x₀ xcut : ℝ)
    (u : SkylineNoise) : List ℝ × List ℕ :=
  match reconstructedTree S x₀ u with
  | none => ([], [])
  | some tree => cutTree xcut tree

/-- Consecutive-leaf divergence ages determine the resolved planar topology by recursive
splitting at the largest age. A decreasing permutation records its ordered branching times. -/
abbrev UpperTree (n : ℕ) := Fin (n - 1) → ℝ

abbrev CladeSizes (n : ℕ) := Fin n → ℕ

def ValidUpperTree {n : ℕ} (x₀ xcut : ℝ) (t : UpperTree n) : Prop :=
  (∀ i, xcut < t i ∧ t i < x₀) ∧
    ∃ rank : Equiv.Perm (Fin (n - 1)), StrictAnti (t ∘ rank)

noncomputable def upperCoordinates {k : ℕ} (S : Skyline k) (x₀ xcut : ℝ) (n : ℕ)
    (u : SkylineNoise) : UpperTree n :=
  fun i => (cutObservation S x₀ xcut u).1.getD i.val 0

/-- The unnormalized upper-tree law includes survival of all `n` cut lineages.
No descendant-count allocation is supplied to this marginal. -/
noncomputable def upperLaw {k : ℕ} (S : Skyline k) (x₀ xcut : ℝ) (n : ℕ) :
    Measure (UpperTree n) :=
  Measure.map (upperCoordinates S x₀ xcut n)
    (noiseLaw.restrict {u | (cutObservation S x₀ xcut u).2.length = n})

/-- The upper-tree measure for a specified clade-size vector, before any conditioning on
continuous branching times. Its density is the higher-level phylogeny likelihood. -/
noncomputable def cladeLaw {k : ℕ} (S : Skyline k) (x₀ xcut : ℝ) (n : ℕ)
    (v : CladeSizes n) : Measure (UpperTree n) :=
  Measure.map (upperCoordinates S x₀ xcut n)
    (noiseLaw.restrict {u | (cutObservation S x₀ xcut u).2 = List.ofFn v})

/-- For a single lineage of age `t`, condition only on the positive-probability survival
of its descendant population to the present. -/
noncomputable def survivingLineageLaw {k : ℕ} (S : Skyline k) (t : ℝ) :
    Measure SkylineNoise :=
  cond noiseLaw {u | 1 ≤ speciesCount (reconstructedTree S t u)}


open MeasureTheory ProbabilityTheory Set Filter Real
open scoped unitInterval BigOperators ENNReal Topology

noncomputable section

variable {k : ℕ} {S : Skyline k} {x₀ h : ℝ}

namespace Skyline

variable (S) in
/-- Exponential of cumulative total hazard. -/
def clock (t : ℝ) := exp (eventHazard S 0 t)

variable (S) in
/-- Exponential of cumulative net growth. -/
def growth (t : ℝ) := exp (∫ s in (0 : ℝ)..t, rateAt S S.birth s - rateAt S S.death s)

variable (S) in
/-- Normalizer for survival and geometric counts. -/
def scale (t : ℝ) := 1 + ∫ s in (0 : ℝ)..t, rateAt S S.birth s * S.growth s

variable (S) in
/-- Extinction parameter. -/
def pZero (t : ℝ) := 1 - S.growth t / S.scale t

variable (S) in
/-- Geometric continuation parameter. -/
def ratio (t : ℝ) := 1 - 1 / S.scale t

variable (S) in
/-- Weight of a singleton tree. -/
def tip (t : ℝ) := (1 - S.pZero t) * (1 - S.ratio t)

variable (S) in
/-- Weight for an internal divergence. -/
def weight (t : ℝ) := rateAt S S.birth t * S.tip t

variable (S) in
/-- Mass for one ordered depth test. -/
def mass (J : Set ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, J.indicator S.weight s

/-- Absolute continuity and the a.e. derivative on a time interval. -/
def Evolves (T : ℝ) (f g : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval f 0 T ∧
    ∀ᵐ s : ℝ, s ∈ Icc 0 T → HasDerivAt f (g s) s

lemma evolves_integral {f g : ℝ → ℝ} (hh : 0 ≤ h) (hf : Evolves h f g) :
    (∫ s in (0 : ℝ)..h, g s) = f h - f 0 := by
  rw [← hf.1.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le hh]
  filter_upwards [hf.2] with s hs hs'
  exact (hs (Ioc_subset_Icc_self hs')).deriv.symm

lemma Evolves.integrable {f g : ℝ → ℝ} (hf : Evolves h f g) (hh : 0 ≤ h) :
    IntervalIntegrable g volume 0 h := by
  refine hf.1.intervalIntegrable_deriv.congr_ae ?_
  rw [uIoc_of_le hh, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hf.2] with s hs hs'
  exact (hs (Ioc_subset_Icc_self hs')).deriv

/-- On `[0,h]` with `h ≥ 0`, let `Y` be absolutely continuous with derivative `G` almost
 everywhere. If `X` is `Y 0` plus the integral of an integrable `F` from `0`, and
 `|F - G| ≤ K |X - Y|` pointwise for a nonnegative constant `K`, then `X h = Y h`. -/
lemma evolves_unique {X Y F G : ℝ → ℝ} {K : ℝ} (hh : 0 ≤ h) (hK : 0 ≤ K)
    (hy : Evolves h Y G) (hi : IntervalIntegrable F volume 0 h)
    (hx : ∀ t ∈ Icc 0 h, X t = Y 0 + ∫ s in (0 : ℝ)..t, F s)
    (he : ∀ s ∈ Icc 0 h, |F s - G s| ≤ K * |X s - Y s|) : X h = Y h := by
  have hi' := hi.sub (hy.integrable hh)
  have hd (t) (ht : t ∈ Icc 0 h) : X t - Y t = ∫ s in (0 : ℝ)..t, F s - G s := by
    have hsub : uIcc 0 t ⊆ uIcc 0 h := by
      rw [uIcc_of_le hh, uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hyt : Evolves t Y G := ⟨hy.1.mono hsub, hy.2.mono fun s hs hs' =>
      hs (Icc_subset_Icc_right ht.2 hs')⟩
    rw [hx t ht, intervalIntegral.integral_sub (hi.mono_set hsub) (hyt.integrable ht.1),
      evolves_integral ht.1 hyt]
    ring
  have hc := (hi'.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn
  rw [uIcc_of_le hh] at hc
  have hm : IntegrableOn (fun t => |X t - Y t|) (Icc 0 h) :=
    (hc.congr (fun t ht => hd t ht)).abs.integrableOn_Icc
  have hu (t) (ht : t ∈ Icc 0 h) :
      |X t - Y t| ≤ 0 + K * ∫ s in (0 : ℝ)..t, |X s - Y s| := by
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 h := Icc_subset_Icc_right ht.2
    rw [hd t ht, zero_add, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
      (intervalIntegral.integral_mono_on ht.1 ?_ ?_ (fun s hs => he s (hsub hs)))
    · exact hi'.abs.mono_set (by rwa [uIcc_of_le hh, uIcc_of_le ht.1])
    · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
        (hm.mono_set hsub)).const_mul K
  have hr := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral hK hm
    (fun t _ => abs_nonneg _) hu h ⟨hh, le_rfl⟩
  simpa [sub_eq_zero] using hr

lemma rate_meas (S : Skyline k) (v : Fin (k + 1) → ℝ) : Measurable (rateAt S v) := by
  unfold rateAt
  exact measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite measurableSet_Ici measurable_const measurable_const)

private lemma rate_int (S : Skyline k) (v : Fin (k + 1) → ℝ) (a b : ℝ) :
    IntervalIntegrable (rateAt S v) volume a b := by
  apply IntegrableOn.intervalIntegrable
  unfold uIcc
  let M := |v 0| + ∑ i : Fin k, |v i.succ - v i.castSucc|
  refine Integrable.of_bound (rate_meas S v).aestronglyMeasurable M (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, rateAt]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  refine Finset.sum_le_sum fun i _ => ?_
  split <;> simp

private lemma rate_eq (τ : Fin (k + 1) → ℝ) (ht : StrictMono τ) (t : ℝ) :
    ∃ j : Fin (k + 1), ∀ v : Fin (k + 1) → ℝ,
      v 0 + (∑ i : Fin k, if τ i.succ ≤ t then v i.succ - v i.castSucc else 0) = v j := by
  induction k with
  | zero => exact ⟨0, fun v => by simp⟩
  | succ k ih =>
    by_cases h : τ (0 : Fin (k + 1)).succ ≤ t
    · obtain ⟨j, hj⟩ := ih (fun i => τ i.succ) (ht.comp (fun _ _ h => Fin.succ_lt_succ_iff.mpr h))
      refine ⟨j.succ, fun v => ?_⟩
      rw [Fin.sum_univ_succ, ite_eq_left h, ← hj (fun i => v i.succ)]
      simp only [Fin.castSucc_zero, Fin.succ_castSucc]
      ring
    · refine ⟨0, fun v => ?_⟩
      rw [Finset.sum_eq_zero, add_zero]
      intro i _
      exact ite_eq_right fun hi =>
        h ((ht.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))).trans hi)

private lemma selected (hS : ValidSkyline S x₀) (t : ℝ) :
    ∃ j, rateAt S S.birth t = S.birth j ∧ rateAt S S.death t = S.death j := by
  obtain ⟨j, hj⟩ := rate_eq S.times hS.2.1 t
  exact ⟨j, hj S.birth, hj S.death⟩

lemma rate_bounds (hS : ValidSkyline S x₀) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
    0 < rateAt S S.birth t ∧ 0 ≤ rateAt S S.death t ∧
    rateAt S S.birth t + rateAt S S.death t ≤ M := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => S.birth i + S.death i) Finset.univ_nonempty
  have hb := hS.2.2.2.1
  have hd := hS.2.2.2.2
  refine ⟨_, add_nonneg (hb j).le (hd j), fun t => ?_⟩
  obtain ⟨i, hi, hi'⟩ := selected hS t
  rw [hi, hi']
  exact ⟨hb i, hd i, hj i (Finset.mem_univ _)⟩

lemma hazard_continuous (S : Skyline k) : Continuous (eventHazard S 0) :=
  intervalIntegral.continuous_primitive
    (fun a b => (rate_int S S.birth a b).add (rate_int S S.death a b)) _

lemma hazard_sub (S : Skyline k) (s t : ℝ) :
    eventHazard S s t = eventHazard S 0 t - eventHazard S 0 s := by
  unfold eventHazard
  exact (intervalIntegral.integral_interval_sub_left
    ((rate_int S S.birth _ _).add (rate_int S S.death _ _))
    ((rate_int S S.birth _ _).add (rate_int S S.death _ _))).symm

lemma hazard_strict (hS : ValidSkyline S x₀) : StrictMono (eventHazard S 0) := by
  intro a b hab
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ S.birth Finset.univ_nonempty
  rw [← sub_pos, ← hazard_sub]
  have hlo : 0 < ∫ _s in a..b, S.birth j := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_pos (sub_pos.mpr hab) (hS.2.2.2.1 j)
  refine hlo.trans_le (intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
    ((rate_int S S.birth _ _).add (rate_int S S.death _ _)) ?_)
  intro s _
  obtain ⟨i, hi, hi'⟩ := selected hS s
  rw [hi, hi']
  exact (hj i (Finset.mem_univ _)).trans (le_add_of_nonneg_right (hS.2.2.2.2 i))

private lemma primitive {f : ℝ → ℝ} (hh : 0 ≤ h) (hi : IntervalIntegrable f volume 0 h) :
    Evolves h (fun t => ∫ s in (0 : ℝ)..t, f s) f := by
  refine ⟨hi.absolutelyContinuousOnInterval_intervalIntegral (by simp), ?_⟩
  filter_upwards [hi.ae_hasDerivAt_integral] with s hs hs'
  rw [uIcc_of_le hh] at hs
  exact hs hs' 0 ⟨le_rfl, hh⟩

private lemma exp_primitive {f : ℝ → ℝ} (hh : 0 ≤ h) (hi : IntervalIntegrable f volume 0 h) :
    let e := fun t => exp (∫ s in (0 : ℝ)..t, f s)
    Evolves h e (fun t => e t * f t) := by
  have hp := primitive hh hi
  constructor
  · obtain ⟨C, hc⟩ := hp.1.exists_bound
    obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
      (by decide) (convex_Icc (-C) C) isCompact_Icc
    exact hK.comp_absolutelyContinuousOnInterval
      (fun s hs => abs_le.mp (by simpa using hc s hs)) hp.1
  · filter_upwards [hp.2] with s hs hmem
    exact (hs hmem).exp

lemma clock_evolves (S : Skyline k) (hh : 0 ≤ h) : Evolves h S.clock
    (fun s => S.clock s * (rateAt S S.birth s + rateAt S S.death s)) :=
  exp_primitive hh ((rate_int S S.birth _ _).add (rate_int S S.death _ _))

private lemma growth_cont (S : Skyline k) : Continuous S.growth :=
  (intervalIntegral.continuous_primitive
    (fun a b => (rate_int S S.birth a b).sub (rate_int S S.death a b)) 0).rexp

private lemma growth_evolves (S : Skyline k) (hh : 0 ≤ h) : Evolves h S.growth
    (fun t => S.growth t * (rateAt S S.birth t - rateAt S S.death t)) :=
  exp_primitive hh ((rate_int S S.birth _ _).sub (rate_int S S.death _ _))

private lemma scale_int (S : Skyline k) (a b : ℝ) :
    IntervalIntegrable (fun t => rateAt S S.birth t * S.growth t) volume a b :=
  (rate_int S S.birth a b).mul_continuousOn (growth_cont S).continuousOn

private lemma scale_evolves (S : Skyline k) (hh : 0 ≤ h) : Evolves h S.scale
    (fun t => rateAt S S.birth t * S.growth t) := by
  have hp := primitive hh (scale_int S 0 h)
  exact ⟨contDiffOn_const.absolutelyContinuousOnInterval.add hp.1,
    hp.2.mono fun t ht ht' => (ht ht').const_add 1⟩

private lemma scale_ge (hS : ValidSkyline S x₀) (hh : 0 ≤ h) : 1 ≤ S.scale h := by
  obtain ⟨_, _, hb⟩ := rate_bounds hS
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hh fun t _ =>
    mul_nonneg (hb t).1.le (exp_pos _).le)

private lemma scale_pos (hS : ValidSkyline S x₀) (hh : 0 ≤ h) : 0 < S.scale h :=
  zero_lt_one.trans_le (scale_ge hS hh)

private lemma inv_ac (hS : ValidSkyline S x₀) (hh : 0 ≤ h) :
    AbsolutelyContinuousOnInterval (fun s => (S.scale s)⁻¹) 0 h := by
  have hd := (scale_evolves S hh).1
  obtain ⟨C, hc⟩ := hd.exists_bound
  have hcd : ContDiffOn ℝ 1 (fun s : ℝ => s⁻¹) (Icc 1 C) :=
    (contDiffOn_inv ℝ).mono fun _ hs => (zero_lt_one.trans_le hs.1).ne'
  obtain ⟨_, hk⟩ := hcd.exists_lipschitzOnWith (by decide) (convex_Icc 1 C) isCompact_Icc
  refine hk.comp_absolutelyContinuousOnInterval ?_ hd
  intro t ht
  refine ⟨scale_ge hS (show t ∈ Icc 0 h by rwa [← uIcc_of_le hh]).1,
    (le_abs_self _).trans ?_⟩
  simpa using hc t ht

private lemma pZero_ac (hS : ValidSkyline S x₀) (hh : 0 ≤ h) :
    AbsolutelyContinuousOnInterval S.pZero 0 h := by
  unfold pZero
  simp only [div_eq_mul_inv]
  exact contDiffOn_const.absolutelyContinuousOnInterval.sub
    ((growth_evolves S hh).1.mul (inv_ac hS hh))

private lemma ratio_ac (hS : ValidSkyline S x₀) (hh : 0 ≤ h) :
    AbsolutelyContinuousOnInterval S.ratio 0 h := by
  unfold ratio
  simp only [one_div]
  exact contDiffOn_const.absolutelyContinuousOnInterval.sub (inv_ac hS hh)

private lemma tip_ac (hS : ValidSkyline S x₀) (hh : 0 ≤ h) :
    AbsolutelyContinuousOnInterval S.tip 0 h := by
  have ho : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) 0 h :=
    contDiffOn_const.absolutelyContinuousOnInterval
  exact (ho.sub (pZero_ac hS hh)).mul (ho.sub (ratio_ac hS hh))

lemma params (hS : ValidSkyline S x₀) (hh : 0 ≤ h) :
    0 ≤ S.pZero h ∧ S.pZero h < 1 ∧ 0 ≤ S.ratio h ∧ S.ratio h < 1 := by
  have hE : 0 < S.growth h := exp_pos _
  have hD := scale_pos hS hh
  have hg := growth_evolves S hh
  obtain ⟨_, _, hb⟩ := rate_bounds hS
  have hle : S.growth h ≤ S.scale h := by
    have he := intervalIntegral.integral_mono_on hh (hg.integrable hh) (scale_int S 0 h)
      (fun t _ => by
        rw [mul_comm (rateAt S S.birth t)]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (hb t).2.1) (exp_pos _).le)
    rw [evolves_integral hh hg, show S.growth 0 = 1 by simp [growth]] at he
    unfold scale
    linarith
  exact ⟨sub_nonneg.mpr ((div_le_one hD).mpr hle), sub_lt_self _ (div_pos hE hD),
    sub_nonneg.mpr ((div_le_one hD).mpr (scale_ge hS hh)), sub_lt_self _ (div_pos one_pos hD)⟩

lemma constant_rates (hS : ValidSkyline S x₀) (hh : 0 ≤ h) (lam mu : ℝ)
    (hr : ∀ s ∈ Ico 0 h, rateAt S S.birth s = lam ∧ rateAt S S.death s = mu)
    (hne : lam ≠ mu) :
    S.pZero h = mu * (1 - exp (-(lam - mu) * h)) / (lam - mu * exp (-(lam - mu) * h)) ∧
    S.ratio h = lam * (1 - exp (-(lam - mu) * h)) / (lam - mu * exp (-(lam - mu) * h)) := by
  have ha : ∀ᵐ s : ℝ, s ∈ uIoc 0 h → rateAt S S.birth s = lam ∧ rateAt S S.death s = mu := by
    rw [uIoc_of_le hh]
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ h by simp [ae_iff]] with s hs hs'
    exact hr _ ⟨hs'.1.le, hs'.2.lt_of_ne hs⟩
  have hex : exp (-(lam - mu) * h) = (S.growth h)⁻¹ := by
    have e : (∫ s in (0 : ℝ)..h, rateAt S S.birth s - rateAt S S.death s) =
        ∫ _s in (0 : ℝ)..h, lam - mu := intervalIntegral.integral_congr_ae
      (ha.mono fun s hs hs' => congrArg₂ (· - ·) (hs hs').1 (hs hs').2)
    rw [growth, e, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm h,
      neg_mul, exp_neg]
  have he : (lam - mu) * (S.scale h - 1) = lam * (S.growth h - 1) := by
    have hd := evolves_integral hh (scale_evolves S hh)
    have hg := evolves_integral hh (growth_evolves S hh)
    rw [show S.scale 0 = 1 by simp [scale]] at hd
    rw [show S.growth 0 = 1 by simp [growth]] at hg
    rw [← hd, ← hg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ha] with s hs hs'
    rw [(hs hs').1, (hs hs').2]
    ring
  have hE : 0 < S.growth h := exp_pos _
  have hD := scale_pos hS hh
  have hR := sub_ne_zero.mpr hne
  have hd : lam - mu * (S.growth h)⁻¹ = (lam - mu) * S.scale h / S.growth h := by
    field_simp
    linarith
  rw [hex, hd, pZero, ratio]
  constructor <;> field_simp <;> linarith

lemma pZero_evolves (hS : ValidSkyline S x₀) (hh : 0 ≤ h) :
    Evolves h (fun t => S.clock t * S.pZero t)
      (fun s => S.clock s * (rateAt S S.death s + rateAt S S.birth s * S.pZero s ^ 2)) := by
  have hc := clock_evolves S hh
  refine ⟨hc.1.mul (pZero_ac hS hh), ?_⟩
  filter_upwards [hc.2, (growth_evolves S hh).2, (scale_evolves S hh).2] with s c g d hs
  have hD := scale_pos hS hs.1
  convert (c hs).mul (((g hs).div (d hs) hD.ne').const_sub 1) using 1
  · rfl
  simp only [pZero, Pi.div_apply]
  field_simp
  ring

private lemma ratio_evolves (hS : ValidSkyline S x₀) (hh : 0 ≤ h) :
    Evolves h S.ratio S.weight := by
  refine ⟨ratio_ac hS hh, ?_⟩
  filter_upwards [(scale_evolves S hh).2] with s d hs
  have hD := scale_pos hS hs.1
  convert ((hasDerivAt_const s (1 : ℝ)).div (d hs) hD.ne').const_sub 1 using 1
  · rfl
  simp only [weight, tip, pZero, ratio]
  field_simp
  ring

lemma tip_evolves (hS : ValidSkyline S x₀) (hh : 0 ≤ h) :
    Evolves h (fun t => S.clock t * S.tip t)
      (fun s => S.clock s * rateAt S S.birth s * (2 * S.pZero s * S.tip s)) := by
  have hc := clock_evolves S hh
  refine ⟨hc.1.mul (tip_ac hS hh), ?_⟩
  filter_upwards [hc.2, (growth_evolves S hh).2, (scale_evolves S hh).2,
    (ratio_evolves hS hh).2] with s c g d q hs
  have hD := scale_pos hS hs.1
  have p := ((g hs).div (d hs) hD.ne').const_sub 1
  convert (c hs).mul ((p.const_sub 1).mul ((q hs).const_sub 1)) using 1
  · rfl
  simp only [weight, tip, pZero, ratio, Pi.div_apply, Pi.mul_apply]
  field_simp
  ring

lemma weight_meas (S : Skyline k) : Measurable S.weight := by
  have hd : Continuous S.scale := continuous_const.add (intervalIntegral.continuous_primitive
    (scale_int S) 0)
  have hg := growth_cont S
  have hb := rate_meas S S.birth
  unfold weight tip pZero ratio
  fun_prop

lemma weight_nonneg (hS : ValidSkyline S x₀) (hh : 0 ≤ h) : 0 ≤ S.weight h := by
  obtain ⟨_, hp, _, hq⟩ := params hS hh
  obtain ⟨_, _, hb⟩ := rate_bounds hS
  exact mul_nonneg (hb h).1.le (mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hq.le))

lemma weight_int (hS : ValidSkyline S x₀) (hh : 0 ≤ h) :
    IntervalIntegrable S.weight volume 0 h :=
  (rate_int S S.birth 0 h).mul_continuousOn (tip_ac hS hh).continuousOn

lemma mass_evolves (hS : ValidSkyline S x₀) (hh : 0 ≤ h) {J : Set ℝ} (hJ : MeasurableSet J) :
    Evolves h (S.mass J) (J.indicator S.weight) := by
  apply primitive hh
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp (weight_int hS hh)).indicator hJ

lemma mass_univ (hS : ValidSkyline S x₀) (hh : 0 ≤ h) : S.mass univ h = S.ratio h := by
  rw [mass, indicator_univ, evolves_integral hh (ratio_evolves hS hh)]
  simp [ratio, scale]

end Skyline

end

end WantedExt.Biology.HigherLevelPhylogenyRichnessWanted
