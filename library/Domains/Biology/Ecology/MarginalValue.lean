/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charnov's marginal value theorem

A forager meets patch types `i` with probabilities `pᵢ > 0` (`∑ i, p i = 1`), spends time `tᵢ ≥ 0`
in a patch of type `i`, gaining `gᵢ(tᵢ)`, and travels on average `τ > 0` between patches. Its
long-run intake rate is `E(t) = (∑ i, p i * g i (t i)) / (τ + ∑ i, p i * t i)`. With gains `gᵢ` on
`[0, ∞)` that vanish at `0`, are nondecreasing, concave, and differentiable on `(0, ∞)`, Charnov
(1976) showed that at an optimal interior allocation (`tᵢ* > 0`) the marginal gain in every patch
equals the optimal rate: `deriv (g i) (t* i) = E(t*)`. Concavity makes this condition sufficient
for global optimality on `[0, ∞)`, and strict concavity makes the maximizer unique.

## Main definitions

* `intakeRate p g τ t`: the long-run intake rate `(∑ i, p i * g i (t i)) / (τ + ∑ i, p i * t i)`.
* `IsGainFamily g`: every `g i` vanishes at `0`, is monotone and concave on `[0, ∞)`, and is
  differentiable on `(0, ∞)`.

## Main results

* `deriv_eq_intakeRate_of_isMaxOn`: necessity of `deriv (g i) (ts i) = intakeRate p g τ ts` at an
  interior maximizer `ts`.
* `isMaxOn_of_deriv_eq`: sufficiency of `deriv (g i) (ts i) = intakeRate p g τ ts` under concavity.
* `eq_of_intakeRate_eq`: uniqueness of the maximizer `ts` under strict concavity.

## References

* E. L. Charnov, *Optimal foraging, the marginal value theorem*, Theoretical Population Biology
  **9** (1976), 129–136. https://doi.org/10.1016/0040-5809(76)90040-X
* É. Wajnberg, P. Bernhard, F. Hamelin and G. Boivin, *Optimal patch time allocation for
  time-limited foragers*, Behavioral Ecology and Sociobiology **60** (2006), 1–10.
  https://doi.org/10.1007/s00265-005-0131-7
-/

@[expose] public section

namespace Domains.Biology.Ecology.MarginalValue

open Filter Set Topology

/-- **Long-run intake rate.** For finite patch types `ι`, encounter weights `p : ι → ℝ`, gain
functions `g : ι → ℝ → ℝ`, travel time `τ : ℝ`, and residence-time allocation `t : ι → ℝ`, the
long-run intake rate is `(∑ i, p i * g i (t i)) / (τ + ∑ i, p i * t i)`. -/
public noncomputable def intakeRate {ι : Type*} [Fintype ι] (p : ι → ℝ) (g : ι → ℝ → ℝ) (τ : ℝ)
    (t : ι → ℝ) : ℝ :=
  (∑ i, p i * g i (t i)) / (τ + ∑ i, p i * t i)

/-- **Gain functions.** The standing hypotheses on a family of patch gain functions
`g : ι → ℝ → ℝ`: for every patch type `i`, `g i 0 = 0`, `MonotoneOn (g i) (Set.Ici 0)`,
`ConcaveOn ℝ (Set.Ici 0) (g i)`, and `DifferentiableOn ℝ (g i) (Set.Ioi 0)`. -/
public def IsGainFamily {ι : Type*} (g : ι → ℝ → ℝ) : Prop :=
  ∀ i, g i 0 = 0 ∧ MonotoneOn (g i) (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) (g i) ∧
    DifferentiableOn ℝ (g i) (Set.Ioi 0)

private lemma denom_pos {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i) {τ : ℝ}
    (hτ : 0 < τ) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) : 0 < τ + ∑ i, p i * t i :=
  add_pos_of_pos_of_nonneg hτ (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (ht i))

private lemma hasDerivAt_of_isGainFamily {ι : Type*} {g : ι → ℝ → ℝ} (hg : IsGainFamily g)
    {i : ι} {a : ℝ} (ha : 0 < a) : HasDerivAt (g i) (deriv (g i) a) a :=
  (((hg i).2.2.2 a ha).differentiableAt (Ioi_mem_nhds ha)).hasDerivAt

private lemma concaveOn_sub_le_deriv_mul {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) {a d y : ℝ}
    (ha : 0 < a) (hd : HasDerivAt f d a) (hy : 0 ≤ y) :
    f y - f a ≤ d * (y - a) := by
  have hslope : Tendsto (slope f a) (𝓝[≠] a) (𝓝 d) := hasDerivAt_iff_tendsto_slope.mp hd
  rcases lt_trichotomy y a with hlt | rfl | hgt
  · have hlt_tend : Tendsto (slope f a) (𝓝[<] a) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono a fun _ hz => ne_of_lt hz)
    have hle : d ≤ slope f a y := by
      refine le_of_tendsto hlt_tend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hlt) fun z hz => ?_)
      exact hf.slope_anti ha.le ⟨hy, hlt.ne⟩ ⟨hy.trans hz.1.le, hz.2.ne⟩ hz.1.le
    rw [slope_def_field] at hle
    have hneg : y - a < 0 := sub_neg.mpr hlt
    nlinarith [(le_div_iff_of_neg hneg).mp hle]
  · simp
  · have hgt_tend : Tendsto (slope f a) (𝓝[>] a) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono a fun _ hz => ne_of_gt hz)
    have hle : slope f a y ≤ d := by
      refine ge_of_tendsto hgt_tend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hgt) fun z hz => ?_)
      exact hf.slope_anti ha.le ⟨(ha.trans hz.1).le, hz.1.ne'⟩ ⟨hy, hgt.ne'⟩ hz.2.le
    rw [slope_def_field] at hle
    have hpos : 0 < y - a := sub_pos.mpr hgt
    nlinarith [(div_le_iff₀ hpos).mp hle]

private lemma strictConcaveOn_sub_lt_deriv_mul {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Ici 0) f)
    {a d y : ℝ} (ha : 0 < a) (hd : HasDerivAt f d a) (hy : 0 ≤ y) (hne : y ≠ a) :
    f y - f a < d * (y - a) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let m : ℝ := (y + a) / 2
    have hym : y < m := by dsimp [m]; linarith
    have hma : m < a := by dsimp [m]; linarith
    have hm0 : 0 ≤ m := by linarith
    have hsec : (f m - f a) / (m - a) < (f y - f a) / (y - a) :=
      hf.secant_strict_mono ha.le hy hm0 hlt.ne hma.ne hym
    have hweak := concaveOn_sub_le_deriv_mul hf.concaveOn ha hd hm0
    have hdm : d ≤ (f m - f a) / (m - a) := (le_div_iff_of_neg (sub_neg.mpr hma)).mpr hweak
    have hdlt : d < (f y - f a) / (y - a) := lt_of_le_of_lt hdm hsec
    exact (lt_div_iff_of_neg (sub_neg.mpr hlt)).mp hdlt
  · let m : ℝ := (a + y) / 2
    have ham : a < m := by dsimp [m]; linarith
    have hmy : m < y := by dsimp [m]; linarith
    have hm0 : 0 ≤ m := by linarith
    have hsec : (f y - f a) / (y - a) < (f m - f a) / (m - a) :=
      hf.secant_strict_mono ha.le hm0 hy ham.ne' hgt.ne' hmy
    have hweak := concaveOn_sub_le_deriv_mul hf.concaveOn ha hd hm0
    have hmd : (f m - f a) / (m - a) ≤ d := (div_le_iff₀ (sub_pos.mpr ham)).mpr hweak
    have hlt' : (f y - f a) / (y - a) < d := lt_of_lt_of_le hsec hmd
    exact (div_lt_iff₀ (sub_pos.mpr hgt)).mp hlt'

/-- **The marginal value theorem, necessity.** For any finite patch-type index `ι` (including
empty `ι`, where `intakeRate` is `0` and the derivative condition is vacuous), arbitrary positive
patch weights `p : ι → ℝ` (`∀ i, 0 < p i`), a gain family `g : ι → ℝ → ℝ` satisfying
`IsGainFamily g`, positive travel time `τ > 0`, and an interior allocation `ts : ι → ℝ`
(`∀ i, 0 < ts i`) maximizing `intakeRate` over nonnegative allocations, the marginal gain equals
the optimal intake rate in every patch type: `deriv (g i) (ts i) = intakeRate p g τ ts`.

Sources: Charnov (1976); Wajnberg, Bernhard, Hamelin and Boivin (2006), p. 1 Eq. (1) and p. 3,
state the model for patch probabilities summing to `1`; the extension to arbitrary positive weights
(including empty `ι`) is derived here. -/
public theorem deriv_eq_intakeRate_of_isMaxOn {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (g : ι → ℝ → ℝ) (hg : IsGainFamily g) (τ : ℝ)
    (hτ : 0 < τ) (ts : ι → ℝ) (hts : ∀ i, 0 < ts i)
    (hmax : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → intakeRate p g τ t ≤ intakeRate p g τ ts) (i : ι) :
    deriv (g i) (ts i) = intakeRate p g τ ts := by
  classical
  let N0 : ℝ := ∑ j ∈ Finset.univ.erase i, p j * g j (ts j)
  let D0 : ℝ := τ + ∑ j ∈ Finset.univ.erase i, p j * ts j
  let N : ℝ → ℝ := fun x => N0 + p i * g i x
  let D : ℝ → ℝ := fun x => D0 + p i * x
  let φ : ℝ → ℝ := fun x => intakeRate p g τ (Function.update ts i x)
  have hφ_eq (x : ℝ) : φ x = N x / D x := by
    dsimp only [φ, intakeRate, N, D, N0, D0]
    have hnum : ∑ j, p j * g j (Function.update ts i x j) =
        (∑ j ∈ Finset.univ.erase i, p j * g j (ts j)) + p i * g i x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hden : ∑ j, p j * Function.update ts i x j =
        (∑ j ∈ Finset.univ.erase i, p j * ts j) + p i * x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hnum, hden, add_assoc]
  have hφ_ts : φ (ts i) = intakeRate p g τ ts := by
    dsimp only [φ]
    rw [Function.update_eq_self]
  have hD_ts : D (ts i) = τ + ∑ j, p j * ts j := by
    dsimp only [D, D0]
    rw [add_assoc, add_comm (∑ j ∈ Finset.univ.erase i, p j * ts j),
      Finset.add_sum_erase Finset.univ (fun j => p j * ts j) (Finset.mem_univ i)]
  have hN_ts : N (ts i) = ∑ j, p j * g j (ts j) := by
    dsimp only [N, N0]
    rw [add_comm,
      Finset.add_sum_erase Finset.univ (fun j => p j * g j (ts j)) (Finset.mem_univ i)]
  have hD_pos : 0 < D (ts i) := by
    rw [hD_ts]
    exact denom_pos hp hτ fun j => (hts j).le
  have hloc : IsLocalMax φ (ts i) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds (hts i)) fun x hx => ?_
    rw [hφ_ts]
    apply hmax
    intro j
    by_cases hji : j = i
    · subst hji; simpa using hx.le
    · rw [Function.update_of_ne hji]; exact (hts j).le
  have hd_g : HasDerivAt (g i) (deriv (g i) (ts i)) (ts i) :=
    hasDerivAt_of_isGainFamily hg (hts i)
  have hd_N : HasDerivAt N (p i * deriv (g i) (ts i)) (ts i) :=
    (hd_g.const_mul (p i)).const_add N0
  have hd_D : HasDerivAt D (p i) (ts i) := by
    simpa only [mul_one] using ((hasDerivAt_id' (ts i)).const_mul (p i)).const_add D0
  have hd_φ : HasDerivAt φ
      ((p i * deriv (g i) (ts i) * D (ts i) - N (ts i) * p i) / D (ts i) ^ 2) (ts i) := by
    have hdiv := hd_N.div hd_D hD_pos.ne'
    have hfun : φ = fun x => N x / D x := funext hφ_eq
    rw [hfun]
    exact hdiv
  have hzero : (p i * deriv (g i) (ts i) * D (ts i) - N (ts i) * p i) / D (ts i) ^ 2 = 0 :=
    hloc.hasDerivAt_eq_zero hd_φ
  have hnum0 : p i * deriv (g i) (ts i) * D (ts i) - N (ts i) * p i = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 2 hD_pos.ne')
  have hpi : p i ≠ 0 := (hp i).ne'
  have hmul : deriv (g i) (ts i) * D (ts i) = N (ts i) := by
    apply mul_left_cancel₀ hpi
    linarith
  rw [intakeRate, ← hN_ts, ← hD_ts]
  exact (eq_div_iff hD_pos.ne').mpr hmul

/-- **The marginal value theorem, sufficiency.** Under the hypotheses of
`deriv_eq_intakeRate_of_isMaxOn` (finite `ι`, `∀ i, 0 < p i`, `IsGainFamily g`, `τ > 0`,
`∀ i, 0 < ts i`; when `ι` is empty, `intakeRate` is `0` and the derivative condition is vacuous),
if `deriv (g i) (ts i) = intakeRate p g τ ts` for every patch type `i`, then
`intakeRate p g τ t ≤ intakeRate p g τ ts` for every nonnegative allocation `t`.

Sources: Charnov (1976); Wajnberg, Bernhard, Hamelin and Boivin (2006), p. 1 Eq. (1) and p. 3,
state the model for patch probabilities summing to `1`; the extension to arbitrary positive weights
(including empty `ι`) is derived here. -/
public theorem isMaxOn_of_deriv_eq {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (g : ι → ℝ → ℝ) (hg : IsGainFamily g) (τ : ℝ)
    (hτ : 0 < τ) (ts : ι → ℝ) (hts : ∀ i, 0 < ts i)
    (hmv : ∀ i, deriv (g i) (ts i) = intakeRate p g τ ts) :
    ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → intakeRate p g τ t ≤ intakeRate p g τ ts := by
  intro t ht
  let E : ℝ := intakeRate p g τ ts
  have hD_ts : 0 < τ + ∑ i, p i * ts i := denom_pos hp hτ fun i => (hts i).le
  have hD_t : 0 < τ + ∑ i, p i * t i := denom_pos hp hτ ht
  have hE_eq : ∑ i, p i * g i (ts i) = E * (τ + ∑ i, p i * ts i) :=
    (div_mul_cancel₀ _ hD_ts.ne').symm
  have hterm (i : ι) : p i * (g i (t i) - g i (ts i)) ≤ p i * (E * (t i - ts i)) := by
    have hd : HasDerivAt (g i) E (ts i) := by
      dsimp only [E]
      rw [← hmv i]
      exact hasDerivAt_of_isGainFamily hg (hts i)
    exact mul_le_mul_of_nonneg_left
      (concaveOn_sub_le_deriv_mul (hg i).2.2.1 (hts i) hd (ht i)) (hp i).le
  have hsum : ∑ i, p i * (g i (t i) - g i (ts i)) ≤ ∑ i, p i * (E * (t i - ts i)) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hlhs : ∑ i, p i * (g i (t i) - g i (ts i)) =
      (∑ i, p i * g i (t i)) - ∑ i, p i * g i (ts i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hrhs : ∑ i, p i * (E * (t i - ts i)) =
      E * ((∑ i, p i * t i) - ∑ i, p i * ts i) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hlhs, hrhs] at hsum
  have hnum : ∑ i, p i * g i (t i) ≤ E * (τ + ∑ i, p i * t i) := by
    linarith [hE_eq, hsum]
  exact (div_le_iff₀ hD_t).mpr hnum

/-- **Uniqueness under strict concavity.** Under the hypotheses of `isMaxOn_of_deriv_eq` (finite
`ι`, `∀ i, 0 < p i`, `IsGainFamily g`, `τ > 0`, `∀ i, 0 < ts i`, and
`∀ i, deriv (g i) (ts i) = intakeRate p g τ ts`; when `ι` is empty, the allocation is unique), if
moreover every `g i` is strictly concave on `[0, ∞)`, then any nonnegative allocation `t` attaining
`intakeRate p g τ t = intakeRate p g τ ts` satisfies `t = ts`.

Sources: Charnov (1976); Wajnberg, Bernhard, Hamelin and Boivin (2006), p. 1 Eq. (1) and p. 3,
state the model for patch probabilities summing to `1`; the extension to arbitrary positive weights
(including empty `ι`) is derived here. -/
public theorem eq_of_intakeRate_eq {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (g : ι → ℝ → ℝ) (hg : IsGainFamily g)
    (hstrict : ∀ i, StrictConcaveOn ℝ (Set.Ici 0) (g i)) (τ : ℝ) (hτ : 0 < τ) (ts : ι → ℝ)
    (hts : ∀ i, 0 < ts i) (hmv : ∀ i, deriv (g i) (ts i) = intakeRate p g τ ts)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (heq : intakeRate p g τ t = intakeRate p g τ ts) :
    t = ts := by
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  let E : ℝ := intakeRate p g τ ts
  have hD_ts : 0 < τ + ∑ i, p i * ts i := denom_pos hp hτ fun i => (hts i).le
  have hD_t : 0 < τ + ∑ i, p i * t i := denom_pos hp hτ ht
  have hE_eq : ∑ i, p i * g i (ts i) = E * (τ + ∑ i, p i * ts i) :=
    (div_mul_cancel₀ _ hD_ts.ne').symm
  have hle (i : ι) : p i * (g i (t i) - g i (ts i)) ≤ p i * (E * (t i - ts i)) := by
    have hd : HasDerivAt (g i) E (ts i) := by
      dsimp only [E]
      rw [← hmv i]
      exact hasDerivAt_of_isGainFamily hg (hts i)
    exact mul_le_mul_of_nonneg_left
      (concaveOn_sub_le_deriv_mul (hg i).2.2.1 (hts i) hd (ht i)) (hp i).le
  have hlt : p i₀ * (g i₀ (t i₀) - g i₀ (ts i₀)) < p i₀ * (E * (t i₀ - ts i₀)) := by
    have hd : HasDerivAt (g i₀) E (ts i₀) := by
      dsimp only [E]
      rw [← hmv i₀]
      exact hasDerivAt_of_isGainFamily hg (hts i₀)
    exact mul_lt_mul_of_pos_left
      (strictConcaveOn_sub_lt_deriv_mul (hstrict i₀) (hts i₀) hd (ht i₀) hi₀) (hp i₀)
  have hsum : ∑ i, p i * (g i (t i) - g i (ts i)) < ∑ i, p i * (E * (t i - ts i)) :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
  have hlhs : ∑ i, p i * (g i (t i) - g i (ts i)) =
      (∑ i, p i * g i (t i)) - ∑ i, p i * g i (ts i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hrhs : ∑ i, p i * (E * (t i - ts i)) =
      E * ((∑ i, p i * t i) - ∑ i, p i * ts i) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hlhs, hrhs] at hsum
  have hnum : ∑ i, p i * g i (t i) < E * (τ + ∑ i, p i * t i) := by
    linarith [hE_eq, hsum]
  have hrate_lt : intakeRate p g τ t < E := (div_lt_iff₀ hD_t).mpr hnum
  exact hrate_lt.ne heq

end Domains.Biology.Ecology.MarginalValue
