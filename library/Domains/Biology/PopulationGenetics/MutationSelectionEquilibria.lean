/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.MutationSelectionBalance
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Mutation–selection balance with one-way mutation: haploids and recessive mutants

One locus with a wild-type allele `A` and a mutant allele `a`, in an infinite population with
discrete generations. Each generation selection acts against `a`, and then each `A` gene mutates
to `a` with probability `u`, with no back mutation; `p` is the frequency of `A`.

**Haploids.** With fitnesses `1` for `A` and `1 - s` for `a`, the next generation has
`p' = p (1 - u) / (1 - (1 - p) s)` (`haploidStep`). For `0 < s ≤ 1` and `0 < u < 1` the mean
fitness `1 - (1 - p) s` is positive on `[0, 1]` exactly when `s < 1` or `p > 0`, and `(0, 1]` is
invariant. For `u < s` the only fixed point in `(0, 1]` is `p_e = 1 - u / s`, every orbit from
`(0, 1]` converges to it monotonically, and the mean fitness there is `1 - u`; for `u ≥ s` every
orbit from `[0, 1]` is nonincreasing and tends to `0` (`haploid_mutation_selection_balance`).

**Recessive mutants.** In a diploid population in Hardy–Weinberg proportions with viabilities
`1, 1, 1 - s` for `AA, Aa, aa`, the next generation has `p' = p (1 - u) / (1 - s (1 - p)²)`
(`recessiveStep`). In terms of the mutant frequency `q = 1 - p`, and where the mean fitness is
positive, this is the diploid selection–mutation map `MutationSelectionBalance.diploidStep` with
heterozygote cost `0` and homozygote cost `s`. For `0 < u < s` the interior equilibrium has mutant
frequency `√(u / s)` and mean fitness `1 - u`; for `u ≥ s` the only fixed point in `[0, 1]` is
`p = 0` (`recessive_mutation_selection_balance`).

Both maps are defined for all real arguments, with `x / 0 = 0`. The state `s = 1`, `p = 0`, in
which every individual has fitness `0`, makes the mean fitness vanish; the theorems evaluate the
maps only where the mean fitness is positive.

## Main definitions

* `haploidStep s u p`: one generation of the haploid recursion.
* `recessiveStep s u p`: one generation of the recursion for a recessive mutant.

## Main results

* `haploid_mutation_selection_balance`: positivity of the mean fitness, invariance of `(0, 1]`,
  the fixed points, the case `s = 1`, monotonicity of the map, the equilibrium `1 - u / s` with
  mean fitness `1 - u`, and monotone convergence of every orbit.
* `recessive_mutation_selection_balance`: positivity of the mean fitness, the link with
  `diploidStep`, the fixed points, the equilibrium mutant frequency `√(u / s)` with mean fitness
  `1 - u`, and the case `u ≥ s`.

## Implementation notes

For `p > 0` the haploid mean fitness is positive and
`p' - p = p s (p_e - p) / (1 - (1 - p) s)`, so `p' - p` has the sign of `p_e - p`. The map is
nondecreasing on the points of `[0, 1]` of positive mean fitness (strictly increasing for
`s < 1`), so an orbit started at `p₀ ≤ p_e` stays in `[p₀, p_e]` and is nondecreasing, one
started at `p₀ ≥ p_e` stays in `[p_e, p₀]` and is nonincreasing, and for `u ≥ s` an orbit started at
`p₀ ∈ [0, 1]` stays in `[0, p₀]` and is nonincreasing. A monotone bounded orbit converges, its limit
is a fixed point by continuity, and the fixed points pin the limit down.

## References

* [J. Felsenstein, *Theoretical Evolutionary Genetics* (§III.4, eqs. (III-13)–(III-18),
  pp. 146–148; §III.6, eqs. (III-19)–(III-24), pp. 149–150; §III.7, eqs. (III-28)–(III-31),
  pp. 156–157)][felsenstein2019teg]
-/

@[expose] public section

open Filter Set Topology
open MathlibExt.Biology.PopulationGenetics.MutationSelectionBalance (diploidStep selected
  meanFitness meanFitness_pos)

namespace Domains.Biology.PopulationGenetics.MutationSelectionEquilibria

/-! ### Haploids -/

/-- **Haploid mutation–selection recursion.** For real numbers $s$, $u$ and $p$,

$$f_{s,u}(p) = \frac{p\,(1 - u)}{1 - (1 - p)\,s},$$

with $x/0$ read as $0$. In an infinite haploid population with discrete generations, where the
wild-type allele $A$ has fitness $1$ and the mutant allele $a$ has fitness $1 - s$, selection
followed by mutation of each $A$ gene to $a$ with probability $u$, with no back mutation, takes the
frequency $p$ of $A$ to $f_{s,u}(p)$ whenever the mean fitness $1 - (1 - p)s$ is positive.

Source: [J. Felsenstein, *Theoretical Evolutionary Genetics* (§III.4, eqs. (III-13)–(III-15),
p. 146)][felsenstein2019teg], which derives the recursion for the frequency $p$ of $A$, fitnesses
$1$ and $1 - s$ and a forward mutation rate $u$. -/
noncomputable def haploidStep (s u p : ℝ) : ℝ := p * (1 - u) / (1 - (1 - p) * s)

section Haploid

variable {s u : ℝ}

-- On `[0, 1]` the mean fitness is positive exactly when `s < 1` or `p > 0`.
private theorem haploid_meanFitness_pos_iff (hs₀ : 0 < s) (hs₁ : s ≤ 1) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : 0 < 1 - (1 - p) * s ↔ s < 1 ∨ 0 < p := by
  constructor
  · intro h
    by_contra hcon
    have hs : s = 1 := le_antisymm hs₁ (not_lt.1 fun h' => hcon (Or.inl h'))
    have hp0 : p = 0 := le_antisymm (not_lt.1 fun h' => hcon (Or.inr h')) hp.1
    rw [hs, hp0] at h
    norm_num at h
  · rintro (h | h)
    · nlinarith [mul_nonneg hp.1 hs₀.le]
    · nlinarith [mul_pos h hs₀]

-- The mean fitness is positive at every `p > 0`.
private theorem haploid_meanFitness_pos (hs₀ : 0 < s) (hs₁ : s ≤ 1) {p : ℝ} (hp : 0 < p) :
    0 < 1 - (1 - p) * s := by
  nlinarith [mul_pos hp hs₀]

-- The increment of one generation, where the mean fitness is nonzero.
private theorem haploidStep_sub_self {p : ℝ} (hw : 1 - (1 - p) * s ≠ 0) :
    haploidStep s u p - p = p * (s - u - s * p) / (1 - (1 - p) * s) := by
  unfold haploidStep
  field_simp
  ring

-- The fixed points where the mean fitness is nonzero.
private theorem haploidStep_eq_self_iff (hs₀ : 0 < s) {p : ℝ} (hw : 1 - (1 - p) * s ≠ 0) :
    haploidStep s u p = p ↔ p = 0 ∨ p = 1 - u / s := by
  rw [← sub_eq_zero, haploidStep_sub_self hw, div_eq_zero_iff, or_iff_left hw, mul_eq_zero]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · field_simp
    linarith
  · rw [h]
    field_simp
    ring

-- The map is nondecreasing on the points of positive mean fitness.
private theorem haploidStep_le_haploidStep (hs₁ : s ≤ 1) (hu₁ : u < 1) {a b : ℝ}
    (ha : 0 < 1 - (1 - a) * s) (hb : 0 < 1 - (1 - b) * s) (hab : a ≤ b) :
    haploidStep s u a ≤ haploidStep s u b := by
  unfold haploidStep
  rw [div_le_div_iff₀ ha hb]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hs₁)) (sub_pos.2 hu₁).le]

-- For `s < 1` the map is strictly increasing on `[0, 1]`.
private theorem strictMonoOn_haploidStep (hs₀ : 0 < s) (hs₁ : s < 1) (hu₁ : u < 1) :
    StrictMonoOn (haploidStep s u) (Icc 0 1) := by
  intro a ha b hb hab
  have hwa : 0 < 1 - (1 - a) * s := by nlinarith [mul_nonneg ha.1 hs₀.le]
  have hwb : 0 < 1 - (1 - b) * s := by nlinarith [mul_nonneg hb.1 hs₀.le]
  unfold haploidStep
  rw [div_lt_div_iff₀ hwa hwb]
  nlinarith [mul_pos (mul_pos (sub_pos.2 hab) (sub_pos.2 hs₁)) (sub_pos.2 hu₁)]

-- The map sends `p > 0` to a positive frequency.
private theorem haploidStep_pos (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hu₁ : u < 1) {p : ℝ}
    (hp : 0 < p) : 0 < haploidStep s u p :=
  div_pos (mul_pos hp (sub_pos.2 hu₁)) (haploid_meanFitness_pos hs₀ hs₁ hp)

-- The map sends a frequency of positive mean fitness to a frequency at most `1`.
private theorem haploidStep_le_one (hs₁ : s ≤ 1) (hu₀ : 0 ≤ u) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hw : 0 < 1 - (1 - p) * s) : haploidStep s u p ≤ 1 := by
  unfold haploidStep
  rw [div_le_one hw]
  nlinarith [mul_nonneg (sub_nonneg.2 hp.2) (sub_nonneg.2 hs₁), mul_nonneg hp.1 hu₀]

-- The map is continuous wherever the mean fitness is nonzero.
private theorem continuousAt_haploidStep {p : ℝ} (hw : 1 - (1 - p) * s ≠ 0) :
    ContinuousAt (haploidStep s u) p := by
  change ContinuousAt (fun x => x * (1 - u) / (1 - (1 - x) * s)) p
  exact (continuousAt_id.mul continuousAt_const).div
    (continuousAt_const.sub ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)) hw

-- The sign of the increment: that of `1 - u / s - p` at every `p > 0`.
private theorem sign_haploidStep_sub_self (hs₀ : 0 < s) (hs₁ : s ≤ 1) {p : ℝ} (hp : 0 < p) :
    SignType.sign (haploidStep s u p - p) = SignType.sign (1 - u / s - p) := by
  have hw := haploid_meanFitness_pos hs₀ hs₁ hp
  have h : haploidStep s u p - p = p * s / (1 - (1 - p) * s) * (1 - u / s - p) := by
    rw [haploidStep_sub_self hw.ne']
    field_simp
  rw [h, sign_mul, sign_pos (div_pos (mul_pos hp hs₀) hw), one_mul]

-- From `p₀ ∈ (0, 1 - u / s]` the orbit increases to `1 - u / s`.
private theorem haploid_orbit_up (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hu₁ : u < 1) {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hpe : p₀ ≤ 1 - u / s) :
    Monotone (fun t => (haploidStep s u)^[t] p₀) ∧
      Tendsto (fun t => (haploidStep s u)^[t] p₀) atTop (𝓝 (1 - u / s)) := by
  set pe := 1 - u / s with hpe_def
  have hwpe : 0 < 1 - (1 - pe) * s := haploid_meanFitness_pos hs₀ hs₁ (hp₀.trans_le hpe)
  have hfix : haploidStep s u pe = pe := (haploidStep_eq_self_iff hs₀ hwpe.ne').2 (Or.inr rfl)
  have hmaps : MapsTo (haploidStep s u) (Icc p₀ pe) (Icc p₀ pe) := by
    intro p hp
    have hp0 : 0 < p := hp₀.trans_le hp.1
    have hw := haploid_meanFitness_pos hs₀ hs₁ hp0
    have hsign := sign_haploidStep_sub_self (u := u) hs₀ hs₁ hp0
    have hge : p ≤ haploidStep s u p := by
      have h1 : 0 ≤ SignType.sign (pe - p) := sign_nonneg_iff.2 (sub_nonneg.2 hp.2)
      rw [← hpe_def] at hsign
      rw [← hsign] at h1
      exact sub_nonneg.1 (sign_nonneg_iff.1 h1)
    refine ⟨hp.1.trans hge, ?_⟩
    calc haploidStep s u p ≤ haploidStep s u pe :=
          haploidStep_le_haploidStep hs₁ hu₁ hw hwpe hp.2
      _ = pe := hfix
  have horb : ∀ t, (haploidStep s u)^[t] p₀ ∈ Icc p₀ pe := fun t =>
    hmaps.iterate t ⟨le_rfl, hpe⟩
  have hmono : Monotone (fun t => (haploidStep s u)^[t] p₀) := by
    refine monotone_nat_of_le_succ fun t => ?_
    rw [Function.iterate_succ_apply']
    have hx := horb t
    have hx0 : 0 < (haploidStep s u)^[t] p₀ := hp₀.trans_le hx.1
    have hsign := sign_haploidStep_sub_self (u := u) hs₀ hs₁ hx0
    have h1 : 0 ≤ SignType.sign (pe - (haploidStep s u)^[t] p₀) :=
      sign_nonneg_iff.2 (sub_nonneg.2 hx.2)
    rw [← hpe_def] at hsign
    rw [← hsign] at h1
    exact sub_nonneg.1 (sign_nonneg_iff.1 h1)
  have hbdd : BddAbove (range fun t => (haploidStep s u)^[t] p₀) :=
    ⟨pe, by rintro _ ⟨t, rfl⟩; exact (horb t).2⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ t, (haploidStep s u)^[t] p₀ with hL
  have hL0 : p₀ ≤ L := by simpa using le_ciSup hbdd 0
  have hwL : 0 < 1 - (1 - L) * s := haploid_meanFitness_pos hs₀ hs₁ (hp₀.trans_le hL0)
  have hLfix : haploidStep s u L = L :=
    isFixedPt_of_tendsto_iterate hlim (continuousAt_haploidStep hwL.ne')
  have hLe : L = pe := by
    rcases (haploidStep_eq_self_iff hs₀ hwL.ne').1 hLfix with h | h
    · linarith
    · exact h
  exact ⟨hmono, hLe ▸ hlim⟩

-- From `p₀ ∈ [1 - u / s, 1]` the orbit decreases to `1 - u / s`.
private theorem haploid_orbit_down (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hu₁ : u < 1) (hus : u < s)
    {p₀ : ℝ} (hpe : 1 - u / s ≤ p₀) :
    Antitone (fun t => (haploidStep s u)^[t] p₀) ∧
      Tendsto (fun t => (haploidStep s u)^[t] p₀) atTop (𝓝 (1 - u / s)) := by
  set pe := 1 - u / s with hpe_def
  have hpe0 : 0 < pe := by
    have : u / s < 1 := (div_lt_one hs₀).2 hus
    linarith
  have hwpe : 0 < 1 - (1 - pe) * s := haploid_meanFitness_pos hs₀ hs₁ hpe0
  have hfix : haploidStep s u pe = pe := (haploidStep_eq_self_iff hs₀ hwpe.ne').2 (Or.inr rfl)
  have hmaps : MapsTo (haploidStep s u) (Icc pe p₀) (Icc pe p₀) := by
    intro p hp
    have hp0 : 0 < p := hpe0.trans_le hp.1
    have hw := haploid_meanFitness_pos hs₀ hs₁ hp0
    have hsign := sign_haploidStep_sub_self (u := u) hs₀ hs₁ hp0
    have hle : haploidStep s u p ≤ p := by
      have h1 : SignType.sign (pe - p) ≤ 0 := sign_nonpos_iff.2 (sub_nonpos.2 hp.1)
      rw [← hpe_def] at hsign
      rw [← hsign] at h1
      exact sub_nonpos.1 (sign_nonpos_iff.1 h1)
    refine ⟨?_, hle.trans hp.2⟩
    calc pe = haploidStep s u pe := hfix.symm
      _ ≤ haploidStep s u p := haploidStep_le_haploidStep hs₁ hu₁ hwpe hw hp.1
  have horb : ∀ t, (haploidStep s u)^[t] p₀ ∈ Icc pe p₀ := fun t =>
    hmaps.iterate t ⟨hpe, le_rfl⟩
  have hanti : Antitone (fun t => (haploidStep s u)^[t] p₀) := by
    refine antitone_nat_of_succ_le fun t => ?_
    rw [Function.iterate_succ_apply']
    have hx := horb t
    have hx0 : 0 < (haploidStep s u)^[t] p₀ := hpe0.trans_le hx.1
    have hsign := sign_haploidStep_sub_self (u := u) hs₀ hs₁ hx0
    have h1 : SignType.sign (pe - (haploidStep s u)^[t] p₀) ≤ 0 :=
      sign_nonpos_iff.2 (sub_nonpos.2 hx.1)
    rw [← hpe_def] at hsign
    rw [← hsign] at h1
    exact sub_nonpos.1 (sign_nonpos_iff.1 h1)
  have hbdd : BddBelow (range fun t => (haploidStep s u)^[t] p₀) :=
    ⟨pe, by rintro _ ⟨t, rfl⟩; exact (horb t).1⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ t, (haploidStep s u)^[t] p₀ with hL
  have hL0 : pe ≤ L := le_ciInf fun t => (horb t).1
  have hwL : 0 < 1 - (1 - L) * s := haploid_meanFitness_pos hs₀ hs₁ (hpe0.trans_le hL0)
  have hLfix : haploidStep s u L = L :=
    isFixedPt_of_tendsto_iterate hlim (continuousAt_haploidStep hwL.ne')
  have hLe : L = pe := by
    rcases (haploidStep_eq_self_iff hs₀ hwL.ne').1 hLfix with h | h
    · linarith
    · exact h
  exact ⟨hanti, hLe ▸ hlim⟩

-- For `u ≥ s`, from `p₀ ∈ [0, 1]` the orbit decreases to `0`.
private theorem haploid_orbit_zero (hs₀ : 0 < s) (hs₁ : s < 1) (hu₁ : u < 1) (hsu : s ≤ u)
    {p₀ : ℝ}
    (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) :
    Antitone (fun t => (haploidStep s u)^[t] p₀) ∧
      Tendsto (fun t => (haploidStep s u)^[t] p₀) atTop (𝓝 0) := by
  have hw : ∀ p ∈ Icc (0 : ℝ) 1, 0 < 1 - (1 - p) * s := fun p hp =>
    (haploid_meanFitness_pos_iff hs₀ hs₁.le hp).2 (Or.inl hs₁)
  have hle : ∀ p ∈ Icc (0 : ℝ) 1, haploidStep s u p ≤ p := fun p hp => by
    have h := haploidStep_sub_self (u := u) (hw p hp).ne'
    have : p * (s - u - s * p) / (1 - (1 - p) * s) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hp.1 (by nlinarith [mul_nonneg hs₀.le hp.1]))
        (hw p hp).le
    linarith
  have hnonneg : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ haploidStep s u p := fun p hp =>
    div_nonneg (mul_nonneg hp.1 (by linarith)) (hw p hp).le
  have hmaps : MapsTo (haploidStep s u) (Icc 0 p₀) (Icc 0 p₀) := by
    intro p hp
    have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans hp₀.2⟩
    exact ⟨hnonneg p hp', (hle p hp').trans hp.2⟩
  have horb : ∀ t, (haploidStep s u)^[t] p₀ ∈ Icc 0 p₀ := fun t =>
    hmaps.iterate t ⟨hp₀.1, le_rfl⟩
  have hanti : Antitone (fun t => (haploidStep s u)^[t] p₀) := by
    refine antitone_nat_of_succ_le fun t => ?_
    rw [Function.iterate_succ_apply']
    exact hle _ ⟨(horb t).1, (horb t).2.trans hp₀.2⟩
  have hbdd : BddBelow (range fun t => (haploidStep s u)^[t] p₀) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (horb t).1⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ t, (haploidStep s u)^[t] p₀ with hL
  have hL0 : 0 ≤ L := le_ciInf fun t => (horb t).1
  have hL1 : L ≤ 1 := (ciInf_le hbdd 0).trans (by simpa using hp₀.2)
  have hwL := hw L ⟨hL0, hL1⟩
  have hLfix : haploidStep s u L = L :=
    isFixedPt_of_tendsto_iterate hlim (continuousAt_haploidStep hwL.ne')
  have hLe : L = 0 := by
    rcases (haploidStep_eq_self_iff hs₀ hwL.ne').1 hLfix with h | h
    · exact h
    · have : 1 ≤ u / s := (one_le_div hs₀).2 hsu
      linarith
  exact ⟨hanti, hLe ▸ hlim⟩

end Haploid

/-- **Haploid mutation–selection balance: equilibria and monotone convergence.** Let
$0 < s \le 1$ and $0 < u < 1$. In an infinite haploid population with discrete generations, let
the wild-type allele $A$ have fitness $1$ and the mutant allele $a$ fitness $1 - s$; each
generation selection acts and then each $A$ gene mutates to $a$ with probability $u$, with no back
mutation. If $p$ is the frequency of $A$, the next generation has

$$f(p) = \frac{p\,(1 - u)}{1 - (1 - p)\,s},$$

whose denominator $1 - (1 - p)s$ is the mean fitness; $f^t$ is the $t$-th iterate of $f$. Then:

1. for $p \in [0, 1]$, the mean fitness $1 - (1 - p)s$ is positive if and only if $s < 1$ or
   $p > 0$;
2. $f(p) > 0$ for every $p \in (0, 1]$, and for every $p_0 \in (0, 1]$ and every natural number
   $t$, $f^t(p_0) \in (0, 1]$ and the mean fitness $1 - (1 - f^t(p_0))s$ is positive;
3. if $s < 1$, a point $p \in [0, 1]$ is a fixed point of $f$ if and only if $p = 0$, or $u < s$
   and $p = 1 - u/s$;
4. if $s = 1$, then $f(p) = 1 - u$ for every $p \in (0, 1]$;
5. if $s < 1$, then $f$ is strictly increasing on $[0, 1]$;
6. if $u < s$, then $p_e = 1 - u/s$ lies in $(0, 1)$; a point $p \in (0, 1]$ is a fixed point of
   $f$ if and only if its mutant frequency $1 - p$ equals $u/s$; at such a fixed point the mean
   fitness $1 - (1 - p)s$ equals $1 - u$ and the mutational load $1 - (1 - (1 - p)s)$ equals $u$;
   for every $p \in (0, 1]$ the difference $f(p) - p$ has the sign of $p_e - p$; and for every
   $p_0 \in (0, 1]$ the sequence $(f^t(p_0))_{t \ge 0}$ is nondecreasing if $p_0 \le p_e$,
   nonincreasing if $p_0 \ge p_e$, and converges to $p_e$;
7. if $u \ge s$, then $s < 1$; for every $p \in (0, 1]$ the difference $f(p) - p$ has the sign of
   $-p$; and for every $p_0 \in [0, 1]$ the sequence $(f^t(p_0))_{t \ge 0}$ is nonincreasing and
   converges to $0$.

Source: [J. Felsenstein, *Theoretical Evolutionary Genetics* (§III.4, eqs. (III-15)–(III-18),
pp. 146–148; §III.7, eqs. (III-28)–(III-29), p. 156)][felsenstein2019teg], which derives the
recursion, the equilibria $p = 0$ and $1 - p = u/s$, and the mean fitness $1 - u$ at the second,
that is, a load of $u$, and remarks on p. 148 that for $s < u$ the mutant allele goes to fixation,
the equilibrium that matters then being $p = 0$. The positivity and invariance statements, the
case $s = 1$, the monotonicity of $f$, the facts that $p_e$ lies in $(0, 1)$ when $u < s$ and
that $s < 1$ when $u \ge s$, the sign of $f(p) - p$, the monotonicity of the orbits and the
convergence are derived here. -/
theorem haploid_mutation_selection_balance {s u : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hu₀ : 0 < u)
    (hu₁ : u < 1) :
    (∀ p ∈ Icc (0 : ℝ) 1, 0 < 1 - (1 - p) * s ↔ s < 1 ∨ 0 < p) ∧
    ((∀ p ∈ Ioc (0 : ℝ) 1, 0 < haploidStep s u p) ∧
      ∀ p₀ ∈ Ioc (0 : ℝ) 1, ∀ t : ℕ,
        (haploidStep s u)^[t] p₀ ∈ Ioc (0 : ℝ) 1 ∧ 0 < 1 - (1 - (haploidStep s u)^[t] p₀) * s) ∧
    (s < 1 → ∀ p ∈ Icc (0 : ℝ) 1, haploidStep s u p = p ↔ p = 0 ∨ (u < s ∧ p = 1 - u / s)) ∧
    (s = 1 → ∀ p ∈ Ioc (0 : ℝ) 1, haploidStep s u p = 1 - u) ∧
    (s < 1 → StrictMonoOn (haploidStep s u) (Icc 0 1)) ∧
    (u < s → 1 - u / s ∈ Ioo (0 : ℝ) 1 ∧
      (∀ p ∈ Ioc (0 : ℝ) 1, haploidStep s u p = p ↔ 1 - p = u / s) ∧
      (∀ p ∈ Ioc (0 : ℝ) 1, haploidStep s u p = p →
        1 - (1 - p) * s = 1 - u ∧ 1 - (1 - (1 - p) * s) = u) ∧
      (∀ p ∈ Ioc (0 : ℝ) 1,
        SignType.sign (haploidStep s u p - p) = SignType.sign (1 - u / s - p)) ∧
      ∀ p₀ ∈ Ioc (0 : ℝ) 1,
        (p₀ ≤ 1 - u / s → Monotone fun t => (haploidStep s u)^[t] p₀) ∧
        (1 - u / s ≤ p₀ → Antitone fun t => (haploidStep s u)^[t] p₀) ∧
        Tendsto (fun t => (haploidStep s u)^[t] p₀) atTop (𝓝 (1 - u / s))) ∧
    (s ≤ u → s < 1 ∧
      (∀ p ∈ Ioc (0 : ℝ) 1, SignType.sign (haploidStep s u p - p) = SignType.sign (-p)) ∧
      ∀ p₀ ∈ Icc (0 : ℝ) 1,
        Antitone (fun t => (haploidStep s u)^[t] p₀) ∧
        Tendsto (fun t => (haploidStep s u)^[t] p₀) atTop (𝓝 0)) := by
  have hmaps : MapsTo (haploidStep s u) (Ioc 0 1) (Ioc 0 1) := fun p hp =>
    ⟨haploidStep_pos hs₀ hs₁ hu₁ hp.1,
      haploidStep_le_one hs₁ hu₀.le ⟨hp.1.le, hp.2⟩ (haploid_meanFitness_pos hs₀ hs₁ hp.1)⟩
  refine ⟨fun p hp => haploid_meanFitness_pos_iff hs₀ hs₁ hp,
    ⟨fun p hp => haploidStep_pos hs₀ hs₁ hu₁ hp.1, fun p₀ hp₀ t => ?_⟩,
    fun hs p hp => ?_, fun hs p hp => ?_, fun hs => strictMonoOn_haploidStep hs₀ hs hu₁,
    fun hus => ?_, fun hsu => ?_⟩
  · have h := hmaps.iterate t hp₀
    exact ⟨h, haploid_meanFitness_pos hs₀ hs₁ h.1⟩
  · have hw := (haploid_meanFitness_pos_iff hs₀ hs₁ hp).2 (Or.inl hs)
    rw [haploidStep_eq_self_iff hs₀ hw.ne']
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h
      · exact Or.inl h
      · by_cases hus : u < s
        · exact Or.inr ⟨hus, h⟩
        · have : 1 ≤ u / s := (one_le_div hs₀).2 (not_lt.1 hus)
          exact Or.inl (le_antisymm (by linarith) hp.1)
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h.2
  · subst hs
    unfold haploidStep
    have : 1 - (1 - p) * 1 = p := by ring
    rw [this, mul_div_cancel_left₀ _ hp.1.ne']
  · have hpe0 : 0 < 1 - u / s := by
      have : u / s < 1 := (div_lt_one hs₀).2 hus
      linarith
    have hpe1 : 1 - u / s < 1 := by
      have : 0 < u / s := div_pos hu₀ hs₀
      linarith
    refine ⟨⟨hpe0, hpe1⟩, fun p hp => ?_, fun p hp hfix => ?_,
      fun p hp => sign_haploidStep_sub_self hs₀ hs₁ hp.1, fun p₀ hp₀ => ?_⟩
    · rw [haploidStep_eq_self_iff hs₀ (haploid_meanFitness_pos hs₀ hs₁ hp.1).ne',
        or_iff_right hp.1.ne']
      constructor <;> intro h <;> linarith
    · rcases (haploidStep_eq_self_iff hs₀ (haploid_meanFitness_pos hs₀ hs₁ hp.1).ne').1 hfix
        with h | h
      · exact absurd h hp.1.ne'
      · have h1 : 1 - (1 - p) * s = 1 - u := by
          rw [h]
          field_simp
          ring
        exact ⟨h1, by linarith⟩
    · refine ⟨fun h => (haploid_orbit_up hs₀ hs₁ hu₁ hp₀.1 h).1,
        fun h => (haploid_orbit_down hs₀ hs₁ hu₁ hus h).1, ?_⟩
      rcases le_total p₀ (1 - u / s) with h | h
      · exact (haploid_orbit_up hs₀ hs₁ hu₁ hp₀.1 h).2
      · exact (haploid_orbit_down hs₀ hs₁ hu₁ hus h).2
  · have hs : s < 1 := hsu.trans_lt hu₁
    refine ⟨hs, fun p hp => ?_, fun p₀ hp₀ => haploid_orbit_zero hs₀ hs hu₁ hsu hp₀⟩
    rw [sign_haploidStep_sub_self hs₀ hs₁ hp.1]
    have h1 : 1 ≤ u / s := (one_le_div hs₀).2 hsu
    rw [sign_neg (by linarith [hp.1]), sign_neg (neg_lt_zero.2 hp.1)]

/-! ### Recessive mutants -/

/-- **Recessive mutation–selection recursion.** For real numbers $s$, $u$ and $p$,

$$g_{s,u}(p) = \frac{p\,(1 - u)}{1 - s\,(1 - p)^2},$$

with $x/0$ read as $0$. At one diploid locus of an infinite randomly mating population with
nonoverlapping generations, where the genotypes $AA$, $Aa$, $aa$ have viabilities $1$, $1$,
$1 - s$, selection followed by mutation of each $A$ gene to $a$ with probability $u$, with no back
mutation, takes the frequency $p$ of $A$ among newborns, which are in Hardy–Weinberg proportions,
to $g_{s,u}(p)$ whenever the mean fitness $1 - s(1 - p)^2$ of the newborns is positive.

Source: [J. Felsenstein, *Theoretical Evolutionary Genetics* (§III.6, eqs. (III-19)–(III-21),
p. 149)][felsenstein2019teg], which derives the recursion for the frequency $p$ of $A$,
viabilities $1$, $1$, $1 - s$ and a forward mutation rate $u$. -/
noncomputable def recessiveStep (s u p : ℝ) : ℝ := p * (1 - u) / (1 - s * (1 - p) ^ 2)

section Recessive

variable {s u : ℝ}

-- On `[0, 1]` the mean fitness of the newborns is positive exactly when `s < 1` or `p > 0`.
private theorem recessive_meanFitness_pos_iff (hs₀ : 0 < s) (hs₁ : s ≤ 1) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : 0 < 1 - s * (1 - p) ^ 2 ↔ s < 1 ∨ 0 < p := by
  constructor
  · intro h
    by_contra hcon
    have hs : s = 1 := le_antisymm hs₁ (not_lt.1 fun h' => hcon (Or.inl h'))
    have hp0 : p = 0 := le_antisymm (not_lt.1 fun h' => hcon (Or.inr h')) hp.1
    rw [hs, hp0] at h
    norm_num at h
  · rintro (h | h)
    · have h1 : (1 - p) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg hp.1 (by linarith [hp.2] : (0 : ℝ) ≤ 2 - p)]
      nlinarith [mul_le_mul_of_nonneg_left h1 hs₀.le]
    · have hm : meanFitness 0 s (1 - p) = 1 - s * (1 - p) ^ 2 := by
        unfold meanFitness
        ring
      rw [← hm]
      exact meanFitness_pos zero_le_one hs₁ (by linarith [hp.2]) (by linarith)

-- Where the mean fitness is nonzero, `1 - g(p)` is the diploid map at heterozygote cost `0`.
private theorem one_sub_recessiveStep {p : ℝ} (hw : 1 - s * (1 - p) ^ 2 ≠ 0) :
    1 - recessiveStep s u p = diploidStep 0 s u (1 - p) := by
  have hm : meanFitness 0 s (1 - p) = 1 - s * (1 - p) ^ 2 := by
    unfold meanFitness
    ring
  unfold recessiveStep diploidStep selected
  rw [hm]
  field_simp
  ring

-- The fixed points where the mean fitness is nonzero.
private theorem recessiveStep_eq_self_iff {p : ℝ} (hw : 1 - s * (1 - p) ^ 2 ≠ 0) :
    recessiveStep s u p = p ↔ p = 0 ∨ s * (1 - p) ^ 2 = u := by
  unfold recessiveStep
  rw [div_eq_iff hw]
  constructor
  · intro h
    have h' : p * (s * (1 - p) ^ 2 - u) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (h0 | h0)
    · rw [h0]
      ring
    · rw [h0]

end Recessive

/-- **Recessive mutation–selection balance: equilibria and load.** Let $0 < s \le 1$ and
$0 < u < 1$. At one diploid locus of an infinite randomly mating population with nonoverlapping
generations, let the genotypes $AA$, $Aa$, $aa$ have viabilities $1$, $1$, $1 - s$; after selection
each $A$ gene mutates to $a$ with probability $u$, with no back mutation. If $p$ is the frequency
of $A$ among newborns, which are in Hardy–Weinberg proportions, the next generation has

$$g(p) = \frac{p\,(1 - u)}{1 - s\,(1 - p)^2},$$

whose denominator $1 - s(1 - p)^2$ is the mean fitness of the newborns. Then:

1. for $p \in [0, 1]$, the mean fitness $1 - s(1 - p)^2$ is positive if and only if $s < 1$ or
   $p > 0$;
2. for $p \in [0, 1]$ with $s < 1$ or $p > 0$, the mutant frequency $q = 1 - p$ is sent to
   $1 - g(p) = (1 - u)\,q\,(1 - sq)/(1 - sq^2) + u$, which is one generation of the diploid
   selection–mutation map for the mutant frequency (selection with genotype fitnesses $1$,
   $1 - h$, $1 - t$ for $AA$, $Aa$, $aa$ under Hardy–Weinberg proportions, then mutation of $A$ to
   $a$ with probability $u$) with heterozygote cost $h = 0$ and homozygote cost $t = s$;
3. for $p \in [0, 1]$ with $s < 1$ or $p > 0$, $g(p) = p$ if and only if $p = 0$ or
   $s(1 - p)^2 = u$;
4. if $u < s$, then $1 - \sqrt{u/s}$ lies in $(0, 1)$; a point $p \in (0, 1)$ is a fixed point of
   $g$ if and only if its mutant frequency $1 - p$ equals $\sqrt{u/s}$; and at such a fixed point
   the mean fitness $1 - s(1 - p)^2$ equals $1 - u$ and the mutational load
   $1 - (1 - s(1 - p)^2)$ equals $u$;
5. if $u \ge s$, then $s < 1$ and $p = 0$ is the only fixed point of $g$ in $[0, 1]$.

Source: [J. Felsenstein, *Theoretical Evolutionary Genetics* (§III.6, eqs. (III-21)–(III-24),
pp. 149–150; §III.7, eqs. (III-30)–(III-31), pp. 156–157)][felsenstein2019teg], which derives the
recursion, the equilibria $p_e = 0$ and $(1 - p_e)^2 = u/s$, the mutant frequency
$q_e = \sqrt{u/s}$ at the second and the mean fitness $1 - u$ there, that is, a load of $u$, and
remarks on p. 150 that for $s < u$ the value (III-24) of the equilibrium mutant frequency is greater
than $1$. The positivity statement, the identification with the diploid map, the fact that
$1 - \sqrt{u/s}$ lies in $(0, 1)$ when $u < s$ and the statement for $u \ge s$ are derived
here. -/
theorem recessive_mutation_selection_balance {s u : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (hu₀ : 0 < u) (hu₁ : u < 1) :
    (∀ p ∈ Icc (0 : ℝ) 1, 0 < 1 - s * (1 - p) ^ 2 ↔ s < 1 ∨ 0 < p) ∧
    (∀ p ∈ Icc (0 : ℝ) 1, s < 1 ∨ 0 < p →
      1 - recessiveStep s u p = diploidStep 0 s u (1 - p)) ∧
    (∀ p ∈ Icc (0 : ℝ) 1, s < 1 ∨ 0 < p →
      (recessiveStep s u p = p ↔ p = 0 ∨ s * (1 - p) ^ 2 = u)) ∧
    (u < s → 1 - √(u / s) ∈ Ioo (0 : ℝ) 1 ∧
      (∀ p ∈ Ioo (0 : ℝ) 1, recessiveStep s u p = p ↔ 1 - p = √(u / s)) ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, recessiveStep s u p = p →
        1 - s * (1 - p) ^ 2 = 1 - u ∧ 1 - (1 - s * (1 - p) ^ 2) = u) ∧
    (s ≤ u → s < 1 ∧ ∀ p ∈ Icc (0 : ℝ) 1, recessiveStep s u p = p ↔ p = 0) := by
  have hw : ∀ p ∈ Icc (0 : ℝ) 1, s < 1 ∨ 0 < p → 0 < 1 - s * (1 - p) ^ 2 := fun p hp h =>
    (recessive_meanFitness_pos_iff hs₀ hs₁ hp).2 h
  refine ⟨fun p hp => recessive_meanFitness_pos_iff hs₀ hs₁ hp,
    fun p hp h => one_sub_recessiveStep (hw p hp h).ne',
    fun p hp h => recessiveStep_eq_self_iff (hw p hp h).ne', fun hus => ?_, fun hsu => ?_⟩
  · have hq0 : 0 < u / s := div_pos hu₀ hs₀
    have hq1 : u / s < 1 := (div_lt_one hs₀).2 hus
    have hfix : ∀ p ∈ Ioo (0 : ℝ) 1, recessiveStep s u p = p ↔ s * (1 - p) ^ 2 = u :=
      fun p hp => by
        rw [recessiveStep_eq_self_iff (hw p ⟨hp.1.le, hp.2.le⟩ (Or.inr hp.1)).ne',
          or_iff_right hp.1.ne']
    refine ⟨⟨?_, ?_⟩, fun p hp => ?_, fun p hp h => ?_⟩
    · have : √(u / s) < 1 := by
        rw [Real.sqrt_lt' one_pos]
        simpa using hq1
      linarith
    · have : 0 < √(u / s) := Real.sqrt_pos.2 hq0
      linarith
    · rw [hfix p hp]
      constructor
      · intro h
        have h' : (1 - p) ^ 2 = u / s := by
          field_simp
          linarith
        rw [← h', Real.sqrt_sq (by linarith [hp.2])]
      · intro h
        have h' : (1 - p) ^ 2 = u / s := by rw [h, Real.sq_sqrt hq0.le]
        rw [h']
        field_simp
    · have h' := (hfix p hp).1 h
      exact ⟨by linarith, by linarith⟩
  · have hs : s < 1 := hsu.trans_lt hu₁
    refine ⟨hs, fun p hp => ?_⟩
    rw [recessiveStep_eq_self_iff (hw p hp (Or.inl hs)).ne']
    refine ⟨fun h => ?_, fun h => Or.inl h⟩
    rcases h with h | h
    · exact h
    · have h1 : (1 - p) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg hp.1 (by linarith [hp.2] : (0 : ℝ) ≤ 2 - p)]
      have h2 : 1 ≤ (1 - p) ^ 2 := by
        by_contra hcon
        nlinarith [mul_lt_mul_of_pos_left (not_le.1 hcon) hs₀]
      exact le_antisymm (by nlinarith [mul_le_mul_of_nonneg_left hp.2 hp.1]) hp.1

end Domains.Biology.PopulationGenetics.MutationSelectionEquilibria
