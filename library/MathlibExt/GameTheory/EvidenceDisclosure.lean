/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# When an advocate shows its evidence to a judge

An advocate, for example a language model arguing a case before another model that judges, either
shows verifiable evidence of its quality or stays silent, and wants the judge's estimate of its
quality to be as high as possible; the judge estimates the quality by its mean given what it sees.
First, for finitely many types with positive prior probabilities and an advocate that surely has
evidence; second, in Dye's model, for a quality uniform on $[0, 1]$ and an advocate that has no
evidence with probability $\varepsilon \in (0, 1)$. Which evidence is hidden?

* `silentMean`, `IsDisclosureEquilibrium`, `isDisclosureEquilibrium_iff`: for types with positive
  prior probabilities, an advocate that surely has evidence and wants the judge's estimate as high
  as possible, and a judge who estimates by the prior mean of the silent types, in every
  equilibrium in which some type stays silent every silent type has the lowest quality.
* `dyeMean`, `IsDyeEquilibrium`: in Dye's model with quality uniform on $[0, 1]$ and no evidence
  with probability $\varepsilon$, the judge's estimate after silence when the informed advocate
  hides the qualities below a threshold $t$, and the equilibrium thresholds.
* `isDyeEquilibrium_iff`: in Dye's model with quality uniform on $[0, 1]$, no evidence with
  probability $\varepsilon \in (0, 1)$, an advocate that wants the judge's estimate as high as
  possible and a judge who estimates by the mean given silence, the unique equilibrium threshold
  below which the informed advocate hides its evidence is
  $\sqrt{\varepsilon} / (1 + \sqrt{\varepsilon})$.

**Reading.** When the advocate surely has evidence and the prior probabilities are positive, in
every equilibrium in which some type stays silent the estimate after silence is the lowest quality,
and every type of higher quality shows its evidence. When the advocate has no evidence with
probability $\varepsilon \in (0, 1)$ and its quality is uniform on $[0, 1]$, the informed advocate
hides exactly the evidence below $\sqrt{\varepsilon} / (1 + \sqrt{\varepsilon})$ in the unique
threshold equilibrium: for $\varepsilon = 1/4$ every quality below $1/3$ is hidden, a third of the
informed advocates, and for $\varepsilon = 1/2$ every quality below $\sqrt{2} - 1$.

## References

* S. J. Grossman, *The informational role of warranties and private disclosure about product
  quality*, Journal of Law and Economics 24 (1981).
* P. R. Milgrom, *Good news and bad news: representation theorems and applications*, Bell Journal
  of Economics 12 (1981).
* R. A. Dye, *Disclosure of nonproprietary information*, Journal of Accounting Research 23 (1985).
* W.-O. Jung and Y. K. Kwon, *Disclosure when the market is unsure of information endowment of
  managers*, Journal of Accounting Research 26 (1988).
-/

@[expose] public section

namespace MathlibExt.GameTheory.EvidenceDisclosure

open Finset

/-! ### Verifiable evidence that the advocate surely has -/

variable {ι : Type*}

/-- **The prior mean of the qualities of a set of types.** For prior probabilities $\pi_i$ and
qualities $q_i$, the value at a set $S$ of types is
$\sum_{i \in S} \pi_i q_i / \sum_{i \in S} \pi_i$, the judge's estimate after silence when exactly
the types in $S$ stay silent. When $\sum_{i \in S} \pi_i = 0$, for instance for the empty set,
the value is $0$, by the convention $x / 0 = 0$.

Source: in substance, the judge's estimate after silence of S. J. Grossman, *The informational role
of warranties and private disclosure about product quality*, Journal of Law and Economics 24 (1981)
and P. R. Milgrom, *Good news and bad news: representation theorems and applications*, Bell Journal
of Economics 12 (1981). Written here for finitely many types. -/
noncomputable def silentMean (π q : ι → ℝ) (S : Finset ι) : ℝ :=
  (∑ i ∈ S, π i * q i) / ∑ i ∈ S, π i

/-- **An equilibrium of verifiable disclosure in which the types in $S$ stay silent and the judge
estimates $a$ after silence.** An advocate knows its type $i$, of quality $q_i$ and prior
probability $\pi_i > 0$, among finitely many types, and either shows its verifiable evidence, which
reveals $q_i$, or stays silent; it wants the judge's estimate of its quality to be as high as
possible. The judge's estimate after silence is $a$; when some types stay silent it is the prior
mean of their qualities. The pair $(S, a)$ is an equilibrium when $a$ is the prior mean of the
qualities in $S$ if $S$ is nonempty, every type in $S$ prefers silence ($q_i \le a$), and every
other type prefers to show its evidence ($a \le q_i$).

Source: in substance, the disclosure game of S. J. Grossman, *The informational role of warranties
and private disclosure about product quality*, Journal of Law and Economics 24 (1981) and P. R.
Milgrom, *Good news and bad news: representation theorems and applications*, Bell Journal of
Economics 12 (1981). Written here for finitely many types. -/
def IsDisclosureEquilibrium (π q : ι → ℝ) (S : Finset ι) (a : ℝ) : Prop :=
  (S.Nonempty → a = silentMean π q S) ∧ (∀ i ∈ S, q i ≤ a) ∧ ∀ i ∉ S, a ≤ q i

/-- **When an advocate that surely has verifiable evidence of its quality wants the judge's
estimate as high as possible and the judge estimates by the prior mean of the silent types, in
every equilibrium in which some type stays silent every silent type has the lowest quality, for
types with positive prior probabilities.** An advocate knows its type $i$, of quality $q_i$ and
prior probability $\pi_i > 0$, among finitely many types, and either shows its verifiable evidence,
which reveals $q_i$, or stays silent; it wants the judge's estimate of its quality to be as high as
possible. The judge's estimate after silence is $a$; when some types stay silent it is the prior
mean of their qualities. For a nonempty set $S$ of silent types, $(S, a)$ is an equilibrium if and
only if every type in $S$ has the quality $a$ and $a$ is at most every quality.

Source: in substance, the unraveling of verifiable disclosure is in S. J. Grossman, *The
informational role of warranties and private disclosure about product quality*, Journal of Law and
Economics 24 (1981) and P. R. Milgrom, *Good news and bad news: representation theorems and
applications*, Bell Journal of Economics 12 (1981). Written here for finitely many silent types. -/
theorem isDisclosureEquilibrium_iff {π q : ι → ℝ} (hπ : ∀ i, 0 < π i) {S : Finset ι}
    (hS : S.Nonempty) (a : ℝ) :
    IsDisclosureEquilibrium π q S a ↔ ∀ i ∈ S, q i = a ∧ ∀ j, a ≤ q j := by
  have hpos : 0 < ∑ i ∈ S, π i := sum_pos (fun i _ => hπ i) hS
  constructor
  · rintro ⟨hmean, hle, hout⟩
    have ha := hmean hS
    -- the weighted deviations from the mean sum to zero and are nonnegative
    have hzero : ∑ i ∈ S, π i * (a - q i) = 0 := by
      have : ∑ i ∈ S, π i * (a - q i) = a * ∑ i ∈ S, π i - ∑ i ∈ S, π i * q i := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [this, ha, silentMean, div_mul_cancel₀ _ hpos.ne']
      ring
    have hall := (sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (hπ i).le (sub_nonneg.2 (hle i hi))).1 hzero
    have heq : ∀ i ∈ S, q i = a := fun i hi => by
      have := hall i hi
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (hπ i).ne'
      · linarith
    refine fun i hi => ⟨heq i hi, fun j => ?_⟩
    by_cases hj : j ∈ S
    · rw [heq j hj]
    · exact hout j hj
  · intro h
    refine ⟨fun _ => ?_, fun i hi => (h i hi).1.le, fun i _ => ?_⟩
    · rw [silentMean, eq_div_iff hpos.ne', mul_sum]
      exact sum_congr rfl fun i hi => by rw [(h i hi).1]; ring
    · obtain ⟨k, hk⟩ := hS
      exact (h k hk).2 i

/-! ### Dye's model: no evidence with probability ε, uniform quality -/

/-- **The judge's estimate after silence in Dye's model with uniform quality.** An advocate's
quality is uniform on $[0, 1]$; with probability $\varepsilon \in (0, 1)$, independently of the
quality, it has no evidence and stays silent, and otherwise it either shows its verifiable evidence,
which reveals the quality, or stays silent. The informed advocate hides exactly the qualities below
a threshold $t$, and wants the judge's estimate of its quality to be as high as possible; the
judge's estimate after silence is the mean of the quality given silence. The value at the threshold
$t$ is the ratio of $\varepsilon \int_0^1 q\,dq + (1 - \varepsilon) \int_0^t q\,dq$ to
$\varepsilon + (1 - \varepsilon) t$, the mean of the quality over the silent advocates when
$\varepsilon \in [0, 1]$, $t \in [0, 1]$ and this denominator is positive. The formula is taken for
all real $\varepsilon$ and $t$; when the denominator is $0$ the value is $0$, by the convention
$x / 0 = 0$.

Source: in substance, the model of R. A. Dye, *Disclosure of nonproprietary information*, Journal of
Accounting Research 23 (1985). Written here for the uniform law. -/
noncomputable def dyeMean (ε t : ℝ) : ℝ :=
  (ε * (∫ q in (0 : ℝ)..1, q) + (1 - ε) * ∫ q in (0 : ℝ)..t, q) / (ε + (1 - ε) * t)

/-- **An equilibrium threshold in Dye's model with uniform quality.** An advocate's quality is
uniform on $[0, 1]$; with probability $\varepsilon \in (0, 1)$, independently of the quality, it has
no evidence and stays silent, and otherwise it either shows its verifiable evidence, which reveals
the quality, or stays silent. The informed advocate hides exactly the qualities below a threshold
$t$, and wants the judge's estimate of its quality to be as high as possible; the judge's estimate
after silence is the mean of the quality given silence. The threshold $t \in [0, 1]$ is an
equilibrium when every informed quality below $t$ prefers silence, being at most the estimate after
silence, and every informed quality above $t$ prefers to show its evidence.

Source: in substance, the threshold equilibria of R. A. Dye, *Disclosure of nonproprietary
information*, Journal of Accounting Research 23 (1985). Written here for the uniform law. -/
def IsDyeEquilibrium (ε t : ℝ) : Prop :=
  t ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ q ∈ Set.Icc (0 : ℝ) 1, q < t → q ≤ dyeMean ε t) ∧
    ∀ q ∈ Set.Icc (0 : ℝ) 1, t < q → dyeMean ε t ≤ q

-- The mean after silence in closed form.
private lemma dyeMean_eq (ε t : ℝ) :
    dyeMean ε t = (ε / 2 + (1 - ε) * t ^ 2 / 2) / (ε + (1 - ε) * t) := by
  rw [dyeMean, integral_id, integral_id]
  ring_nf

/-- **When an advocate whose quality is uniform on $[0, 1]$ has no evidence with probability
$\varepsilon \in (0, 1)$ and wants the judge's estimate as high as possible, and the judge estimates
by the mean given silence, the unique equilibrium threshold below which the informed advocate hides
its evidence is $\sqrt{\varepsilon} / (1 + \sqrt{\varepsilon})$.** An advocate's quality is uniform
on $[0, 1]$; with probability $\varepsilon \in (0, 1)$, independently of the quality, it has no
evidence and stays silent, and otherwise it either shows its verifiable evidence, which reveals the
quality, or stays silent. The informed advocate hides exactly the qualities below a threshold $t$,
and wants the judge's estimate of its quality to be as high as possible; the judge's estimate after
silence is the mean of the quality given silence. A threshold $t$ is an equilibrium if and only if
$t = \sqrt{\varepsilon} / (1 + \sqrt{\varepsilon})$.

Source: in substance, the threshold equilibrium is in R. A. Dye, *Disclosure of nonproprietary
information*, Journal of Accounting Research 23 (1985), and its uniqueness in W.-O. Jung and
Y. K. Kwon, *Disclosure when the market is unsure of information endowment of managers*, Journal
of Accounting Research 26 (1988). Derived here: the closed form for the uniform law. -/
theorem isDyeEquilibrium_iff {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (t : ℝ) :
    IsDyeEquilibrium ε t ↔ t = √ε / (1 + √ε) := by
  set r := √ε with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hε
  have hrr : r ^ 2 = ε := Real.sq_sqrt hε.le
  have hr1 : r < 1 := by nlinarith
  -- the fixed points of the mean after silence in [0, 1]
  have hfix : ∀ t, 0 ≤ t → (dyeMean ε t = t ↔ t = r / (1 + r)) := by
    intro t ht
    have hden : 0 < ε + (1 - ε) * t := by nlinarith
    rw [dyeMean_eq, div_eq_iff hden.ne', eq_div_iff (by linarith)]
    constructor
    · intro h
      -- (1 - ε) t² + 2 ε t - ε = 0 factors
      have hq : (1 + r) * (1 - r) * (t * (1 + r) - r) * (t + r / (1 - r)) = 0 := by
        field_simp
        rw [← hrr] at h
        nlinarith
      have h1 : 0 < 1 + r := by linarith
      have h2 : 0 < 1 - r := by linarith
      have h3 : 0 < t + r / (1 - r) := by positivity
      rcases mul_eq_zero.1 hq with h4 | h4
      · rcases mul_eq_zero.1 h4 with h5 | h5
        · nlinarith
        · linarith
      · linarith
    · intro h
      rw [← hrr]
      have h1 : 0 < 1 + r := by linarith
      rw [show t = r / (1 + r) from by rw [eq_div_iff h1.ne']; exact h]
      field_simp
      ring
  have hm0 : dyeMean ε 0 = 1 / 2 := by
    rw [dyeMean_eq]
    field_simp
    ring
  have hm1 : dyeMean ε 1 = 1 / 2 := by
    rw [dyeMean_eq]
    ring
  constructor
  · rintro ⟨⟨ht0, ht1⟩, hlow, hhigh⟩
    -- the threshold is interior
    have htpos : 0 < t := by
      rcases eq_or_lt_of_le ht0 with h | h
      · have := hhigh (1 / 4) ⟨by norm_num, by norm_num⟩ (by rw [← h]; norm_num)
        rw [← h, hm0] at this
        norm_num at this
      · exact h
    have htlt : t < 1 := by
      rcases eq_or_lt_of_le ht1 with h | h
      · have := hlow (3 / 4) ⟨by norm_num, by norm_num⟩ (by rw [h]; norm_num)
        rw [h, hm1] at this
        norm_num at this
      · exact h
    -- the threshold type is indifferent
    have h1 : t ≤ dyeMean ε t := by
      by_contra hlt
      push Not at hlt
      have := hlow ((dyeMean ε t + t) / 2) ⟨by
        have : 0 ≤ dyeMean ε t := by
          rw [dyeMean_eq]
          exact div_nonneg (by positivity) (by nlinarith)
        linarith, by linarith⟩ (by linarith)
      linarith
    have h2 : dyeMean ε t ≤ t := by
      by_contra hlt
      push Not at hlt
      have := hhigh (min 1 ((dyeMean ε t + t) / 2)) ⟨by
        exact le_min zero_le_one (by linarith), min_le_left _ _⟩ (lt_min htlt (by linarith))
      have := min_le_right 1 ((dyeMean ε t + t) / 2)
      linarith
    exact (hfix t ht0).1 (le_antisymm h2 h1)
  · intro ht
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have hm := (hfix t ht0).2 ht
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one (by linarith)]
      linarith
    refine ⟨⟨ht0, ht1⟩, fun q _ hq => by rw [hm]; exact hq.le,
      fun q _ hq => by rw [hm]; exact hq.le⟩

end MathlibExt.GameTheory.EvidenceDisclosure

end
