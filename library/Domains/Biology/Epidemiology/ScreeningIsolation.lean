/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Isolation under periodic screening

An infected person is tested every few days and isolates after a positive test. In the model of
Larremore et al. (2021), this file defines the fraction of the person's infectiousness that the
isolation removes, and shows that a higher limit of detection of the test never increases it.

## Model

Days are integers. An infected person has viral load `V t` and infectiousness `F t` on day `t`. The
person is tested every `D ≥ 1` days, on the days `t ≡ φ (mod D)`, where the phase `φ` is one of
`0, …, D - 1`. A test on day `t` is positive when `V t` exceeds the limit of detection `L` of the
test, and it then leads to isolation on day `t + T`, where `T` is the sample-to-answer turnaround
time. Symptoms lead to isolation on day `ts`; `ts = ⊤` stands for an infection without symptoms.

## Main definitions

* `firstPositiveTest V φ L`: the first day of a positive test, or `⊤`.
* `isolationDay V φ L T ts`: the day of isolation, or `⊤`.
* `removedFraction F u`: the fraction of the infectiousness that isolation from day `u` on removes.

## Main results

* `antitoneOn_removedFraction_isolationDay`: for a fixed phase, turnaround time and symptom day, the
  removed fraction is nonincreasing in the limit of detection `L ≥ 0`.

## References

* D. B. Larremore, B. Wilder, E. Lester, S. Shehata, J. M. Burke, J. A. Hay, M. Tambe, M. J. Mina
  and R. Parker, *Test sensitivity is secondary to frequency and turnaround time for COVID-19
  screening*, Science Advances 7 (2021), eabd5393, Materials and Methods, “Testing, isolation, and
  sample-to-answer turnaround times”, and Results, Fig. 1C, https://doi.org/10.1126/sciadv.abd5393.
-/

@[expose] public section

open Set

namespace Domains.Biology.Epidemiology.ScreeningIsolation

/-- **First positive test of periodic screening.** A person has viral load `V t` on day `t : ℤ` and
is tested every `D` days, on the days `t ≡ φ (mod D)`, where the phase `φ` is one of `0, …, D - 1`.
A test on day `t` is positive when the viral load exceeds the limit of detection `L` of the test,
that is, when `L < V t`. The value is the first day of a positive test, and `⊤` when no test is
positive.

The value is also `⊤` when there are positive tests but no first one. This does not happen if
`L ≥ 0` and `V` is zero before some day, such as the day of infection.

Source: D. B. Larremore et al., *Test sensitivity is secondary to frequency and turnaround time for
COVID-19 screening*, Science Advances 7 (2021), eabd5393, Materials and Methods, “Testing,
isolation, and sample-to-answer turnaround times”, https://doi.org/10.1126/sciadv.abd5393. -/
noncomputable def firstPositiveTest (V : ℤ → ℝ) {D : ℕ} (φ : Fin D) (L : ℝ) : WithTop ℤ :=
  sInf ((↑) '' {t : ℤ | L < V t ∧ t ≡ (φ : ℕ) [ZMOD D]})

/-- **Isolation day under periodic screening.** A person with viral load `V t` on day `t : ℤ` is
tested every `D` days, on the days `t ≡ φ (mod D)`, where the phase `φ` is one of `0, …, D - 1`. A
test on day `t` is positive when `V t` exceeds the limit of detection `L`, and it then leads to
isolation on day `t + T`, where the natural number `T` is the sample-to-answer turnaround time in
days. Symptoms lead to isolation on day `ts`. With the first day `τ = firstPositiveTest V φ L` of a
positive test, the value is the day `min (τ + T) ts` on which isolation starts. Here `τ = ⊤` when
there is no first positive test, `ts = ⊤` stands for a person without symptoms, and the value `⊤`
means that the person never isolates.

Source: D. B. Larremore et al., *Test sensitivity is secondary to frequency and turnaround time for
COVID-19 screening*, Science Advances 7 (2021), eabd5393, Materials and Methods, “Testing,
isolation, and sample-to-answer turnaround times”, https://doi.org/10.1126/sciadv.abd5393. -/
noncomputable def isolationDay (V : ℤ → ℝ) {D : ℕ} (φ : Fin D) (L : ℝ) (T : ℕ) (ts : WithTop ℤ) :
    WithTop ℤ :=
  min (firstPositiveTest V φ L + T) ts

/-- **Fraction of infectiousness removed by isolation.** A person has infectiousness `F t` on day
`t : ℤ` and isolates from day `u` on, where `u = ⊤` means never. The value is
`(∑_{t ≥ u} F t) / ∑_t F t`, the part of the total infectiousness that falls on day `u` or later,
and `0` for `u = ⊤`.

The definition is meant for `F ≥ 0` with a positive and finite total: in Lean a divergent sum is
`0`, and so is a quotient by `0`.

Source: D. B. Larremore et al., *Test sensitivity is secondary to frequency and turnaround time for
COVID-19 screening*, Science Advances 7 (2021), eabd5393, Results, “Impact of repeated population
screening on individuals” (Fig. 1C), https://doi.org/10.1126/sciadv.abd5393. -/
noncomputable def removedFraction (F : ℤ → ℝ) (u : WithTop ℤ) : ℝ :=
  (∑' t : {t : ℤ | u ≤ t}, F t) / ∑' t, F t

-- A higher limit of detection gives no new positive tests, so the first one is not earlier.
private theorem monotoneOn_firstPositiveTest {V : ℤ → ℝ} {t₀ : ℤ} (hV : ∀ t < t₀, V t = 0) {D : ℕ}
    (φ : Fin D) : MonotoneOn (firstPositiveTest V φ) (Ici 0) := by
  have hbdd {L : ℝ} (hL : 0 ≤ L) :
      BddBelow ((↑) '' {t : ℤ | L < V t ∧ t ≡ (φ : ℕ) [ZMOD D]} : Set (WithTop ℤ)) := by
    refine WithTop.coe_mono.map_bddBelow ⟨t₀, fun t ht => ?_⟩
    by_contra! h
    exact absurd ht.1 (by simp [hV t h, hL])
  exact fun L hL L' hL' hLL' => (WithTop.isGLB_sInf' (hbdd hL')).mono
    (WithTop.isGLB_sInf' (hbdd hL)) (image_mono fun t ht => ⟨hLL'.trans_lt ht.1, ht.2⟩)

-- Isolating later never removes more.
private theorem antitone_removedFraction {F : ℤ → ℝ} (hF : ∀ t, 0 ≤ F t) (hpos : 0 < ∑' t, F t) :
    Antitone (removedFraction F) := by
  have hF' : Summable F := by
    by_contra h
    exact hpos.ne' (tsum_eq_zero_of_not_summable h)
  intro u u' huu'
  have hsub : {t : ℤ | u' ≤ t} ⊆ {t : ℤ | u ≤ t} := fun t ht => huu'.trans ht
  exact div_le_div_of_nonneg_right ((hF'.subtype _).tsum_le_tsum_of_inj (inclusion hsub)
    (inclusion_injective hsub) (fun t _ => hF t) (fun _ => le_rfl) (hF'.subtype _)) hpos.le

/-- **Removed fraction is nonincreasing in the limit of detection.** One infected person has viral
load `V t` and infectiousness `F t ≥ 0` on day `t : ℤ`, with `V t = 0` on every day before the day
`t₀` of infection, and with a positive and finite total infectiousness `∑_t F t`; the hypothesis
`0 < ∑' t, F t` says both, as a divergent sum is `0` in Lean. The person is tested every `D ≥ 1`
days, on the days `t ≡ φ (mod D)`, where the phase `φ` is one of `0, …, D - 1`. A test on day `t` is
positive when `V t` exceeds the limit of detection `L`. Let `τ` be the first day of a positive test,
or `⊤` when there is none. The person isolates on day `u = min (τ + T) ts`, where the natural number
`T` is the sample-to-answer turnaround time in days and `ts` is the day on which symptoms lead to
isolation, or `⊤` without symptoms; `u = ⊤` means that the person never isolates.

For fixed `φ`, `D`, `T` and `ts`, the fraction `(∑_{t ≥ u} F t) / ∑_t F t` of the infectiousness
that isolation removes is nonincreasing in `L ≥ 0`: if `0 ≤ L ≤ L'`, then the fraction for `L'` is
at most the fraction for `L`. So on the same testing days a less sensitive test never removes more
infectiousness.

The proof does not use that `V t ≥ 0` on every day, nor that `F t = 0` before day `t₀`: no test
before day `t₀` is positive since `V t = 0 ≤ L` there, and a sum of values `F t ≥ 0` over fewer days
is never larger; both hypotheses are kept because the model assumes them.

Source: D. B. Larremore et al., *Test sensitivity is secondary to frequency and turnaround time for
COVID-19 screening*, Science Advances 7 (2021), eabd5393, Materials and Methods, “Testing,
isolation, and sample-to-answer turnaround times”, and Results, Fig. 1C,
https://doi.org/10.1126/sciadv.abd5393, for the model. -/
theorem antitoneOn_removedFraction_isolationDay {V F : ℤ → ℝ} {t₀ : ℤ}
    (_hV_nonneg : ∀ t, 0 ≤ V t) (hV : ∀ t < t₀, V t = 0) (hF : ∀ t, 0 ≤ F t)
    (_hF_before : ∀ t < t₀, F t = 0) (hpos : 0 < ∑' t, F t) {D : ℕ} (φ : Fin D) (T : ℕ)
    (ts : WithTop ℤ) :
    AntitoneOn (fun L => removedFraction F (isolationDay V φ L T ts)) (Ici 0) := by
  intro L hL L' hL' hLL'
  refine antitone_removedFraction hF hpos (min_le_min_right ts ?_)
  gcongr
  exact monotoneOn_firstPositiveTest hV φ hL hL' hLL'

end Domains.Biology.Epidemiology.ScreeningIsolation
