/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import MathlibExt.MeasureTheory.Function.ConditionalExpectation.LebesguePullOut
public import MathlibExt.Analysis.Series.AveragingRecursion
public import MathlibExt.Probability.SqMartingaleConvergence

/-!
# Noise averaging in stochastic approximation

A scalar process driven by step sizes `α t` and noise `w t` follows the recursion
`W (t + 1) = (1 - α t) * W t + α t * w t`. Tsitsiklis (1994), Lemma 1: if the noise is
conditionally centered given the past, with conditional second moment at most an envelope `B t`
that is bounded above along almost every path, and the step sizes lie in `[0, 1]`, have a
divergent sum and have square sums bounded by a deterministic constant, then `W t → 0` almost
surely, from any initial value. Lemma 2 of the same paper is the restarted form: almost surely,
for every `δ > 0`, the recursion restarted from `0` at any late enough time stays within `δ` of
`0` forever. Both are noise-averaging steps of that paper's convergence proofs for asynchronous
stochastic approximation and Q-learning.

## Setting and source conditions

`ℱ : Filtration ℕ m0` is a filtration on a probability space `(Ω, m0, μ)`. The step sizes `α t`
and the envelopes `B t` are real and `ℱ t`-measurable, and the noise `w t` is
`ℱ (t + 1)`-measurable (the source's `w(t - 1)` is `F(t)`-measurable). The conditions of
Tsitsiklis (1994), Lemma 1, are hypotheses of `ae_tendsto_zero`, each assumed almost surely:

* (a) `E[w t | ℱ t] = 0` and (b) `E[w t ^ 2 | ℱ t] ≤ B t`:
  `IsCenteredNoise (ℱ t) μ (w t) (B t)`, which reads a negative `B t` as `0` (see Encoding);
* (c) `α t ∈ [0, 1]`;
* (d) `∑ t, α t = ∞`: the partial sums `∑ t ∈ Finset.range n, α t` tend to infinity;
* (e) `∑ t, α t ^ 2 ≤ C` for a deterministic constant `C`: every partial sum of the squares is
  at most `C`;
* the sequence `B t` is bounded above.

The recursion is also assumed almost surely. Nothing is assumed about the initial value `W 0`,
not even integrability, and nothing about the sign of `B t`, which the source takes nonnegative.

## Encoding

The noise need not be integrable, so (a) and (b) use the conditional Lebesgue expectation
`μ⁻[· | m]` (`MeasureTheory.condLExp`) of `ℝ≥0∞`-valued functions. `IsCenteredNoise m μ w B`
consists of two statements about `μ⁻[· | m]`, each almost everywhere:
`μ⁻[ofReal (w ^ 2) | m] ≤ ofReal B` and `μ⁻[ofReal w | m] = μ⁻[ofReal (-w) | m]`. They are (b)
and (a), a conditional second moment at most `max B 0` and equal conditional expectations of the
positive and negative parts of `w`, when `w` is a.e.-measurable for the ambient σ-algebra `m0`,
`m ≤ m0` and `μ.trim` is σ-finite. In `ae_tendsto_zero` all three hold: `w t` is
`ℱ (t + 1)`-measurable, and every `ℱ t` is a sub-σ-algebra whose trim of a finite measure is
σ-finite. Since `ENNReal.ofReal` sends negative numbers to `0`, the first condition then bounds the
conditional second moment by `max B 0`: for a nonnegative envelope it is (b) itself, and where
`B < 0` it asks the conditional second moment to vanish. Both sides of the centering equality are
finite (`IsCenteredNoise.condLExp_abs_lt_top`), so in that setting it is a genuine centering
condition and not an equality `∞ = ∞`. Outside it the two statements need not mean this: if
`m ≤ m0` fails or `μ.trim` is not σ-finite, `μ⁻[· | m]` is `0` and every `w` satisfies the
contract, and for a `w` that is not a.e.-measurable the lower integrals behind `μ⁻[· | m]` see only
the measurable minorants of `ofReal w` and `ofReal (w ^ 2)`, so a nonnegative `w` that is not
almost everywhere `0` can satisfy it with envelope `0`. The Bochner conditional expectation
`μ[· | m]` is `0` for a non-integrable function, and a real `tsum` is `0` for a divergent series,
so neither is used to state (a), (b), (d) or (e).

## Main definitions

* `IsCenteredNoise m μ w B`: two conditions on `μ⁻[· | m]`; for an a.e.-measurable `w`, a
  sub-σ-algebra `m` and a σ-finite `μ.trim`, `w` is conditionally centered given `m` and its
  conditional second moment is at most `max B 0`.
* `restart α w t₀ n`: the recursion started from `0` at time `t₀`, at time `t₀ + n` (the source's
  `W(t₀ + n; t₀)`).

## Main results

* `IsCenteredNoise.condLExp_abs_lt_top`: `μ⁻[ofReal |w| | m]` is finite almost everywhere.
* `IsCenteredNoise.localize`: for a measurable `w`, a sub-σ-algebra `m` and a finite measure, on an
  `m`-measurable event on which `B ≤ k`, for a constant `k ≥ 0`, the localized noise is square
  integrable and conditionally centered, with conditional second moment at most `k`, for the
  Bochner conditional expectation.
* `IsCenteredNoise.of_memLp`: square-integrable noise with the usual conditional moment
  conditions satisfies the contract.
* `IsCenteredNoise.div`: dividing by an `m`-measurable `G ≥ G₀ > 0` gives noise with envelope
  `B / G ^ 2`.
* `ae_tendsto_zero`: Tsitsiklis (1994), Lemma 1.
* `ae_uniform_tail_restart`: Tsitsiklis (1994), Lemma 2, on one full-measure event.
* `ae_tendsto_zero_and_uniform_tail_fintype`: both conclusions for finitely many coordinates on
  one common event, with one restart threshold for all coordinates.

## Implementation notes

Fix a level `k : ℕ`, so `k ≥ 0` as `IsCenteredNoise.localize` requires. The cutoff is applied at
each step: the localized noise at time `t` is
`{B t ≤ k}.indicator (w t)`, and on this `ℱ t`-measurable event `IsCenteredNoise.localize` turns
the contract into Bochner moment bounds. So the partial sums of `α t * {B t ≤ k}.indicator (w t)`
form a square-integrable martingale whose predictable quadratic variation is at most `k * C`. It
converges almost surely by `MeasureTheory.Martingale.ae_tendsto_of_tendsto_predictableQuadVar`.
Where `B t ≤ k` for every `t`, this series is `∑ t, α t * w t`; intersecting over `k : ℕ` and
applying the deterministic lemma `MetaMathlibExt.tendsto_zero_of_averaging_of_tendsto_sum` path
by path gives Lemma 1.
Lemma 2 follows from Lemma 1 applied to `restart α w 0`, since
`restart α w t₀ n = W (t₀ + n) - (∏ s ∈ Finset.range n, (1 - α (t₀ + s))) * W t₀` for any `W`
that follows the recursion. No Robbins–Siegmund theorem is needed.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16
  (1994), 185–202: Assumptions 2 and 3 (p. 188), Lemma 1 (p. 190), the rescaled noise
  `w(t) / G(t)` (p. 191) and Lemma 2 with equation (15) (p. 192).
* T. Jaakkola, M. I. Jordan and S. P. Singh, *On the convergence of stochastic iterative dynamic
  programming algorithms*, MIT A.I. Memo No. 1441 (1993), Appendix, Lemma 1: a related lemma with
  separate gains for the iterate and the noise, a deterministic bound on the conditional variance
  and almost surely finite square sums of the gains. It is a topic reference, not the statement
  formalized here.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Cslib.MachineLearning.StochasticApproximation.NoiseAveraging

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Noise contract.** Two conditions on the conditional Lebesgue expectation `μ⁻[· | m]`,
which needs no integrability of `w`: `μ⁻[ofReal (w ^ 2) | m] ≤ ofReal B` and
`μ⁻[ofReal w | m] = μ⁻[ofReal (-w) | m]`, each almost everywhere. They are conditions (a) and (b)
of Tsitsiklis (1994), Lemma 1, for one step, when `w` is a.e.-measurable for the ambient
σ-algebra `m0`, `m ≤ m0` and `μ.trim` is σ-finite, as for a measurable noise and every σ-algebra
of a filtration under a finite measure. Then the conditional second moment of `w` given `m` is at
most `max B 0`, and the positive part `ofReal w` and the negative part `ofReal (-w)` have the same
conditional expectation. `ENNReal.ofReal` sends a negative `B` to `0`, so for a nonnegative
envelope `B` the bound is the bound by `B` itself, while where `B < 0` it asks the conditional
second moment to vanish, not to be at most `B`. Outside that setting the two conditions need not
mean this: if `m ≤ m0` fails or `μ.trim` is not σ-finite, `μ⁻[· | m]` is `0` and every `w`
satisfies the contract, and a nonnegative `w` that is not a.e.-measurable can satisfy it with
envelope `0` without being almost everywhere `0`. Square-integrable noise with the usual
conditions `μ[w | m] = 0` and `μ[w ^ 2 | m] ≤ B` satisfies it (`IsCenteredNoise.of_memLp`). -/
structure IsCenteredNoise (m : MeasurableSpace Ω) (μ : Measure[m0] Ω) (w B : Ω → ℝ) : Prop where
  /-- `μ⁻[ofReal (w ^ 2) | m] ≤ ofReal B` almost everywhere. In the setting above this is
  condition (b): the conditional second moment of `w` given `m` is at most `B` where `B ≥ 0` and
  `0` where `B < 0`. -/
  condLExp_sq_le : μ⁻[fun ω => ENNReal.ofReal (w ω ^ 2) | m] ≤ᵐ[μ] fun ω => ENNReal.ofReal (B ω)
  /-- `μ⁻[ofReal w | m] = μ⁻[ofReal (-w) | m]` almost everywhere. In the setting above this is
  condition (a): the positive and negative parts of `w` have the same conditional expectation
  given `m`. -/
  condLExp_pos_eq_neg :
    μ⁻[fun ω => ENNReal.ofReal (w ω) | m] =ᵐ[μ] μ⁻[fun ω => ENNReal.ofReal (-w ω) | m]

/-- **Restarted recursion.** `restart α w t₀ n` is the recursion
`W (t + 1) = (1 - α t) * W t + α t * w t` started from `0` at time `t₀` and evaluated at time
`t₀ + n`: the process `W(t; t₀)` of Tsitsiklis (1994, p. 192) at `t = t₀ + n`. -/
noncomputable def restart (α w : ℕ → Ω → ℝ) (t₀ : ℕ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun ω => (1 - α (t₀ + n) ω) * restart α w t₀ n ω + α (t₀ + n) ω * w (t₀ + n) ω

/-! ### Bridges between the contract and ordinary moment conditions -/

private theorem abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  nlinarith [sq_nonneg (|x| - 1), abs_nonneg x, sq_abs x]

/-- **Finite conditional Lebesgue expectation of `|w|`.** If `w` satisfies the contract, then
`μ⁻[ofReal |w| | m] < ∞` almost surely, for every `m` and `μ`. Hence both sides of
`IsCenteredNoise.condLExp_pos_eq_neg` are finite almost surely. When `w` is a.e.-measurable,
`m ≤ m0` and `μ.trim` is σ-finite, `μ⁻[ofReal |w| | m]` is the conditional first absolute moment
of `w`, and that equality is therefore a genuine centering condition. Outside that setting it
need not be: if `m ≤ m0` fails or `μ.trim` is not σ-finite, `μ⁻[· | m]` is `0` and every `w`
satisfies the contract, and a nonnegative `w` that is not a.e.-measurable can satisfy it with
envelope `0` without being almost everywhere `0`. -/
theorem IsCenteredNoise.condLExp_abs_lt_top {m : MeasurableSpace Ω} {w B : Ω → ℝ}
    (hw : IsCenteredNoise m μ w B) :
    ∀ᵐ ω ∂μ, μ⁻[fun ω => ENNReal.ofReal |w ω| | m] ω < ∞ := by
  by_cases hm : m ≤ m0
  swap; · simp [condLExp_of_not_le hm]
  by_cases hσ : SigmaFinite (μ.trim hm)
  swap; · simp [condLExp_of_not_sigmaFinite hm hσ]
  have hle : (fun ω => ENNReal.ofReal |w ω|) ≤ᵐ[μ]
      (fun ω => ENNReal.ofReal 1 + ENNReal.ofReal (w ω ^ 2)) := by
    filter_upwards with ω
    calc ENNReal.ofReal |w ω| ≤ ENNReal.ofReal (1 + w ω ^ 2) :=
            ENNReal.ofReal_le_ofReal (abs_le_one_add_sq _)
      _ = ENNReal.ofReal 1 + ENNReal.ofReal (w ω ^ 2) :=
            ENNReal.ofReal_add zero_le_one (sq_nonneg _)
  have hmono : μ⁻[fun ω => ENNReal.ofReal |w ω| | m] ≤ᵐ[μ]
      μ⁻[fun ω => ENNReal.ofReal 1 + ENNReal.ofReal (w ω ^ 2) | m] :=
    condLExp_mono hle
  have hconst : μ⁻[fun _ : Ω => ENNReal.ofReal 1 | m] = fun _ => ENNReal.ofReal 1 :=
    condLExp_const hm μ _
  have hadd : μ⁻[fun ω => ENNReal.ofReal 1 + ENNReal.ofReal (w ω ^ 2) | m]
      =ᵐ[μ] fun ω => ENNReal.ofReal 1 + μ⁻[fun ω => ENNReal.ofReal (w ω ^ 2) | m] ω := by
    have h : μ⁻[(fun _ : Ω => ENNReal.ofReal 1) + (fun ω => ENNReal.ofReal (w ω ^ 2)) | m]
        =ᵐ[μ] μ⁻[fun _ : Ω => ENNReal.ofReal 1 | m] + μ⁻[fun ω => ENNReal.ofReal (w ω ^ 2) | m] :=
      condLExp_add_left (fun ω => ENNReal.ofReal (w ω ^ 2)) (aemeasurable_const)
    rw [hconst] at h
    exact h
  have hle2 : μ⁻[fun ω => ENNReal.ofReal |w ω| | m] ≤ᵐ[μ]
      fun ω => ENNReal.ofReal 1 + ENNReal.ofReal (B ω) := by
    filter_upwards [hmono, hadd, hw.condLExp_sq_le] with ω h1 h2 h3
    calc μ⁻[fun ω => ENNReal.ofReal |w ω| | m] ω
          ≤ μ⁻[fun ω => ENNReal.ofReal 1 + ENNReal.ofReal (w ω ^ 2) | m] ω := h1
      _ = ENNReal.ofReal 1 + μ⁻[fun ω => ENNReal.ofReal (w ω ^ 2) | m] ω := h2
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (B ω) := by gcongr
  filter_upwards [hle2] with ω h
  exact lt_of_le_of_lt h
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)

/-- **Centering equivalence.** For an integrable real function `f`, the conditional expectation
`μ[f | m]` vanishes almost everywhere iff the conditional Lebesgue expectations of its positive
part `ofReal f` and of its negative part `ofReal (-f)` agree almost everywhere. -/
private theorem condExp_eq_zero_iff_condLExp_eq {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Integrable f μ) :
    μ[f | m] =ᵐ[μ] 0 ↔
      μ⁻[fun ω => ENNReal.ofReal (f ω) | m] =ᵐ[μ] μ⁻[fun ω => ENNReal.ofReal (-f ω) | m] := by
  have hpos := toReal_condLExp m hf.1.aemeasurable.ennreal_ofReal hf.lintegral_lt_top.ne
  have hneg := toReal_condLExp m hf.neg.1.aemeasurable.ennreal_ofReal hf.neg.lintegral_lt_top.ne
  have hsub := condExp_sub hf.pos_part hf.neg_part m
  simp only [Pi.neg_apply, ENNReal.toReal_ofReal'] at hpos hneg
  have hf0 : (fun ω => max (f ω) 0) - (fun ω => max (-f ω) 0) = f :=
    funext fun ω => max_zero_sub_max_neg_zero_eq_self (f ω)
  rw [hf0] at hsub
  refine eventually_congr ?_
  filter_upwards [hpos, hneg, hsub, condLExp_ne_top (mΩ := m) hf.lintegral_lt_top.ne,
    condLExp_ne_top (mΩ := m) hf.neg.lintegral_lt_top.ne] with ω h₁ h₂ h₃ h₄ h₅
  rw [h₃, Pi.sub_apply, ← h₁, ← h₂, Pi.zero_apply, sub_eq_zero]
  exact ENNReal.toReal_eq_toReal_iff' h₄ h₅

/-- **Localized moment bridge.** Let `μ` be a finite measure and `m ≤ m0` a sub-σ-algebra, let
`w` be measurable and satisfy the contract, and let `A` be an `m`-measurable event on which
`B ≤ k`, for a constant `k ≥ 0`. Then the localized noise `A.indicator w` is square integrable,
its Bochner conditional expectation given `m` vanishes, and its Bochner conditional second moment
is at most `k`. Measurability of `w` is for the ambient σ-algebra `m0`. -/
theorem IsCenteredNoise.localize [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {w B : Ω → ℝ} (hwm : Measurable[m0] w)
    (hw : IsCenteredNoise m μ w B) {A : Set Ω} (hA : MeasurableSet[m] A) {k : ℝ} (hk : 0 ≤ k)
    (hBk : ∀ ω ∈ A, B ω ≤ k) :
    MemLp (A.indicator w) 2 μ ∧ μ[A.indicator w | m] =ᵐ[μ] 0 ∧
      μ[fun ω => A.indicator w ω ^ 2 | m] ≤ᵐ[μ] fun _ => k := by
  have hind : ∀ g : ℝ → ℝ≥0∞, g 0 = 0 → Measurable g →
      μ⁻[fun ω => g (A.indicator w ω) | m] =ᵐ[μ] A.indicator (μ⁻[fun ω => g (w ω) | m]) :=
    fun g hg0 hg => by
      rw [show (fun ω => g (A.indicator w ω)) = A.indicator (fun ω => g (w ω)) from
        (Set.indicator_comp_of_zero hg0).symm]
      exact condLExp_indicator hA (hg.comp hwm).aemeasurable
  have hle : μ⁻[fun ω => ENNReal.ofReal (A.indicator w ω ^ 2) | m] ≤ᵐ[μ]
      fun _ => ENNReal.ofReal k := by
    filter_upwards [hind (fun y => ENNReal.ofReal (y ^ 2)) (by simp) (by fun_prop),
      hw.condLExp_sq_le] with ω h hsq
    rw [h]
    exact Set.indicator_apply_le' (fun hω => hsq.trans (ENNReal.ofReal_le_ofReal (hBk ω hω)))
      fun _ => zero_le
  have hw_ind := (hwm.indicator (hm _ hA)).aestronglyMeasurable (μ := μ)
  have hsq_nonneg : 0 ≤ᵐ[μ] fun ω => A.indicator w ω ^ 2 := .of_forall fun _ => sq_nonneg _
  have hsq_int : Integrable (fun ω => A.indicator w ω ^ 2) μ := by
    refine ⟨hw_ind.pow 2, (hasFiniteIntegral_iff_ofReal hsq_nonneg).2 ?_⟩
    rw [← lintegral_condLExp hm]
    exact (lintegral_mono_ae hle).trans_lt (by simp [ENNReal.mul_lt_top_iff])
  have hmem : MemLp (A.indicator w) 2 μ := (memLp_two_iff_integrable_sq hw_ind).2 hsq_int
  refine ⟨hmem, (condExp_eq_zero_iff_condLExp_eq (hmem.integrable one_le_two)).2 ?_, ?_⟩
  · filter_upwards [hind ENNReal.ofReal ENNReal.ofReal_zero ENNReal.measurable_ofReal,
      hind (fun y => ENNReal.ofReal (-y)) (by simp) (by fun_prop),
      hw.condLExp_pos_eq_neg] with ω h₁ h₂ h
    by_cases hω : ω ∈ A <;> simp [h₁, h₂, hω, h]
  · filter_upwards [condLExp_ofReal m hsq_int hsq_nonneg, hle] with ω h₁ h₂
    exact (ENNReal.ofReal_le_ofReal_iff hk).1 (h₁ ▸ h₂)

/-- **Square-integrable noise satisfies the contract.** Under a finite measure `μ`, if `w` is
square integrable with the usual conditional moment conditions, `μ[w | m] = 0` and
`μ[w ^ 2 | m] ≤ B` almost surely, then `IsCenteredNoise m μ w B`. -/
theorem IsCenteredNoise.of_memLp [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    {w B : Ω → ℝ} (hw2 : MemLp w 2 μ) (hmean : μ[w | m] =ᵐ[μ] 0)
    (hsq : μ[fun ω => w ω ^ 2 | m] ≤ᵐ[μ] B) :
    IsCenteredNoise m μ w B := by
  refine ⟨?_, (condExp_eq_zero_iff_condLExp_eq (hw2.integrable one_le_two)).1 hmean⟩
  filter_upwards [condLExp_ofReal m hw2.integrable_sq (.of_forall fun _ => sq_nonneg _), hsq]
    with ω h₁ h₂
  exact h₁.trans_le (ENNReal.ofReal_le_ofReal h₂)

/-- **Pulling a nonnegative factor out of `μ⁻[ofReal · | m]`.** If `c` is `m`-measurable and
almost everywhere nonnegative and `x` is measurable for the ambient σ-algebra `m0`, then
`μ⁻[ofReal (c * x) | m] = ofReal c * μ⁻[ofReal x | m]` almost everywhere. -/
private theorem condLExp_ofReal_mul_left {m : MeasurableSpace Ω} {c x : Ω → ℝ}
    (hc : Measurable[m] c) (hx : Measurable[m0] x) (hnn : ∀ᵐ ω ∂μ, 0 ≤ c ω) :
    μ⁻[fun ω => ENNReal.ofReal (c ω * x ω) | m] =ᵐ[μ]
      fun ω => ENNReal.ofReal (c ω) * μ⁻[fun ω => ENNReal.ofReal (x ω) | m] ω := by
  have hcongr : (fun ω => ENNReal.ofReal (c ω * x ω)) =ᵐ[μ]
      (fun ω => ENNReal.ofReal (c ω)) * (fun ω => ENNReal.ofReal (x ω)) := by
    filter_upwards [hnn] with ω hω
    exact ENNReal.ofReal_mul hω
  exact (condLExp_congr_ae hcongr).trans (condLExp_mul_of_measurable_left
    (ENNReal.measurable_ofReal.comp hc) (ENNReal.measurable_ofReal.comp hx).aemeasurable)

/-- **Predictable positive-scaling bridge.** If `w` is measurable and satisfies the contract with
envelope `B`, and `G` is `m`-measurable with `G ≥ G₀` almost surely for a constant `G₀ > 0`, then
`w / G` satisfies the contract with envelope `B / G ^ 2`. This is the rescaled noise
`w(t) / G(t)` of Tsitsiklis (1994, pp. 191–192, proof of Theorem 1). Measurability of `w` is for
the ambient σ-algebra `m0`. -/
theorem IsCenteredNoise.div {m : MeasurableSpace Ω}
    {w B G : Ω → ℝ} {G₀ : ℝ} (hwm : Measurable[m0] w) (hGm : StronglyMeasurable[m] G)
    (hG₀ : 0 < G₀) (hG : ∀ᵐ ω ∂μ, G₀ ≤ G ω) (hw : IsCenteredNoise m μ w B) :
    IsCenteredNoise m μ (fun ω => w ω / G ω) (fun ω => B ω / G ω ^ 2) := by
  have hInv : Measurable[m] fun ω => (G ω)⁻¹ := hGm.measurable.inv
  simp only [div_eq_inv_mul, ← inv_pow]
  constructor
  · simp only [mul_pow]
    filter_upwards [condLExp_ofReal_mul_left (hInv.pow_const 2) (hwm.pow_const 2)
      (.of_forall fun _ => sq_nonneg _), hw.condLExp_sq_le] with ω h hsq
    rw [h, ENNReal.ofReal_mul (sq_nonneg _)]
    gcongr
  · have hnn : ∀ᵐ ω ∂μ, 0 ≤ (G ω)⁻¹ := hG.mono fun ω h => inv_nonneg.2 (hG₀.le.trans h)
    simp only [← mul_neg]
    filter_upwards [condLExp_ofReal_mul_left hInv hwm hnn,
      condLExp_ofReal_mul_left (x := fun ω => -w ω) hInv hwm.neg hnn,
      hw.condLExp_pos_eq_neg] with ω h₁ h₂ h
    rw [h₁, h₂, h]

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {α w B W : ℕ → Ω → ℝ} {C : ℝ}

private noncomputable def localizedNoise (B w : ℕ → Ω → ℝ) (k : ℝ) (t : ℕ) : Ω → ℝ :=
  {ω | B t ω ≤ k}.indicator (w t)

private noncomputable def localizedSum (α B w : ℕ → Ω → ℝ) (k : ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ t ∈ Finset.range n, (α t * localizedNoise B w k t)

private theorem ae_exists_tendsto_localizedSum {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {α w B : ℕ → Ω → ℝ} {C : ℝ}
    (hα_adapted : StronglyAdapted ℱ α) (hB_adapted : StronglyAdapted ℱ B)
    (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t))
    (hw : ∀ t, IsCenteredNoise (ℱ t) μ (w t) (B t))
    (hα01 : ∀ᵐ ω ∂μ, ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ n, ∑ t ∈ Finset.range n, α t ω ^ 2 ≤ C)
    (k : ℕ) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n => localizedSum α B w ↑k n ω) atTop (𝓝 l) := by
  have hA : ∀ t, MeasurableSet[ℱ t] {ω | B t ω ≤ (k : ℝ)} := fun t =>
    measurableSet_le (hB_adapted t).measurable measurable_const
  have hx : ∀ t, MemLp (localizedNoise B w k t) 2 μ ∧ μ[localizedNoise B w k t | ℱ t] =ᵐ[μ] 0 ∧
      μ[fun ω => localizedNoise B w k t ω ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => (k : ℝ) := fun t =>
    (hw t).localize (ℱ.le t) ((hw_meas t).mono (ℱ.le (t + 1))).measurable (hA t)
      k.cast_nonneg fun _ h => h
  have hmeas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (α t * localizedNoise B w k t) := fun t =>
    ((hα_adapted t).mono (ℱ.mono t.le_succ)).mul
      ((hw_meas t).indicator (ℱ.mono t.le_succ _ (hA t)))
  have hmem : ∀ t, MemLp (α t * localizedNoise B w k t) 2 μ := fun t => by
    refine (hx t).1.of_le ((hmeas t).mono (ℱ.le (t + 1))).aestronglyMeasurable ?_
    filter_upwards [hα01] with ω h
    rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (h t).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h t).2
  have hsub : ∀ t, localizedSum α B w k (t + 1) - localizedSum α B w k t
      = α t * localizedNoise B w k t := fun t => by
    rw [localizedSum, localizedSum, Finset.sum_range_succ, add_sub_cancel_left]
  have hmart : Martingale (localizedSum α B w k) ℱ μ := by
    refine martingale_of_condExp_sub_eq_zero_nat
      (fun n => Finset.stronglyMeasurable_sum _ fun t ht =>
        (hmeas t).mono (ℱ.mono (Finset.mem_range.1 ht)))
      (fun n => integrable_finsetSum' _ fun t _ => (hmem t).integrable one_le_two) fun t => ?_
    rw [hsub]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hα_adapted t)
      ((hmem t).integrable one_le_two) ((hx t).1.integrable one_le_two), (hx t).2.1] with ω h₁ h₂
    rw [h₁, Pi.mul_apply, h₂, Pi.zero_apply, mul_zero]
  have hQ : ∀ t, ∀ᵐ ω ∂μ, (μ[fun ω' => (localizedSum α B w k (t + 1) ω'
      - localizedSum α B w k t ω') ^ 2 | ℱ t]) ω ≤ α t ω ^ 2 * k := fun t => by
    have hsq : (fun ω => (α t * localizedNoise B w k t) ω ^ 2)
        = α t ^ 2 * fun ω => localizedNoise B w k t ω ^ 2 := funext fun ω => mul_pow _ _ _
    simp only [← Pi.sub_apply, hsub, hsq]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left ((hα_adapted t).pow 2)
      (hsq ▸ (hmem t).integrable_sq) (hx t).1.integrable_sq, (hx t).2.2] with ω h₁ h₂
    exact h₁.trans_le (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
  have hnn : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ (μ[fun ω' => (localizedSum α B w k (t + 1) ω'
      - localizedSum α B w k t ω') ^ 2 | ℱ t]) ω := fun t =>
    condExp_nonneg (.of_forall fun _ => sq_nonneg _)
  filter_upwards [hmart.ae_tendsto_of_tendsto_predictableQuadVar
      fun n => (memLp_finsetSum' _ fun t _ => hmem t).integrable_sq,
    ae_all_iff.2 hQ, ae_all_iff.2 hnn, hα_sq] with ω h hQω hnnω hsqω
  refine h ⟨_, (summable_of_sum_range_le (c := C * k) hnnω fun n => ?_).hasSum.tendsto_sum_nat⟩
  calc _ ≤ ∑ t ∈ Finset.range n, α t ω ^ 2 * (k : ℝ) := Finset.sum_le_sum fun t _ => hQω t
    _ ≤ C * k := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hsqω n) k.cast_nonneg

/-- **Tsitsiklis (1994), Lemma 1.** On a probability space with a filtration `ℱ` indexed by `ℕ`,
let `W (t + 1) = (1 - α t) * W t + α t * w t` almost surely, where the step sizes `α t` and the
envelopes `B t` are `ℱ t`-measurable and the noise `w t` is `ℱ (t + 1)`-measurable. Suppose that
(a), (b) for every `t` the noise `w t` is conditionally centered given `ℱ t`, with conditional
second moment at most `max (B t) 0` (`IsCenteredNoise`), and that almost surely (c) `α t ∈ [0, 1]`
for every `t`, (d) `∑ t, α t = ∞`, (e) every partial sum of `α t ^ 2` is at most the
deterministic constant `C`, and the sequence `B t` is bounded above. Then `W t → 0` almost
surely, for any initial value `W 0`. -/
theorem ae_tendsto_zero
    (hα_adapted : StronglyAdapted ℱ α) (hB_adapted : StronglyAdapted ℱ B)
    (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t))
    (hw : ∀ t, IsCenteredNoise (ℱ t) μ (w t) (B t)) -- (a), (b)
    (hα01 : ∀ᵐ ω ∂μ, ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1) -- (c)
    (hα_div : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ t ∈ Finset.range n, α t ω) atTop atTop) -- (d)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ n, ∑ t ∈ Finset.range n, α t ω ^ 2 ≤ C) -- (e)
    (hB_bdd : ∀ᵐ ω ∂μ, BddAbove (Set.range fun t => B t ω))
    (hW : ∀ᵐ ω ∂μ, ∀ t, W (t + 1) ω = (1 - α t ω) * W t ω + α t ω * w t ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => W t ω) atTop (𝓝 0) := by
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ l,
      Tendsto (fun n => localizedSum α B w ↑k n ω) atTop (𝓝 l) :=
    ae_all_iff.mpr
      (fun k => ae_exists_tendsto_localizedSum hα_adapted hB_adapted hw_meas hw hα01 hα_sq k)
  filter_upwards [hall, hα01, hα_div, hW, hB_bdd] with ω hallω hα01ω hαdivω hWω
    hBddω
  obtain ⟨K, hK⟩ := hBddω
  have hkle : ∀ t, B t ω ≤ ((Nat.ceil K : ℕ) : ℝ) := fun t =>
    (hK (Set.mem_range_self t)).trans (Nat.le_ceil _)
  obtain ⟨l, hl⟩ := hallω (Nat.ceil K)
  have hS : Tendsto (fun n => ∑ t ∈ Finset.range n, α t ω * w t ω) atTop (𝓝 l) :=
    hl.congr fun n => by simp [localizedSum, localizedNoise, hkle]
  exact MetaMathlibExt.tendsto_zero_of_averaging_of_tendsto_sum hα01ω hαdivω hS hWω

private theorem restart_zero_add {Ω : Type*} (α w : ℕ → Ω → ℝ) (ω : Ω) (t₀ n : ℕ) :
    restart α w 0 (t₀ + n) ω
      = (∏ k ∈ Finset.range n, (1 - α (t₀ + k) ω)) * restart α w 0 t₀ ω
        + restart α w t₀ n ω := by
  induction n with
  | zero =>
    have hzero : ∀ t₀' : ℕ, restart α w t₀' 0 ω = 0 := fun t₀' => rfl
    simp only [Finset.prod_range_zero, hzero, one_mul, add_zero]
  | succ n ih =>
    have hadd : t₀ + (n + 1) = (t₀ + n) + 1 := by omega
    have hsucc : ∀ t₀' n' : ℕ, restart α w t₀' (n' + 1) ω
        = (1 - α (t₀' + n') ω) * restart α w t₀' n' ω + α (t₀' + n') ω * w (t₀' + n') ω :=
      fun t₀' n' => rfl
    rw [hadd, hsucc, hsucc, Nat.zero_add, ih, Finset.prod_range_succ]
    ring

private theorem abs_restart_le {Ω : Type*} (α w : ℕ → Ω → ℝ) (ω : Ω) (t₀ n : ℕ)
    (h01 : ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1) :
    |restart α w t₀ n ω| ≤ |restart α w 0 (t₀ + n) ω| + |restart α w 0 t₀ ω| := by
  have hdecomp := restart_zero_add α w ω t₀ n
  have hfac : ∀ k ∈ Finset.range n, 0 ≤ 1 - α (t₀ + k) ω ∧ 1 - α (t₀ + k) ω ≤ 1 :=
    fun k _ => ⟨sub_nonneg.mpr (h01 (t₀ + k)).2, sub_le_self _ (h01 (t₀ + k)).1⟩
  have hP0 : 0 ≤ ∏ k ∈ Finset.range n, (1 - α (t₀ + k) ω) :=
    Finset.prod_nonneg fun k hk => (hfac k hk).1
  have hP1 : ∏ k ∈ Finset.range n, (1 - α (t₀ + k) ω) ≤ 1 :=
    Finset.prod_le_one₀ (fun k hk => (hfac k hk).1) fun k hk => (hfac k hk).2
  have heq : restart α w t₀ n ω = restart α w 0 (t₀ + n) ω
      - (∏ k ∈ Finset.range n, (1 - α (t₀ + k) ω)) * restart α w 0 t₀ ω := by
    linarith
  rw [heq]
  have hPabs : |(∏ k ∈ Finset.range n, (1 - α (t₀ + k) ω))| ≤ 1 := by
    rw [abs_of_nonneg hP0]
    exact hP1
  have hmul : |(∏ k ∈ Finset.range n, (1 - α (t₀ + k) ω)) * restart α w 0 t₀ ω|
      ≤ |restart α w 0 t₀ ω| := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_right hPabs (abs_nonneg (restart α w 0 t₀ ω))
    simpa using h
  calc |restart α w 0 (t₀ + n) ω
          - (∏ k ∈ Finset.range n, (1 - α (t₀ + k) ω)) * restart α w 0 t₀ ω|
        ≤ |restart α w 0 (t₀ + n) ω|
          + |(∏ k ∈ Finset.range n, (1 - α (t₀ + k) ω)) * restart α w 0 t₀ ω| :=
          abs_sub _ _
      _ ≤ |restart α w 0 (t₀ + n) ω| + |restart α w 0 t₀ ω| :=
          add_le_add_right hmul _

/-- **Tsitsiklis (1994), Lemma 2.** The restarted recursion has a uniform tail: under the
hypotheses of `ae_tendsto_zero` on `α`, `w` and `B`, almost surely, for every `δ > 0` there is a
time `T` such that the recursion restarted from `0` at any time `t₀ ≥ T` stays in `[-δ, δ]`
forever, that is, `|W(t; t₀)| ≤ δ` whenever `T ≤ t₀ ≤ t`. One full-measure event serves every
`δ`. -/
theorem ae_uniform_tail_restart
    (hα_adapted : StronglyAdapted ℱ α) (hB_adapted : StronglyAdapted ℱ B)
    (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t))
    (hw : ∀ t, IsCenteredNoise (ℱ t) μ (w t) (B t))
    (hα01 : ∀ᵐ ω ∂μ, ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ t ∈ Finset.range n, α t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ n, ∑ t ∈ Finset.range n, α t ω ^ 2 ≤ C)
    (hB_bdd : ∀ᵐ ω ∂μ, BddAbove (Set.range fun t => B t ω)) :
    ∀ᵐ ω ∂μ, ∀ δ > 0, ∃ T, ∀ t₀ ≥ T, ∀ n, |restart α w t₀ n ω| ≤ δ := by
  have hW : ∀ᵐ ω ∂μ, ∀ t, restart α w 0 (t + 1) ω
      = (1 - α t ω) * restart α w 0 t ω + α t ω * w t ω := by
    filter_upwards with ω t
    have hdef : restart α w 0 (t + 1) ω
        = (1 - α (0 + t) ω) * restart α w 0 t ω + α (0 + t) ω * w (0 + t) ω := rfl
    rw [hdef, Nat.zero_add]
  have hlim := ae_tendsto_zero (W := restart α w 0) hα_adapted hB_adapted hw_meas hw
    hα01 hα_div hα_sq hB_bdd hW
  filter_upwards [hlim, hα01] with ω hlimω h01ω
  intro δ hδ
  have hδ2 : (0 : ℝ) < δ / 2 := by linarith
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hlimω) (δ / 2) hδ2
  refine ⟨T, fun t₀ ht₀ n => ?_⟩
  have hle := abs_restart_le α w ω t₀ n h01ω
  have habs : ∀ t ≥ T, |restart α w 0 t ω| ≤ δ / 2 := by
    intro t ht
    have h := hT t ht
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  have h2 := habs (t₀ + n) (by omega)
  have h3 := habs t₀ ht₀
  linarith

/-- **Finitely many coordinates.** If each coordinate `i : ι` of a finite family satisfies the
hypotheses of `ae_tendsto_zero`, with one constant `C` for all coordinates, then on one
full-measure event every coordinate `W i t` tends to `0`, and for every `δ > 0` one restart
threshold `T` serves all coordinates. This is the form used in equation (15) of
Tsitsiklis (1994). -/
theorem ae_tendsto_zero_and_uniform_tail_fintype {ι : Type*} [Finite ι]
    {α w B W : ι → ℕ → Ω → ℝ} {C : ℝ}
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hB_adapted : ∀ i, StronglyAdapted ℱ (B i))
    (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t) (B i t))
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hB_bdd : ∀ᵐ ω ∂μ, ∀ i, BddAbove (Set.range fun t => B i t ω))
    (hW : ∀ᵐ ω ∂μ, ∀ i t, W i (t + 1) ω = (1 - α i t ω) * W i t ω + α i t ω * w i t ω) :
    ∀ᵐ ω ∂μ, (∀ i, Tendsto (fun t => W i t ω) atTop (𝓝 0)) ∧
      ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n, |restart (α i) (w i) t₀ n ω| ≤ δ := by
  rw [ae_all_iff] at hα01 hα_div hα_sq hB_bdd hW
  filter_upwards [ae_all_iff.2 fun i => ae_tendsto_zero (hα_adapted i) (hB_adapted i) (hw_meas i)
      (hw i) (hα01 i) (hα_div i) (hα_sq i) (hB_bdd i) (hW i),
    ae_all_iff.2 fun i => ae_uniform_tail_restart (hα_adapted i) (hB_adapted i) (hw_meas i)
      (hw i) (hα01 i) (hα_div i) (hα_sq i) (hB_bdd i)] with ω h1 h2
  refine ⟨h1, fun δ hδ => ?_⟩
  choose T hT using fun i => h2 i δ hδ
  refine ⟨(@Finset.univ ι (Fintype.ofFinite ι)).sup T, fun i t₀ ht₀ n => hT i t₀ ?_ n⟩
  exact le_trans (Finset.le_sup (@Finset.mem_univ ι (Fintype.ofFinite ι) i)) ht₀

end Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
