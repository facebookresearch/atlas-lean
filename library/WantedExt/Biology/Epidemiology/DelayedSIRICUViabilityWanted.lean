/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Domains.Biology.Epidemiology.SIRICUViability

/-!
# Viability of a delayed SIR epidemic under an ICU constraint

The susceptible and infected fractions `(s, i)` of the controlled delayed SIR model

  `s'(t) = -b(t) s(t) i(t - h)`,   `i'(t) = b(t) s(t) i(t - h) - γ i(t)`,

with recovery rate `γ > 0`, delay `h > 0` and a measurable transmission rate
`b(t) ∈ [β_⋆, β]`, `0 < β_⋆ < β`, start from a continuous history on `[-h, 0]` (`IsSolution`).
The source assumes `γ < 1` and `β < 1`; the statement here takes all such rates.
An ICU capacity `0 < i_M ≤ 1` imposes `i(t) ≤ i_M`; `C = {(s, i) ∈ T | i ≤ i_M}`
(`feasibleSet`) is the feasible part of the triangle `T` (`SIRICUViability.triangle`).

For a set `K` of states, `𝒦` is the set of continuous histories with current state in `K` and
past in `C` (`IsHistoryIn`); it is forward invariant if every admissible control keeps every
solution's history in `𝒦` (`IsForwardInvariant`), and viable if some admissible control does
(`IsViable`). For `b ∈ {β, β_⋆}`, the worst-case curve `Γ_b` (`boundaryCurve`, ending at
`ŝ_b`, `boundaryEnd`) bounds the region `region γ i_M b`; the sets `A` and `B` of the source are
`region γ i_M β` and `region γ i_M β_⋆`. `greedyRate` is the greedy feedback on `B`.

`maximal_forwardInvariant_and_viable_sets` states that, among the sets `K ⊆ C`, `A` is the largest
forward invariant and `B` the largest viable set with past in `C`, and that the greedy feedback has
closed-loop solutions that stay in `B`.

## References

* D. Breda, M. Della Rossa and L. Freddi, *Viability and control of a delayed SIR epidemic with
  an ICU state constraint*, ESAIM: Control, Optimisation and Calculus of Variations 31 (2025),
  article 9, doi:10.1051/cocv/2024083; preprint arXiv:2401.12907 (v2): system (1.1),
  Section 2 (Lemma 2.1, Definitions 2.4 and 2.10) and Section 4.1 (the curves `Γ_β`, `Γ_{β_⋆}`,
  Theorem 4.2, Lemma 4.6 and Theorem 4.7).
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Epidemiology.DelayedSIRICUViabilityWanted

open Real Set MeasureTheory
open Domains.Biology.Epidemiology.SIRICUViability (triangle IsLockdownControl)

/-! ### The model -/

/-- **Solution of the controlled delayed SIR model.** For a recovery rate `γ`, a delay `h` and a
transmission rate `b`, `(s, i)` is continuous on `[-h, ∞)`, absolutely continuous on every
`[0, T]`, and for almost every `t > 0` it is differentiable with
`s'(t) = -b(t) s(t) i(t - h)` and `i'(t) = b(t) s(t) i(t - h) - γ i(t)`. Its values on
`[-h, 0]` are its history `φ`, and its values before `-h` play no role.

Source: Breda, Della Rossa and Freddi, arXiv:2401.12907, system (1.1) and Section 2.1 (the
solutions of the delayed differential inclusion, after Haddad). -/
structure IsSolution (γ h : ℝ) (b s i : ℝ → ℝ) : Prop where
  /-- The susceptible fraction is continuous on `[-h, ∞)`. -/
  continuousOn_susceptible : ContinuousOn s (Ici (-h))
  /-- The infected fraction is continuous on `[-h, ∞)`. -/
  continuousOn_infected : ContinuousOn i (Ici (-h))
  /-- The susceptible fraction is absolutely continuous on each `[0, T]`. -/
  absolutelyContinuousOnInterval_susceptible : ∀ T, 0 ≤ T →
    AbsolutelyContinuousOnInterval s 0 T
  /-- The infected fraction is absolutely continuous on each `[0, T]`. -/
  absolutelyContinuousOnInterval_infected : ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval i 0 T
  /-- The delayed equations hold at almost every positive time. -/
  ae_hasDerivAt : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
    HasDerivAt s (-(b t * s t * i (t - h))) t ∧
      HasDerivAt i (b t * s t * i (t - h) - γ * i t) t

/-- **Feasible set** `C = {(s, i) ∈ T | i ≤ i_M}`: the states of the triangle
`T = {(s, i) | 0 ≤ s, 0 ≤ i, s + i ≤ 1}` that meet the ICU constraint.

Source: Breda, Della Rossa and Freddi, arXiv:2401.12907, Section 4 (the set `C`). -/
def feasibleSet (iM : ℝ) : Set (ℝ × ℝ) := {x | x ∈ triangle ∧ x.2 ≤ iM}

/-- **History with current state in `K` and past in `C`.** The restriction of `(s, i)` to
`[-h, 0]` is continuous, takes its values in `C = feasibleSet i_M`, and ends at a state
`(s(0), i(0)) ∈ K`: it belongs to `𝒦 = {φ ∈ C([-h, 0]; ℝ²) | φ(0) ∈ K, φ(t) ∈ C ∀ t}`. The
history of a solution at time `t` is `τ ↦ (s(t + τ), i(t + τ))` on `[-h, 0]`.

Source: Breda, Della Rossa and Freddi, arXiv:2401.12907, Definition 2.10 (sets with past in
`C`) and Assumption 4.1. -/
def IsHistoryIn (h iM : ℝ) (K : Set (ℝ × ℝ)) (s i : ℝ → ℝ) : Prop :=
  ContinuousOn s (Icc (-h) 0) ∧ ContinuousOn i (Icc (-h) 0) ∧ (s 0, i 0) ∈ K ∧
    ∀ τ ∈ Icc (-h) 0, (s τ, i τ) ∈ feasibleSet iM

/-- **Forward invariance with past in `C`.** For every measurable transmission rate `b` with
`b(t) ∈ [β_⋆, β]` for `t ≥ 0` and every solution `(s, i)` whose history lies in `𝒦`
(`IsHistoryIn h i_M K`), the history at every time `t ≥ 0` lies in `𝒦`: `(s(t), i(t)) ∈ K` and
`(s, i)` stays in `C`.

Source: Breda, Della Rossa and Freddi, arXiv:2401.12907, Definition 2.4 (1). -/
def IsForwardInvariant (γ β βstar h iM : ℝ) (K : Set (ℝ × ℝ)) : Prop :=
  ∀ b : ℝ → ℝ, Measurable b → IsLockdownControl βstar β b → ∀ s i : ℝ → ℝ,
    IsSolution γ h b s i → IsHistoryIn h iM K s i → ∀ t, 0 ≤ t →
      IsHistoryIn h iM K (fun τ => s (t + τ)) (fun τ => i (t + τ))

/-- **Viability with past in `C`.** For every history `(s₀, i₀)` in `𝒦`
(`IsHistoryIn h i_M K`) there are a measurable transmission rate `b` with `b(t) ∈ [β_⋆, β]` for
`t ≥ 0` and a solution `(s, i)` with history `(s₀, i₀)` on `[-h, 0]` whose history at every
time `t ≥ 0` lies in `𝒦`.

Source: Breda, Della Rossa and Freddi, arXiv:2401.12907, Definition 2.4 (2). -/
def IsViable (γ β βstar h iM : ℝ) (K : Set (ℝ × ℝ)) : Prop :=
  ∀ s₀ i₀ : ℝ → ℝ, IsHistoryIn h iM K s₀ i₀ → ∃ b : ℝ → ℝ, Measurable b ∧
    IsLockdownControl βstar β b ∧ ∃ s i : ℝ → ℝ, IsSolution γ h b s i ∧
      EqOn s s₀ (Icc (-h) 0) ∧ EqOn i i₀ (Icc (-h) 0) ∧ ∀ t, 0 ≤ t →
        IsHistoryIn h iM K (fun τ => s (t + τ)) (fun τ => i (t + τ))

/-! ### The worst-case curves and regions -/

-- Notes on the source, arXiv:2401.12907 (v2), Section 4.1:
-- * The source parametrizes the worst-case curve by the solution `ŝ_b(t) = (γ / b) e^{b i_M t}`,
--   `î_b(t)` of `s' = b i_M s`, `i' = -b i_M s + γ i` from `(γ / b, i_M)`. For `b i_M = γ` it
--   prints `î_b(t) = i_M e^{γ t} (1 - t)`, the crossing time `1` and `ŝ_b = (γ / b) e^{b i_M}`;
--   the solution is `i_M e^{γ t} (1 - γ t)`, which reaches `0` at `t = 1 / γ`, where
--   `s = (γ / b) e`. That is also the zero of the source's closed form
--   `Γ_b(s) = (1 + log (γ / b)) s - s log s` for this case, and `boundaryEnd` uses it.
-- * In Lemma 4.6 the source prints the greedy rate on `S₂` as `min β (β_⋆ i(0) / i(-h))`. On the
--   part of `S₂` of positive height, where `w₂ > 0`, and for `i(-h) > 0`, its proof's tangency
--   relation `(w₂ - w₁) β_⋆ s(0) i_M = w₂ γ i(0)` turns the condition
--   `(w₂ - w₁) b s(0) i(-h) ≤ w₂ γ i(0)` into `b ≤ β_⋆ i_M / i(-h)`, the value of Remark 4.8 (2);
--   the printed value can fall below `β_⋆`. `greedyRate` uses `β_⋆ i_M / i(-h)`. At the tip
--   `i(0) = 0` the condition gives no such bound: with `w₁ = w₂` it reads `0 ≤ 0` for every `b`.
--   For `i(-h) = 0` it holds for every `b`, and `greedyRate` is `β`.

/-- **Worst-case boundary curve `Γ_b`.** With `ω = γ / (b i_M)`,
`Γ_b(s) = c s^ω + s / (ω - 1)`, `c = (γ / b)^(-ω) (i_M - γ / (b (ω - 1)))`, when `b i_M ≠ γ`,
and `Γ_b(s) = (1 + log (γ / b)) s - s log s` when `b i_M = γ` (`ω = 1`). `region γ i_M b` uses
it on `[γ / b, ŝ_b]` (`boundaryEnd`).

Source: Breda, Della Rossa and Freddi, arXiv:2401.12907, Section 4.1 (the curves `Γ_β` and
`Γ_{β_⋆}`): the graph of `Γ_b` over `[γ / b, ŝ_b]` is the curve traced by the solution of the
time-reversed worst-case system `s' = b i_M s`, `i' = -b i_M s + γ i` from `(γ / b, i_M)` until
it reaches `i = 0`, and `Γ_b` solves `Γ' = -1 + γ Γ / (b i_M s)`, `Γ_b(γ / b) = i_M`. -/
def boundaryCurve (γ iM b s : ℝ) : ℝ :=
  if b * iM = γ then (1 + log (γ / b)) * s - s * log s
  else
    (γ / b) ^ (-(γ / (b * iM))) * (iM - γ / (b * (γ / (b * iM) - 1))) * s ^ (γ / (b * iM)) +
      s / (γ / (b * iM) - 1)

/-- **End point `ŝ_b` of the worst-case curve.**
`ŝ_b = (γ / b) (b i_M / γ)^(b i_M / (b i_M - γ))` when `b i_M ≠ γ`, and `ŝ_b = (γ / b) e` when
`b i_M = γ`.

Source: Breda, Della Rossa and Freddi, arXiv:2401.12907, Section 4.1 (the points `ŝ_β` and
`ŝ_{β_⋆}`, where the solution tracing `Γ_b` reaches `i = 0`). For `b i_M = γ` the source prints
`(γ / b) e^{b i_M}`; `(γ / b) e` is the zero of its closed form of `Γ_b` for that case. -/
def boundaryEnd (γ iM b : ℝ) : ℝ :=
  if b * iM = γ then γ / b * exp 1 else γ / b * (b * iM / γ) ^ (b * iM / (b * iM - γ))

/-- **Region below the worst-case curve.** `([0, γ / b] × [0, i_M]) ∩ T` together with
`{(s, i) ∈ T | s ∈ [γ / b, ŝ_b], i ≤ Γ_b(s)}`, for the triangle
`T = {(s, i) | 0 ≤ s, 0 ≤ i, s + i ≤ 1}`. The source's sets are `A = region γ i_M β` and
`B = region γ i_M β_⋆`; neither depends on the delay `h`.

Source: Breda, Della Rossa and Freddi, arXiv:2401.12907, Section 4.1 (the sets `R`, `A`, `R_⋆`
and `B`). -/
def region (γ iM b : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ triangle ∧ x.1 ∈ Icc 0 (γ / b) ∧ x.2 ∈ Icc 0 iM} ∪
    {x | x ∈ triangle ∧ x.1 ∈ Icc (γ / b) (boundaryEnd γ iM b) ∧
      x.2 ≤ boundaryCurve γ iM b x.1}

/-! ### The greedy feedback -/

/-- **Constrained segment `S₁`.** The states `(s, i_M)` with `s ∈ [γ / β, γ / β_⋆]`, a piece of
the line `i = i_M`.

Source: Breda, Della Rossa and Freddi, arXiv:2401.12907, Lemma 4.6 (the set `S₁`). -/
def constrainedSegment (γ β βstar iM : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Icc (γ / β) (γ / βstar) ∧ x.2 = iM}

/-- **Constrained curve `S₂`.** The states `(s, Γ_{β_⋆}(s)) ∈ T` with `s ∈ [γ / β_⋆, ŝ_{β_⋆}]`:
the graph of `Γ_{β_⋆}` (`boundaryCurve γ i_M β_⋆`) over `[γ / β_⋆, ŝ_{β_⋆}]` (`boundaryEnd`),
within the triangle `T`.

Source: Breda, Della Rossa and Freddi, arXiv:2401.12907, Lemma 4.6 (the set `S₂`). -/
def constrainedCurve (γ βstar iM : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ triangle ∧ x.1 ∈ Icc (γ / βstar) (boundaryEnd γ iM βstar) ∧
    x.2 = boundaryCurve γ iM βstar x.1}

open scoped Classical in
/-- **Greedy transmission rate.** At a history with current state `(s(0), i(0)) = (s, i)` and
delayed infected fraction `i(-h) = i_d`, the past lying in `C` and the current state in `B`:

* `min β (γ i_M / (s i_d))` on the segment `S₁` (`constrainedSegment`);
* otherwise `min β (β_⋆ i_M / i_d)` on the graph `S₂` of `Γ_{β_⋆}` (`constrainedCurve`);
* `β` elsewhere,

with the convention `1 / 0 = +∞`: on `S₁` and `S₂` the rate is `β` when `i_d = 0`.

Source: Breda, Della Rossa and Freddi, arXiv:2401.12907, Lemma 4.6 and Remark 4.8 (2): the
greedy feedback chooses, at these histories, the largest rate in `[β_⋆, β]` whose velocity
`(-b s i_d, b s i_d - γ i)` lies in the tangent cone of `B`, except at the zero-infection tip of
`S₂`, where its rate is admissible but need not be the largest; on `S₂` the source prints
`min β (β_⋆ i / i_d)`, and `β_⋆ i_M / i_d` is the value its proof's tangency relation gives
(see the note above `boundaryCurve`). -/
def greedyRate (γ β βstar iM s i iDelayed : ℝ) : ℝ :=
  if (s, i) ∈ constrainedSegment γ β βstar iM then
    if iDelayed = 0 then β else min β (γ * iM / (s * iDelayed))
  else if (s, i) ∈ constrainedCurve γ βstar iM then
    if iDelayed = 0 then β else min β (βstar * iM / iDelayed)
  else β

/-! ### The theorem -/

/-- **Maximal forward invariant and viable sets of the delayed SIR model under an ICU
constraint** (Breda, Della Rossa and Freddi). Let `γ > 0`, `0 < β_⋆ < β`, `h > 0` and
`0 < i_M ≤ 1`, and consider the delayed SIR model `s' = -b s i(· - h)`,
`i' = b s i(· - h) - γ i` (`IsSolution`) with measurable transmission rates
`b(t) ∈ [β_⋆, β]`, from continuous histories on `[-h, 0]` that are known only to lie in
`C = {(s, i) ∈ T | i ≤ i_M}` (`feasibleSet`). Let `A = region γ i_M β` and
`B = region γ i_M β_⋆`, the regions below the worst-case curves `Γ_β` and `Γ_{β_⋆}`. Then:

1. among the sets `K ⊆ C` whose histories with current state in `K` and past in `C` form a
   forward invariant set (`IsForwardInvariant`: the ICU constraint holds for every admissible
   control), `A` is the largest;
2. among the sets `K ⊆ C` whose such histories form a viable set (`IsViable`: some admissible
   control keeps the ICU constraint forever), `B` is the largest;
3. for every continuous history on `[-h, 0]` with values in `C` and current state in `B`, the
   greedy feedback `b(t) = greedyRate (s(t), i(t), i(t - h))` (`β` off the boundary pieces
   `S₁` and `S₂` of `B`, and on them the largest rate keeping the velocity tangent to `B`, except
   at the zero-infection tip of `S₂`, where it is an admissible such rate) has a closed-loop
   solution with that history whose state `(s(t), i(t))` lies in `B` for all `t ≥ 0`.

Source: D. Breda, M. Della Rossa and L. Freddi, *Viability and control of a delayed SIR epidemic
with an ICU state constraint*, ESAIM: COCV 31 (2025), article 9; preprint arXiv:2401.12907,
Theorem 4.2 (items 1 and 2) and Theorem 4.7 (1), with the greedy rate of Lemma 4.6 as corrected
in `greedyRate` (item 3). The source assumes `γ < 1` and `β < 1` and does not prove the other
rates, for which the statement follows by rescaling time. -/
theorem_wanted maximal_forwardInvariant_and_viable_sets {γ β βstar h iM : ℝ} (hγ : 0 < γ)
    (hβstar : 0 < βstar) (hβ : βstar < β) (hh : 0 < h) (hiM : 0 < iM) (hiM₁ : iM ≤ 1) :
    IsGreatest {K | K ⊆ feasibleSet iM ∧ IsForwardInvariant γ β βstar h iM K}
        (region γ iM β) ∧
      IsGreatest {K | K ⊆ feasibleSet iM ∧ IsViable γ β βstar h iM K} (region γ iM βstar) ∧
      ∀ s₀ i₀ : ℝ → ℝ, IsHistoryIn h iM (region γ iM βstar) s₀ i₀ → ∃ s i : ℝ → ℝ,
        IsSolution γ h (fun t => greedyRate γ β βstar iM (s t) (i t) (i (t - h))) s i ∧
          EqOn s s₀ (Icc (-h) 0) ∧ EqOn i i₀ (Icc (-h) 0) ∧
          ∀ t, 0 ≤ t → (s t, i t) ∈ region γ iM βstar

end WantedExt.Biology.Epidemiology.DelayedSIRICUViabilityWanted
