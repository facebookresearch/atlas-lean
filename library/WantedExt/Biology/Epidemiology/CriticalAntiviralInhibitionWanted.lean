/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.CriticalAntiviralInhibition

/-!
# Critical antiviral inhibition and the viral peak

Three of the four items of the source's Theorem 3.1 on the viral peak under an antiviral
treatment of the target-cell-limited infection model, for its quasi-steady-state approximation:
a super-critical inhibition makes the virus peak at the treatment time, of two super-critical
inhibitions the stronger leaves the lower viral load right after the treatment time, and a
sub-critical inhibition lets the virus peak at some time after the treatment time.

The rest of item 3, that an early enough sub-critical treatment peaks after the untreated virus,
and item 4, that the stronger of two such treatments delays the peak more, are not stated:

* the early-treatment time `t_e(η_p, t_tr)` is defined in terms of the treatment time `t_tr`
  that it then bounds. If it may depend on `t_tr`, the claim is a later peak for every `t_tr`, and
  that fails near the critical inhibition: `peak_delay_le` bounds the delay of the peak after
  `t_tr` by `log R(t_tr) / (β (1 - η_β) V(t_tr))`, which tends to `0` as `η` tends to `η^c`. If
  it depends on `η_p` alone, the claim is not what is written;
* the source shows the monotonicity of the peak time in its Lemma 1 only for an explicit
  approximation of the solution (a replacement of `ln z` by `(z - 1)(w₁ z + w₂)`) and for small
  enough treatment times, and the quasi-steady-state system has no interior local minimum `ť_V` of
  the virus, for the positive untreated trajectories considered here, to bound the treatment times
  from below.

## References

* [P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19* (Theorem 3.1,
  Definition 4)][abuin2021antiviral].
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.CriticalAntiviralInhibitionWanted

open Set Domains.Biology.Epidemiology.CriticalAntiviralInhibition

/-- **A super-critical inhibition makes the virus peak at the treatment time.** In the
quasi-steady-state approximation of the target-cell-limited model, let `(U₀, V₀)` be the untreated
run from more than the critical number of target cells, `U_c < U₀ 0`, and some virus,
`0 < V₀ 0`, whose virus peaks at `tHat`, and start at a time `tTr` with `0 ≤ tTr < tHat`, while
the untreated virus is still increasing, a treatment of one inhibition `eta < 1`, of infection
or of replication. If `eta` exceeds the critical inhibition `η^c(t_tr) = 1 - c δ / (U(t_tr) β p)`,
the treated virus `V` peaks at `tTr` itself and decreases strictly afterwards, and the treatment
is effective: it peaks before the untreated virus.

The source takes `t_tr` between the local minimum `ť_V` of the untreated virus in the full model
and its peak `t̂_V`. The quasi-steady-state system has no interior local minimum for the positive
untreated trajectories considered here, and the full model is not formalized here, so `tTr` ranges
over all of `[0, tHat)`, where `tHat` is the peak time of the untreated quasi-steady-state run.

Source: [P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19*
(Theorem 3.1 (i), Definition 4)][abuin2021antiviral]. -/
public theorem_wanted viral_peak_at_treatment_of_super_critical_inhibition
    (P : Params) (U₀ V₀ : ℝ → ℝ) (tHat : ℝ) (hrun : IsQssRun P 0 0 0 U₀ V₀)
    (hU₀ : P.criticalCells < U₀ 0) (hV₀ : 0 < V₀ 0) (hHat : IsMaxOn V₀ (Ici 0) tHat)
    (tTr : ℝ) (htTr : tTr ∈ Ico 0 tHat) (target : Target) (eta : ℝ) (heta : eta < 1)
    (hcrit : P.criticalInhibition (U₀ tTr) < eta) (U V : ℝ → ℝ)
    (hrunT : IsTreatedRun P U₀ V₀ target eta tTr U V) :
    IsMaxOn V (Ici 0) tTr ∧ StrictAntiOn V (Ici tTr) ∧ IsEffective V tHat

/-- **Of two super-critical inhibitions the stronger leaves the lower viral load.** In the
setting of `viral_peak_at_treatment_of_super_critical_inhibition`, let two treatments of the same
process, with strengths `eta₁ < eta₂ < 1` both above the critical inhibition
`η^c(t_tr)` at `U₀ tTr`, start at `tTr`, with treated runs `(U₁, V₁)` and `(U₂, V₂)`. Both
treatments are effective, and there is a time `tStar > tTr` such that the virus of the stronger
treatment is lower than that of the weaker one on `(tTr, tStar]`.

Source: [P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19*
(Theorem 3.1 (ii), Definition 4)][abuin2021antiviral]. -/
public theorem_wanted stronger_super_critical_inhibition_lowers_viral_load
    (P : Params) (U₀ V₀ : ℝ → ℝ) (tHat : ℝ) (hrun : IsQssRun P 0 0 0 U₀ V₀)
    (hU₀ : P.criticalCells < U₀ 0) (hV₀ : 0 < V₀ 0) (hHat : IsMaxOn V₀ (Ici 0) tHat)
    (tTr : ℝ) (htTr : tTr ∈ Ico 0 tHat) (target : Target) (eta₁ eta₂ : ℝ) (heta₂ : eta₂ < 1)
    (hcrit : P.criticalInhibition (U₀ tTr) < eta₁) (hlt : eta₁ < eta₂) (U₁ V₁ U₂ V₂ : ℝ → ℝ)
    (hrun₁ : IsTreatedRun P U₀ V₀ target eta₁ tTr U₁ V₁)
    (hrun₂ : IsTreatedRun P U₀ V₀ target eta₂ tTr U₂ V₂) :
    IsEffective V₁ tHat ∧ IsEffective V₂ tHat ∧
      ∃ tStar, tTr < tStar ∧ ∀ t ∈ Ioc tTr tStar, V₂ t < V₁ t

/-- **A sub-critical inhibition lets the virus peak after the treatment time.** In the setting
of `viral_peak_at_treatment_of_super_critical_inhibition`, if the strength `eta` of the
treatment satisfies `0 ≤ eta` and is below the critical inhibition `η^c(t_tr)` at `U₀ tTr`, the
treated virus `V` peaks at some time `tPeak > tTr`.

Only this first clause of item 3 is stated: its second clause, an early-treatment time after
which the treated peak comes after the untreated one, and item 4 are not (see the module
documentation). The source credits the peak to the reproduction number falling to `1` after the
treatment time.

Source: [P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19*
(Theorem 3.1 (iii))][abuin2021antiviral]. -/
public theorem_wanted viral_peak_after_treatment_of_sub_critical_inhibition
    (P : Params) (U₀ V₀ : ℝ → ℝ) (tHat : ℝ) (hrun : IsQssRun P 0 0 0 U₀ V₀)
    (hU₀ : P.criticalCells < U₀ 0) (hV₀ : 0 < V₀ 0) (hHat : IsMaxOn V₀ (Ici 0) tHat)
    (tTr : ℝ) (htTr : tTr ∈ Ico 0 tHat) (target : Target) (eta : ℝ) (heta : 0 ≤ eta)
    (hcrit : eta < P.criticalInhibition (U₀ tTr)) (U V : ℝ → ℝ)
    (hrunT : IsTreatedRun P U₀ V₀ target eta tTr U V) :
    ∃ tPeak, tTr < tPeak ∧ IsMaxOn V (Ici 0) tPeak

end WantedExt.Biology.Epidemiology.CriticalAntiviralInhibitionWanted
