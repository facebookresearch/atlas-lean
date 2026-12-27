/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Attributable fractions for susceptibility and infectivity cofactors

Sexual acts between an uninfected and an infected partner come in finitely many types. Each type
has a rate, a baseline per-act transmission probability, a susceptibility cofactor and an
infectivity cofactor. The incidence is the rate-weighted sum of the transmission probabilities
multiplied by both cofactors. The population attributable fraction of a set of cofactors compares
the incidence with the counterfactual incidence in which those cofactors are set to one.

Since every cofactor is at least one, removing a cofactor removes nonnegative incidence. The
excess of the sum of the two single attributable fractions over the joint one is the incidence
counted by both single-cofactor counterfactual comparisons, normalized by the total incidence.

## References

* L. J. Abu-Raddad, A. S. Magaret, C. Celum, A. Wald, I. M. Longini, S. G. Self and L. Corey,
  *Genital herpes has played a more important role than any other sexually transmitted infection
  in driving HIV prevalence in Africa*, PLoS ONE 3 (2008), e2230, Methods, "Measures of
  epidemiologic synergy".
-/

open Finset

namespace Domains.Biology.Epidemiology.CofactorAttributableFractions

variable {ι : Type*} [Fintype ι]

@[expose] public section

/-- **Incidence from typed acts.** For finitely many act types $\tau$ with rates $n_\tau$,
baseline per-act transmission probabilities $\beta_\tau$, susceptibility cofactors $a_\tau$ and
infectivity cofactors $c_\tau$, the incidence is
$\Lambda = \sum_\tau n_\tau \beta_\tau a_\tau c_\tau$.

This act-type form is derived here; the source computes incidence from a compartmental model.

Source: L. J. Abu-Raddad, A. S. Magaret, C. Celum, A. Wald, I. M. Longini, S. G. Self and
L. Corey, *Genital herpes has played a more important role than any other sexually transmitted
infection in driving HIV prevalence in Africa*, PLoS ONE 3 (2008), e2230, Methods. -/
noncomputable def incidence (n β a c : ι → ℝ) : ℝ :=
  ∑ τ, n τ * β τ * a τ * c τ

/-- **Attributable fraction of the susceptibility cofactor.** For rates $n$, baseline
transmission probabilities $\beta$, susceptibility cofactors $a$ and infectivity cofactors $c$,
$\mathrm{PAF}_{\mathrm{Sus}} = 1 - \Lambda_{\neg a} / \Lambda$, where $\Lambda$ is the
incidence and $\Lambda_{\neg a}$ the incidence with every $a_\tau$ replaced by $1$.

Division is Lean's total division, so when $\Lambda = 0$ the value is $1$. This is an
algebraic convention; the attributable fraction is meaningful only when $\Lambda > 0$.

Source: L. J. Abu-Raddad, A. S. Magaret, C. Celum, A. Wald, I. M. Longini, S. G. Self and
L. Corey, *Genital herpes has played a more important role than any other sexually transmitted
infection in driving HIV prevalence in Africa*, PLoS ONE 3 (2008), e2230, Methods. -/
noncomputable def pafSus (n β a c : ι → ℝ) : ℝ :=
  1 - incidence n β 1 c / incidence n β a c

/-- **Attributable fraction of the infectivity cofactor.** For rates $n$, baseline transmission
probabilities $\beta$, susceptibility cofactors $a$ and infectivity cofactors $c$,
$\mathrm{PAF}_{\mathrm{Inf}} = 1 - \Lambda_{\neg c} / \Lambda$, where $\Lambda$ is the
incidence and $\Lambda_{\neg c}$ the incidence with every $c_\tau$ replaced by $1$.

Division is Lean's total division, so when $\Lambda = 0$ the value is $1$. This is an
algebraic convention; the attributable fraction is meaningful only when $\Lambda > 0$.

Source: L. J. Abu-Raddad, A. S. Magaret, C. Celum, A. Wald, I. M. Longini, S. G. Self and
L. Corey, *Genital herpes has played a more important role than any other sexually transmitted
infection in driving HIV prevalence in Africa*, PLoS ONE 3 (2008), e2230, Methods. -/
noncomputable def pafInf (n β a c : ι → ℝ) : ℝ :=
  1 - incidence n β a 1 / incidence n β a c

/-- **Joint attributable fraction of both cofactors.** For rates $n$, baseline transmission
probabilities $\beta$, susceptibility cofactors $a$ and infectivity cofactors $c$,
$\mathrm{PAF}_{\mathrm{Sus+Inf}} = 1 - \Lambda_{\neg ac} / \Lambda$, where $\Lambda$ is the
incidence and $\Lambda_{\neg ac}$ the incidence with every $a_\tau$ and every $c_\tau$ replaced
by $1$.

Division is Lean's total division, so when $\Lambda = 0$ the value is $1$. This is an
algebraic convention; the attributable fraction is meaningful only when $\Lambda > 0$.

Source: L. J. Abu-Raddad, A. S. Magaret, C. Celum, A. Wald, I. M. Longini, S. G. Self and
L. Corey, *Genital herpes has played a more important role than any other sexually transmitted
infection in driving HIV prevalence in Africa*, PLoS ONE 3 (2008), e2230, Methods. -/
noncomputable def pafSusInf (n β a c : ι → ℝ) : ℝ :=
  1 - incidence n β 1 1 / incidence n β a c

/-- **Time-averaged relative risk of a cofactor.** If a cofactor $a$ multiplies the per-act risk
during a fraction $f$ of the acts of an otherwise homogeneous group, the average per-act risk
relative to the risk without the cofactor is $f a + (1 - f)$.

Derived here.

Source: L. J. Abu-Raddad, A. S. Magaret, C. Celum, A. Wald, I. M. Longini, S. G. Self and
L. Corey, *Genital herpes has played a more important role than any other sexually transmitted
infection in driving HIV prevalence in Africa*, PLoS ONE 3 (2008), e2230, Methods. -/
noncomputable def averageRelativeRisk (f a : ℝ) : ℝ :=
  f * a + (1 - f)

end

/-- The incidence lost to removing either cofactor, net of what removing both loses, is the
incidence counted by both single-cofactor counterfactual comparisons. -/
private theorem incidence_inclusion_exclusion (n β a c : ι → ℝ) :
    incidence n β a c - incidence n β 1 c - incidence n β a 1 + incidence n β 1 1 =
      ∑ τ, n τ * β τ * (a τ - 1) * (c τ - 1) := by
  simp only [incidence, Pi.one_apply]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun τ _ => by ring

/-- **Attributable fractions for susceptibility and infectivity cofactors.** Let finitely many
act types $\tau$ have rates $n_\tau \ge 0$, baseline per-act transmission probabilities
$\beta_\tau > 0$, susceptibility cofactors $a_\tau \ge 1$ and infectivity cofactors
$c_\tau \ge 1$, with incidence $\Lambda = \sum_\tau n_\tau \beta_\tau a_\tau c_\tau > 0$, and let
$\mathrm{PAF}_{\mathrm{Sus}}$, $\mathrm{PAF}_{\mathrm{Inf}}$ and $\mathrm{PAF}_{\mathrm{Sus+Inf}}$
be the attributable fractions of the susceptibility cofactors, of the infectivity cofactors and
of both. Then:

1. $\max(\mathrm{PAF}_{\mathrm{Sus}}, \mathrm{PAF}_{\mathrm{Inf}})
   \le \mathrm{PAF}_{\mathrm{Sus+Inf}}
   \le \mathrm{PAF}_{\mathrm{Sus}} + \mathrm{PAF}_{\mathrm{Inf}}$;
2. $\mathrm{PAF}_{\mathrm{Sus}} + \mathrm{PAF}_{\mathrm{Inf}} - \mathrm{PAF}_{\mathrm{Sus+Inf}}
   = \frac{1}{\Lambda} \sum_\tau n_\tau \beta_\tau (a_\tau - 1)(c_\tau - 1) \ge 0$, with equality
   $\mathrm{PAF}_{\mathrm{Sus}} + \mathrm{PAF}_{\mathrm{Inf}} = \mathrm{PAF}_{\mathrm{Sus+Inf}}$
   if and only if no act type with $n_\tau > 0$ has both $a_\tau > 1$ and $c_\tau > 1$;
3. for every $a > 1$ and $0 \le f \le 1$, the time-averaged relative risk $f a + (1 - f)$ of a
   cofactor $a$ acting during a fraction $f$ of the acts equals $1 + f(a - 1)$, is at most $a$,
   and is less than $a$ when $f < 1$.

The source defines the three fractions as direct effects at a fixed time and notes the upper
bound in item 1, since infections attributable to both cofactors are counted in both single
fractions. The finite act-type weighting, the lower bound, the identity and equality criterion
in item 2, and item 3 are derived here. The source's further remark, that these fractions count
only direct effects at the given time, is not formalized.

Source: L. J. Abu-Raddad, A. S. Magaret, C. Celum, A. Wald, I. M. Longini, S. G. Self and
L. Corey, *Genital herpes has played a more important role than any other sexually transmitted
infection in driving HIV prevalence in Africa*, PLoS ONE 3 (2008), e2230, Methods, "Measures of
epidemiologic synergy". -/
public theorem attributableFractions_cofactors (n β a c : ι → ℝ) (hn : ∀ τ, 0 ≤ n τ)
    (hβ : ∀ τ, 0 < β τ) (ha : ∀ τ, 1 ≤ a τ) (hc : ∀ τ, 1 ≤ c τ)
    (hΛ : 0 < incidence n β a c) :
    (max (pafSus n β a c) (pafInf n β a c) ≤ pafSusInf n β a c ∧
      pafSusInf n β a c ≤ pafSus n β a c + pafInf n β a c) ∧
    (pafSus n β a c + pafInf n β a c - pafSusInf n β a c =
        (∑ τ, n τ * β τ * (a τ - 1) * (c τ - 1)) / incidence n β a c ∧
      0 ≤ (∑ τ, n τ * β τ * (a τ - 1) * (c τ - 1)) / incidence n β a c ∧
      (pafSus n β a c + pafInf n β a c = pafSusInf n β a c ↔
        ∀ τ, 0 < n τ → ¬ (1 < a τ ∧ 1 < c τ))) ∧
    ∀ f a₀ : ℝ, 1 < a₀ → 0 ≤ f → f ≤ 1 →
      averageRelativeRisk f a₀ = 1 + f * (a₀ - 1) ∧ averageRelativeRisk f a₀ ≤ a₀ ∧
        (f < 1 → averageRelativeRisk f a₀ < a₀) := by
  have hnβ (τ : ι) : 0 ≤ n τ * β τ := mul_nonneg (hn τ) (hβ τ).le
  have hterm (τ : ι) : 0 ≤ n τ * β τ * (a τ - 1) * (c τ - 1) :=
    mul_nonneg (mul_nonneg (hnβ τ) (by linarith [ha τ])) (by linarith [hc τ])
  set S := ∑ τ, n τ * β τ * (a τ - 1) * (c τ - 1) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun τ _ => hterm τ
  have hgap : pafSus n β a c + pafInf n β a c - pafSusInf n β a c = S / incidence n β a c := by
    rw [hS, ← incidence_inclusion_exclusion]
    simp only [pafSus, pafInf, pafSusInf]
    field_simp
    ring
  have hgap0 : 0 ≤ S / incidence n β a c := div_nonneg hS0 hΛ.le
  have hsus : incidence n β 1 1 ≤ incidence n β 1 c :=
    sum_le_sum fun τ _ => by
      simpa only [Pi.one_apply, mul_one] using mul_le_mul_of_nonneg_left (hc τ) (hnβ τ)
  have hinf : incidence n β 1 1 ≤ incidence n β a 1 :=
    sum_le_sum fun τ _ => by
      simpa only [Pi.one_apply, mul_one] using mul_le_mul_of_nonneg_left (ha τ) (hnβ τ)
  refine ⟨⟨max_le ?_ ?_, by linarith⟩, ⟨hgap, hgap0, ?_⟩, ?_⟩
  · simp only [pafSus, pafSusInf]
    linarith [div_le_div_of_nonneg_right hsus hΛ.le]
  · simp only [pafInf, pafSusInf]
    linarith [div_le_div_of_nonneg_right hinf hΛ.le]
  · have hiff : pafSus n β a c + pafInf n β a c = pafSusInf n β a c ↔ S = 0 := by
      rw [← sub_eq_zero, sub_eq_add_neg, ← sub_eq_add_neg, hgap, div_eq_zero_iff]
      exact ⟨fun h => h.resolve_right hΛ.ne', Or.inl⟩
    rw [hiff, hS, sum_eq_zero_iff_of_nonneg fun τ _ => hterm τ]
    constructor
    · intro h τ hnτ ⟨haτ, hcτ⟩
      have := h τ (mem_univ τ)
      have hpos : 0 < n τ * β τ * (a τ - 1) * (c τ - 1) :=
        mul_pos (mul_pos (mul_pos hnτ (hβ τ)) (by linarith)) (by linarith)
      linarith
    · intro h τ _
      rcases (hn τ).lt_or_eq with hnτ | hnτ
      · have hac := h τ hnτ
        rcases (ha τ).lt_or_eq with haτ | haτ
        · have hcτ : c τ = 1 := le_antisymm (not_lt.mp fun hc' => hac ⟨haτ, hc'⟩) (hc τ)
          simp [hcτ]
        · simp [← haτ]
      · simp [← hnτ]
  · intro f a₀ ha₀ hf0 hf1
    refine ⟨by simp only [averageRelativeRisk]; ring, ?_, fun hf => ?_⟩
    · simp only [averageRelativeRisk]
      nlinarith
    · simp only [averageRelativeRisk]
      nlinarith

end Domains.Biology.Epidemiology.CofactorAttributableFractions
