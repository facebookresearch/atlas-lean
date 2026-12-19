/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Externalities.SocialCostOfCarbon
public import MathlibExt.GameTheory.DiscountedRepeatedGame
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.LeftRightNhds
import MathlibExt.GameTheory.GrimTriggerEquilibrium

/-!
# Nash reversion in the repeated emissions game

In Kotchen's model of global and domestic social costs of carbon, repeat the emissions game in
periods $0, 1, \dots$, with emissions observed and payoffs the normalized discounted sums of net
benefits. Under Nash reversion, countries play a profile $x$ until some country deviates, and the
Nash equilibrium $\hat x$ forever after. A country's best one-period deviation is to its Nash
emissions, and it gains nothing from deviating once exactly when the discounted loss from
reversion covers the gain of the deviation. When every country is better off at $x$ than at
$\hat x$, as at emissions slightly below the Nash level, patient countries gain nothing from such
a deviation.

## Main results

* `nashReversion_oneShot`: the best deviation, the condition for one-period deviations, patience,
  and Nash play.

## Implementation notes

The repeated game is `MathlibExt.GameTheory.DiscountedRepeatedGame` over the emissions game, with
`nashReversion` as the Nash reversion strategies. A one-period deviation is the library's: at a
history, a country takes another action once, and everyone then follows the strategies.

## References

* M. J. Kotchen, *Which social cost of carbon? A theoretical perspective*, Journal of the
  Association of Environmental and Resource Economists 5(3) (2018), 673–694 (the version read: the
  published article, on the author's page): Section 4.2.
-/

@[expose] public section

open Set Filter Topology MathlibExt.GameTheory MathlibExt.GameTheory.DiscountedRepeatedGame
  MathlibExt.Economics.SocialCostOfCarbon

namespace Domains.Economics.Externalities.SocialCostOfCarbonNashReversion

variable {ι : Type*} [Fintype ι]

-- The Nash reversion strategies supporting the profile `x`, with the profile `σ` as punishment:
-- `x` at every history whose past profiles are all `x`, and `σ` at every other history.
@[nolint docBlame]
noncomputable def nashReversion {U : ι → Set ℝ} (x σ : ∀ i, U i) : Policy (fun i => U i) :=
  fun h => by classical exact if ∀ b ∈ h, b = x then x else σ

section Reversion

variable {U : ι → Set ℝ} (x σ : ∀ i, U i)

private lemma nashReversion_of_onPath {h : History (fun i => U i)} (hh : ∀ b ∈ h, b = x) :
    nashReversion x σ h = x := by
  unfold nashReversion
  split_ifs
  rfl

private lemma nashReversion_of_offPath {h : History (fun i => U i)} (hh : ¬ ∀ b ∈ h, b = x) :
    nashReversion x σ h = σ := by
  unfold nashReversion
  split_ifs
  rfl

private lemma historyAt_onPath {h : History (fun i => U i)} (hh : ∀ b ∈ h, b = x) (n : ℕ) :
    nashReversion x σ (historyAt (nashReversion x σ) h n) = x := by
  induction n generalizing h with
  | zero => exact nashReversion_of_onPath x σ hh
  | succ n ih =>
    have hx := nashReversion_of_onPath x σ hh
    refine ih fun b hb => ?_
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hx
    · exact hh b hb

private lemma historyAt_offPath {h : History (fun i => U i)} (hh : ¬ ∀ b ∈ h, b = x) (n : ℕ) :
    nashReversion x σ (historyAt (nashReversion x σ) h n) = σ := by
  induction n generalizing h with
  | zero => exact nashReversion_of_offPath x σ hh
  | succ n ih => exact ih fun h' => hh fun b hb => h' b (List.mem_cons_of_mem _ hb)

end Reversion

/-- **One-period deviations under Nash reversion in the repeated emissions game.** Let countries $i$
choose emissions $x_i$ in nonempty open intervals $U_i$, let each benefit $B_i$ be differentiable on
$U_i$ with a strictly decreasing derivative $B_i'$ there, and let $\alpha_i$ be the marginal damages
of global emissions. Write $v_i(x) = B_i(x_i) - \alpha_i\sum_j x_j$ for country $i$'s net benefit at
the emissions $x$, and $(y, x_{-i})$ for $x$ with its $i$-th emissions replaced by $y$. In the
emissions game each country chooses its emissions, with its net benefit as payoff; let $\hat x$ be
its Nash equilibrium, the emissions from which no country gains by changing its own. Repeat the game
in periods $t = 0, 1, \dots$, with the emissions of every period observed and payoffs the normalized
discounted sums of net benefits with a discount factor $\delta$. For a profile $x$ of emissions, the
Nash reversion strategies play $x$ at every history whose past profiles are all $x$, and $\hat x$ at
every other history. Then:
1. for every profile $x$, country $i$'s net benefit $v_i(y, x_{-i})$ is largest at
   $y = \hat x_i$;
2. for $0 < \delta < 1$, country $i$ does not gain, at any history, from changing its emissions in
   one period and then following the Nash reversion strategies if and only if
   $\frac{1 - \delta}{\delta}\bigl(v_i(\hat x_i, x_{-i}) - v_i(x)\bigr) \le v_i(x) - v_i(\hat x)$;
3. if $v_i(x) > v_i(\hat x)$ for every $i$, as for efficient emissions $x^*$, which maximize the
   aggregate surplus $\sum_j B_j(x_j) - A\sum_j x_j$ with $A = \sum_j \alpha_j$, when
   $v_i(x^*) > v_i(\hat x)$ for every $i$, there is $\bar\delta < 1$ such that for
   $\bar\delta \le \delta < 1$ no country gains, at any history, from such a change; for every
   $i$, the net benefit $v_i(\hat x + \varepsilon\mathbf 1)$ has derivative $\alpha_i(1 - n)$ in
   $\varepsilon$ at $\varepsilon = 0$, where $\mathbf 1 = (1, \dots, 1)$ and $n$ is the number of
   countries; and if there are at least two countries and every $\alpha_i > 0$, there is
   $\varepsilon_0 < 0$ such that for $\varepsilon_0 < \varepsilon < 0$ every
   $\hat x_i + \varepsilon$ lies in $U_i$ and $v_i(\hat x + \varepsilon\mathbf 1) > v_i(\hat x)$
   for every $i$;
4. for $0 \le \delta < 1$, when $\hat x$ is played at every history, no country gains, at any
   history, from changing its emissions in one period.

Source: derived here, for equations (10)–(12), the result that playing the Nash equilibrium is a
subgame perfect equilibrium for every discount factor (p. 684), and the results that the emissions
$\hat x + \varepsilon\mathbf 1$ with $\varepsilon < 0$, where $v_i(\hat x + \varepsilon\mathbf 1)$
has derivative $\alpha_i(1 - n)$ in $\varepsilon$ at $\varepsilon = 0$, and the efficient emissions
$x^*$ are supported by Nash reversion when the discount factor is close enough to $1$ (p. 685), of
M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the
Association of Environmental and Resource Economists* 5(3):673–694, 2018 (the version read: the
published article, on the author's page): Section 4.2 (pp. 684–685), which are stated there for
$n \ge 2$ countries and benefits with $B_i' > 0$ and $B_i'' < 0$, for subgame perfect equilibria,
with (11) and (12) as the condition for the Nash reversion strategies to be one, and with
$v_i(x^*) \ge v_i(\hat x)$ for every $i$ for the efficient emissions. -/
theorem nashReversion_oneShot [DecidableEq ι] {B : ι → ℝ → ℝ} {α : ι → ℝ} {U : ι → Set ℝ}
    (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, Convex ℝ (U i)) (hUn : ∀ i, (U i).Nonempty)
    (hB : ∀ i, DifferentiableOn ℝ (B i) (U i)) (hB' : ∀ i, StrictAntiOn (deriv (B i)) (U i))
    {σ : ∀ i, U i} (hσ : (emissionsGame B α U hUn).IsNash σ) :
    (∀ (x : ∀ i, U i) (i : ι) (y : U i),
      (emissionsGame B α U hUn).payoff i (Function.update x i y) ≤
        (emissionsGame B α U hUn).payoff i (Function.update x i (σ i))) ∧
    (∀ δ, 0 < δ → δ < 1 → ∀ (x : ∀ i, U i) (i : ι),
      (∀ (h : History (fun j => U j)) (a : U i),
        (1 - δ) * (emissionsGame B α U hUn).payoff i (Function.update (nashReversion x σ h) i a) +
            δ * value (emissionsGame B α U hUn) δ (nashReversion x σ)
              (Function.update (nashReversion x σ h) i a :: h) i ≤
          value (emissionsGame B α U hUn) δ (nashReversion x σ) h i) ↔
        (1 - δ) / δ * ((emissionsGame B α U hUn).payoff i (Function.update x i (σ i)) -
            (emissionsGame B α U hUn).payoff i x) ≤
          (emissionsGame B α U hUn).payoff i x - (emissionsGame B α U hUn).payoff i σ) ∧
    ((∀ x : ∀ i, U i,
      (∀ i, (emissionsGame B α U hUn).payoff i σ < (emissionsGame B α U hUn).payoff i x) →
        ∃ δ₀ < 1, ∀ δ, δ₀ ≤ δ → δ < 1 →
          OneShot (emissionsGame B α U hUn) δ (nashReversion x σ)) ∧
      (∀ i, HasDerivAt (fun ε => netBenefit B α i (fun j => (σ j : ℝ) + ε))
        (α i * (1 - Fintype.card ι)) 0) ∧
      (Nontrivial ι → (∀ i, 0 < α i) → ∃ ε₀ < 0, ∀ ε, ε₀ < ε → ε < 0 → ∀ i,
        (σ i : ℝ) + ε ∈ U i ∧
          netBenefit B α i (fun j => σ j) < netBenefit B α i (fun j => σ j + ε))) ∧
    (∀ δ, 0 ≤ δ → δ < 1 → OneShot (emissionsGame B α U hUn) δ fun _ => σ) := by
  set G := emissionsGame B α U hUn with hGdef
  have hmain := efficient_and_nash_emissions (α := α) hUo hUc hUn hB hB'
  have hdσ : ∀ i, deriv (B i) (σ i) = α i := (hmain.2.2.1.1 σ).1 hσ
  -- item 1: the Nash emissions are a best response to every profile
  have h1 : ∀ (x : ∀ i, U i) (i : ι) (y : U i),
      G.payoff i (Function.update x i y) ≤ G.payoff i (Function.update x i (σ i)) :=
    fun x i y => ((hmain.2.1 x i (σ i)).2 (hdσ i)) y
  have hnash : ∀ i (a : U i), G.payoff i (Function.update σ i a) ≤ G.payoff i σ := fun i a => by
    have := h1 σ i a
    rwa [Function.update_eq_self] at this
  -- the values of the reversion strategies on and off their path
  have hvalue_on : ∀ δ, 0 ≤ δ → δ < 1 → ∀ (x : ∀ i, U i) (h : History (fun j => U j)),
      (∀ b ∈ h, b = x) → ∀ i, value G δ (nashReversion x σ) h i = G.payoff i x :=
    fun δ h0 h1' x h hh i => GrimTriggerEquilibrium.value_eq_of_payoff_eq h0 h1' fun n => by
      rw [historyAt_onPath x σ hh n]
  have hvalue_off : ∀ δ, 0 ≤ δ → δ < 1 → ∀ (x : ∀ i, U i) (h : History (fun j => U j)),
      (¬ ∀ b ∈ h, b = x) → ∀ i, value G δ (nashReversion x σ) h i = G.payoff i σ :=
    fun δ h0 h1' x h hh i => GrimTriggerEquilibrium.value_eq_of_payoff_eq h0 h1' fun n => by
      rw [historyAt_offPath x σ hh n]
  have hupdate_ne : ∀ (x : ∀ i, U i) (i : ι) (a : U i), a ≠ x i → Function.update x i a ≠ x :=
    fun x i a ha hb => ha (by simpa using congrFun hb i)
  -- item 2
  have h2 : ∀ δ, 0 < δ → δ < 1 → ∀ (x : ∀ i, U i) (i : ι),
      (∀ (h : History (fun j => U j)) (a : U i),
        (1 - δ) * G.payoff i (Function.update (nashReversion x σ h) i a) +
            δ * value G δ (nashReversion x σ) (Function.update (nashReversion x σ h) i a :: h) i ≤
          value G δ (nashReversion x σ) h i) ↔
        (1 - δ) / δ * (G.payoff i (Function.update x i (σ i)) - G.payoff i x) ≤
          G.payoff i x - G.payoff i σ := by
    intro δ hδ0 hδ1 x i
    have hδ0' := hδ0.le
    have h1δ : 0 ≤ 1 - δ := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ0]
    constructor
    · intro hcond
      by_cases hxσ : σ i = x i
      · -- the Nash emissions are `x i`: compare with deviations close to `x i`
        rw [show Function.update x i (σ i) = x by rw [hxσ, Function.update_eq_self]]
        set S := ∑ j ∈ Finset.univ \ {i}, (x j : ℝ)
        set f : ℝ → ℝ := fun t => (1 - δ) * (B i t - α i * (t + S)) + δ * G.payoff i σ
        have hpay : ∀ a : U i, G.payoff i (Function.update x i a) = B i a - α i * (a + S) :=
          fun a => by
            change netBenefit B α i (fun j => (Function.update x i a j : ℝ)) = _
            rw [show (fun j => (Function.update x i a j : ℝ)) =
                Function.update (fun j => (x j : ℝ)) i (a : ℝ) from
              funext fun j => Function.apply_update (fun k (v : U k) => (v : ℝ)) x i a j]
            simp only [netBenefit, Function.update_self]
            rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
        have hxi : (x i : ℝ) ∈ U i := (x i).2
        have hcont : ContinuousAt f (x i) := by
          have hBc : ContinuousAt (B i) (x i) :=
            ((hB i _ hxi).differentiableAt ((hUo i).mem_nhds hxi)).continuousAt
          exact ((continuousAt_const.mul (hBc.sub (continuousAt_const.mul
            (continuousAt_id.add continuousAt_const)))).add continuousAt_const)
        have hev : ∀ᶠ t in 𝓝[≠] (x i : ℝ), f t ≤ G.payoff i x := by
          filter_upwards [nhdsWithin_le_nhds ((hUo i).mem_nhds hxi), self_mem_nhdsWithin]
            with t ht hne
          have hne' : (⟨t, ht⟩ : U i) ≠ x i := fun he => hne (congrArg Subtype.val he)
          have := hcond [] ⟨t, ht⟩
          rw [nashReversion_of_onPath x σ (by simp), hvalue_on δ hδ0' hδ1 x [] (by simp),
            hvalue_off δ hδ0' hδ1 x _ (fun hall => hupdate_ne x i _ hne'
              (hall _ (List.mem_cons_self ..))), hpay] at this
          exact this
        have hlim := le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
        have hfx : f (x i) = (1 - δ) * G.payoff i x + δ * G.payoff i σ := by
          simp only [f]
          rw [← hpay (x i), Function.update_eq_self]
        rw [hfx] at hlim
        nlinarith
      · have := hcond [] (σ i)
        rw [nashReversion_of_onPath x σ (by simp), hvalue_on δ hδ0' hδ1 x [] (by simp),
          hvalue_off δ hδ0' hδ1 x _ (fun hall => hupdate_ne x i _ hxσ
            (hall _ (List.mem_cons_self ..)))] at this
        linarith
    · intro hineq h a
      by_cases hon : ∀ b ∈ h, b = x
      · rw [nashReversion_of_onPath x σ hon, hvalue_on δ hδ0' hδ1 x h hon]
        by_cases ha : a = x i
        · rw [ha, Function.update_eq_self, hvalue_on δ hδ0' hδ1 x _ (fun b hb => by
            rcases List.mem_cons.1 hb with rfl | hb
            · rfl
            · exact hon b hb)]
          linarith
        · rw [hvalue_off δ hδ0' hδ1 x _ (fun hall => hupdate_ne x i a ha
            (hall _ (List.mem_cons_self ..)))]
          have := mul_le_mul_of_nonneg_left (h1 x i a) h1δ
          linarith
      · rw [nashReversion_of_offPath x σ hon, hvalue_off δ hδ0' hδ1 x h hon,
          hvalue_off δ hδ0' hδ1 x _ (fun hall => hon fun b hb => hall b
            (List.mem_cons_of_mem _ hb))]
        have := mul_le_mul_of_nonneg_left (hnash i a) h1δ
        linarith
  -- the derivative of the net benefit along `σ + ε 1`
  have hdnb : ∀ i, HasDerivAt (fun ε => netBenefit B α i (fun j => (σ j : ℝ) + ε))
      (α i * (1 - Fintype.card ι)) 0 := fun i => by
    have hσi : (σ i : ℝ) ∈ U i := (σ i).2
    have hBd : HasDerivAt (B i) (α i) (σ i) := by
      rw [← hdσ i]
      exact ((hB i _ hσi).differentiableAt ((hUo i).mem_nhds hσi)).hasDerivAt
    have hb : HasDerivAt (fun ε => B i (σ i + ε)) (α i) 0 :=
      HasDerivAt.comp_const_add (σ i : ℝ) 0 (by simpa using hBd)
    have h := hb.sub ((((hasDerivAt_id (0 : ℝ)).const_mul (Fintype.card ι : ℝ)).const_add
      (∑ j, (σ j : ℝ))).const_mul (α i))
    convert h using 1
    · funext ε
      simp only [netBenefit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, id, Pi.sub_apply]
    · ring
  refine ⟨h1, h2, ⟨fun x hx => ?_, hdnb, fun hnt hα => ?_⟩, fun δ hδ0 hδ1 h i a => ?_⟩
  · -- item 3, patience
    have hg : ∀ i, 0 ≤ G.payoff i (Function.update x i (σ i)) - G.payoff i x := fun i => by
      have := h1 x i (x i)
      rw [Function.update_eq_self] at this
      linarith
    have hev : ∀ i, ∀ᶠ δ in 𝓝[<] (1 : ℝ), (1 - δ) / δ *
        (G.payoff i (Function.update x i (σ i)) - G.payoff i x) <
          G.payoff i x - G.payoff i σ := fun i => by
      have ht : Tendsto (fun δ : ℝ => (1 - δ) / δ *
          (G.payoff i (Function.update x i (σ i)) - G.payoff i x)) (𝓝[<] 1) (𝓝 0) := by
        have : ContinuousAt (fun δ : ℝ => (1 - δ) / δ *
            (G.payoff i (Function.update x i (σ i)) - G.payoff i x)) 1 :=
          ((continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero).mul
            continuousAt_const
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      exact ht.eventually (gt_mem_nhds (sub_pos.2 (hx i)))
    have hpos : ∀ᶠ δ in 𝓝[<] (1 : ℝ), 0 < δ :=
      nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ) < 1 from one_pos)).1
      (hpos.and (eventually_all.2 hev))
    have hl' : l < 1 := hl
    refine ⟨max ((l + 1) / 2) (1 / 2), max_lt (by linarith) (by norm_num),
      fun δ hδ hδ1 h i a => ?_⟩
    have hmem : δ ∈ Ioo l 1 := ⟨by linarith [le_max_left ((l + 1) / 2) (1 / 2)], hδ1⟩
    obtain ⟨hδ0, hall⟩ := hsub hmem
    exact (h2 δ hδ0 hδ1 x i).2 (hall i).le h a
  · -- item 3, emissions slightly below the Nash level
    have hcard : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
    have hev : ∀ i, ∀ᶠ ε in 𝓝[<] (0 : ℝ), (σ i : ℝ) + ε ∈ U i ∧
        netBenefit B α i (fun j => σ j) < netBenefit B α i (fun j => σ j + ε) := fun i => by
      have hσi : (σ i : ℝ) ∈ U i := (σ i).2
      have hmem : ∀ᶠ ε in 𝓝 (0 : ℝ), (σ i : ℝ) + ε ∈ U i := by
        have : Tendsto (fun ε : ℝ => (σ i : ℝ) + ε) (𝓝 0) (𝓝 (σ i : ℝ)) :=
          (show Continuous (fun ε : ℝ => (σ i : ℝ) + ε) by fun_prop).tendsto' 0 _ (by simp)
        exact this.eventually ((hUo i).mem_nhds hσi)
      set φ : ℝ → ℝ := fun ε =>
        netBenefit B α i (fun j => σ j + ε) - netBenefit B α i (fun j => σ j) with hφ
      have hderiv : HasDerivAt φ (α i * (1 - Fintype.card ι)) 0 :=
        (hdnb i).sub_const _
      have hneg : α i * (1 - Fintype.card ι) < 0 := by nlinarith [hα i]
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hderiv).eventually
        (gt_mem_nhds hneg)
      have hφ0 : φ 0 = 0 := by simp [hφ]
      filter_upwards [nhdsWithin_mono (0 : ℝ)
          (fun t ht => Set.mem_compl_singleton_iff.2 (ne_of_lt ht)) hslope,
        nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with ε hε hεU (hε0 : ε < 0)
      refine ⟨hεU, ?_⟩
      simp only [zero_add, hφ0, sub_zero, smul_eq_mul] at hε
      have : 0 < φ ε := by
        have h := mul_lt_mul_of_neg_left hε hε0
        rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hε0.ne, one_mul] at h
      simp only [hφ] at this
      linarith
    obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (-1 : ℝ) < 0 by norm_num)).1
      (eventually_all.2 hev)
    exact ⟨l, hl, fun ε hε hε0 => hsub ⟨hε, hε0⟩⟩
  · -- item 4, Nash play
    change (1 - δ) * G.payoff i (Function.update σ i a) +
        δ * value G δ (fun _ => σ) (Function.update σ i a :: h) i ≤ value G δ (fun _ => σ) h i
    rw [GrimTriggerEquilibrium.value_eq_of_payoff_eq hδ0 hδ1 fun _ => rfl,
      GrimTriggerEquilibrium.value_eq_of_payoff_eq hδ0 hδ1 fun _ => rfl]
    have := mul_le_mul_of_nonneg_left (hnash i a) (by linarith : (0 : ℝ) ≤ 1 - δ)
    linarith

end Domains.Economics.Externalities.SocialCostOfCarbonNashReversion
