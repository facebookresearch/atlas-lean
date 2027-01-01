/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# Multiplicative weights on two equal links: convergence exactly when the step is at most 4

One unit of traffic splits between two links whose latency equals their load: a share $x$ uses the
first link and $1 - x$ the second. Every driver updates by multiplicative weights with a step
$\varepsilon > 0$, so the share of the first link becomes
$x e^{-\varepsilon x}/(x e^{-\varepsilon x} + (1 - x) e^{-\varepsilon(1 - x)})$. The even split
$1/2$ is the equilibrium. From every start with both links used the shares converge to it exactly
when $\varepsilon \le 4$. For $\varepsilon > 4$ some share $x^* \ne 1/2$ is sent to $1 - x^*$ and
back to $x^*$, and an orbit converges to $1/2$ only if it reaches $1/2$.

* `mwuStep`: the update of the share of the first link.
* `mwuStep_mem_Ioo`: for every real $\varepsilon$, the update keeps $(0, 1)$, commutes with
  exchanging the links and keeps $1/2$.
* `tendsto_iterate_mwuStep_iff`: for $\varepsilon > 0$, convergence to $1/2$ from every start in
  $(0, 1)$ holds exactly when $\varepsilon \le 4$.
* `exists_period_two`: for $\varepsilon > 4$, some $x^* \in (1/2, 1)$ is sent to $1 - x^*$ and back.
* `exists_iterate_eq_half_of_tendsto`: for $\varepsilon > 4$, an orbit from $(0, 1)$ converges to
  $1/2$ only if it reaches $1/2$.

**Reading.** With the step $4$ the shares from $1/10$ converge to the even split; with the step $5$
some start with both links used does not converge to it, and some share in $(1/2, 1)$ is sent to its
complement and back; for every step the even split stays even (tests).

## References

* G. Palaiopanos, I. Panageas and G. Piliouras, *Multiplicative weights update with constant
  step-size in congestion games: convergence, limit cycles and chaos*, Advances in Neural
  Information Processing Systems 30 (2017).
* T. Chotibut, F. Falniowski, M. Misiurewicz and G. Piliouras, *The route to chaos in routing games:
  when is price of anarchy too optimistic?*, Advances in Neural Information Processing Systems 33
  (2020).
-/

@[expose] public section

namespace MathlibExt.GameTheory.TwoLinkMultiplicativeWeights

open Real Set Filter Topology

/-- **The multiplicative-weights update of the share of traffic on the first of two links whose
latency equals their load.** One unit of traffic splits between two links, a share $x$ on the first
and $1 - x$ on the second, and the latency of each link equals its load. Every driver updates by
multiplicative weights with the step $\varepsilon$: the weight of each link is multiplied by
$e^{-\varepsilon \ell}$, $\ell$ its latency, and the new share of the first link is its share of the
weights, $x e^{-\varepsilon x}/(x e^{-\varepsilon x} + (1 - x) e^{-\varepsilon(1 - x)})$. The
formula is defined for every real $x$, with Lean's convention $t/0 = 0$.

Source: in substance, the update with a constant step of G. Palaiopanos, I. Panageas and G.
Piliouras, *Multiplicative weights update with constant step-size in congestion games: convergence,
limit cycles and chaos*, Advances in Neural Information Processing Systems 30 (2017), here for two
links whose latency equals their load. -/
noncomputable def mwuStep (ε x : ℝ) : ℝ :=
  x * exp (-ε * x) / (x * exp (-ε * x) + (1 - x) * exp (-ε * (1 - x)))

-- The update in logit coordinates.
private noncomputable def step (ε u : ℝ) : ℝ := u + ε * (1 - 2 * sigmoid u)

-- One minus the logistic function, from Mathlib's `sigmoid_neg` and `sigmoid_mul_rexp_neg`.
private lemma one_sub_sigmoid (u : ℝ) : 1 - sigmoid u = sigmoid u * exp (-u) := by
  rw [sigmoid_mul_rexp_neg, sigmoid_neg]

-- The update is conjugate to `step` through the logistic function.
private lemma mwuStep_sigmoid (ε u : ℝ) : mwuStep ε (sigmoid u) = sigmoid (step ε u) := by
  set s := sigmoid u with hs
  have hs0 : 0 < s := sigmoid_pos u
  have h1 : (1 - s) * exp (-ε * (1 - s)) = s * exp (-u) * exp (-ε * (1 - s)) :=
    congrArg (· * exp (-ε * (1 - s))) (one_sub_sigmoid u)
  have hk : exp (-ε * s) * exp (ε * s) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  have hE : exp (-(u + ε * (1 - 2 * s))) = exp (-u) * exp (-ε * (1 - s)) * exp (ε * s) := by
    rw [← exp_add, ← exp_add]; ring_nf
  have hD : s * exp (-ε * s) + (1 - s) * exp (-ε * (1 - s)) =
      s * exp (-ε * s) * (1 + exp (-(u + ε * (1 - 2 * s)))) := by
    rw [h1, hE]
    linear_combination (-(s * exp (-u) * exp (-ε * (1 - s)))) * hk
  have hpos : 0 < s * exp (-ε * s) := by positivity
  unfold mwuStep step
  rw [hD, sigmoid_def (u + _), ← hs]
  field_simp

-- `step` is odd.
private lemma step_neg (ε u : ℝ) : step ε (-u) = -step ε u := by
  unfold step; rw [sigmoid_neg]; ring

-- The iterates are conjugate too.
private lemma iterate_sigmoid (ε u : ℝ) (t : ℕ) :
    (mwuStep ε)^[t] (sigmoid u) = sigmoid ((step ε)^[t] u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, mwuStep_sigmoid, Function.iterate_succ_apply']

-- Every share in `(0, 1)` is the logistic function of its logit, a case of `sigmoid_log_sub_log`.
private lemma sigmoid_log (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : sigmoid (log (x / (1 - x))) = x := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  rw [log_div hx.1.ne' h1.ne', sigmoid_log_sub_log hx.1 h1]
  ring_nf

-- The logit of the logistic function.
private lemma log_sigmoid_div (u : ℝ) : log (sigmoid u / (1 - sigmoid u)) = u := by
  rw [one_sub_sigmoid, div_mul_eq_div_div, div_self (sigmoid_pos u).ne', one_div, ← exp_neg,
    neg_neg, log_exp]

-- The logistic function at `0`.
private lemma sigmoid_zero' : sigmoid 0 = 1 / 2 := by rw [sigmoid_zero]; norm_num

-- `2σ(u) - 1 < u/2` for `u > 0`.
private lemma two_sigmoid_sub_one_lt {u : ℝ} (hu : 0 < u) : 2 * sigmoid u - 1 < u / 2 := by
  let φ : ℝ → ℝ := fun v => v / 2 - (2 * sigmoid v - 1)
  have hd : ∀ v, HasDerivAt φ (1 / 2 - 2 * (sigmoid v * (1 - sigmoid v))) v := fun v => by
    have := (((hasDerivAt_id v).div_const 2).sub (((hasDerivAt_sigmoid v).const_mul 2).sub_const 1))
    convert this using 1
    funext w; simp [φ]
  have hmono : StrictMonoOn φ (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun v _ => (hd v).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Ici] at hv
      rw [(hd v).deriv]
      have : 1 / 2 < sigmoid v := by rw [← sigmoid_zero']; exact sigmoid_lt hv
      nlinarith
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hu.le) hu
  simp only [φ, sigmoid_zero'] at this
  linarith

-- The logistic function exceeds `1/2` at positive points.
private lemma one_half_lt_sigmoid {u : ℝ} (hu : 0 < u) : 1 / 2 < sigmoid u := by
  rw [← sigmoid_zero']; exact sigmoid_lt hu

-- `a u ≤ 2σ(u) - 1` for `0 ≤ u` with `u² ≤ 4 - 8a`.
private lemma le_two_sigmoid_sub_one {a u : ℝ} (hu : 0 ≤ u) (hua : u ^ 2 ≤ 4 - 8 * a) :
    a * u ≤ 2 * sigmoid u - 1 := by
  let χ : ℝ → ℝ := fun v => 2 * sigmoid v - 1 - a * v
  have hd : ∀ v, HasDerivAt χ (2 * (sigmoid v * (1 - sigmoid v)) - a) v := fun v => by
    have := ((((hasDerivAt_sigmoid v).const_mul 2).sub_const 1).sub ((hasDerivAt_id v).const_mul a))
    convert this using 1
    · funext w; simp [χ]
    · simp
  have hmono : MonotoneOn χ (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun v _ => (hd v).continuousAt.continuousWithinAt
    · exact fun v _ => (hd v).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [(hd v).deriv]
      have h1 := two_sigmoid_sub_one_lt hv.1
      have h2 := one_half_lt_sigmoid hv.1
      have h3 : v ^ 2 < u ^ 2 := by nlinarith [hv.1, hv.2]
      nlinarith
  have := hmono (left_mem_Icc.2 hu) (right_mem_Icc.2 hu) hu
  simp only [χ, sigmoid_zero'] at this
  linarith

/-- **For every real $\varepsilon$, the update keeps a split with both links used in $(0, 1)$,
commutes with exchanging the two links, and keeps the even split $1/2$.** One unit of traffic splits
between two links whose latency equals their load, a share $x$ on the first and $1 - x$ on the
second, and every driver updates by multiplicative weights with the step $\varepsilon$:
$x \mapsto x e^{-\varepsilon x}/(x e^{-\varepsilon x} + (1 - x) e^{-\varepsilon(1 - x)})$. For every
real $\varepsilon$ and every $x \in (0, 1)$:

1. the new share is in $(0, 1)$;
2. the new share from $1 - x$ is $1$ minus the new share from $x$;
3. the new share from $1/2$ is $1/2$.

Source: derived here. -/
theorem mwuStep_mem_Ioo (ε : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    mwuStep ε x ∈ Ioo (0 : ℝ) 1 ∧ mwuStep ε (1 - x) = 1 - mwuStep ε x ∧
      mwuStep ε (1 / 2) = 1 / 2 := by
  have h0 : 0 < x := hx.1
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have ha : 0 < x * exp (-ε * x) := by positivity
  have hb : 0 < (1 - x) * exp (-ε * (1 - x)) := by positivity
  refine ⟨⟨div_pos ha (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_, ?_⟩
  · unfold mwuStep
    rw [show (1 : ℝ) - (1 - x) = x by ring]
    field_simp
    ring
  · unfold mwuStep
    have : 0 < exp (-ε * (1 / 2)) := exp_pos _
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring

-- For `0 < ε ≤ 4` the step strictly decreases `|u|` off `0`.
private lemma abs_step_lt {ε u : ℝ} (hε : 0 < ε) (h4 : ε ≤ 4) (hu : 0 < u) : |step ε u| < u := by
  have h1 := two_sigmoid_sub_one_lt hu
  have h2 := one_half_lt_sigmoid hu
  unfold step
  rw [abs_lt]
  constructor <;> nlinarith

-- `|step ε u|` depends only on `|u|`.
private lemma abs_step_abs (ε u : ℝ) : |step ε (|u|)| = |step ε u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, step_neg, abs_neg]

-- With `0 < ε ≤ 4` every orbit of `step` tends to `0`.
private lemma tendsto_iterate_step {ε : ℝ} (hε : 0 < ε) (h4 : ε ≤ 4) (u : ℝ) :
    Tendsto (fun t => (step ε)^[t] u) atTop (𝓝 0) := by
  set r : ℕ → ℝ := fun t => |(step ε)^[t] u| with hr
  have hG : Continuous fun v => |step ε v| := by
    unfold step; fun_prop
  have hrs : ∀ t, r (t + 1) = |step ε (r t)| := fun t => by
    simp only [hr, Function.iterate_succ_apply']
    exact (abs_step_abs _ _).symm
  have hle : ∀ v, 0 ≤ v → |step ε v| ≤ v := fun v hv => by
    rcases hv.lt_or_eq with h | h
    · exact (abs_step_lt hε h4 h).le
    · subst h; simp [step]
  have hanti : Antitone r := antitone_nat_of_succ_le fun t => by
    rw [hrs]; exact hle _ (abs_nonneg _)
  have hbdd : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨t, rfl⟩; exact abs_nonneg _⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ t, r t
  have hL0 : 0 ≤ L := le_ciInf fun t => abs_nonneg _
  have h1 : Tendsto (fun t => r (t + 1)) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun t => r (t + 1)) atTop (𝓝 |step ε L|) := by
    simp only [hrs]; exact (hG.tendsto L).comp hlim
  have hfix : |step ε L| = L := tendsto_nhds_unique h2 h1
  have hL : L = 0 := by
    by_contra hne
    have := abs_step_lt hε h4 (lt_of_le_of_ne hL0 (Ne.symm hne))
    linarith
  rw [hL] at hlim
  exact tendsto_zero_iff_abs_tendsto_zero _ |>.2 hlim

-- The period-two point of `step` for `ε > 4`.
private lemma exists_step_eq_neg {ε : ℝ} (hε : 4 < ε) :
    ∃ u, 0 < u ∧ step ε u = -u := by
  set a := 1 / ε + 1 / 4
  set u₁ := min 1 (2 - 8 / ε)
  have hε0 : 0 < ε := by linarith
  have h8 : 0 < 2 - 8 / ε := by
    rw [sub_pos, div_lt_iff₀ hε0]; linarith
  have hu₁ : 0 < u₁ := lt_min one_pos h8
  have hu₁1 : u₁ ≤ 1 := min_le_left _ _
  have hu₁sq : u₁ ^ 2 ≤ 4 - 8 * a := by
    have : u₁ ^ 2 ≤ u₁ := by nlinarith
    have : u₁ ≤ 2 - 8 / ε := min_le_right _ _
    have e : 4 - 8 * a = 2 - 8 / ε := by simp only [a]; ring
    linarith
  set ψ : ℝ → ℝ := fun v => ε * (2 * sigmoid v - 1) - 2 * v
  have hψ1 : 0 < ψ u₁ := by
    have h := le_two_sigmoid_sub_one hu₁.le hu₁sq
    have : ε * a = 1 + ε / 4 := by simp only [a]; field_simp
    simp only [ψ]
    nlinarith
  have hψ2 : ψ ε < 0 := by
    simp only [ψ]
    nlinarith [sigmoid_lt_one ε]
  have hcont : ContinuousOn ψ (Icc u₁ ε) := by
    apply Continuous.continuousOn; simp only [ψ]; fun_prop
  obtain ⟨u, hu, hψu⟩ := intermediate_value_Ioo' (by linarith) hcont ⟨hψ2, hψ1⟩
  refine ⟨u, hu₁.trans hu.1, ?_⟩
  simp only [ψ] at hψu
  unfold step
  linarith

/-- **For $\varepsilon > 4$, some share $x^* \in (1/2, 1)$ is sent to $1 - x^*$ and back to $x^*$.**
One unit of traffic splits between two links whose latency equals their load, a share $x$ on the
first and $1 - x$ on the second, and every driver updates by multiplicative weights with the step
$\varepsilon$:
$x \mapsto x e^{-\varepsilon x}/(x e^{-\varepsilon x} + (1 - x) e^{-\varepsilon(1 - x)})$. Let
$\varepsilon > 4$. There is $x^* \in (1/2, 1)$ whose new share is $1 - x^*$ and such that the new
share from $1 - x^*$ is $x^*$.

Source: in substance, the cycles of G. Palaiopanos, I. Panageas and G. Piliouras, *Multiplicative
weights update with constant step-size in congestion games: convergence, limit cycles and chaos*,
Advances in Neural Information Processing Systems 30 (2017), and, for routing on two links with
linear latencies, the cycle of period two beyond the threshold of convergence, in T. Chotibut, F.
Falniowski, M. Misiurewicz and G. Piliouras, *The route to chaos in routing games: when is price of
anarchy too optimistic?*, Advances in Neural Information Processing Systems 33 (2020). Derived here:
the cycle of period two for two links whose latency equals their load. -/
theorem exists_period_two {ε : ℝ} (hε : 4 < ε) :
    ∃ x ∈ Ioo (1 / 2 : ℝ) 1, mwuStep ε x = 1 - x ∧ mwuStep ε (1 - x) = x := by
  obtain ⟨u, hu, hstep⟩ := exists_step_eq_neg hε
  have hx : sigmoid u ∈ Ioo (0 : ℝ) 1 := ⟨sigmoid_pos u, sigmoid_lt_one u⟩
  have hf : mwuStep ε (sigmoid u) = 1 - sigmoid u := by
    rw [mwuStep_sigmoid, hstep, sigmoid_neg]
  refine ⟨sigmoid u, ⟨one_half_lt_sigmoid hu, sigmoid_lt_one u⟩, hf, ?_⟩
  rw [(mwuStep_mem_Ioo ε hx).2.1, hf]
  ring

/-- **For $\varepsilon > 0$, the shares converge to $1/2$ from every start with both links used
exactly when $\varepsilon \le 4$.** One unit of traffic splits between two links whose latency
equals their load, a share $x$ on the first and $1 - x$ on the second, and every driver updates by
multiplicative weights with the step $\varepsilon$:
$x \mapsto x e^{-\varepsilon x}/(x e^{-\varepsilon x} + (1 - x) e^{-\varepsilon(1 - x)})$. Let
$\varepsilon > 0$. The iterates of the update from $x_0$ tend to $1/2$ for every $x_0 \in (0, 1)$ if
and only if $\varepsilon \le 4$.

Source: in substance, the change from convergence to cycles as the step grows, in G. Palaiopanos, I.
Panageas and G. Piliouras, *Multiplicative weights update with constant step-size in congestion
games: convergence, limit cycles and chaos*, Advances in Neural Information Processing Systems 30
(2017), and, for routing on two links with linear latencies, the threshold of convergence to the
equilibrium and the cycle of period two beyond it, in T. Chotibut, F. Falniowski, M. Misiurewicz and
G. Piliouras, *The route to chaos in routing games: when is price of anarchy too optimistic?*,
Advances in Neural Information Processing Systems 33 (2020). Derived here: the statement with the
threshold $4$ for two links whose latency equals their load. -/
theorem tendsto_iterate_mwuStep_iff {ε : ℝ} (hε : 0 < ε) :
    (∀ x₀ ∈ Ioo (0 : ℝ) 1, Tendsto (fun t => (mwuStep ε)^[t] x₀) atTop (𝓝 (1 / 2))) ↔ ε ≤ 4 := by
  constructor
  · intro h
    by_contra h4
    replace h4 := not_le.1 h4
    obtain ⟨x, hx, hf1, hf2⟩ := exists_period_two h4
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hper : ∀ t, (mwuStep ε)^[2 * t] x = x := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [show 2 * (t + 1) = 2 + 2 * t by ring, Function.iterate_add_apply, ih]
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hf1, hf2]
    have hlim := (h x hx').comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
    have : Tendsto (fun _ : ℕ => x) atTop (𝓝 (1 / 2)) := by
      refine hlim.congr fun t => ?_
      simp only [Function.comp_apply, id]
      exact hper t
    have := tendsto_nhds_unique tendsto_const_nhds this
    linarith [hx.1]
  · intro h4 x₀ hx₀
    have h := (continuous_sigmoid.tendsto 0).comp (tendsto_iterate_step hε h4 (log (x₀ / (1 - x₀))))
    rw [sigmoid_zero'] at h
    refine h.congr fun t => ?_
    simp only [Function.comp_apply]
    rw [← iterate_sigmoid, sigmoid_log x₀ hx₀]

-- For `ε > 4`, `step` pushes small nonzero values away from `0` by the factor `ε/4`.
private lemma le_abs_step {ε u : ℝ} (hε : 4 < ε) (hu : |u| ≤ min 1 (2 - 8 / ε)) :
    ε / 4 * |u| ≤ |step ε u| := by
  have hε0 : 0 < ε := by linarith
  have key : ∀ v, 0 ≤ v → v ≤ min 1 (2 - 8 / ε) → ε / 4 * v ≤ |step ε v| := by
    intro v hv hvm
    set a := 1 / ε + 1 / 4
    have hv1 : v ≤ 1 := hvm.trans (min_le_left _ _)
    have hvsq : v ^ 2 ≤ 4 - 8 * a := by
      have : v ^ 2 ≤ v := by nlinarith
      have : v ≤ 2 - 8 / ε := hvm.trans (min_le_right _ _)
      have e : 4 - 8 * a = 2 - 8 / ε := by simp only [a]; ring
      linarith
    have h := le_two_sigmoid_sub_one hv hvsq
    have : ε * a = 1 + ε / 4 := by simp only [a]; field_simp
    unfold step
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h] at hu ⊢; exact key u h hu
  · have := key (-u) (by linarith) (by rwa [abs_of_nonpos h] at hu)
    rw [step_neg, abs_neg] at this
    rwa [abs_of_nonpos h]

/-- **For $\varepsilon > 4$, the shares from a start with both links used converge to $1/2$ only if
they reach $1/2$ after finitely many steps.** One unit of traffic splits between two links whose
latency equals their load, a share $x$ on the first and $1 - x$ on the second, and every driver
updates by multiplicative weights with the step $\varepsilon$:
$x \mapsto x e^{-\varepsilon x}/(x e^{-\varepsilon x} + (1 - x) e^{-\varepsilon(1 - x)})$. Let
$\varepsilon > 4$ and $x_0 \in (0, 1)$. If the iterates of the update from $x_0$ tend to $1/2$, then
one of them equals $1/2$.

Source: derived here. -/
theorem exists_iterate_eq_half_of_tendsto {ε : ℝ} (hε : 4 < ε) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (h : Tendsto (fun t => (mwuStep ε)^[t] x₀) atTop (𝓝 (1 / 2))) :
    ∃ t, (mwuStep ε)^[t] x₀ = 1 / 2 := by
  set u₀ := log (x₀ / (1 - x₀))
  set v : ℕ → ℝ := fun t => (step ε)^[t] u₀ with hv
  have hx : ∀ t, (mwuStep ε)^[t] x₀ = sigmoid (v t) := fun t => by
    rw [← sigmoid_log x₀ hx₀, iterate_sigmoid]
  -- the logits tend to `0`
  have hlogit : ContinuousAt (fun y : ℝ => log (y / (1 - y))) (1 / 2) := by
    apply ContinuousAt.log _ (by norm_num)
    exact continuousAt_id.div (continuousAt_const.sub continuousAt_id)
      (by show (1 : ℝ) - 1 / 2 ≠ 0; norm_num)
  have hv0 : Tendsto v atTop (𝓝 0) := by
    have := hlogit.tendsto.comp h
    rw [show log ((1 / 2 : ℝ) / (1 - 1 / 2)) = 0 by norm_num] at this
    refine this.congr fun t => ?_
    simp only [Function.comp_apply, hx, log_sigmoid_div]
  by_contra hne
  push Not at hne
  have hne' : ∀ t, v t ≠ 0 := fun t h0 => hne t (by rw [hx, h0, sigmoid_zero'])
  set δ := min 1 (2 - 8 / ε)
  have hδ : 0 < δ := by
    have hε0 : 0 < ε := by linarith
    refine lt_min one_pos ?_
    rw [sub_pos, div_lt_iff₀ hε0]; linarith
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 hv0) δ hδ
  have hsmall : ∀ t ≥ T, |v t| ≤ δ := fun t ht => by
    have := hT t ht
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  have hgrow : ∀ k, (ε / 4) ^ k * |v T| ≤ |v (T + k)| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : v (T + (k + 1)) = step ε (v (T + k)) := by
        simp only [hv, ← add_assoc, Function.iterate_succ_apply']
      rw [hstep, pow_succ]
      have := le_abs_step hε (hsmall (T + k) (Nat.le_add_right _ _))
      have h4 : 0 ≤ ε / 4 := by linarith
      nlinarith
  have hvT : 0 < |v T| := abs_pos.2 (hne' T)
  have hpow : Tendsto (fun k : ℕ => (ε / 4) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  obtain ⟨k, hk⟩ := (hpow.eventually_gt_atTop (δ / |v T|)).exists
  have h1 := hgrow k
  have h2 := hsmall (T + k) (Nat.le_add_right _ _)
  rw [div_lt_iff₀ hvT] at hk
  linarith

end MathlibExt.GameTheory.TwoLinkMultiplicativeWeights
