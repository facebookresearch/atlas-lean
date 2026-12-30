/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.FiniteHorizon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CSLibExt.MachineLearning.HedgeHoeffding
import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Risk-sensitive Markov decision processes

A finite-horizon Markov decision process with real rewards is evaluated by the exponential
utility of its total reward: a policy $\pi$ started at $s$ has value
$J^\beta_\pi(s) = \frac1\beta \log E^\pi_s[\exp(\beta \sum_{t < H} r(s_t, a_t))]$, with
$\beta < 0$ for risk aversion and $\beta > 0$ for risk seeking.

* `riskSensitive_bellman`: the values $V_k$ of the recursion
  $V_{k+1}(s) = \max_a (r(s, a) + \frac1\beta \log \sum_y P(y \mid s, a) e^{\beta V_k(y)})$ bound
  $J^\beta_\pi$ for every history-dependent randomized policy, and a deterministic Markov
  policy attains them.
* `riskSensitive_robust_gap`: the certainty equivalent in the recursion is the value of a choice
  of the next-state law at a relative-entropy price (a minimum for $\beta < 0$, a maximum for
  $\beta > 0$), and $J^\beta_\pi$ and $V_H$ differ from their risk-neutral counterparts by at most
  $|\beta| (H R)^2 / 8$ when the rewards lie in an interval of length $R$.

## Implementation notes

The expectations over histories are given by their recursions over histories (a history is the
list of past state–action pairs): the exponential moments `W` and the expected total rewards `G`
are hypotheses that determine them. The variational formula is Gibbs's inequality, taken from
`KLRegularizedReward.sub_eq_log_partitionFunction_sub_klDiv`. The risk-neutral gap follows the
proof of Hoeffding's lemma along the recursion: `W` stays below the chord of $x \mapsto e^{\beta x}$
on $[H m, H (m + R)]$ at the expected total reward, and `Hedge.hoeffding_core` bounds the chord.

## References

* R. A. Howard and J. E. Matheson, *Risk-sensitive Markov decision processes*, Management Science
  18(7), 356–369, 1972 (not read; unverified).
* [T. Osogami, *Robustness and Risk-Sensitivity in Markov Decision Processes*, Advances in Neural
  Information Processing Systems 25, 2012][osogami2012robustness] (read: Section 3).
* S. R. S. Varadhan, *Large deviations*, Annals of Probability 36(2), 397–419, 2008 (read: Section
  2, in arXiv:0804.2330).
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58, 13–30, 1963, (4.12)–(4.16), p. 22 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.RiskSensitive

open Finset

section Weights

variable {ι : Type*} [Fintype ι]

-- A weighted sum of positive numbers, with nonnegative weights summing to one, is positive.
private lemma sum_mul_pos {p f : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hf : ∀ i, 0 < f i) : 0 < ∑ i, p i * f i := by
  have hne : ∑ i, p i ≠ 0 := by rw [h1]; exact one_ne_zero
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j) (hf j).le)
    ⟨i, mem_univ i, mul_pos (lt_of_le_of_ne (hp i) (Ne.symm hi)) (hf i)⟩

-- The certainty equivalent `log (∑ i, p i * exp (β * c i)) / β` of the values `c` under the
-- weights `p`.
private noncomputable def ce (β : ℝ) (p c : ι → ℝ) : ℝ :=
  Real.log (∑ i, p i * Real.exp (β * c i)) / β

-- The certainty equivalent is nondecreasing in the values, for both signs of `β`.
private lemma ce_mono {β : ℝ} {p c c' : ι → ℝ} (hβ : β ≠ 0) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (hc : ∀ i, c i ≤ c' i) : ce β p c ≤ ce β p c' := by
  have hpos : ∀ d : ι → ℝ, 0 < ∑ i, p i * Real.exp (β * d i) :=
    fun d => sum_mul_pos hp h1 fun i => Real.exp_pos _
  unfold ce
  rw [div_eq_mul_inv, div_eq_mul_inv]
  rcases lt_or_gt_of_ne hβ with hneg | hpos'
  · refine mul_le_mul_of_nonpos_right ?_ (inv_nonpos.2 hneg.le)
    refine Real.log_le_log (hpos c') (sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (hc i) hneg.le)) (hp i)
  · refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hpos'.le)
    refine Real.log_le_log (hpos c) (sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hc i) hpos'.le)) (hp i)

-- The certainty equivalent of a constant is that constant.
private lemma ce_const {β : ℝ} {p : ι → ℝ} (hβ : β ≠ 0) (h1 : ∑ i, p i = 1) (m : ℝ) :
    ce β p (fun _ => m) = m := by
  unfold ce
  rw [← Finset.sum_mul, h1, one_mul, Real.log_exp]
  field_simp

-- The certainty equivalent of values that equal `m` wherever the weight is nonzero is `m`.
private lemma ce_eq_of_support {β : ℝ} {p c : ι → ℝ} (hβ : β ≠ 0) (h1 : ∑ i, p i = 1) {m : ℝ}
    (hc : ∀ i, p i ≠ 0 → c i = m) : ce β p c = m := by
  have e : ∑ i, p i * Real.exp (β * c i) = ∑ i, p i * Real.exp (β * m) :=
    sum_congr rfl fun i _ => by
      by_cases hi : p i = 0
      · rw [hi, zero_mul, zero_mul]
      · rw [hc i hi]
  have := ce_const hβ h1 m
  unfold ce at this ⊢
  rw [e, this]

-- The certainty equivalent is at most every upper bound of the values.
private lemma ce_le {β : ℝ} {p c : ι → ℝ} (hβ : β ≠ 0) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) {m : ℝ} (hc : ∀ i, c i ≤ m) : ce β p c ≤ m :=
  (ce_mono hβ hp h1 hc).trans_eq (ce_const hβ h1 m)

-- `exp (β * ce β p c)` is the exponential moment.
private lemma exp_mul_ce {β : ℝ} {p : ι → ℝ} (hβ : β ≠ 0) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (c : ι → ℝ) :
    Real.exp (β * ce β p c) = ∑ i, p i * Real.exp (β * c i) := by
  unfold ce
  rw [show β * (Real.log (∑ i, p i * Real.exp (β * c i)) / β) =
    Real.log (∑ i, p i * Real.exp (β * c i)) by field_simp,
    Real.exp_log (sum_mul_pos hp h1 fun i => Real.exp_pos _)]

-- Jensen's inequality for the exponential function.
private lemma exp_sum_le {p x : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    Real.exp (∑ i, p i * x i) ≤ ∑ i, p i * Real.exp (x i) := by
  have := convexOn_exp.map_sum_le (t := univ) (w := p) (p := x) (fun i _ => hp i) h1
    (fun i _ => Set.mem_univ _)
  simpa [smul_eq_mul] using this

end Weights

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {β : ℝ}

-- The exponential moments of a history-dependent policy are positive.
omit [Nonempty A] in
private lemma W_pos (hM : M.Stochastic) {pol : List (S × A) → S → A → ℝ}
    (hpol0 : ∀ h s a, 0 ≤ pol h s a) (hpol1 : ∀ h s, ∑ a, pol h s a = 1)
    {W : ℕ → List (S × A) → S → ℝ} (hW0 : ∀ h s, W 0 h s = 1)
    (hW : ∀ k h s, W (k + 1) h s = ∑ a, pol h s a *
      (Real.exp (β * M.reward s a) * ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y)) :
    ∀ k h s, 0 < W k h s := by
  intro k
  induction k with
  | zero => intro h s; rw [hW0]; exact one_pos
  | succ k ih =>
    intro h s
    rw [hW]
    exact sum_mul_pos (hpol0 h s) (hpol1 h s) fun a =>
      mul_pos (Real.exp_pos _) (sum_mul_pos (hM.1 s a) (hM.2 s a) fun y => ih _ y)

-- One step of the exponential-moment recursion, written with certainty equivalents.
omit [Nonempty A] in
private lemma log_W_succ (hM : M.Stochastic) (hβ : β ≠ 0) {pol : List (S × A) → S → A → ℝ}
    (hpol0 : ∀ h s a, 0 ≤ pol h s a) (hpol1 : ∀ h s, ∑ a, pol h s a = 1)
    {W : ℕ → List (S × A) → S → ℝ} (hW0 : ∀ h s, W 0 h s = 1)
    (hW : ∀ k h s, W (k + 1) h s = ∑ a, pol h s a *
      (Real.exp (β * M.reward s a) * ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y))
    (k : ℕ) (h : List (S × A)) (s : S) :
    Real.log (W (k + 1) h s) / β = ce β (pol h s) fun a => M.reward s a +
      ce β (M.prob s a) fun y => Real.log (W k (h ++ [(s, a)]) y) / β := by
  have hWp := W_pos hM hpol0 hpol1 hW0 hW
  have e : W (k + 1) h s = ∑ a, pol h s a * Real.exp (β * (M.reward s a +
      ce β (M.prob s a) fun y => Real.log (W k (h ++ [(s, a)]) y) / β)) := by
    rw [hW]
    refine sum_congr rfl fun a _ => ?_
    have hin : ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y = ∑ y, M.prob s a y *
        Real.exp (β * (Real.log (W k (h ++ [(s, a)]) y) / β)) :=
      sum_congr rfl fun y _ => by
        rw [show β * (Real.log (W k (h ++ [(s, a)]) y) / β) =
          Real.log (W k (h ++ [(s, a)]) y) by field_simp, Real.exp_log (hWp _ _ _)]
    rw [hin, ← exp_mul_ce hβ (hM.1 s a) (hM.2 s a), ← Real.exp_add, mul_add]
  rw [e]
  rfl

-- Every policy is bounded by the recursion (item 1 of `riskSensitive_bellman`).
private lemma bellman_le (hM : M.Stochastic) (hβ : β ≠ 0) {V : ℕ → S → ℝ}
    (hV0 : ∀ s, V 0 s = 0)
    (hV : ∀ k s, V (k + 1) s = univ.sup' univ_nonempty fun a =>
      M.reward s a + Real.log (∑ y, M.prob s a y * Real.exp (β * V k y)) / β)
    {pol : List (S × A) → S → A → ℝ} (hpol0 : ∀ h s a, 0 ≤ pol h s a)
    (hpol1 : ∀ h s, ∑ a, pol h s a = 1) {W : ℕ → List (S × A) → S → ℝ}
    (hW0 : ∀ h s, W 0 h s = 1)
    (hW : ∀ k h s, W (k + 1) h s = ∑ a, pol h s a *
      (Real.exp (β * M.reward s a) * ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y)) :
    ∀ k h s, Real.log (W k h s) / β ≤ V k s := by
  intro k
  induction k with
  | zero => intro h s; rw [hW0, hV0, Real.log_one, zero_div]
  | succ k ih =>
    intro h s
    rw [log_W_succ hM hβ hpol0 hpol1 hW0 hW, hV]
    refine ce_le hβ (hpol0 h s) (hpol1 h s) fun a => ?_
    refine le_trans ?_ (le_sup' _ (mem_univ a))
    exact add_le_add le_rfl (ce_mono hβ (hM.1 s a) (hM.2 s a) fun y => ih _ y)

-- A policy that plays only maximizing actions attains the recursion (item 2).
omit [Nonempty A] in
private lemma bellman_eq (hM : M.Stochastic) (hβ : β ≠ 0) {V : ℕ → S → ℝ}
    (hV0 : ∀ s, V 0 s = 0) {pol : List (S × A) → S → A → ℝ}
    (hpol1 : ∀ h s, ∑ a, pol h s a = 1) {W : ℕ → List (S × A) → S → ℝ}
    (hW0 : ∀ h s, W 0 h s = 1)
    (hW : ∀ k h s, W (k + 1) h s = ∑ a, pol h s a *
      (Real.exp (β * M.reward s a) * ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y)) {H : ℕ}
    (hmax : ∀ h s a, h.length < H → pol h s a ≠ 0 →
      M.reward s a + Real.log (∑ y, M.prob s a y * Real.exp (β * V (H - 1 - h.length) y)) / β =
        V (H - h.length) s) :
    ∀ k h, h.length + k = H → ∀ s, W k h s = Real.exp (β * V k s) := by
  intro k
  induction k with
  | zero => intro h _ s; rw [hW0, hV0, mul_zero, Real.exp_zero]
  | succ k ih =>
    intro h hh s
    rw [hW]
    have hk1 : H - 1 - h.length = k := by omega
    have hk2 : H - h.length = k + 1 := by omega
    have hterm : ∀ a, pol h s a * (Real.exp (β * M.reward s a) *
        ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y) =
        pol h s a * Real.exp (β * V (k + 1) s) := by
      intro a
      by_cases ha : pol h s a = 0
      · rw [ha, zero_mul, zero_mul]
      have hb := hmax h s a (by omega) ha
      rw [hk1, hk2] at hb
      have hin : ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y =
          ∑ y, M.prob s a y * Real.exp (β * V k y) :=
        sum_congr rfl fun y _ => by rw [ih _ (by simp; omega) y]
      have hc := exp_mul_ce hβ (hM.1 s a) (hM.2 s a) (V k)
      unfold ce at hc
      rw [hin, ← hb, mul_add, Real.exp_add, hc]
    rw [sum_congr rfl fun a _ => hterm a, ← sum_mul, hpol1, one_mul]

-- A deterministic Markov policy taking maximizing actions (item 3).
private lemma exists_greedy [DecidableEq A] (V : ℕ → S → ℝ)
    (hV : ∀ k s, V (k + 1) s = univ.sup' univ_nonempty fun a =>
      M.reward s a + Real.log (∑ y, M.prob s a y * Real.exp (β * V k y)) / β) (H : ℕ) :
    ∃ σ : ℕ → S → A, ∀ (h : List (S × A)) s a, h.length < H →
      (if a = σ (H - h.length) s then (1 : ℝ) else 0) ≠ 0 →
      M.reward s a + Real.log (∑ y, M.prob s a y * Real.exp (β * V (H - 1 - h.length) y)) / β =
        V (H - h.length) s := by
  choose g hg using fun (k : ℕ) (s : S) => exists_max_image univ
    (fun a => M.reward s a + Real.log (∑ y, M.prob s a y * Real.exp (β * V k y)) / β)
    univ_nonempty
  refine ⟨fun k s => g (k - 1) s, fun h s a hlt ha => ?_⟩
  have haeq : a = g (H - h.length - 1) s := by
    by_contra hne
    exact ha (by simp [hne])
  have hk : H - h.length = (H - 1 - h.length) + 1 := by omega
  have hk' : H - h.length - 1 = H - 1 - h.length := by omega
  rw [hk'] at haeq
  subst haeq
  rw [hk, hV]
  exact le_antisymm (le_sup' (fun b => M.reward s b + Real.log (∑ y, M.prob s b y *
    Real.exp (β * V (H - 1 - h.length) y)) / β) (mem_univ _))
    (sup'_le _ _ fun b _ => (hg _ s).2 b (mem_univ b))

-- Gibbs's inequality for probability vectors, from `sub_eq_log_partitionFunction_sub_klDiv`.
omit [Fintype A] [Nonempty A] in
private lemma gibbs_le {p q f : S → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) (hqp : ∀ y, p y = 0 → q y = 0) :
    ∑ y, q y * f y - ∑ y, q y * Real.log (q y / p y) ≤
      Real.log (∑ y, p y * Real.exp (f y)) := by
  classical
  let _ : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  let P : PMF S := PMF.ofFintype (fun y => ENNReal.ofReal (p y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hp0 y, hp1, ENNReal.ofReal_one])
  let Q : PMF S := PMF.ofFintype (fun y => ENNReal.ofReal (q y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hq0 y, hq1, ENNReal.ofReal_one])
  have hP : ∀ y, (P y).toReal = p y := fun y => by
    simp only [P, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp0 y)]
  have hQ : ∀ y, (Q y).toReal = q y := fun y => by
    simp only [Q, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq0 y)]
  have h := Cslib.MachineLearning.KLRegularizedReward.sub_eq_log_partitionFunction_sub_klDiv
    (X := Unit) (fun z => f z.2) (fun _ => P) one_ne_zero () (δ := Q) (fun y hy => by
      have h' : ENNReal.ofReal (p y) = 0 := by simpa only [P, PMF.ofFintype_apply] using hy
      have hpy : p y = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 h') (hp0 y)
      simp only [Q, PMF.ofFintype_apply, hqp y hpy, ENNReal.ofReal_zero])
  simp only [Cslib.MachineLearning.KLRegularizedReward.partitionFunction, hP, hQ, one_mul,
    div_one] at h
  have hk := ENNReal.toReal_nonneg (a := InformationTheory.klDiv Q.toMeasure
    (Cslib.MachineLearning.KLRegularizedReward.optimalPolicy (fun z : Unit × S => f z.2)
      (fun _ => P) 1 ()).toMeasure)
  linarith

-- The tilted vector `p y * exp (f y) / Z` attains Gibbs's inequality.
omit [Fintype A] [Nonempty A] in
private lemma gibbs_tilted {p f : S → ℝ} {Z : ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hZ : Z = ∑ y, p y * Real.exp (f y)) :
    (∀ y, 0 ≤ p y * Real.exp (f y) / Z) ∧ ∑ y, p y * Real.exp (f y) / Z = 1 ∧
      (∀ y, p y = 0 → p y * Real.exp (f y) / Z = 0) ∧
      ∑ y, p y * Real.exp (f y) / Z * f y -
        ∑ y, p y * Real.exp (f y) / Z * Real.log (p y * Real.exp (f y) / Z / p y) =
          Real.log Z := by
  have hZp : 0 < Z := hZ ▸ sum_mul_pos hp0 hp1 fun y => Real.exp_pos _
  have hsum : ∑ y, p y * Real.exp (f y) / Z = 1 := by
    rw [← sum_div, ← hZ, div_self hZp.ne']
  refine ⟨fun y => div_nonneg (mul_nonneg (hp0 y) (Real.exp_pos _).le) hZp.le, hsum,
    fun y hy => by rw [hy, zero_mul, zero_div], ?_⟩
  have hterm : ∀ y, p y * Real.exp (f y) / Z * Real.log (p y * Real.exp (f y) / Z / p y) =
      p y * Real.exp (f y) / Z * f y - p y * Real.exp (f y) / Z * Real.log Z := by
    intro y
    by_cases hpy : p y = 0
    · simp [hpy]
    · rw [show p y * Real.exp (f y) / Z / p y = Real.exp (f y) / Z by field_simp,
        Real.log_div (Real.exp_pos _).ne' hZp.ne', Real.log_exp]
      ring
  rw [sum_congr rfl fun y _ => hterm y, sum_sub_distrib, ← sum_mul, hsum]
  ring

-- Jensen's inequality along the recursion: `exp (β * G) ≤ W`.
omit [Nonempty A] in
private lemma exp_le_W (hM : M.Stochastic) {pol : List (S × A) → S → A → ℝ}
    (hpol0 : ∀ h s a, 0 ≤ pol h s a) (hpol1 : ∀ h s, ∑ a, pol h s a = 1)
    {W : ℕ → List (S × A) → S → ℝ} (hW0 : ∀ h s, W 0 h s = 1)
    (hW : ∀ k h s, W (k + 1) h s = ∑ a, pol h s a *
      (Real.exp (β * M.reward s a) * ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y))
    {G : ℕ → List (S × A) → S → ℝ} (hG0 : ∀ h s, G 0 h s = 0)
    (hG : ∀ k h s, G (k + 1) h s = ∑ a, pol h s a *
      (M.reward s a + ∑ y, M.prob s a y * G k (h ++ [(s, a)]) y)) :
    ∀ k h s, Real.exp (β * G k h s) ≤ W k h s := by
  intro k
  induction k with
  | zero => intro h s; rw [hW0, hG0, mul_zero, Real.exp_zero]
  | succ k ih =>
    intro h s
    have hin : ∀ a, β * (M.reward s a + ∑ y, M.prob s a y * G k (h ++ [(s, a)]) y) =
        ∑ y, M.prob s a y * (β * M.reward s a + β * G k (h ++ [(s, a)]) y) := by
      intro a
      have e : ∀ y, M.prob s a y * (β * M.reward s a + β * G k (h ++ [(s, a)]) y) =
          β * M.reward s a * M.prob s a y + β * (M.prob s a y * G k (h ++ [(s, a)]) y) :=
        fun y => by ring
      rw [sum_congr rfl fun y _ => e y, sum_add_distrib, ← mul_sum, ← mul_sum, hM.2 s a]
      ring
    calc Real.exp (β * G (k + 1) h s)
        = Real.exp (∑ a, pol h s a * ∑ y, M.prob s a y *
            (β * M.reward s a + β * G k (h ++ [(s, a)]) y)) := by
          rw [hG, mul_sum]
          exact congrArg Real.exp (sum_congr rfl fun a _ => by rw [← hin a]; ring)
      _ ≤ ∑ a, pol h s a * Real.exp (∑ y, M.prob s a y *
            (β * M.reward s a + β * G k (h ++ [(s, a)]) y)) := exp_sum_le (hpol0 h s) (hpol1 h s)
      _ ≤ ∑ a, pol h s a * (Real.exp (β * M.reward s a) *
            ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y) := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hpol0 h s a)
          refine (exp_sum_le (hM.1 s a) (hM.2 s a)).trans ?_
          rw [mul_sum]
          refine sum_le_sum fun y _ => ?_
          have := mul_le_mul_of_nonneg_left (ih (h ++ [(s, a)]) y)
            (mul_nonneg (hM.1 s a y) (Real.exp_pos (β * M.reward s a)).le)
          rw [Real.exp_add]
          linarith
      _ = W (k + 1) h s := (hW k h s).symm

-- One step of the chord bound: convexity of `exp` at three points.
private lemma box_le (t : ℝ) (k : ℕ) {ρ θ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (t * ρ) * (1 - θ + θ * Real.exp (t * k)) ≤
      1 - (ρ + k * θ) / (k + 1) + (ρ + k * θ) / (k + 1) * Real.exp (t * (k + 1)) := by
  have hK : (0 : ℝ) < k + 1 := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have c1 : Real.exp (t * ρ) ≤ 1 - ρ + ρ * Real.exp t := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t) (sub_nonneg.2 hρ.2) hρ.1
      (sub_add_cancel 1 ρ)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    rwa [mul_comm t ρ]
  have c2 : (k + 1) * Real.exp (t * k) ≤ 1 + k * Real.exp (t * (k + 1)) := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * (k + 1)))
      (div_nonneg zero_le_one hK.le) (div_nonneg hk0 hK.le)
      (by rw [← add_div, add_comm]; exact div_self hK.ne')
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    rw [show (k : ℝ) / (k + 1) * (t * (k + 1)) = t * k by field_simp] at h
    have := mul_le_mul_of_nonneg_left h hK.le
    calc (k + 1) * Real.exp (t * k) ≤ _ := this
      _ = 1 + k * Real.exp (t * (k + 1)) := by field_simp
  have c3 : (k + 1) * Real.exp t ≤ k + Real.exp (t * (k + 1)) := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * (k + 1)))
      (div_nonneg hk0 hK.le) (div_nonneg zero_le_one hK.le)
      (by rw [← add_div]; exact div_self hK.ne')
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    rw [show 1 / ((k : ℝ) + 1) * (t * (k + 1)) = t by field_simp] at h
    have := mul_le_mul_of_nonneg_left h hK.le
    calc (k + 1) * Real.exp t ≤ _ := this
      _ = k + Real.exp (t * (k + 1)) := by field_simp
  have hE : Real.exp t * Real.exp (t * k) = Real.exp (t * (k + 1)) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 ≤ 1 - θ + θ * Real.exp (t * k) := by
    nlinarith [Real.exp_pos (t * k), hθ.1, hθ.2]
  have step1 := mul_le_mul_of_nonneg_right c1 hpos
  have expand : (1 - ρ + ρ * Real.exp t) * (1 - θ + θ * Real.exp (t * k)) =
      (1 - ρ) * (1 - θ) + (1 - ρ) * θ * Real.exp (t * k) + ρ * (1 - θ) * Real.exp t +
        ρ * θ * Real.exp (t * (k + 1)) := by rw [← hE]; ring
  have m2 := mul_le_mul_of_nonneg_left c2 (mul_nonneg (sub_nonneg.2 hρ.2) hθ.1)
  have m3 := mul_le_mul_of_nonneg_left c3 (mul_nonneg hρ.1 (sub_nonneg.2 hθ.2))
  have key : (k + 1) * ((1 - ρ) * (1 - θ) + (1 - ρ) * θ * Real.exp (t * k) +
      ρ * (1 - θ) * Real.exp t + ρ * θ * Real.exp (t * (k + 1))) ≤
      (k + 1) - ρ - k * θ + (ρ + k * θ) * Real.exp (t * (k + 1)) := by
    nlinarith [m2, m3]
  have hrhs : 1 - (ρ + k * θ) / (k + 1) + (ρ + k * θ) / (k + 1) * Real.exp (t * (k + 1)) =
      ((k + 1) - ρ - k * θ + (ρ + k * θ) * Real.exp (t * (k + 1))) / (k + 1) := by
    field_simp
    ring
  rw [hrhs, le_div_iff₀ hK]
  calc Real.exp (t * ρ) * (1 - θ + θ * Real.exp (t * k)) * (k + 1)
      ≤ (1 - ρ + ρ * Real.exp t) * (1 - θ + θ * Real.exp (t * k)) * (k + 1) :=
        mul_le_mul_of_nonneg_right step1 hK.le
    _ ≤ _ := by rw [expand]; linarith [key]

-- Hoeffding's lemma for a two-point law, from `Hedge.hoeffding_core`.
private lemma chord_le_exp {θ s : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    1 - θ + θ * Real.exp s ≤ Real.exp (s * θ + s ^ 2 / 8) := by
  rcases le_or_gt s 0 with hs | hs
  · have := Cslib.MachineLearning.Hedge.hoeffding_core θ s hθ hs
    linarith
  · have h1 : (1 - θ) ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hθ.2, by linarith [hθ.1]⟩
    have hc := Cslib.MachineLearning.Hedge.hoeffding_core (1 - θ) (-s) h1 (by linarith)
    have he : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hm := mul_le_mul_of_nonneg_left hc (Real.exp_pos s).le
    have e2 : Real.exp s * Real.exp (-s * (1 - θ) + (-s) ^ 2 / 8) =
        Real.exp (s * θ + s ^ 2 / 8) := by
      rw [← Real.exp_add]; ring_nf
    calc 1 - θ + θ * Real.exp s = Real.exp s * (1 + (1 - θ) * (Real.exp (-s) - 1)) := by
          linear_combination (θ - 1) * he
      _ ≤ _ := hm
      _ = _ := e2


-- An affine function of a weighted average is the weighted average of its values.
omit [Fintype S] [Fintype A] [Nonempty A] in
private lemma sum_affine {ι : Type*} [Fintype ι] {w x : ι → ℝ} (h1 : ∑ i, w i = 1) (c E : ℝ) :
    ∑ i, w i * (c * (1 - x i + x i * E)) =
      c * (1 - ∑ i, w i * x i + (∑ i, w i * x i) * E) := by
  have e : ∀ i, w i * (c * (1 - x i + x i * E)) = c * w i + c * (E - 1) * (w i * x i) :=
    fun i => by ring
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, ← mul_sum, ← mul_sum, h1]
  ring

-- The chord bound along the recursion: `G = k m + θ k R` and `W` lies below the chord of
-- `x ↦ exp (β x)` on `[k m, k (m + R)]` at `G`.
omit [Nonempty A] in
private lemma chord_bound (hM : M.Stochastic) {m R : ℝ}
    (hr : ∀ s a, M.reward s a ∈ Set.Icc m (m + R)) {pol : List (S × A) → S → A → ℝ}
    (hpol0 : ∀ h s a, 0 ≤ pol h s a) (hpol1 : ∀ h s, ∑ a, pol h s a = 1)
    {W : ℕ → List (S × A) → S → ℝ} (hW0 : ∀ h s, W 0 h s = 1)
    (hW : ∀ k h s, W (k + 1) h s = ∑ a, pol h s a *
      (Real.exp (β * M.reward s a) * ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y))
    {G : ℕ → List (S × A) → S → ℝ} (hG0 : ∀ h s, G 0 h s = 0)
    (hG : ∀ k h s, G (k + 1) h s = ∑ a, pol h s a *
      (M.reward s a + ∑ y, M.prob s a y * G k (h ++ [(s, a)]) y)) :
    ∀ (k : ℕ) h s, ∃ θ ∈ Set.Icc (0 : ℝ) 1, G k h s = k * m + θ * (k * R) ∧
      W k h s ≤ Real.exp (β * (k * m)) * (1 - θ + θ * Real.exp (β * R * k)) := by
  intro k
  induction k with
  | zero =>
    intro h s
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hG0], ?_⟩
    simp [hW0]
  | succ k ih =>
    intro h s
    choose θf hθf using ih
    have hρex : ∀ a, ∃ ρ ∈ Set.Icc (0 : ℝ) 1, M.reward s a = m + ρ * R := by
      intro a
      obtain ⟨h1, h2⟩ := hr s a
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ R by linarith) with hR | hR
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [← hR] at h2; linarith⟩
      · refine ⟨(M.reward s a - m) / R,
          ⟨div_nonneg (by linarith) hR.le, (div_le_one hR).2 (by linarith)⟩, ?_⟩
        field_simp
        ring
    choose ρ hρ using hρex
    have hK : (0 : ℝ) < k + 1 := by positivity
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hPt : ∀ a, ∑ y, M.prob s a y * θf (h ++ [(s, a)]) y ∈ Set.Icc (0 : ℝ) 1 := fun a =>
      ⟨sum_nonneg fun y _ => mul_nonneg (hM.1 s a y) (hθf _ y).1.1,
        (sum_le_sum fun y _ => mul_le_of_le_one_right (hM.1 s a y) (hθf _ y).1.2).trans
          (hM.2 s a).le⟩
    -- The new weight and its average form.
    have hX : ∀ a, ∑ y, M.prob s a y * ((ρ a + k * θf (h ++ [(s, a)]) y) / (k + 1)) =
        (ρ a + k * ∑ y, M.prob s a y * θf (h ++ [(s, a)]) y) / (k + 1) := by
      intro a
      have e : ∀ y, M.prob s a y * ((ρ a + k * θf (h ++ [(s, a)]) y) / (k + 1)) =
          ρ a / (k + 1) * M.prob s a y + k / (k + 1) * (M.prob s a y * θf (h ++ [(s, a)]) y) :=
        fun y => by ring
      rw [sum_congr rfl fun y _ => e y, sum_add_distrib, ← mul_sum, ← mul_sum, hM.2 s a]
      ring
    refine ⟨(∑ a, pol h s a * (ρ a + k * ∑ y, M.prob s a y * θf (h ++ [(s, a)]) y)) / (k + 1),
      ⟨div_nonneg (sum_nonneg fun a _ => mul_nonneg (hpol0 h s a)
        (add_nonneg (hρ a).1.1 (mul_nonneg hk0 (hPt a).1))) hK.le, (div_le_one hK).2 ?_⟩, ?_, ?_⟩
    · calc ∑ a, pol h s a * (ρ a + k * ∑ y, M.prob s a y * θf (h ++ [(s, a)]) y)
          ≤ ∑ a, pol h s a * (1 + k * 1) := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (add_le_add (hρ a).1.2 (mul_le_mul_of_nonneg_left (hPt a).2 hk0)) (hpol0 h s a)
        _ = k + 1 := by rw [← sum_mul, hpol1]; ring
    · rw [hG]
      have e : ∀ a, pol h s a * (M.reward s a + ∑ y, M.prob s a y * G k (h ++ [(s, a)]) y) =
          (m + k * m) * pol h s a +
            R * (pol h s a * (ρ a + k * ∑ y, M.prob s a y * θf (h ++ [(s, a)]) y)) := by
        intro a
        have e' : ∀ y, M.prob s a y * G k (h ++ [(s, a)]) y =
            k * m * M.prob s a y + k * R * (M.prob s a y * θf (h ++ [(s, a)]) y) :=
          fun y => by rw [(hθf _ y).2.1]; ring
        rw [sum_congr rfl fun y _ => e' y, sum_add_distrib, ← mul_sum, ← mul_sum, hM.2 s a,
          (hρ a).2]
        ring
      rw [sum_congr rfl fun a _ => e a, sum_add_distrib, ← mul_sum, ← mul_sum, hpol1]
      push_cast
      field_simp
      ring
    · have hterm : ∀ a y, Real.exp (β * M.reward s a) * W k (h ++ [(s, a)]) y ≤
          Real.exp (β * ((k + 1) * m)) * (1 - (ρ a + k * θf (h ++ [(s, a)]) y) / (k + 1) +
            (ρ a + k * θf (h ++ [(s, a)]) y) / (k + 1) * Real.exp (β * R * (k + 1))) := by
        intro a y
        have hb := box_le (β * R) k (hρ a).1 (hθf (h ++ [(s, a)]) y).1
        have hw := mul_le_mul_of_nonneg_left (hθf (h ++ [(s, a)]) y).2.2
          (Real.exp_pos (β * M.reward s a)).le
        refine hw.trans ?_
        have e : Real.exp (β * M.reward s a) * (Real.exp (β * (k * m)) *
            (1 - θf (h ++ [(s, a)]) y + θf (h ++ [(s, a)]) y * Real.exp (β * R * k))) =
            Real.exp (β * ((k + 1) * m)) * (Real.exp (β * R * ρ a) *
              (1 - θf (h ++ [(s, a)]) y + θf (h ++ [(s, a)]) y * Real.exp (β * R * k))) := by
          have h1 : Real.exp (β * (m + ρ a * R)) * Real.exp (β * (k * m)) =
              Real.exp (β * ((k + 1) * m)) * Real.exp (β * R * ρ a) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          rw [(hρ a).2]
          linear_combination
            (1 - θf (h ++ [(s, a)]) y + θf (h ++ [(s, a)]) y * Real.exp (β * R * k)) * h1
        rw [e]
        exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      calc W (k + 1) h s = ∑ a, pol h s a *
            (Real.exp (β * M.reward s a) * ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y) := hW k h s
        _ ≤ ∑ a, pol h s a * ∑ y, M.prob s a y * (Real.exp (β * ((k + 1) * m)) *
            (1 - (ρ a + k * θf (h ++ [(s, a)]) y) / (k + 1) +
              (ρ a + k * θf (h ++ [(s, a)]) y) / (k + 1) * Real.exp (β * R * (k + 1)))) := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hpol0 h s a)
          rw [mul_sum]
          refine sum_le_sum fun y _ => ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hterm a y) (hM.1 s a y)
        _ = _ := by
          simp only [sum_affine (hM.2 _ _), hX]
          rw [sum_affine (hpol1 h s)]
          have hS : ∑ i, pol h s i * ((ρ i + k * ∑ y, M.prob s i y * θf (h ++ [(s, i)]) y) /
              (k + 1)) = (∑ i, pol h s i * (ρ i + k * ∑ y, M.prob s i y *
                θf (h ++ [(s, i)]) y)) / (k + 1) := by
            rw [sum_div]; exact sum_congr rfl fun i _ => by ring
          rw [hS]
          push_cast
          ring


-- The risk-neutral gap for one policy (item 2 of `riskSensitive_robust_gap`).
omit [Nonempty A] in
private lemma gap_le (hM : M.Stochastic) (hβ : β ≠ 0) {m R : ℝ}
    (hr : ∀ s a, M.reward s a ∈ Set.Icc m (m + R)) {pol : List (S × A) → S → A → ℝ}
    (hpol0 : ∀ h s a, 0 ≤ pol h s a) (hpol1 : ∀ h s, ∑ a, pol h s a = 1)
    {W : ℕ → List (S × A) → S → ℝ} (hW0 : ∀ h s, W 0 h s = 1)
    (hW : ∀ k h s, W (k + 1) h s = ∑ a, pol h s a *
      (Real.exp (β * M.reward s a) * ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y))
    {G : ℕ → List (S × A) → S → ℝ} (hG0 : ∀ h s, G 0 h s = 0)
    (hG : ∀ k h s, G (k + 1) h s = ∑ a, pol h s a *
      (M.reward s a + ∑ y, M.prob s a y * G k (h ++ [(s, a)]) y)) (H : ℕ) (s : S) :
    |Real.log (W H [] s) / β - G H [] s| ≤ |β| * (H * R) ^ 2 / 8 := by
  obtain ⟨θ, hθ, hGθ, hWθ⟩ := chord_bound hM hr hpol0 hpol1 hW0 hW hG0 hG H [] s
  have hWp := W_pos hM hpol0 hpol1 hW0 hW H [] s
  have hlow := exp_le_W hM hpol0 hpol1 hW0 hW hG0 hG H [] s
  have hup : W H [] s ≤ Real.exp (β * G H [] s + β * (β * ((H * R) ^ 2 / 8))) := by
    refine hWθ.trans ?_
    have hc := chord_le_exp (s := β * R * H) hθ
    calc Real.exp (β * (H * m)) * (1 - θ + θ * Real.exp (β * R * H))
        ≤ Real.exp (β * (H * m)) * Real.exp (β * R * H * θ + (β * R * H) ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, hGθ]; congr 1; ring
  have h1 : β * G H [] s ≤ Real.log (W H [] s) := by
    rw [← Real.log_exp (β * G H [] s)]
    exact Real.log_le_log (Real.exp_pos _) hlow
  have h2 : Real.log (W H [] s) ≤ β * G H [] s + β * (β * ((H * R) ^ 2 / 8)) :=
    (Real.log_le_iff_le_exp hWp).2 hup
  have hx : Real.log (W H [] s) = β * (Real.log (W H [] s) / β) := by field_simp
  rw [hx] at h1 h2
  set x := Real.log (W H [] s) / β
  set c := (H * R : ℝ) ^ 2 / 8 with hc
  have hc0 : 0 ≤ c := by positivity
  rw [mul_div_assoc, abs_le]
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · rw [abs_of_neg hneg]
    have hA : x ≤ G H [] s := by
      by_contra hcon
      exact absurd h1 (not_le.2 (mul_lt_mul_of_neg_left (not_le.1 hcon) hneg))
    have hB : G H [] s + β * c ≤ x := by
      by_contra hcon
      have := mul_lt_mul_of_neg_left (not_le.1 hcon) hneg
      linarith
    constructor <;> nlinarith
  · rw [abs_of_pos hpos]
    have hA : G H [] s ≤ x := le_of_mul_le_mul_left h1 hpos
    have hB : x ≤ G H [] s + β * c := by
      have : β * x ≤ β * (G H [] s + β * c) := by linarith
      exact le_of_mul_le_mul_left this hpos
    constructor <;> nlinarith

-- The exponential moments of a policy, defined by their recursion.
private noncomputable def expMoment (M : MDP S A ℝ) (β : ℝ)
    (pol : List (S × A) → S → A → ℝ) : ℕ → List (S × A) → S → ℝ
  | 0 => fun _ _ => 1
  | k + 1 => fun h s => ∑ a, pol h s a *
      (Real.exp (β * M.reward s a) * ∑ y, M.prob s a y * expMoment M β pol k (h ++ [(s, a)]) y)

-- The expected total rewards of a policy, defined by their recursion.
private noncomputable def meanReward (M : MDP S A ℝ) (pol : List (S × A) → S → A → ℝ) :
    ℕ → List (S × A) → S → ℝ
  | 0 => fun _ _ => 0
  | k + 1 => fun h s => ∑ a, pol h s a *
      (M.reward s a + ∑ y, M.prob s a y * meanReward M pol k (h ++ [(s, a)]) y)

-- No policy has a larger expected total reward than the finite-horizon value.
private lemma meanReward_le (hM : M.Stochastic) {pol : List (S × A) → S → A → ℝ}
    (hpol0 : ∀ h s a, 0 ≤ pol h s a) (hpol1 : ∀ h s, ∑ a, pol h s a = 1) :
    ∀ k h s, meanReward M pol k h s ≤ FiniteHorizon.finiteHorizonValue M 1 k s := by
  intro k
  induction k with
  | zero => intro h s; simp [meanReward, FiniteHorizon.finiteHorizonValue_zero]
  | succ k ih =>
    intro h s
    rw [FiniteHorizon.finiteHorizonValue_succ]
    change ∑ a, pol h s a * (M.reward s a + ∑ y, M.prob s a y *
      meanReward M pol k (h ++ [(s, a)]) y) ≤ _
    calc ∑ a, pol h s a * (M.reward s a + ∑ y, M.prob s a y *
          meanReward M pol k (h ++ [(s, a)]) y)
        ≤ ∑ a, pol h s a * bellman M 1 (FiniteHorizon.finiteHorizonValue M 1 k) s := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hpol0 h s a)
          calc M.reward s a + ∑ y, M.prob s a y * meanReward M pol k (h ++ [(s, a)]) y
              ≤ qValue M 1 (FiniteHorizon.finiteHorizonValue M 1 k) s a := by
                rw [qValue, one_mul]
                exact add_le_add le_rfl (sum_le_sum fun y _ =>
                  mul_le_mul_of_nonneg_left (ih _ y) (hM.1 s a y))
            _ ≤ _ := le_sup' _ (mem_univ a)
      _ = _ := by rw [← sum_mul, hpol1, one_mul]

-- The backward-recursion policy, as a history policy, attains the finite-horizon value.
private lemma meanReward_greedy [DecidableEq A] (H : ℕ) :
    ∀ k (h : List (S × A)), h.length + k = H → ∀ s,
      meanReward M (fun h s a => if a = FiniteHorizon.finiteHorizonGreedy M 1 (H - h.length) s
        then 1 else 0) k h s = FiniteHorizon.finiteHorizonValue M 1 k s := by
  intro k
  induction k with
  | zero => intro h _ s; simp [meanReward, FiniteHorizon.finiteHorizonValue_zero]
  | succ k ih =>
    intro h hh s
    have hk : H - h.length = k + 1 := by omega
    rw [FiniteHorizon.finiteHorizonValue_succ,
      ← qValue_greedy (M := M) (γ := 1) (FiniteHorizon.finiteHorizonValue M 1 k) s]
    simp only [meanReward, hk, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ,
      ↓reduceIte]
    rw [qValue, one_mul]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [ih _ (by simp; omega) y]
    rfl

/-- **Bellman recursion for the exponential utility.** Let $M$ be a Markov decision process with
a finite set of states $S$, a finite nonempty set of actions $A$, real rewards $r(s, a)$ and
transition probabilities $P(y \mid s, a)$ that are nonnegative and sum to $1$ over $y$; let
$\beta \ne 0$ and let $H \in \mathbb{N}$ be the horizon. Let $V_0 = 0$ and, for $k \ge 0$,
$$V_{k+1}(s) = \max_a \Bigl( r(s, a) + \frac1\beta
  \log \sum_y P(y \mid s, a)\, e^{\beta V_k(y)} \Bigr).$$
A history-dependent randomized policy $\pi$ gives a probability $\pi(a \mid h, s)$ to each action
$a$ after a history $h$ (the list of past state–action pairs) at the current state $s$. Its
exponential moments are given by their recursion: $W_0(h, s) = 1$ and
$$W_{k+1}(h, s) = \sum_a \pi(a \mid h, s)\, e^{\beta r(s, a)} \sum_y P(y \mid s, a)\,
  W_k(h (s, a), y),$$
where $h (s, a)$ is $h$ followed by $(s, a)$; $W_H(\varnothing, s)$ is the expectation of
$\exp(\beta \sum_{t < H} r(s_t, a_t))$ from $s_0 = s$ under $\pi$, and
$J^\beta_\pi(s) = \frac1\beta \log W_H(\varnothing, s)$ is the exponential-utility value. Then:

1. $J^\beta_\pi(s) \le V_H(s)$ for every state $s$;
2. if, after every history $h$ of length $j < H$, $\pi$ gives positive probability only to actions
   that attain the maximum in the definition of $V_{H-j}(s)$, then $J^\beta_\pi(s) = V_H(s)$ for
   every state $s$;
3. there is a map $\sigma$ from $\mathbb{N} \times S$ to $A$ such that the deterministic policy
   that plays $\sigma(H - j, s)$ after a history of length $j$ satisfies the condition of item 2.

Source: the recursion for the value of a single policy, for costs and $\beta > 0$, is equation (35)
(p. 7) of [T. Osogami, *Robustness and Risk-Sensitivity in Markov Decision Processes*, Advances in
Neural Information Processing Systems 25, 2012][osogami2012robustness] (read: Section 3). The
exponential-utility criterion for Markov decision processes and its dynamic programming go back to
R. A. Howard and J. E. Matheson, *Risk-sensitive Markov decision processes*, Management Science
18(7), 356–369, 1972 (not read; unverified). Derived here: items 1 to 3, for history-dependent
randomized policies, both signs of $\beta$ and a finite horizon, and the proofs. -/
theorem riskSensitive_bellman [DecidableEq A] (hM : M.Stochastic) (hβ : β ≠ 0) (H : ℕ)
    {V : ℕ → S → ℝ} (hV0 : ∀ s, V 0 s = 0)
    (hV : ∀ k s, V (k + 1) s = univ.sup' univ_nonempty fun a =>
      M.reward s a + Real.log (∑ y, M.prob s a y * Real.exp (β * V k y)) / β)
    {pol : List (S × A) → S → A → ℝ} (hpol0 : ∀ h s a, 0 ≤ pol h s a)
    (hpol1 : ∀ h s, ∑ a, pol h s a = 1) {W : ℕ → List (S × A) → S → ℝ}
    (hW0 : ∀ h s, W 0 h s = 1)
    (hW : ∀ k h s, W (k + 1) h s = ∑ a, pol h s a *
      (Real.exp (β * M.reward s a) * ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y)) :
    (∀ s, Real.log (W H [] s) / β ≤ V H s) ∧
    ((∀ (h : List (S × A)) s a, h.length < H → pol h s a ≠ 0 →
        M.reward s a + Real.log (∑ y, M.prob s a y * Real.exp (β * V (H - 1 - h.length) y)) / β =
          V (H - h.length) s) →
      ∀ s, Real.log (W H [] s) / β = V H s) ∧
    ∃ σ : ℕ → S → A, ∀ (h : List (S × A)) s a, h.length < H →
      (if a = σ (H - h.length) s then (1 : ℝ) else 0) ≠ 0 →
      M.reward s a + Real.log (∑ y, M.prob s a y * Real.exp (β * V (H - 1 - h.length) y)) / β =
        V (H - h.length) s := by
  refine ⟨bellman_le hM hβ hV0 hV hpol0 hpol1 hW0 hW H [], fun hmax s => ?_,
    exists_greedy V hV H⟩
  rw [bellman_eq hM hβ hV0 hpol1 hW0 hW hmax H [] (by simp) s, Real.log_exp]
  field_simp

/-- **Changing the model at a relative-entropy price, and the risk-neutral limit.** Let $M$ be a
Markov decision process with a finite set of states $S$, a finite nonempty set of actions $A$,
real rewards $r(s, a)$ and transition probabilities $P(y \mid s, a)$ that are nonnegative and
sum to $1$ over $y$, and let $\beta \ne 0$. For probability vectors $q$ and $p$ on $S$ with
$q(y) = 0$ whenever $p(y) = 0$, let $\mathrm{KL}(q \,\|\, p) = \sum_y q(y) \log (q(y) / p(y))$,
where a term with $q(y) = 0$ is $0$. Then:

1. for every probability vector $p$ on $S$ and every real function $v$ on $S$, the certainty
   equivalent $c = \frac1\beta \log \sum_y p(y)\, e^{\beta v(y)}$ satisfies:
   if $\beta < 0$, $c$ is the least value of
   $\sum_y q(y) v(y) + \mathrm{KL}(q \,\|\, p) / |\beta|$, and if $\beta > 0$, $c$ is the greatest
   value of $\sum_y q(y) v(y) - \mathrm{KL}(q \,\|\, p) / \beta$, over the probability vectors $q$
   with $q(y) = 0$ whenever $p(y) = 0$;
2. let the rewards lie in an interval $[m, m + R]$, let $H \in \mathbb{N}$, and let a
   history-dependent randomized policy $\pi$ give the probability $\pi(a \mid h, s)$ to the action
   $a$ after the history $h$ (the list of past state–action pairs) at the current state $s$; let
   $W_0 = 1$, $G_0 = 0$ and, with $h (s, a)$ for $h$ followed by $(s, a)$,
   $$W_{k+1}(h, s) = \sum_a \pi(a \mid h, s)\, e^{\beta r(s, a)} \sum_y P(y \mid s, a)\,
     W_k(h (s, a), y),$$
   $$G_{k+1}(h, s) = \sum_a \pi(a \mid h, s) \Bigl( r(s, a) + \sum_y P(y \mid s, a)\,
     G_k(h (s, a), y) \Bigr),$$
   so that $W_H(\varnothing, s)$ and $G_H(\varnothing, s)$ are the expectations of
   $\exp(\beta \sum_{t < H} r(s_t, a_t))$ and of $\sum_{t < H} r(s_t, a_t)$ from $s_0 = s$ under
   $\pi$; then for every state $s$,
   $\bigl| \frac1\beta \log W_H(\varnothing, s) - G_H(\varnothing, s) \bigr| \le
   |\beta| (H R)^2 / 8$;
3. with the rewards as in item 2, let $V_0 = V^0_0 = 0$ and
   $$V_{k+1}(s) = \max_a \Bigl( r(s, a) + \frac1\beta
     \log \sum_y P(y \mid s, a)\, e^{\beta V_k(y)} \Bigr), \qquad
     V^0_{k+1}(s) = \max_a \Bigl( r(s, a) + \sum_y P(y \mid s, a)\, V^0_k(y) \Bigr);$$
   then $|V_H(s) - V^0_H(s)| \le |\beta| (H R)^2 / 8$ for every state $s$.

Source: item 1 is equation (34) (p. 7) of [T. Osogami, *Robustness and Risk-Sensitivity in Markov
Decision Processes*, Advances in Neural Information Processing Systems 25,
2012][osogami2012robustness] (read: Section 3), for the variable $Y = v$ and $\gamma = \beta$ if
$\beta > 0$, and for $Y = -v$ and $\gamma = |\beta|$ if $\beta < 0$, the case of costs and an
adversary of its Theorem 4 (p. 8). As printed, (34) has the factor $\gamma$ in front of the relative
entropy and the expectation of $Y$ under the reference law; with the definition $\frac1\gamma \log
E[e^{\gamma Y}]$ given there, the factor must be $1/\gamma$ and the expectation must be under $q$,
as here. Item 1 is also the finite case of the Gibbs variational principle for bounded functions, in
S. R. S. Varadhan, *Large deviations*, Annals of Probability 36(2), 397–419, 2008 (read: Section 2,
in arXiv:0804.2330). For expectations over the paths of the process, the bound of item 2 is
Hoeffding's inequality $E[e^{h (X - E X)}] \le e^{h^2 (b - a)^2 / 8}$ for a random variable with $a
\le X \le b$, in W. Hoeffding, *Probability inequalities for sums of bounded random variables*,
Journal of the American Statistical Association 58, 13–30, 1963, (4.12)–(4.16), p. 22 (not read;
unverified), applied with $h = \beta$ to the total reward, which lies in an interval of length $H
R$, together with Jensen's inequality for the other side. Derived here: item 3 and the form of item
2 for the recursions over histories, with their proofs. -/
theorem riskSensitive_robust_gap (hM : M.Stochastic) (hβ : β ≠ 0) :
    (∀ p v : S → ℝ, (∀ y, 0 ≤ p y) → ∑ y, p y = 1 →
      (β < 0 → IsLeast {x | ∃ q : S → ℝ, (∀ y, 0 ≤ q y) ∧ ∑ y, q y = 1 ∧
          (∀ y, p y = 0 → q y = 0) ∧
          x = ∑ y, q y * v y + (∑ y, q y * Real.log (q y / p y)) / |β|}
        (Real.log (∑ y, p y * Real.exp (β * v y)) / β)) ∧
      (0 < β → IsGreatest {x | ∃ q : S → ℝ, (∀ y, 0 ≤ q y) ∧ ∑ y, q y = 1 ∧
          (∀ y, p y = 0 → q y = 0) ∧
          x = ∑ y, q y * v y - (∑ y, q y * Real.log (q y / p y)) / β}
        (Real.log (∑ y, p y * Real.exp (β * v y)) / β))) ∧
    ∀ m R : ℝ, (∀ s a, M.reward s a ∈ Set.Icc m (m + R)) →
      (∀ (pol : List (S × A) → S → A → ℝ) (W G : ℕ → List (S × A) → S → ℝ) (H : ℕ),
        (∀ h s a, 0 ≤ pol h s a) → (∀ h s, ∑ a, pol h s a = 1) → (∀ h s, W 0 h s = 1) →
        (∀ k h s, W (k + 1) h s = ∑ a, pol h s a *
          (Real.exp (β * M.reward s a) * ∑ y, M.prob s a y * W k (h ++ [(s, a)]) y)) →
        (∀ h s, G 0 h s = 0) →
        (∀ k h s, G (k + 1) h s = ∑ a, pol h s a *
          (M.reward s a + ∑ y, M.prob s a y * G k (h ++ [(s, a)]) y)) →
        ∀ s, |Real.log (W H [] s) / β - G H [] s| ≤ |β| * (H * R) ^ 2 / 8) ∧
      ∀ (V : ℕ → S → ℝ) (H : ℕ), (∀ s, V 0 s = 0) →
        (∀ k s, V (k + 1) s = univ.sup' univ_nonempty fun a =>
          M.reward s a + Real.log (∑ y, M.prob s a y * Real.exp (β * V k y)) / β) →
        ∀ s, |V H s - FiniteHorizon.finiteHorizonValue M 1 H s| ≤ |β| * (H * R) ^ 2 / 8 := by
  classical
  refine ⟨fun p v hp0 hp1 => ?_, fun m R hr => ⟨fun pol W G H hpol0 hpol1 hW0 hW hG0 hG s =>
    gap_le hM hβ hr hpol0 hpol1 hW0 hW hG0 hG H s, fun V H hV0 hV s => ?_⟩⟩
  · obtain ⟨hq0, hq1, hqp, hval⟩ := gibbs_tilted (f := fun y => β * v y) hp0 hp1 rfl
    set Z := ∑ y, p y * Real.exp (β * v y)
    set q := fun y => p y * Real.exp (β * v y) / Z
    set KL := ∑ y, q y * Real.log (q y / p y)
    have hval' : β * ∑ y, q y * v y - KL = Real.log Z := by
      rw [← hval, mul_sum]
      congr 1
      exact sum_congr rfl fun y _ => by ring
    have hle : ∀ q' : S → ℝ, (∀ y, 0 ≤ q' y) → ∑ y, q' y = 1 → (∀ y, p y = 0 → q' y = 0) →
        β * ∑ y, q' y * v y - ∑ y, q' y * Real.log (q' y / p y) ≤ Real.log Z := by
      intro q' h0 h1 hqp'
      have := gibbs_le (f := fun y => β * v y) hp0 hp1 h0 h1 hqp'
      rw [mul_sum]
      convert this using 2
      exact sum_congr rfl fun y _ => by ring
    refine ⟨fun hneg => ⟨⟨q, hq0, hq1, hqp, ?_⟩, ?_⟩, fun hpos => ⟨⟨q, hq0, hq1, hqp, ?_⟩, ?_⟩⟩
    · rw [abs_of_neg hneg, ← hval']
      field_simp
      ring
    · rintro x ⟨q', h0, h1, hqp', rfl⟩
      rw [abs_of_neg hneg]
      have e : ∑ y, q' y * v y + (∑ y, q' y * Real.log (q' y / p y)) / -β =
          (β * ∑ y, q' y * v y - ∑ y, q' y * Real.log (q' y / p y)) / β := by
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonpos_of_le hneg.le (hle q' h0 h1 hqp')
    · rw [← hval']
      field_simp
      rfl
    · rintro x ⟨q', h0, h1, hqp', rfl⟩
      have e : ∑ y, q' y * v y - (∑ y, q' y * Real.log (q' y / p y)) / β =
          (β * ∑ y, q' y * v y - ∑ y, q' y * Real.log (q' y / p y)) / β := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (hle q' h0 h1 hqp') hpos.le
  · obtain ⟨σ, hσ⟩ := exists_greedy V hV H
    set polβ : List (S × A) → S → A → ℝ := fun h s a => if a = σ (H - h.length) s then 1 else 0
    set pol0 : List (S × A) → S → A → ℝ := fun h s a =>
      if a = FiniteHorizon.finiteHorizonGreedy M 1 (H - h.length) s then 1 else 0
    have hβ0 : ∀ h s a, 0 ≤ polβ h s a := fun h s a => by
      simp only [polβ]; split_ifs <;> norm_num
    have hβ1 : ∀ h s, ∑ a, polβ h s a = 1 := fun h s => by simp [polβ]
    have h00 : ∀ h s a, 0 ≤ pol0 h s a := fun h s a => by
      simp only [pol0]; split_ifs <;> norm_num
    have h01 : ∀ h s, ∑ a, pol0 h s a = 1 := fun h s => by simp [pol0]
    have eβ := bellman_eq hM hβ hV0 hβ1 (W := expMoment M β polβ) (fun _ _ => rfl)
      (fun _ _ _ => rfl) hσ H [] (by simp) s
    have gβ := gap_le hM hβ hr hβ0 hβ1 (W := expMoment M β polβ) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (G := meanReward M polβ) (fun _ _ => rfl) (fun _ _ _ => rfl) H s
    have lβ := meanReward_le hM hβ0 hβ1 H [] s
    have e0 := meanReward_greedy (M := M) H H [] (by simp) s
    have g0 := gap_le hM hβ hr h00 h01 (W := expMoment M β pol0) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (G := meanReward M pol0) (fun _ _ => rfl) (fun _ _ _ => rfl) H s
    have l0 := bellman_le hM hβ hV0 hV h00 h01 (W := expMoment M β pol0) (fun _ _ => rfl)
      (fun _ _ _ => rfl) H [] s
    rw [eβ, Real.log_exp, mul_div_cancel_left₀ _ hβ] at gβ
    rw [e0] at g0
    rw [abs_le] at gβ g0 ⊢
    constructor <;> linarith [gβ.1, gβ.2, g0.1, g0.2]

end Cslib.Algorithms.Lean.MarkovDecision.RiskSensitive
