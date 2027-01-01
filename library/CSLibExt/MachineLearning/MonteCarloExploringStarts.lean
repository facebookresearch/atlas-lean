/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.FiniteHorizon
public import MathlibExt.Probability.SqMartingaleConvergence
import MathlibExt.Analysis.Series.Kronecker

/-!
# Monte Carlo control with exploring starts converges when the horizon is finite

The simplest way to learn to act is to play whole episodes with the policy that is greedy for the
current estimates, and to estimate the value of each start by the mean of its returns. Here a finite
Markov decision process is played with a horizon $H$. Each episode starts from a triple $(h, s, a)$
of a number of steps to go, a state and a first action, chosen by any rule that uses only the past:
these are the exploring starts. It takes the action $a$, then follows the policy that is greedy for
the current estimates for $h - 1$ steps, and only the estimate of its starting triple is updated.

## Result

* `monte_carlo_exploring_starts`: suppose that the returns are bounded, that their conditional mean
  given the past is the action value of the current greedy policy, that the greedy policies
  maximize the current estimates with $1 \le k \le H$ steps to go (ties broken in any way), and
  that almost surely every triple $(h, s, a)$ with $1 \le h \le H$ is a start infinitely often.
  Then almost surely the estimates converge to the action values $Q^*_h(s, a)$, $1 \le h \le H$, of
  the backward recursion, and from some episode on the greedy policies have the values of the
  backward recursion with every number of steps to go up to $H$. This needs no condition on the
  discount or on the transition numbers. When the transition numbers are probabilities and the
  discount is nonnegative, the values of the backward recursion are the optimal ones, and the
  greedy policies are optimal from some episode on.

The averages contain the returns of old greedy policies, which may be bad. Once the estimates with
fewer than $h$ steps to go have converged, the greedy policies have the values of the backward
recursion at those steps from some episode on, so every later return started with $h$ steps to go
has the conditional mean $Q^*_h(s, a)$; the earlier returns are finitely many, and their weight in
the averages tends to $0$. So the last steps are learned first, although all the starts are played
from the beginning.

Exploration comes only from the starts. For an infinite horizon nothing is claimed.

## Implementation notes

The process is given by `start : ℕ → Ω → ℕ × S × A`, the returns `G : ℕ → Ω → ℝ` and the policies `π
: ℕ → Ω → ℕ → S → A`, with `π n ω k s` the action with `k` steps to go. `visits start n x` counts
the episodes `m < n` started at `x`, `estimate start G n h s a` is the mean of their returns, and
`IsGreedy H Q π` says that `π` maximizes `Q` with `1 ≤ k ≤ H` steps to go. The Markov decision
process, the action values, the finite-horizon values and the values of a policy are the library's
`MDP`, `qValue`, `finiteHorizonValue` and `finiteHorizonPolicyValue`.

Proof ideas. For each triple, the noises $G_m - \mathbb{E}[G_m \mid \mathcal F_m]$ weighted by
$1[x_m = x] / N_{m+1}(x)$, with $N_{m+1}(x)$ the number of visits up to the episode $m$, are the
increments of a martingale whose predictable quadratic variation is at most $8 B^2$, since the
squares of the weights add up to at most $2$; so it converges almost surely, and Kronecker's lemma
along the visits gives that the mean of the noises tends to $0$. Then an induction on the number of
steps to go: with finitely many actions, an action that is greedy for estimates close to
$Q^*_k(s, \cdot)$ maximizes $Q^*_k(s, \cdot)$, and a policy that takes such actions has the values
of the backward recursion.

## References

* C. Wang, S. Yuan, K. Shao and K. Ross, *On the Convergence of the Monte Carlo Exploring Starts
  Algorithm for Reinforcement Learning*, ICLR 2022 (not read; unverified)
* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, second edition, MIT
  Press, 2018 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.MonteCarloExploringStarts

open Finset Filter MeasureTheory Topology
open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon

variable {S A : Type*}

/-! ### Definitions -/

section Defs

variable [DecidableEq S] [DecidableEq A]

-- The number of the episodes `m < n` whose start is `x`.
@[nolint docBlame]
def visits (start : ℕ → ℕ × S × A) (n : ℕ) (x : ℕ × S × A) : ℕ :=
  #{m ∈ range n | start m = x}

-- The mean of the returns `G m` of the episodes `m < n` started at `(h, s, a)`, and `0` if there
-- are none.
@[nolint docBlame]
noncomputable def estimate (start : ℕ → ℕ × S × A) (G : ℕ → ℝ) (n h : ℕ) (s : S) (a : A) : ℝ :=
  (∑ m ∈ range n, if start m = (h, s, a) then G m else 0) / visits start n (h, s, a)

end Defs

-- The policy `π` (with `π k s` the action with `k` steps to go in state `s`) is greedy for the
-- estimates `Q` at every number of steps to go `1 ≤ k ≤ H`, ties being broken in any way.
@[nolint docBlame]
def IsGreedy (H : ℕ) (Q : ℕ → S → A → ℝ) (π : ℕ → S → A) : Prop :=
  ∀ k, 1 ≤ k → k ≤ H → ∀ s a, Q k s a ≤ Q k s (π k s)

/-! ### Counting the visits -/

section Visits

variable [DecidableEq S] [DecidableEq A]

private lemma visits_cast (start : ℕ → ℕ × S × A) (n : ℕ) (x : ℕ × S × A) :
    (visits start n x : ℝ) = ∑ m ∈ range n, if start m = x then (1 : ℝ) else 0 := by
  rw [visits, natCast_card_filter]

private lemma visits_succ (start : ℕ → ℕ × S × A) (n : ℕ) (x : ℕ × S × A) :
    (visits start (n + 1) x : ℝ) = visits start n x + if start n = x then 1 else 0 := by
  rw [visits_cast, visits_cast, sum_range_succ]

private lemma visits_mono (start : ℕ → ℕ × S × A) (x : ℕ × S × A) :
    Monotone fun n => (visits start n x : ℝ) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [visits_succ]
  have : (0 : ℝ) ≤ if start n = x then 1 else 0 := by split_ifs <;> norm_num
  linarith

-- A start chosen infinitely often has a number of visits that tends to infinity.
private lemma tendsto_visits (start : ℕ → ℕ × S × A) (x : ℕ × S × A)
    (h : ∃ᶠ n in atTop, start n = x) :
    Tendsto (fun n => (visits start n x : ℝ)) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (visits_mono start x) fun b => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge b
  suffices ∀ N : ℕ, ∃ n, (N : ℝ) ≤ visits start n x by
    obtain ⟨n, hn⟩ := this N
    exact ⟨n, hN.trans hn⟩
  intro N
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm, hmx⟩ := (frequently_atTop.1 h) n
    refine ⟨m + 1, ?_⟩
    rw [visits_succ, ite_eq_left_iff.2 fun h => absurd hmx h]
    have := visits_mono start x hm
    push_cast
    linarith

-- The squares of the weights `1 / N_{k+1}` of the visits add up to at most `2`.
private lemma sum_weight_sq_le (start : ℕ → ℕ × S × A) (x : ℕ × S × A) (n : ℕ) :
    ∑ k ∈ range n, ((if start k = x then 1 else 0) / (visits start (k + 1) x : ℝ)) ^ 2 ≤ 2 := by
  suffices h : ∀ n, ∑ k ∈ range n,
      ((if start k = x then 1 else 0) / (visits start (k + 1) x : ℝ)) ^ 2 +
        2 / ((visits start n x : ℝ) + 1) ≤ 2 by
    have := h n
    have : 0 ≤ 2 / ((visits start n x : ℝ) + 1) := by positivity
    linarith
  intro n
  induction n with
  | zero => simp [visits]
  | succ n ih =>
    rw [sum_range_succ, visits_succ]
    have hN : (0 : ℝ) ≤ visits start n x := Nat.cast_nonneg _
    split_ifs with hx
    · set j : ℝ := (visits start n x : ℝ) + 1
      have hj : 1 ≤ j := by simp only [j]; linarith
      have key : (1 / j) ^ 2 + 2 / (j + 1) ≤ 2 / j := by
        rw [div_pow, one_pow, div_add_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have e : 2 / ((visits start n x : ℝ) + 1) = 2 / j := rfl
      linarith
    · simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      linarith

end Visits

/-! ### Averages along the visits -/

section Averages

variable [DecidableEq S] [DecidableEq A]

-- If the terms are eventually equal to `q` at the visits of `x`, their average along the visits
-- tends to `q`.
private lemma tendsto_average_of_eventually (start : ℕ → ℕ × S × A) (x : ℕ × S × A)
    (c : ℕ → ℝ) (q : ℝ) (n₀ : ℕ) (hc : ∀ m, n₀ ≤ m → start m = x → c m = q)
    (hN : Tendsto (fun n => (visits start n x : ℝ)) atTop atTop) :
    Tendsto (fun n => (∑ m ∈ range n, if start m = x then c m else 0) / visits start n x)
      atTop (𝓝 q) := by
  set C := (∑ m ∈ range n₀, if start m = x then c m else 0) - q * visits start n₀ x
  have hlim : Tendsto (fun n => C / (visits start n x : ℝ) + q) atTop (𝓝 q) := by
    simpa using (tendsto_const_nhds.div_atTop hN).add (tendsto_const_nhds (x := q))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop n₀, hN.eventually_gt_atTop 0] with n hn hpos
  have hsplit : ∑ m ∈ range n, (if start m = x then c m else 0) =
      (∑ m ∈ range n₀, if start m = x then c m else 0) +
        q * ∑ m ∈ Ico n₀ n, (if start m = x then (1 : ℝ) else 0) := by
    rw [← sum_range_add_sum_Ico _ hn, mul_sum]
    congr 1
    refine sum_congr rfl fun m hm => ?_
    split_ifs with h
    · rw [hc m (mem_Ico.1 hm).1 h, mul_one]
    · rw [mul_zero]
  have hcount : (visits start n x : ℝ) = visits start n₀ x +
      ∑ m ∈ Ico n₀ n, (if start m = x then (1 : ℝ) else 0) := by
    rw [visits_cast, visits_cast, sum_range_add_sum_Ico _ hn]
  rw [hsplit]
  field_simp
  simp only [C]
  rw [hcount]
  ring

-- Kronecker's lemma along the visits: if the series of the bounded terms divided by the number
-- of visits converges, the average of the terms along the visits tends to `0`.
private lemma tendsto_average_of_summable (start : ℕ → ℕ × S × A) (x : ℕ × S × A)
    (e : ℕ → ℝ) (K : ℝ) (heK : ∀ k, |e k| ≤ K)
    (hN : Tendsto (fun n => (visits start n x : ℝ)) atTop atTop)
    (hsum : ∃ l, Tendsto (fun n => ∑ k ∈ range n,
      (if start k = x then 1 else 0) / (visits start (k + 1) x : ℝ) * e k) atTop (𝓝 l)) :
    Tendsto (fun n => (∑ m ∈ range n, if start m = x then e m else 0) / visits start n x)
      atTop (𝓝 0) := by
  obtain ⟨l, hl⟩ := hsum
  set b : ℕ → ℝ := fun k => (visits start (k + 1) x : ℝ) with hb
  have hbmono : Monotone b := fun i j hij => visits_mono start x (by omega)
  have hbtop : Tendsto b atTop atTop := (tendsto_add_atTop_iff_nat 1).2 hN
  have hkr := MetaMathlibExt.tendsto_sum_range_mul_div_of_tendsto hbmono hbtop hl
  have hterm : ∀ k, b k * ((if start k = x then 1 else 0) / (visits start (k + 1) x : ℝ) * e k) =
      if start k = x then e k else 0 := fun k => by
    split_ifs with h
    · have : (1 : ℝ) ≤ visits start (k + 1) x := by
        rw [visits_succ, ite_eq_left_iff.2 fun h' => absurd h h']
        linarith [(Nat.cast_nonneg (visits start k x) : (0 : ℝ) ≤ _)]
      simp only [hb]
      field_simp
    · simp
  simp_rw [hterm] at hkr
  have hlast : Tendsto (fun n => (if start n = x then e n else 0) / b n) atTop (𝓝 0) := by
    have hK : Tendsto (fun n => K / b n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hbtop
    refine squeeze_zero_norm' ?_ hK
    filter_upwards [hbtop.eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn]
    refine div_le_div_of_nonneg_right ?_ hn.le
    split_ifs
    · exact heK n
    · simpa using (abs_nonneg _).trans (heK n)
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have := hkr.add hlast
  rw [add_zero] at this
  refine this.congr fun n => ?_
  simp only [hb, sum_range_succ, add_div]

end Averages

/-! ### Policies that maximize the action values of the backward recursion -/

section Maximizers

variable [Fintype S] [Fintype A] [Nonempty A]

-- If `Q n` converges to `q` and `b n` maximizes `Q n`, then `b n` maximizes `q` from some `n` on.
private lemma eventually_maximizes {Q : ℕ → A → ℝ} {q : A → ℝ}
    (hQ : ∀ a, Tendsto (fun n => Q n a) atTop (𝓝 (q a))) {b : ℕ → A}
    (hb : ∀ᶠ n in atTop, ∀ a, Q n a ≤ Q n (b n)) :
    ∀ᶠ n in atTop, q (b n) = univ.sup' univ_nonempty q := by
  obtain ⟨a₀, -, ha₀⟩ := univ.exists_max_image q univ_nonempty
  have hgap : ∀ᶠ n in atTop, ∀ a, q a < q a₀ → Q n a < Q n a₀ := by
    refine eventually_all.2 fun a => ?_
    by_cases h : q a < q a₀
    · have := ((hQ a₀).sub (hQ a)).eventually (lt_mem_nhds (sub_pos.2 h))
      filter_upwards [this] with n hn
      intro _
      linarith
    · exact Eventually.of_forall fun n h' => absurd h' h
  filter_upwards [hgap, hb] with n hn hbn
  refine le_antisymm (le_sup' q (mem_univ _)) (sup'_le _ _ fun a _ => ?_)
  refine (ha₀ a (mem_univ a)).trans ?_
  by_contra hlt
  push Not at hlt
  have := hn (b n) hlt
  linarith [hbn a₀]

-- A policy that takes, at every number of steps to go `1 ≤ k ≤ j`, an action maximizing the action
-- values of the backward recursion with `k` steps to go has the values of this recursion up to `j`
-- steps to go.
private lemma policyValue_eq_of_maximizes (M : MDP S A ℝ) (γ : ℝ) (π : ℕ → S → A) (j : ℕ)
    (hπ : ∀ k, 1 ≤ k → k ≤ j → ∀ s, qValue M γ (finiteHorizonValue M γ (k - 1)) s (π k s) =
      bellman M γ (finiteHorizonValue M γ (k - 1)) s) :
    ∀ k ≤ j, finiteHorizonPolicyValue M γ π k = finiteHorizonValue M γ k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    funext s
    have h := hπ (k + 1) (by omega) hk s
    simp only [Nat.add_sub_cancel] at h
    rw [finiteHorizonValue_succ, ← h, ← ih (by omega)]
    rfl

end Maximizers

/-! ### The noise along the visits -/

section Noise

variable [DecidableEq S] [DecidableEq A] {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

-- The weight `1[start k = x] / N_{k+1}(x)` of the episode `k` in the averages at the start `x`.
private noncomputable def weight (start : ℕ → Ω → ℕ × S × A) (x : ℕ × S × A) (k : ℕ) (ω : Ω) :
    ℝ :=
  (if start k ω = x then 1 else 0) / (visits (start · ω) (k + 1) x : ℝ)

private lemma weight_abs_le (start : ℕ → Ω → ℕ × S × A) (x : ℕ × S × A) (k : ℕ) (ω : Ω) :
    |weight start x k ω| ≤ 1 := by
  unfold weight
  split_ifs with h
  · have : (1 : ℝ) ≤ visits (start · ω) (k + 1) x := by
      rw [visits_succ, ite_eq_left_iff.2 fun h' => absurd h h']
      linarith [(Nat.cast_nonneg (visits (start · ω) k x) : (0 : ℝ) ≤ _)]
    rw [abs_div, abs_one, abs_of_pos (by linarith)]
    exact div_le_one_of_le₀ this (by linarith)
  · simp

private lemma stronglyMeasurable_weight (ℱ : Filtration ℕ m0) (start : ℕ → Ω → ℕ × S × A)
    (hstart : ∀ n x, MeasurableSet[ℱ n] {ω | start n ω = x}) (x : ℕ × S × A) (k : ℕ) :
    StronglyMeasurable[ℱ k] (weight start x k) := by
  have hind : ∀ m ≤ k,
      StronglyMeasurable[ℱ k] (fun ω => if start m ω = x then (1 : ℝ) else 0) := fun m hm => by
    have e : (fun ω => if start m ω = x then (1 : ℝ) else 0) =
        {ω | start m ω = x}.indicator 1 := by
      funext ω
      simp [Set.indicator_apply]
    rw [e]
    exact stronglyMeasurable_const.indicator (ℱ.mono hm _ (hstart m x))
  have e : weight start x k = fun ω => (if start k ω = x then (1 : ℝ) else 0) /
      ∑ m ∈ range (k + 1), (if start m ω = x then (1 : ℝ) else 0) := by
    funext ω
    rw [weight, visits_cast]
  rw [e]
  exact ((hind k le_rfl).measurable.div (Finset.stronglyMeasurable_fun_sum _ fun m hm =>
    hind m (Nat.lt_succ_iff.1 (mem_range.1 hm))).measurable).stronglyMeasurable

-- For bounded martingale differences `e k`, the series of the terms `e k` divided by the number
-- of visits converges almost surely: its partial sums form a martingale whose predictable
-- quadratic variation is at most `2 K²`.
private lemma ae_exists_tendsto_weighted [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    (start : ℕ → Ω → ℕ × S × A) (hstart : ∀ n x, MeasurableSet[ℱ n] {ω | start n ω = x})
    {e : ℕ → Ω → ℝ} {K : ℝ} (he : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k))
    (heK : ∀ k, ∀ᵐ ω ∂μ, |e k ω| ≤ K) (hce : ∀ k, μ[e k | ℱ k] =ᵐ[μ] 0) (x : ℕ × S × A) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n => ∑ k ∈ range n, weight start x k ω * e k ω) atTop
      (𝓝 l) := by
  set M : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ range n, weight start x k ω * e k ω with hMdef
  have hw := stronglyMeasurable_weight ℱ start hstart x
  have hem : ∀ k, StronglyMeasurable[m0] (e k) := fun k => (he k).mono (ℱ.le _)
  have heint : ∀ k, Integrable (e k) μ := fun k =>
    Integrable.of_bound (hem k).aestronglyMeasurable K (by simpa [Real.norm_eq_abs] using heK k)
  have hwe : ∀ k, StronglyMeasurable[ℱ (k + 1)] (weight start x k * e k) := fun k =>
    ((hw k).mono (ℱ.mono k.le_succ)).mul (he k)
  have hweK : ∀ k, ∀ᵐ ω ∂μ, |weight start x k ω * e k ω| ≤ K := fun k => by
    filter_upwards [heK k] with ω hω
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_abs_le start x k ω)).trans hω
  have hweint : ∀ k, Integrable (weight start x k * e k) μ := fun k =>
    Integrable.of_bound ((hwe k).mono (ℱ.le _)).aestronglyMeasurable K
      (by simpa [Real.norm_eq_abs] using hweK k)
  have hMadapt : StronglyAdapted ℱ M := fun n =>
    Finset.stronglyMeasurable_fun_sum _ fun k hk =>
      (hwe k).mono (ℱ.mono (by simpa using mem_range.1 hk))
  have hMint : ∀ n, Integrable (M n) μ := fun n => integrable_finsetSum _ fun k _ => hweint k
  have hMsucc : ∀ n, M (n + 1) = M n + weight start x n * e n := fun n => by
    ext ω
    simp [hMdef, sum_range_succ]
  have hmart : Martingale M ℱ μ := by
    refine martingale_nat hMadapt hMint fun n => ?_
    rw [hMsucc]
    have h1 := condExp_add (hMint n) (hweint n) (ℱ n : MeasurableSpace Ω)
    have h2 : μ[M n | ℱ n] = M n := condExp_of_stronglyMeasurable (ℱ.le n) (hMadapt n) (hMint n)
    have h3 : μ[weight start x n * e n | ℱ n] =ᵐ[μ] 0 := by
      have := condExp_stronglyMeasurable_mul_of_bound (ℱ.le n) (hw n) (heint n) 1
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact weight_abs_le start x n ω)
      filter_upwards [this, hce n] with ω h h'
      rw [h, Pi.mul_apply, h', Pi.zero_apply, mul_zero]
    filter_upwards [h1, h3] with ω h1 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.zero_apply, add_zero]
  have hMbdd : ∀ n, ∀ᵐ ω ∂μ, |M n ω| ≤ n * K := fun n => by
    filter_upwards [ae_all_iff.2 hweK] with ω hω
    calc |M n ω| ≤ ∑ k ∈ range n, |weight start x k ω * e k ω| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range n, K := sum_le_sum fun k _ => hω k
      _ = n * K := by simp
  have hinteg : ∀ n, Integrable (fun ω => (M n ω) ^ 2) μ := fun n =>
    (MemLp.of_bound ((hMadapt n).mono (ℱ.le n)).aestronglyMeasurable _
      (by simpa [Real.norm_eq_abs] using hMbdd n)).integrable_sq
  have hq : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ μ[(fun ω' => (M (k + 1) ω' - M k ω') ^ 2) | ℱ k] ω ∧
      μ[(fun ω' => (M (k + 1) ω' - M k ω') ^ 2) | ℱ k] ω ≤
        K ^ 2 * (weight start x k ω) ^ 2 := by
    intro k
    have hd : (fun ω' => (M (k + 1) ω' - M k ω') ^ 2) =
        (weight start x k) ^ 2 * fun ω' => (e k ω') ^ 2 := by
      funext ω'
      rw [hMsucc]
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_left]
      ring
    have hbd : ∀ᵐ ω ∂μ, |(fun ω' => (e k ω') ^ 2) ω| ≤ K ^ 2 := by
      filter_upwards [heK k] with ω hω
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    have he2int : Integrable (fun ω' => (e k ω') ^ 2) μ :=
      Integrable.of_bound ((hem k).pow 2).aestronglyMeasurable (K ^ 2)
        (by simpa [Real.norm_eq_abs] using hbd)
    have hpull := condExp_stronglyMeasurable_mul_of_bound (ℱ.le k) ((hw k).pow 2) he2int 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, Pi.pow_apply, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (weight_abs_le start x k ω))
    filter_upwards [condExp_nonneg (m := ℱ k) (ae_of_all μ fun ω => sq_nonneg
      (M (k + 1) ω - M k ω)), hpull, ae_bdd_abs_condExp_of_ae_bdd_abs (m := ℱ k) hbd]
      with ω h0 h1 h2
    refine ⟨h0, ?_⟩
    rw [hd, h1, Pi.mul_apply, Pi.pow_apply]
    have := (le_abs_self _).trans h2
    nlinarith [sq_nonneg (weight start x k ω)]
  filter_upwards [hmart.ae_tendsto_of_tendsto_predictableQuadVar hinteg, ae_all_iff.2 hq]
    with ω h1 h2
  have hle : ∀ n, ∑ k ∈ range n, μ[(fun ω' => (M (k + 1) ω' - M k ω') ^ 2) | ℱ k] ω ≤
      2 * K ^ 2 := fun n => by
    calc ∑ k ∈ range n, μ[(fun ω' => (M (k + 1) ω' - M k ω') ^ 2) | ℱ k] ω
        ≤ ∑ k ∈ range n, K ^ 2 * (weight start x k ω) ^ 2 := sum_le_sum fun k _ => (h2 k).2
      _ = K ^ 2 * ∑ k ∈ range n, (weight start x k ω) ^ 2 := (mul_sum _ _ _).symm
      _ ≤ K ^ 2 * 2 := mul_le_mul_of_nonneg_left (sum_weight_sq_le (start · ω) x n) (sq_nonneg K)
      _ = 2 * K ^ 2 := by ring
  have hconv := (summable_of_sum_range_le (fun k => (h2 k).1) hle).hasSum.tendsto_sum_nat
  exact h1 ⟨_, hconv⟩

end Noise

/-! ### The induction on the number of steps to go -/

section Induction

variable [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A]

-- The argument along one path: given that the averages of the noise along the visits tend to
-- `0` and that the conditional means of the returns are those of the greedy policies, the
-- estimates converge, by induction on the number of steps to go.
private lemma pathwise (M : MDP S A ℝ) (γ : ℝ) (H : ℕ) (start : ℕ → ℕ × S × A)
    (π : ℕ → ℕ → S → A) (G c : ℕ → ℝ) (hπ : ∀ n, IsGreedy H (estimate start G n) (π n))
    (hvisit : ∀ h s a, 1 ≤ h → h ≤ H → ∃ᶠ n in atTop, start n = (h, s, a))
    (hnoise : ∀ x, (∃ᶠ n in atTop, start n = x) → Tendsto (fun n =>
      (∑ m ∈ range n, if start m = x then G m - c m else 0) / visits start n x) atTop (𝓝 0))
    (hmean : ∀ n, c n = qValue M γ (finiteHorizonPolicyValue M γ (π n) ((start n).1 - 1))
      (start n).2.1 (start n).2.2) :
    (∀ h s a, 1 ≤ h → h ≤ H → Tendsto (fun n => estimate start G n h s a) atTop
      (𝓝 (qValue M γ (finiteHorizonValue M γ (h - 1)) s a))) ∧
    ∀ᶠ n in atTop, ∀ k ≤ H, ∀ s,
      finiteHorizonPolicyValue M γ (π n) k s = finiteHorizonValue M γ k s := by
  have hopt : ∀ j ≤ H, (∀ k s a, 1 ≤ k → k ≤ j → Tendsto (fun n => estimate start G n k s a)
      atTop (𝓝 (qValue M γ (finiteHorizonValue M γ (k - 1)) s a))) →
      ∀ᶠ n in atTop, ∀ k ≤ j, finiteHorizonPolicyValue M γ (π n) k =
        finiteHorizonValue M γ k := by
    intro j hj hconv
    have hmax : ∀ᶠ n in atTop, ∀ k ∈ Icc 1 j, ∀ s,
        qValue M γ (finiteHorizonValue M γ (k - 1)) s (π n k s) =
          bellman M γ (finiteHorizonValue M γ (k - 1)) s := by
      refine (eventually_all_finset _).2 fun k hk => eventually_all.2 fun s => ?_
      obtain ⟨hk1, hkj⟩ := mem_Icc.1 hk
      exact eventually_maximizes (fun a => hconv k s a hk1 hkj)
        (Eventually.of_forall fun n a => hπ n k hk1 (hkj.trans hj) s a)
    filter_upwards [hmax] with n hn
    exact policyValue_eq_of_maximizes M γ (π n) j fun k hk1 hkj s =>
      hn k (mem_Icc.2 ⟨hk1, hkj⟩) s
  have hconv : ∀ j ≤ H, ∀ k s a, 1 ≤ k → k ≤ j → Tendsto (fun n => estimate start G n k s a)
      atTop (𝓝 (qValue M γ (finiteHorizonValue M γ (k - 1)) s a)) := by
    intro j
    induction j with
    | zero => intro _ k s a h1 h2; omega
    | succ j ih =>
      intro hj k s a hk1 hkj
      rcases Nat.lt_or_ge k (j + 1) with hlt | hge
      · exact ih (by omega) k s a hk1 (by omega)
      obtain rfl : k = j + 1 := by omega
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hopt j (by omega) (ih (by omega)))
      have hfreq := hvisit (j + 1) s a hk1 hj
      have hmeans := tendsto_average_of_eventually start (j + 1, s, a) c
        (qValue M γ (finiteHorizonValue M γ j) s a) n₀ (fun m hm hx => by
          rw [hmean m, hx]
          change qValue M γ (finiteHorizonPolicyValue M γ (π m) (j + 1 - 1)) s a = _
          rw [Nat.add_sub_cancel, hn₀ m hm j le_rfl])
        (tendsto_visits start _ hfreq)
      have hsum := hmeans.add (hnoise _ hfreq)
      rw [add_zero] at hsum
      simp only [Nat.add_sub_cancel]
      refine hsum.congr fun n => ?_
      rw [estimate, ← add_div, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
  refine ⟨fun h s a h1 h2 => hconv H le_rfl h s a h1 h2, ?_⟩
  filter_upwards [hopt H le_rfl (hconv H le_rfl)] with n hn k hk s
  rw [hn k hk]

end Induction

/-! ### The theorem -/

/-- **With exploring starts and a finite horizon, the averaged returns of episodes that follow the
current greedy policy converge almost surely to the action values of the backward recursion, and
with transition probabilities and a nonnegative discount the greedy policies are optimal from some
episode on.** A finite Markov decision process has a finite set of states, a nonempty finite set of
actions, rewards $r(s, a)$, transition numbers $P(s, a, s')$ and a real discount $\gamma$. With $h$
steps to go, the backward recursion gives the values $V^*_0 = 0$ and
$V^*_h(s) = \max_a Q^*_h(s, a)$, with the action values
$Q^*_h(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*_{h-1}(s')$. A policy $\pi$ takes the
action $\pi(k, s)$ in the state $s$ with $k$ steps to go; its values are $V^\pi_0 = 0$ and
$V^\pi_k(s) = r(s, \pi(k, s)) + \gamma \sum_{s'} P(s, \pi(k, s), s') V^\pi_{k-1}(s')$.

Episodes $n = 0, 1, 2, \dots$ are played on a probability space with a filtration $(\mathcal F_n)$.
The episode $n$ starts from a triple $x_n = (h_n, s_n, a_n)$ of a number of steps to go, a state and
a first action, chosen by any rule whose events are in $\mathcal F_n$, and its return $G_n$ is
$\mathcal F_{n+1}$-measurable, with $|G_n| \le B$ almost surely. The estimate $Q_n(h, s, a)$ is the
mean of the returns $G_m$ of the episodes $m < n$ with $x_m = (h, s, a)$, and $0$ if there are none:
only the starting triple of each episode is updated. The policy $\pi_n$ is greedy for $Q_n$: almost
surely, for every $n$, every $1 \le k \le H$ and every state $s$, the action $\pi_n(k, s)$ maximizes
$Q_n(k, s, \cdot)$, ties being broken in any way. The conditional mean of the return is that of an
episode that takes the action $a_n$ and then follows $\pi_n$ for $h_n - 1$ steps: almost surely

$$\mathbb{E}[G_n \mid \mathcal F_n] = r(s_n, a_n) +
  \gamma \sum_{s'} P(s_n, a_n, s')\, V^{\pi_n}_{h_n - 1}(s'),$$

where $h_n - 1$ is read as $0$ when $h_n = 0$; this holds for episodes simulated in the process. If
almost surely every triple $(h, s, a)$ with $1 \le h \le H$ is a start infinitely often, then almost
surely:

1. $Q_n(h, s, a) \to Q^*_h(s, a)$ for every $1 \le h \le H$, every state $s$ and every action $a$;
2. from some episode on, $V^{\pi_n}_k(s) = V^*_k(s)$ for every $k \le H$ and every state $s$;
3. if the numbers $P(s, a, s')$ are nonnegative with $\sum_{s'} P(s, a, s') = 1$ and $\gamma \ge 0$,
   then from some episode on $\pi_n$ is optimal: $V^\pi_k(s) \le V^{\pi_n}_k(s)$ for every policy
   $\pi$, every $k \le H$ and every state $s$.

Source: derived here. Background: C. Wang, S. Yuan, K. Shao and K. Ross, *On the Convergence of the
Monte Carlo Exploring Starts Algorithm for Reinforcement Learning*, ICLR 2022 (not read;
unverified); R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, second
edition, MIT Press, 2018 (not read; unverified). -/
theorem monte_carlo_exploring_starts [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty A] {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : MDP S A ℝ) (γ : ℝ) (H : ℕ) (ℱ : Filtration ℕ m0) (start : ℕ → Ω → ℕ × S × A)
    (π : ℕ → Ω → ℕ → S → A) (G : ℕ → Ω → ℝ) {B : ℝ}
    (hstart : ∀ n x, MeasurableSet[ℱ n] {ω | start n ω = x})
    (hπ : ∀ᵐ ω ∂μ, ∀ n, IsGreedy H (estimate (start · ω) (G · ω) n) (π n ω))
    (hG : ∀ n, StronglyMeasurable[ℱ (n + 1)] (G n))
    (hB : ∀ n, ∀ᵐ ω ∂μ, |G n ω| ≤ B)
    (hmean : ∀ n, μ[G n | ℱ n] =ᵐ[μ] fun ω => qValue M γ
      (finiteHorizonPolicyValue M γ (π n ω) ((start n ω).1 - 1)) (start n ω).2.1 (start n ω).2.2)
    (hvisit : ∀ᵐ ω ∂μ, ∀ h s a, 1 ≤ h → h ≤ H → ∃ᶠ n in atTop, start n ω = (h, s, a)) :
    ∀ᵐ ω ∂μ,
      (∀ h s a, 1 ≤ h → h ≤ H → Tendsto (fun n => estimate (start · ω) (G · ω) n h s a) atTop
        (𝓝 (qValue M γ (finiteHorizonValue M γ (h - 1)) s a))) ∧
      (∀ᶠ n in atTop, ∀ k ≤ H, ∀ s,
        finiteHorizonPolicyValue M γ (π n ω) k s = finiteHorizonValue M γ k s) ∧
      (M.Stochastic → 0 ≤ γ → ∀ᶠ n in atTop, ∀ (π' : ℕ → S → A), ∀ k ≤ H, ∀ s,
        finiteHorizonPolicyValue M γ π' k s ≤ finiteHorizonPolicyValue M γ (π n ω) k s) := by
  set e : ℕ → Ω → ℝ := fun n ω => G n ω - μ[G n | ℱ n] ω with he_def
  have hGint : ∀ n, Integrable (G n) μ := fun n =>
    Integrable.of_bound ((hG n).mono (ℱ.le _)).aestronglyMeasurable B
      (by simpa [Real.norm_eq_abs] using hB n)
  have he : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k) := fun k =>
    (hG k).sub (stronglyMeasurable_condExp.mono (ℱ.mono k.le_succ))
  have heK : ∀ k, ∀ᵐ ω ∂μ, |e k ω| ≤ 2 * B := fun k => by
    filter_upwards [hB k, ae_bdd_abs_condExp_of_ae_bdd_abs (m := ℱ k) (hB k)] with ω h1 h2
    calc |e k ω| = |G k ω - μ[G k | ℱ k] ω| := rfl
      _ ≤ |G k ω| + |μ[G k | ℱ k] ω| := abs_sub _ _
      _ ≤ 2 * B := by linarith
  have hce : ∀ k, μ[e k | ℱ k] =ᵐ[μ] 0 := fun k => by
    have h1 := condExp_sub (hGint k) (integrable_condExp (m := ℱ k) (μ := μ) (f := G k)) (ℱ k)
    have h2 : μ[μ[G k | ℱ k] | ℱ k] = μ[G k | ℱ k] :=
      condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
    have e1 : e k = G k - μ[G k | ℱ k] := rfl
    filter_upwards [h1] with ω h1
    rw [e1, h1, Pi.sub_apply, h2, sub_self, Pi.zero_apply]
  have hnoise : ∀ᵐ ω ∂μ, ∀ x, ∃ l, Tendsto (fun n => ∑ k ∈ range n, weight start x k ω * e k ω)
      atTop (𝓝 l) :=
    ae_all_iff.2 fun x => ae_exists_tendsto_weighted ℱ start hstart he heK hce x
  filter_upwards [hπ, hvisit, hnoise, ae_all_iff.2 heK, ae_all_iff.2 hmean]
    with ω hπω hvω hnω hbω hmω
  obtain ⟨h1, h2⟩ := pathwise M γ H (start · ω) (π · ω) (G · ω) (fun n => μ[G n | ℱ n] ω) hπω hvω
    (fun x hx => tendsto_average_of_summable (start · ω) x (e · ω) (2 * B) hbω
      (tendsto_visits _ x hx) (hnω x)) hmω
  refine ⟨h1, h2, fun hM hγ => h2.mono fun n hn π' k hk s => ?_⟩
  rw [hn k hk s]
  exact finiteHorizonValue_ge_policy M γ hM hγ π' k s

end Cslib.MachineLearning.MonteCarloExploringStarts
