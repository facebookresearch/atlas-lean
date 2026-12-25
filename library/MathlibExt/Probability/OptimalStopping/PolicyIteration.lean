/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OptimalStopping.SnellEnvelope

/-!
# Improvement of stopping rules by looking ahead

Let `G 0, …, G N` be integrable rewards adapted to a filtration `𝒢` on a finite measure space.
A stopping rule is given by a family of dates `τ n` (the date at which the rule stops when it
has not stopped before `n`) with `τ N = N` and, for `n < N`, either `τ n = n` or
`τ n = τ (n + 1)`, the event `{τ n = n}` being in `𝒢 n`. Its values are
`Y n = E[G (τ n) | 𝒢 n]`. For a window `w`, the look-ahead values are
`W n = max_{n ≤ p ≤ min (n + w) N} E[G (τ p) | 𝒢 n]`, and the improved rule stops at `n < N`
exactly when `W n ≤ G n`.

* `stoppingRule_improvement`: `Y n ≤ W n ≤ Y' n ≤ S n` and `G n ≤ Y' n` almost everywhere,
  where `Y'` are the values of the improved rule and `S` is the Snell envelope.
* `stoppingRule_iteration`: repeating the improvement from any rule, with windows at least `1`,
  gives `Y n = S n` for `n ≥ N - m` after `m` rounds, so an optimal rule after `N` rounds.

## Implementation notes

The rules are families of dates `τ : ℕ → Ω → ℕ` with the properties above, as hypotheses; the
improved rule is any family whose stopping events are `{W n ≤ G n}`, which determines it. The
values are written `μ[fun ω => G (τ n ω) ω | 𝒢 n]`; no stopping time is needed in the proofs,
which go by backward induction through `E[G (τ n) | 𝒢 n] = G n` on `{τ n = n}` and
`E[E[G (τ (n + 1)) | 𝒢 (n + 1)] | 𝒢 n]` off it.

## References

* [A. Kolodko and J. Schoenmakers, *Iterative construction of the optimal Bermudan stopping
  time*, Finance and Stochastics 10(1), 27–49, 2006][kolodko2006iterative] (read: Sections 3
  and 4).
* R. A. Howard, *Dynamic Programming and Markov Processes*, MIT Press, 1960 (not read;
  unverified).
-/

@[expose] public section

open MeasureTheory Filter

namespace MeasureTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {G : ℕ → Ω → ℝ} {N : ℕ}

-- One step of a stopping family: stop now, or follow the family from the next date.
private theorem stopped_eq_piecewise {τ : ℕ → Ω → ℕ}
    (hc : ∀ n < N, ∀ ω, τ n ω = n ∨ τ n ω = τ (n + 1) ω) {n : ℕ} (hn : n < N) :
    (fun ω => G (τ n ω) ω) = {ω | τ n ω = n}.indicator (G n) +
      {ω | τ n ω = n}ᶜ.indicator (fun ω => G (τ (n + 1) ω) ω) := by
  funext ω
  by_cases h : τ n ω = n
  · simp [Set.indicator, h]
  · have h' := (hc n hn ω).resolve_left h
    simp only [Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_compl_iff, h,
      ↓reduceIte, not_false_eq_true, zero_add]
    rw [h']

-- The stopped rewards of a stopping family are integrable.
private theorem integrable_stopped (hint : ∀ k, Integrable (G k) μ) {τ : ℕ → Ω → ℕ}
    (hN : ∀ ω, τ N ω = N) (hc : ∀ n < N, ∀ ω, τ n ω = n ∨ τ n ω = τ (n + 1) ω)
    (hB : ∀ n < N, MeasurableSet[𝒢 n] {ω | τ n ω = n}) {n : ℕ} (hn : n ≤ N) :
    Integrable (fun ω => G (τ n ω) ω) μ := by
  induction h : N - n generalizing n with
  | zero =>
    obtain rfl : n = N := by omega
    have e : (fun ω => G (τ n ω) ω) = G n := funext fun ω => by rw [hN]
    rw [e]
    exact hint n
  | succ k ih =>
    have hlt : n < N := by omega
    rw [stopped_eq_piecewise hc hlt]
    exact ((hint n).indicator (𝒢.le n _ (hB n hlt))).add
      ((ih (n := n + 1) (by omega) (by omega)).indicator (𝒢.le n _ (hB n hlt)).compl)

-- At the last date every stopping family stops, and its value is the last reward.
private theorem condExp_stopped_last [IsFiniteMeasure μ] (hG : StronglyAdapted 𝒢 G)
    (hint : ∀ k, Integrable (G k) μ) {τ : ℕ → Ω → ℕ} (hN : ∀ ω, τ N ω = N) :
    μ[fun ω => G (τ N ω) ω | 𝒢 N] = G N := by
  have e : (fun ω => G (τ N ω) ω) = G N := funext fun ω => by rw [hN]
  rw [e]
  exact condExp_of_stronglyMeasurable (𝒢.le N) (hG N) (hint N)

-- The backward recursion of the values of a stopping family.
private theorem condExp_stopped_ae_eq [IsFiniteMeasure μ] (hG : StronglyAdapted 𝒢 G)
    (hint : ∀ k, Integrable (G k) μ) {τ : ℕ → Ω → ℕ} (hN : ∀ ω, τ N ω = N)
    (hc : ∀ n < N, ∀ ω, τ n ω = n ∨ τ n ω = τ (n + 1) ω)
    (hB : ∀ n < N, MeasurableSet[𝒢 n] {ω | τ n ω = n}) {n : ℕ} (hn : n < N) :
    μ[fun ω => G (τ n ω) ω | 𝒢 n] =ᵐ[μ] {ω | τ n ω = n}.indicator (G n) +
      {ω | τ n ω = n}ᶜ.indicator (μ[μ[fun ω => G (τ (n + 1) ω) ω | 𝒢 (n + 1)] | 𝒢 n]) := by
  set B := {ω | τ n ω = n}
  have hBm : MeasurableSet[𝒢 n] B := hB n hn
  have hi : Integrable (fun ω => G (τ (n + 1) ω) ω) μ := integrable_stopped hint hN hc hB hn
  have h1 : μ[B.indicator (G n) | 𝒢 n] = B.indicator (G n) :=
    condExp_of_stronglyMeasurable (𝒢.le n) ((hG n).indicator hBm)
      ((hint n).indicator (𝒢.le n _ hBm))
  have h2 := condExp_indicator (m := 𝒢 n) hi hBm.compl
  have h3 : μ[fun ω => G (τ (n + 1) ω) ω | 𝒢 n] =ᵐ[μ]
      μ[μ[fun ω => G (τ (n + 1) ω) ω | 𝒢 (n + 1)] | 𝒢 n] :=
    (condExp_condExp_of_le (𝒢.mono n.le_succ) (𝒢.le (n + 1))).symm
  rw [stopped_eq_piecewise hc hn]
  filter_upwards [condExp_add ((hint n).indicator (𝒢.le n _ hBm)) (hi.indicator
    (𝒢.le n _ hBm.compl)) (𝒢 n), h2, h3] with ω ha hb hc'
  rw [ha, Pi.add_apply, h1, hb, Pi.add_apply]
  congr 1
  by_cases hω : ω ∈ Bᶜ
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, hc']
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]

-- The values of a stopping family lie below the Snell envelope.
private theorem condExp_stopped_le_snell [IsFiniteMeasure μ] (hG : StronglyAdapted 𝒢 G)
    (hint : ∀ k, Integrable (G k) μ) {τ : ℕ → Ω → ℕ} (hN : ∀ ω, τ N ω = N)
    (hc : ∀ n < N, ∀ ω, τ n ω = n ∨ τ n ω = τ (n + 1) ω)
    (hB : ∀ n < N, MeasurableSet[𝒢 n] {ω | τ n ω = n}) {n : ℕ} (hn : n ≤ N) :
    μ[fun ω => G (τ n ω) ω | 𝒢 n] ≤ᵐ[μ] snellEnvelope 𝒢 μ G N n := by
  induction h : N - n generalizing n with
  | zero =>
    obtain rfl : n = N := by omega
    rw [condExp_stopped_last hG hint hN, snellEnvelope_of_le le_rfl]
  | succ k ih =>
    have hlt : n < N := by omega
    have hmono : μ[μ[fun ω => G (τ (n + 1) ω) ω | 𝒢 (n + 1)] | 𝒢 n] ≤ᵐ[μ]
        μ[snellEnvelope 𝒢 μ G N (n + 1) | 𝒢 n] :=
      condExp_mono integrable_condExp (integrable_snellEnvelope hint _)
        (ih (n := n + 1) (by omega) (by omega))
    filter_upwards [condExp_stopped_ae_eq hG hint hN hc hB hlt, hmono] with ω h1 h2
    rw [h1, snellEnvelope_of_lt hlt, Pi.add_apply]
    by_cases hω : τ n ω = n
    · rw [Set.indicator_of_mem (show ω ∈ {ω | τ n ω = n} from hω),
        Set.indicator_of_notMem (show ω ∉ {ω | τ n ω = n}ᶜ from fun h => h hω), add_zero]
      exact le_max_left _ _
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | τ n ω = n} from hω),
        Set.indicator_of_mem (show ω ∈ {ω | τ n ω = n}ᶜ from hω), zero_add]
      exact h2.trans (le_max_right _ _)

-- The look-ahead values of a stopping family for a window `w`.
private noncomputable def lookahead (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (G : ℕ → Ω → ℝ)
    (N : ℕ) (τ : ℕ → Ω → ℕ) (w n : ℕ) : Ω → ℝ :=
  (Finset.range (w + 1)).sup' Finset.nonempty_range_add_one
    fun j => μ[fun ω => G (τ (min (n + j) N) ω) ω | 𝒢 n]

private theorem lookahead_apply (τ : ℕ → Ω → ℕ) (w n : ℕ) (ω : Ω) :
    lookahead μ 𝒢 G N τ w n ω = (Finset.range (w + 1)).sup' Finset.nonempty_range_add_one
      fun j => μ[fun ω => G (τ (min (n + j) N) ω) ω | 𝒢 n] ω :=
  Finset.sup'_apply _ _ _

-- Each look-ahead term lies below the look-ahead value.
private theorem le_lookahead (τ : ℕ → Ω → ℕ) {w j : ℕ} (hj : j ≤ w) (n : ℕ) (ω : Ω) :
    μ[fun ω => G (τ (min (n + j) N) ω) ω | 𝒢 n] ω ≤ lookahead μ 𝒢 G N τ w n ω := by
  rw [lookahead_apply]
  exact Finset.le_sup' (fun j => μ[fun ω => G (τ (min (n + j) N) ω) ω | 𝒢 n] ω)
    (Finset.mem_range.2 (by omega))

private theorem stronglyMeasurable_lookahead (τ : ℕ → Ω → ℕ) (w n : ℕ) :
    StronglyMeasurable[𝒢 n] (lookahead μ 𝒢 G N τ w n) := by
  unfold lookahead
  exact Finset.sup'_induction (p := fun f : Ω → ℝ => StronglyMeasurable[𝒢 n] f) _ _
    (fun _ hf _ hg => by let := 𝒢 n; exact hf.sup hg) fun _ _ => stronglyMeasurable_condExp

private theorem integrable_lookahead (τ : ℕ → Ω → ℕ) (w n : ℕ) :
    Integrable (lookahead μ 𝒢 G N τ w n) μ := by
  unfold lookahead
  exact Finset.sup'_induction (p := fun f : Ω → ℝ => Integrable f μ) _ _
    (fun _ hf _ hg => hf.sup hg) fun _ _ => integrable_condExp

-- The look-ahead values are at most the reward or the expected next look-ahead value.
private theorem lookahead_ae_le [IsFiniteMeasure μ] (hG : StronglyAdapted 𝒢 G)
    (hint : ∀ k, Integrable (G k) μ) {τ : ℕ → Ω → ℕ} (hN : ∀ ω, τ N ω = N)
    (hc : ∀ n < N, ∀ ω, τ n ω = n ∨ τ n ω = τ (n + 1) ω)
    (hB : ∀ n < N, MeasurableSet[𝒢 n] {ω | τ n ω = n}) (w : ℕ) {n : ℕ} (hn : n < N) :
    ∀ᵐ ω ∂μ, lookahead μ 𝒢 G N τ w n ω ≤
      max (G n ω) (μ[lookahead μ 𝒢 G N τ w (n + 1) | 𝒢 n] ω) := by
  set W := lookahead μ 𝒢 G N τ w
  -- The first term: the value at `n`.
  have h0 : ∀ᵐ ω ∂μ, μ[fun ω => G (τ (min (n + 0) N) ω) ω | 𝒢 n] ω ≤
      max (G n ω) (μ[W (n + 1) | 𝒢 n] ω) := by
    have hmono : μ[μ[fun ω => G (τ (n + 1) ω) ω | 𝒢 (n + 1)] | 𝒢 n] ≤ᵐ[μ] μ[W (n + 1) | 𝒢 n] :=
      condExp_mono integrable_condExp (integrable_lookahead τ w (n + 1))
        (Eventually.of_forall fun ω => by
          have := le_lookahead (μ := μ) (𝒢 := 𝒢) (G := G) (N := N) τ (Nat.zero_le w) (n + 1) ω
          rwa [Nat.add_zero, min_eq_left (by omega)] at this)
    rw [Nat.add_zero, min_eq_left hn.le]
    filter_upwards [condExp_stopped_ae_eq hG hint hN hc hB hn, hmono] with ω h1 h2
    rw [h1, Pi.add_apply]
    by_cases hω : τ n ω = n
    · rw [Set.indicator_of_mem (show ω ∈ {ω | τ n ω = n} from hω),
        Set.indicator_of_notMem (show ω ∉ {ω | τ n ω = n}ᶜ from fun h => h hω), add_zero]
      exact le_max_left _ _
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | τ n ω = n} from hω),
        Set.indicator_of_mem (show ω ∈ {ω | τ n ω = n}ᶜ from hω), zero_add]
      exact h2.trans (le_max_right _ _)
  -- The later terms: a term of the next look-ahead value, conditioned on `𝒢 n`.
  have hj : ∀ i, i + 1 ≤ w → ∀ᵐ ω ∂μ, μ[fun ω => G (τ (min (n + (i + 1)) N) ω) ω | 𝒢 n] ω ≤
      max (G n ω) (μ[W (n + 1) | 𝒢 n] ω) := by
    intro i hi
    have e : n + (i + 1) = n + 1 + i := by omega
    rw [e]
    have htower := (condExp_condExp_of_le (μ := μ)
      (f := fun ω => G (τ (min (n + 1 + i) N) ω) ω) (𝒢.mono n.le_succ) (𝒢.le (n + 1))).symm
    have hmono : μ[μ[fun ω => G (τ (min (n + 1 + i) N) ω) ω | 𝒢 (n + 1)] | 𝒢 n] ≤ᵐ[μ]
        μ[W (n + 1) | 𝒢 n] :=
      condExp_mono integrable_condExp (integrable_lookahead τ w (n + 1))
        (Eventually.of_forall fun ω => le_lookahead τ (by omega) (n + 1) ω)
    filter_upwards [htower, hmono] with ω h1 h2
    exact (h1.trans_le h2).trans (le_max_right _ _)
  have hall : ∀ᵐ ω ∂μ, ∀ j : ℕ, j ≤ w → μ[fun ω => G (τ (min (n + j) N) ω) ω | 𝒢 n] ω ≤
      max (G n ω) (μ[W (n + 1) | 𝒢 n] ω) := by
    refine ae_all_iff.2 fun j => ?_
    rcases j with _ | i
    · filter_upwards [h0] with ω h _ using h
    · by_cases hi : i + 1 ≤ w
      · filter_upwards [hj i hi] with ω h _ using h
      · exact Eventually.of_forall fun ω h => absurd h hi
  filter_upwards [hall] with ω h
  simp only [W]
  rw [lookahead_apply]
  exact Finset.sup'_le _ _ fun j hj => h j (by rw [Finset.mem_range] at hj; omega)

-- At the last date the look-ahead value is the last reward.
private theorem lookahead_last [IsFiniteMeasure μ] (hG : StronglyAdapted 𝒢 G)
    (hint : ∀ k, Integrable (G k) μ) {τ : ℕ → Ω → ℕ} (hN : ∀ ω, τ N ω = N) (w : ℕ) :
    lookahead μ 𝒢 G N τ w N = G N := by
  funext ω
  rw [lookahead_apply]
  have e : ∀ j, μ[fun ω => G (τ (min (N + j) N) ω) ω | 𝒢 N] = G N := fun j => by
    rw [min_eq_right (Nat.le_add_right N j)]
    exact condExp_stopped_last hG hint hN
  simp only [e]
  exact Finset.sup'_const _ _

/-- **Looking ahead improves a stopping rule.** Let $(\Omega, \mathcal F, \mu)$ be a finite
measure space with a filtration $(\mathcal G_n)_{n \ge 0}$, let $N \ge 0$, and let
$G_0, G_1, \dots$ be integrable real rewards, $G_n$ being $\mathcal G_n$-measurable. Let
$S_N = G_N$ and $S_n = \max(G_n, E[S_{n+1} \mid \mathcal G_n])$ for $n < N$. A stopping family is
a family of random dates $\tau_n$ with $\tau_N = N$ and, for every $n < N$, $\tau_n = n$ or
$\tau_n = \tau_{n+1}$ at every point, the event $\{\tau_n = n\}$ being in $\mathcal G_n$; its
values are $Y_n = E[G_{\tau_n} \mid \mathcal G_n]$. For a stopping family $\tau$ and an integer
$w \ge 0$, let
$$W_n = \max_{n \le p \le \min(n + w, N)} E[G_{\tau_p} \mid \mathcal G_n],$$
and let $\tau'$ be random dates with $\tau'_N = N$ and, for every $n < N$, $\tau'_n = n$ or
$\tau'_n = \tau'_{n+1}$ at every point, and $\tau'_n = n$ exactly where $W_n \le G_n$. Let
$Y'_n = E[G_{\tau'_n} \mid \mathcal G_n]$. Then, for every $n \le N$, almost everywhere:

1. $Y_n \le W_n$;
2. $W_n \le Y'_n$;
3. $G_n \le Y'_n$;
4. $Y'_n \le S_n$.

Source: [A. Kolodko and J. Schoenmakers, *Iterative construction of the optimal Bermudan stopping
time*, Finance and Stochastics 10(1), 27–49, 2006][kolodko2006iterative] (read: Theorem 3.1 and its
proof for items 1, 2 and 4, Corollary 3.2 for item 3, for a window $1 \le w \le N$ and nonnegative
rewards on a probability space); the proof here follows theirs. Derived here: the window $w = 0$ (a
window $w > N$ gives the same values as $w = N$), and rewards of any sign on a finite measure
space. -/
theorem stoppingRule_improvement [IsFiniteMeasure μ] (hG : StronglyAdapted 𝒢 G)
    (hint : ∀ k, Integrable (G k) μ) (w : ℕ) {τ τ' : ℕ → Ω → ℕ} (hN : ∀ ω, τ N ω = N)
    (hc : ∀ n < N, ∀ ω, τ n ω = n ∨ τ n ω = τ (n + 1) ω)
    (hB : ∀ n < N, MeasurableSet[𝒢 n] {ω | τ n ω = n}) :
    let W : ℕ → Ω → ℝ := fun n => (Finset.range (w + 1)).sup' Finset.nonempty_range_add_one
      fun j => μ[fun ω => G (τ (min (n + j) N) ω) ω | 𝒢 n]
    (∀ ω, τ' N ω = N) → (∀ n < N, ∀ ω, τ' n ω = n ∨ τ' n ω = τ' (n + 1) ω) →
    (∀ n < N, ∀ ω, τ' n ω = n ↔ W n ω ≤ G n ω) →
    ∀ n ≤ N, μ[fun ω => G (τ n ω) ω | 𝒢 n] ≤ᵐ[μ] W n ∧
      W n ≤ᵐ[μ] μ[fun ω => G (τ' n ω) ω | 𝒢 n] ∧
      G n ≤ᵐ[μ] μ[fun ω => G (τ' n ω) ω | 𝒢 n] ∧
      μ[fun ω => G (τ' n ω) ω | 𝒢 n] ≤ᵐ[μ] snellEnvelope 𝒢 μ G N n := by
  intro W hN' hc' hB'
  have hWdef : W = lookahead μ 𝒢 G N τ w := rfl
  rw [hWdef] at hB' ⊢
  -- The improved family is adapted.
  have hBm' : ∀ n < N, MeasurableSet[𝒢 n] {ω | τ' n ω = n} := fun n hn => by
    have e : {ω | τ' n ω = n} = {ω | lookahead μ 𝒢 G N τ w n ω ≤ G n ω} :=
      Set.ext fun ω => hB' n hn ω
    rw [e]
    exact @measurableSet_le _ _ _ _ _ (𝒢 n) _ _ _ _ _
      (stronglyMeasurable_lookahead τ w n).measurable (hG n).measurable
  -- Backward induction: `max (G n) (W n) ≤ Y' n`.
  have key : ∀ n ≤ N, ∀ᵐ ω ∂μ, max (G n ω) (lookahead μ 𝒢 G N τ w n ω) ≤
      μ[fun ω => G (τ' n ω) ω | 𝒢 n] ω := by
    intro n hn
    induction h : N - n generalizing n with
    | zero =>
      obtain rfl : n = N := by omega
      rw [lookahead_last hG hint hN, condExp_stopped_last hG hint hN']
      exact Eventually.of_forall fun ω => (max_self _).le
    | succ k ih =>
      have hlt : n < N := by omega
      have hmono : μ[lookahead μ 𝒢 G N τ w (n + 1) | 𝒢 n] ≤ᵐ[μ]
          μ[μ[fun ω => G (τ' (n + 1) ω) ω | 𝒢 (n + 1)] | 𝒢 n] :=
        condExp_mono (integrable_lookahead τ w (n + 1)) integrable_condExp
          (by filter_upwards [ih (n := n + 1) (by omega) (by omega)] with ω h' using
            (le_max_right _ _).trans h')
      filter_upwards [condExp_stopped_ae_eq hG hint hN' hc' hBm' hlt, hmono,
        lookahead_ae_le hG hint hN hc hB w hlt] with ω h1 h2 h3
      rw [h1, Pi.add_apply]
      by_cases hω : τ' n ω = n
      · rw [Set.indicator_of_mem (show ω ∈ {ω | τ' n ω = n} from hω),
          Set.indicator_of_notMem (show ω ∉ {ω | τ' n ω = n}ᶜ from fun h => h hω), add_zero]
        exact max_le le_rfl ((hB' n hlt ω).1 hω)
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | τ' n ω = n} from hω),
          Set.indicator_of_mem (show ω ∈ {ω | τ' n ω = n}ᶜ from hω), zero_add]
        have hlt' : G n ω < lookahead μ 𝒢 G N τ w n ω :=
          lt_of_not_ge fun h => hω ((hB' n hlt ω).2 h)
        have hW : lookahead μ 𝒢 G N τ w n ω ≤ μ[lookahead μ 𝒢 G N τ w (n + 1) | 𝒢 n] ω :=
          (le_max_iff.1 h3).resolve_left (not_le.2 hlt')
        exact max_le (hlt'.le.trans (hW.trans h2)) (hW.trans h2)
  intro n hn
  refine ⟨Eventually.of_forall fun ω => ?_, ?_, ?_,
    condExp_stopped_le_snell hG hint hN' hc' hBm' hn⟩
  · have := le_lookahead (μ := μ) (𝒢 := 𝒢) (G := G) (N := N) τ (Nat.zero_le w) n ω
    rwa [Nat.add_zero, min_eq_left hn] at this
  · filter_upwards [key n hn] with ω h using (le_max_right _ _).trans h
  · filter_upwards [key n hn] with ω h using (le_max_left _ _).trans h

/-- **Repeated look-ahead improvement reaches an optimal stopping rule in at most as many
rounds as there are dates.** Let $(\Omega, \mathcal F, \mu)$ be a finite measure space with a
filtration $(\mathcal G_n)_{n \ge 0}$, let $N \ge 0$, and let $G_0, G_1, \dots$ be integrable
real rewards, $G_n$ being $\mathcal G_n$-measurable. Let $S_N = G_N$ and
$S_n = \max(G_n, E[S_{n+1} \mid \mathcal G_n])$ for $n < N$. For every round $k \ge 0$ let
$\tau^k_0, \dots, \tau^k_N$ be random dates with $\tau^k_N = N$ and, for every $n < N$,
$\tau^k_n = n$ or $\tau^k_n = \tau^k_{n+1}$ at every point, the event $\{\tau^0_n = n\}$ being
in $\mathcal G_n$ for every $n < N$. Let $w_k \ge 1$ be integers, let
$$W^k_n = \max_{n \le p \le \min(n + w_k, N)} E[G_{\tau^k_p} \mid \mathcal G_n],$$
and assume that, for every $k$ and every $n < N$, $\tau^{k+1}_n = n$ exactly where
$W^k_n \le G_n$. Then:

1. for every round $k$ and every date $n \le N$ with $n + k \ge N$,
   $E[G_{\tau^k_n} \mid \mathcal G_n] = S_n$ almost everywhere;
2. $E[G_{\tau^N_0}] = E[S_0]$;
3. $E[G_\sigma] \le E[G_{\tau^N_0}]$ for every stopping time $\sigma \le N$ of the filtration.

Source: [A. Kolodko and J. Schoenmakers, *Iterative construction of the optimal Bermudan
stopping time*, Finance and Stochastics 10(1), 27–49, 2006][kolodko2006iterative] (read:
Proposition 4.3 and its proof, with Lemma 4.2, for a window fixed over the rounds,
$1 \le w \le N$, and nonnegative rewards on a probability space); the proof here follows theirs.
Derived here: windows that change from round to round, and rewards of any sign on a finite
measure space. -/
theorem stoppingRule_iteration [IsFiniteMeasure μ] (hG : StronglyAdapted 𝒢 G)
    (hint : ∀ k, Integrable (G k) μ) (w : ℕ → ℕ) (hw : ∀ k, 1 ≤ w k)
    {τ : ℕ → ℕ → Ω → ℕ} (hN : ∀ k ω, τ k N ω = N)
    (hc : ∀ k, ∀ n < N, ∀ ω, τ k n ω = n ∨ τ k n ω = τ k (n + 1) ω)
    (hB : ∀ n < N, MeasurableSet[𝒢 n] {ω | τ 0 n ω = n}) :
    let W : ℕ → ℕ → Ω → ℝ := fun k n => (Finset.range (w k + 1)).sup'
      Finset.nonempty_range_add_one fun j => μ[fun ω => G (τ k (min (n + j) N) ω) ω | 𝒢 n]
    (∀ k, ∀ n < N, ∀ ω, τ (k + 1) n ω = n ↔ W k n ω ≤ G n ω) →
    (∀ k, ∀ n ≤ N, N ≤ n + k →
      μ[fun ω => G (τ k n ω) ω | 𝒢 n] =ᵐ[μ] snellEnvelope 𝒢 μ G N n) ∧
    ∫ ω, G (τ N 0 ω) ω ∂μ = ∫ ω, snellEnvelope 𝒢 μ G N 0 ω ∂μ ∧
    ∀ σ : Ω → WithTop ℕ, IsStoppingTime 𝒢 σ → (∀ ω, σ ω ≤ N) →
      ∫ ω, stoppedValue G σ ω ∂μ ≤ ∫ ω, G (τ N 0 ω) ω ∂μ := by
  intro W himp
  have hWdef : ∀ k, W k = lookahead μ 𝒢 G N (τ k) (w k) := fun k => rfl
  simp only [hWdef] at himp
  -- Every family is adapted.
  have hBk : ∀ k, ∀ n < N, MeasurableSet[𝒢 n] {ω | τ k n ω = n} := by
    intro k n hn
    rcases k with _ | k
    · exact hB n hn
    · have e : {ω | τ (k + 1) n ω = n} = {ω | lookahead μ 𝒢 G N (τ k) (w k) n ω ≤ G n ω} :=
        Set.ext fun ω => himp k n hn ω
      rw [e]
      exact @measurableSet_le _ _ _ _ _ (𝒢 n) _ _ _ _ _
        (stronglyMeasurable_lookahead (τ k) (w k) n).measurable (hG n).measurable
  have hstep := fun k => stoppingRule_improvement hG hint (w k) (hN k) (hc k) (hBk k) (hN (k + 1))
    (hc (k + 1)) (himp k)
  have h1 : ∀ k, ∀ n ≤ N, N ≤ n + k →
      μ[fun ω => G (τ k n ω) ω | 𝒢 n] =ᵐ[μ] snellEnvelope 𝒢 μ G N n := by
    intro k
    induction k with
    | zero =>
      intro n hn hnk
      obtain rfl : n = N := by omega
      rw [condExp_stopped_last hG hint (hN 0), snellEnvelope_of_le le_rfl]
    | succ k ih =>
      intro n hn hnk
      rcases hn.lt_or_eq with hlt | rfl
      · obtain ⟨-, hW, hGY, hYS⟩ := hstep k n hn
        -- The look-ahead value sees the next date, where the family is already optimal.
        have hnext : μ[snellEnvelope 𝒢 μ G N (n + 1) | 𝒢 n] ≤ᵐ[μ]
            lookahead μ 𝒢 G N (τ k) (w k) n := by
          have htower := (condExp_condExp_of_le (μ := μ)
            (f := fun ω => G (τ k (n + 1) ω) ω) (𝒢.mono n.le_succ) (𝒢.le (n + 1)))
          have hcongr := condExp_congr_ae (m := 𝒢 n) (ih (n + 1) hlt (by omega))
          filter_upwards [htower, hcongr] with ω ha hb
          have := le_lookahead (μ := μ) (𝒢 := 𝒢) (G := G) (N := N) (τ k) (hw k) n ω
          rw [min_eq_left (by omega : n + 1 ≤ N)] at this
          rw [← hb, ha]
          exact this
        filter_upwards [hW, hGY, hYS, hnext] with ω a b c d
        refine le_antisymm c ?_
        rw [snellEnvelope_of_lt hlt]
        exact max_le b (d.trans a)
      · rw [condExp_stopped_last hG hint (hN (k + 1)), snellEnvelope_of_le le_rfl]
  have h2 : ∫ ω, G (τ N 0 ω) ω ∂μ = ∫ ω, snellEnvelope 𝒢 μ G N 0 ω ∂μ := by
    rw [← integral_condExp (𝒢.le 0)]
    exact integral_congr_ae (h1 N 0 (Nat.zero_le N) (by omega))
  refine ⟨h1, h2, fun σ hσ hσN => ?_⟩
  rw [h2]
  exact integral_stoppedValue_le_integral_snellEnvelope_zero hG hint hσ hσN

end MeasureTheory
