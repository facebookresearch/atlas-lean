/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.FiniteHorizon
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Real-time dynamic programming over episodes

Real-time dynamic programming in a finite-horizon problem runs episodes of `H` steps. It keeps a
table of values for every number of remaining steps, acts greedily for it, and backs up only the
pairs of a state and a number of remaining steps that it visits. From an optimistic table, its
total expected loss over any number of episodes is at most the total initial overestimate.

* `sum_integral_loss_le_realTimeDynamicProgramming`: the bound on the total expected loss.

## References

* Y. Efroni, N. Merlis, M. Ghavamzadeh and S. Mannor, *Tight Regret Bounds for Model-Based
  Reinforcement Learning with Greedy Policies*, Advances in Neural Information Processing
  Systems 32, 2019, arXiv:1905.11527 (read: Section 3 and Appendix B).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.RealTimeDP

open MeasureTheory Filter FiniteHorizon

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}

/-! ### Measurability and bounds -/

-- A function of a random element of a finite type, `ω ↦ F (g ω) ω`, is measurable.
private theorem measurable_apply_of_finite {Ω B : Type*} [Finite B] {m : MeasurableSpace Ω}
    {g : Ω → B} (hg : ∀ b, MeasurableSet[m] {ω | g ω = b}) {F : B → Ω → ℝ}
    (hF : ∀ b, Measurable[m] (F b)) : Measurable[m] fun ω => F (g ω) ω := by
  classical
  have := Fintype.ofFinite B
  have h : (fun ω => F (g ω) ω) = fun ω => ∑ b, {ω | g ω = b}.indicator (F b) ω := by
    funext ω
    rw [Finset.sum_eq_single (g ω)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [h]
  exact Finset.measurable_sum (f := fun b => {ω | g ω = b}.indicator (F b)) _
    fun b _ => Measurable.indicator (hF b) (hg b)

omit [Fintype A] [Nonempty A] in
-- The action values of a table with measurable entries are measurable.
private theorem measurable_qValue {Ω : Type*} {m : MeasurableSpace Ω} {V : Ω → S → ℝ}
    (hV : ∀ y, Measurable[m] fun ω => V ω y) (s : S) (a : A) :
    Measurable[m] fun ω => qValue M 1 (V ω) s a :=
  measurable_const.add (measurable_const.mul
    (Finset.measurable_sum _ fun y _ => measurable_const.mul (hV y)))

-- The Bellman update of a table with measurable entries is measurable.
private theorem measurable_bellman {Ω : Type*} {m : MeasurableSpace Ω} {V : Ω → S → ℝ}
    (hV : ∀ y, Measurable[m] fun ω => V ω y) (s : S) :
    Measurable[m] fun ω => bellman M 1 (V ω) s := by
  have h : (fun ω => bellman M 1 (V ω) s) =
      Finset.univ.sup' Finset.univ_nonempty fun a ω => qValue M 1 (V ω) s a := by
    funext ω
    rw [Finset.sup'_apply]
    rfl
  rw [h]
  exact Finset.measurable_sup' _ fun a _ => measurable_qValue hV s a

omit [Fintype A] [Nonempty A] in
-- The values of a random policy are measurable.
private theorem measurable_policyValue [Finite A] {Ω : Type*} {m : MeasurableSpace Ω}
    {π : Ω → ℕ → S → A} (hπ : ∀ j s a, MeasurableSet[m] {ω | π ω j s = a}) :
    ∀ j s, Measurable[m] fun ω => finiteHorizonPolicyValue M 1 (π ω) j s := by
  intro j
  induction j with
  | zero => intro s; exact measurable_const
  | succ j ih =>
    intro s
    exact measurable_apply_of_finite (hπ (j + 1) s)
      (F := fun a ω => qValue M 1 (finiteHorizonPolicyValue M 1 (π ω) j) s a)
      fun a => measurable_qValue ih s a

omit [Nonempty A] in
-- The sum of the absolute rewards bounds every reward.
private theorem abs_reward_le (M : MDP S A ℝ) (s : S) (a : A) :
    |M.reward s a| ≤ ∑ s', ∑ a', |M.reward s' a'| :=
  (Finset.single_le_sum (f := fun a' => |M.reward s a'|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun s' => ∑ a', |M.reward s' a'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s))

omit [Fintype A] [Nonempty A] in
-- A weighted sum of a table bounded by `c` is bounded by `c`.
private theorem abs_sum_prob_le (hM : M.Stochastic) {V : S → ℝ} {c : ℝ} (hV : ∀ y, |V y| ≤ c)
    (s : S) (a : A) : |∑ y, M.prob s a y * V y| ≤ c :=
  calc |∑ y, M.prob s a y * V y| ≤ ∑ y, |M.prob s a y * V y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, M.prob s a y * c := Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (hM.1 s a y)]
        exact mul_le_mul_of_nonneg_left (hV y) (hM.1 s a y)
    _ = c := by rw [← Finset.sum_mul, hM.2, one_mul]

omit [Nonempty A] in
-- An action value of a table bounded by `c` is bounded by `R + c`.
private theorem abs_qValue_le (hM : M.Stochastic) {V : S → ℝ} {c : ℝ} (hV : ∀ y, |V y| ≤ c)
    (s : S) (a : A) : |qValue M 1 V s a| ≤ (∑ s', ∑ a', |M.reward s' a'|) + c := by
  rw [qValue, one_mul]
  exact (abs_add_le _ _).trans (add_le_add (abs_reward_le M s a) (abs_sum_prob_le hM hV s a))

-- The Bellman update of a table bounded by `c` is bounded by `R + c`.
private theorem abs_bellman_le (hM : M.Stochastic) {V : S → ℝ} {c : ℝ} (hV : ∀ y, |V y| ≤ c)
    (s : S) : |bellman M 1 V s| ≤ (∑ s', ∑ a', |M.reward s' a'|) + c := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (qValue M 1 V s)
  change |Finset.univ.sup' Finset.univ_nonempty (qValue M 1 V s)| ≤ _
  rw [ha]
  exact abs_qValue_le hM hV s a

omit [Nonempty A] in
-- The value of a policy with `j` remaining steps is bounded by `j R`.
private theorem abs_policyValue_le (hM : M.Stochastic) (π : ℕ → S → A) :
    ∀ j s, |finiteHorizonPolicyValue M 1 π j s| ≤ j * ∑ s', ∑ a', |M.reward s' a'| := by
  intro j
  induction j with
  | zero => intro s; simp [finiteHorizonPolicyValue]
  | succ j ih =>
    intro s
    have h := abs_qValue_le hM ih s (π (j + 1) s)
    change |qValue M 1 (finiteHorizonPolicyValue M 1 π j) s (π (j + 1) s)| ≤ _
    push_cast
    linarith

-- The optimal value with `j` remaining steps is bounded by `j R`.
private theorem abs_finiteHorizonValue_le (hM : M.Stochastic) :
    ∀ j s, |finiteHorizonValue M 1 j s| ≤ j * ∑ s', ∑ a', |M.reward s' a'| := by
  intro j
  induction j with
  | zero => intro s; simp [finiteHorizonValue_zero]
  | succ j ih =>
    intro s
    have h := abs_bellman_le hM ih s
    rw [finiteHorizonValue_succ]
    push_cast
    linarith

-- A bounded measurable function is integrable for a probability measure.
private theorem integrable_of_abs_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

/-! ### One step of the chain -/

-- For a bounded function of the next state whose values are measurable for the past, the
-- expectation is that of its conditional mean given the past.
private theorem integral_next {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → S} {n : ℕ} {p f : Ω → S → ℝ}
    (hX : ∀ y, MeasurableSet[ℱ (n + 1)] {ω | X (n + 1) ω = y})
    (hp : ∀ y, μ[{ω | X (n + 1) ω = y}.indicator (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
      fun ω => p ω y)
    (hf : ∀ y, Measurable[ℱ n] fun ω => f ω y) {C : ℝ} (hC : ∀ ω y, |f ω y| ≤ C) :
    ∫ ω, f ω (X (n + 1) ω) ∂μ = ∫ ω, ∑ y, p ω y * f ω y ∂μ := by
  classical
  have hm : ∀ y, MeasurableSet {ω | X (n + 1) ω = y} := fun y => ℱ.le (n + 1) _ (hX y)
  have hfi : ∀ y, Integrable (fun ω => f ω y) μ := fun y =>
    integrable_of_abs_le ((hf y).mono (ℱ.le n) le_rfl) fun ω => hC ω y
  have hprod : ∀ y, (fun ω => f ω y) * {ω | X (n + 1) ω = y}.indicator (fun _ => (1 : ℝ)) =
      {ω | X (n + 1) ω = y}.indicator (fun ω => f ω y) := fun y => by
    funext ω
    by_cases h : X (n + 1) ω = y <;> simp [Set.indicator, h]
  have hint : ∀ y, Integrable
      ((fun ω => f ω y) * {ω | X (n + 1) ω = y}.indicator (fun _ => (1 : ℝ))) μ := fun y => by
    rw [hprod]
    exact (hfi y).indicator (hm y)
  have hint1 : ∀ y, Integrable ({ω | X (n + 1) ω = y}.indicator (fun _ => (1 : ℝ))) μ :=
    fun y => (integrable_const 1).indicator (hm y)
  have hae : ∀ y,
      μ[(fun ω => f ω y) * {ω | X (n + 1) ω = y}.indicator (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
        fun ω => p ω y * f ω y := fun y => by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hf y).stronglyMeasurable (hint y)
      (hint1 y), hp y] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, mul_comm]
  have hsplit : (fun ω => f ω (X (n + 1) ω)) = fun ω =>
      ∑ y, ((fun ω => f ω y) * {ω | X (n + 1) ω = y}.indicator (fun _ => (1 : ℝ))) ω := by
    funext ω
    rw [Finset.sum_eq_single (X (n + 1) ω)]
    · simp [Set.indicator]
    · intro y _ hy
      simp [Set.indicator, Ne.symm hy]
    · simp
  rw [hsplit, integral_finsetSum _ fun y _ => hint y,
    integral_finsetSum _ fun y _ => integrable_condExp.congr (hae y)]
  exact Finset.sum_congr rfl fun y _ =>
    (integral_condExp (ℱ.le n)).symm.trans (integral_congr_ae (hae y))

/-! ### The total loss -/

/-- **The total expected loss of real-time dynamic programming is at most the initial
overestimate.** Let $M$ be a Markov decision process with a finite set of states, a finite
nonempty set of actions, real rewards $r(s, a)$ and transition probabilities $P(s, a, y)$ that
are nonnegative and sum to $1$ over $y$, and let $H$ be a horizon. Write
$Q_V(s, a) = r(s, a) + \sum_y P(s, a, y) V(y)$ and $(TV)(s) = \max_a Q_V(s, a)$, let
$V^*_j = T^j 0$ be the optimal value with $j$ remaining steps, and for a policy $\pi$, which
takes the action $\pi_j(s)$ in state $s$ with $j$ remaining steps, let $V^\pi_j$ be its value:
$V^\pi_0 = 0$ and $V^\pi_{j+1}(s) = Q_{V^\pi_j}(s, \pi_{j+1}(s))$.

Episode $k = 0, 1, \dots$ occupies the times $kH, \dots, kH + H - 1$; at time $kH + i$ there
are $H - i$ remaining steps. On a probability space with a filtration $(\mathcal F_n)$, let
$X_n$ be random states such that the event $X_n = y$ belongs to $\mathcal F_n$ for every state
$y$, let $\pi^k$ be random policies such that each event $\pi^k_j(s) = a$ belongs to
$\mathcal F_{kH}$, and let $W^k_j(s)$ be random tables. Assume:
1. within each episode the states follow the policy: for $i + 1 < H$,
   $P(X_{kH+i+1} = y \mid \mathcal F_{kH+i}) = P(X_{kH+i}, \pi^k_{H-i}(X_{kH+i}), y)$ almost
   surely; the first state of an episode is arbitrary;
2. the initial table $W^0 = W$ is deterministic and optimistic, $W_j \ge V^*_j$ for $j \le H$,
   with $W_0 = 0$;
3. each policy is greedy for the table of its episode, $Q_{W^k_{j-1}}(s, \pi^k_j(s)) =
   (TW^k_{j-1})(s)$ for $1 \le j \le H$ and every state $s$;
4. in episode $k$ only the visited pairs are backed up: with $x = X_{kH+i}$ for $i < H$,
   $W^{k+1}_{H-i}(x) = (TW^k_{H-i-1})(x)$, and every other entry of $W^{k+1}$ equals that of
   $W^k$.

Then for every number $K$ of episodes,
$$\sum_{k < K} \mathbb E\bigl[V^*_H(X_{kH}) - V^{\pi^k}_H(X_{kH})\bigr] \le
\sum_{j=1}^{H} \sum_s \bigl(W_j(s) - V^*_j(s)\bigr).$$

Source: the proof of Theorem 4, item 1, of Y. Efroni, N. Merlis, M. Ghavamzadeh and S. Mannor,
*Tight Regret Bounds for Model-Based Reinforcement Learning with Greedy Policies*, Advances in
Neural Information Processing Systems 32, 2019, arXiv:1905.11527 (Appendix B, p. 17, with
Lemma 1(i) and Lemma 2, pp. 15–16; read), which contains this inequality for rewards in $[0, 1]$
and the initial table $W_j(s) = j$ (their $H - (t - 1)$ at step $t$), and concludes
$\mathbb E[\mathrm{Regret}(K)] \le SH^2$. That proof uses the initial table only through its
optimism. Derived here: the statement for any optimistic initial table and any real rewards, and
its form with a filtration and the assumptions 1 to 4. -/
theorem sum_integral_loss_le_realTimeDynamicProgramming {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} (hM : M.Stochastic) {H : ℕ}
    {X : ℕ → Ω → S} {π : ℕ → Ω → ℕ → S → A} {W : ℕ → Ω → ℕ → S → ℝ} {W₀ : ℕ → S → ℝ}
    (hX : ∀ n y, MeasurableSet[ℱ n] {ω | X n ω = y})
    (hπ : ∀ k j s a, MeasurableSet[ℱ (k * H)] {ω | π k ω j s = a})
    (hmarkov : ∀ k i y, i + 1 < H →
      μ[{ω | X (k * H + i + 1) ω = y}.indicator (fun _ => (1 : ℝ)) | ℱ (k * H + i)] =ᵐ[μ]
        fun ω => M.prob (X (k * H + i) ω) (π k ω (H - i) (X (k * H + i) ω)) y)
    (hW₀ : ∀ ω, W 0 ω = W₀) (hW₀0 : ∀ s, W₀ 0 s = 0)
    (hopt : ∀ j, j ≤ H → finiteHorizonValue M 1 j ≤ W₀ j)
    (hgreedy : ∀ k ω j s, 1 ≤ j → j ≤ H →
      qValue M 1 (W k ω (j - 1)) s (π k ω j s) = bellman M 1 (W k ω (j - 1)) s)
    (hupdate : ∀ k ω i, i < H → W (k + 1) ω (H - i) (X (k * H + i) ω) =
      bellman M 1 (W k ω (H - i - 1)) (X (k * H + i) ω))
    (hkeep : ∀ k ω j s, (∀ i, i < H → H - i = j → X (k * H + i) ω ≠ s) →
      W (k + 1) ω j s = W k ω j s)
    (K : ℕ) :
    ∑ k ∈ Finset.range K, ∫ ω, (finiteHorizonValue M 1 H (X (k * H) ω) -
      finiteHorizonPolicyValue M 1 (π k ω) H (X (k * H) ω)) ∂μ ≤
      ∑ j ∈ Finset.range H, ∑ s, (W₀ (j + 1) s - finiteHorizonValue M 1 (j + 1) s) := by
  classical
  set R := ∑ s', ∑ a', |M.reward s' a'|
  set B₀ := ∑ j ∈ Finset.range (H + 1), ∑ s, |W₀ j s|
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hkH : ∀ k, (k + 1) * H = k * H + H := fun k => by ring
  have hsucc : ∀ j, 1 ≤ j →
      finiteHorizonValue M 1 j = bellman M 1 (finiteHorizonValue M 1 (j - 1)) := fun j hj => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [finiteHorizonValue_succ, Nat.add_sub_cancel]
  -- Every entry is either the one backed up at some step of the episode, or kept.
  have hcase : ∀ k ω j s, (∃ i, i < H ∧ H - i = j ∧ X (k * H + i) ω = s) ∨
      W (k + 1) ω j s = W k ω j s := fun k ω j s => by
    by_cases h : ∃ i, i < H ∧ H - i = j ∧ X (k * H + i) ω = s
    · exact Or.inl h
    · exact Or.inr (hkeep k ω j s fun i hi hj hXs => h ⟨i, hi, hj, hXs⟩)
  -- Terminal entries stay `0`.
  have hzero : ∀ k ω s, W k ω 0 s = 0 := by
    intro k
    induction k with
    | zero => intro ω s; rw [hW₀]; exact hW₀0 s
    | succ k ih =>
      intro ω s
      rw [hkeep k ω 0 s fun i hi hj => absurd hj (by omega)]
      exact ih ω s
  -- Optimism is kept.
  have hoptk : ∀ k ω j, j ≤ H → finiteHorizonValue M 1 j ≤ W k ω j := by
    intro k
    induction k with
    | zero => intro ω j hj; rw [hW₀]; exact hopt j hj
    | succ k ih =>
      intro ω j hj s
      rcases hcase k ω j s with ⟨i, hi, rfl, rfl⟩ | h
      · rw [hupdate k ω i hi, hsucc (H - i) (by omega)]
        exact bellman_mono hM zero_le_one (ih ω (H - i - 1) (by omega)) _
      · rw [h]
        exact ih ω j hj s
  -- The tables stay bounded.
  have hbound : ∀ k ω j s, j ≤ H → |W k ω j s| ≤ B₀ + j * R := by
    intro k
    induction k with
    | zero =>
      intro ω j s hj
      rw [hW₀]
      have h1 : |W₀ j s| ≤ B₀ :=
        (Finset.single_le_sum (f := fun s => |W₀ j s|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ s)).trans
          (Finset.single_le_sum (f := fun j => ∑ s, |W₀ j s|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_range.2 (by omega)))
      have h2 : 0 ≤ (j : ℝ) * R := by positivity
      linarith
    | succ k ih =>
      intro ω j s hj
      rcases hcase k ω j s with ⟨i, hi, rfl, rfl⟩ | h
      · rw [hupdate k ω i hi]
        have h1 := abs_bellman_le hM (fun y => ih ω (H - i - 1) y (by omega)) (X (k * H + i) ω)
        have h2 : ((H - i - 1 : ℕ) : ℝ) + 1 = ((H - i : ℕ) : ℝ) := by
          exact_mod_cast (by omega : H - i - 1 + 1 = H - i)
        rw [← h2]
        linarith
      · rw [h]
        exact ih ω j s hj
  set Bt := B₀ + H * R
  have hW : ∀ k ω j s, j ≤ H → |W k ω j s| ≤ Bt := fun k ω j s hj => by
    have h1 := hbound k ω j s hj
    have h2 : (j : ℝ) * R ≤ H * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hR0
    linarith
  -- The tables are measurable for the past of their episode.
  have hmeasW : ∀ k j s, Measurable[ℱ (k * H)] fun ω => W k ω j s := by
    intro k
    induction k with
    | zero => intro j s; simp only [hW₀]; exact measurable_const
    | succ k ih =>
      intro j s
      have hle : ℱ (k * H) ≤ ℱ ((k + 1) * H) := ℱ.mono (by rw [hkH]; omega)
      have hE : MeasurableSet[ℱ ((k + 1) * H)]
          {ω | ∃ i, i < H ∧ H - i = j ∧ X (k * H + i) ω = s} := by
        have h : {ω | ∃ i, i < H ∧ H - i = j ∧ X (k * H + i) ω = s} =
            ⋃ i, {ω : Ω | i < H ∧ H - i = j} ∩ {ω | X (k * H + i) ω = s} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, and_assoc]
        rw [h]
        refine MeasurableSet.iUnion fun i => ?_
        by_cases hi : i < H ∧ H - i = j
        · have h' : {ω : Ω | i < H ∧ H - i = j} = Set.univ := Set.eq_univ_of_forall fun _ => hi
          rw [h', Set.univ_inter]
          exact ℱ.mono (by rw [hkH]; omega) _ (hX (k * H + i) s)
        · have h' : {ω : Ω | i < H ∧ H - i = j} = ∅ := Set.eq_empty_of_forall_notMem fun _ => hi
          rw [h', Set.empty_inter]
          exact @MeasurableSet.empty Ω (ℱ ((k + 1) * H))
      have hfun : (fun ω => W (k + 1) ω j s) =
          Set.piecewise {ω | ∃ i, i < H ∧ H - i = j ∧ X (k * H + i) ω = s}
            (fun ω => bellman M 1 (W k ω (j - 1)) s) (fun ω => W k ω j s) := by
        funext ω
        by_cases hω : ∃ i, i < H ∧ H - i = j ∧ X (k * H + i) ω = s
        · rw [Set.piecewise_eq_of_mem _ _ _ hω]
          obtain ⟨i, hi, hj, hXs⟩ := hω
          rw [← hj, ← hXs]
          exact hupdate k ω i hi
        · rw [Set.piecewise_eq_of_notMem _ _ _ hω]
          exact hkeep k ω j s fun i hi hj hXs => hω ⟨i, hi, hj, hXs⟩
      rw [hfun]
      exact Measurable.piecewise hE
        ((measurable_bellman (fun y => ih (j - 1) y) s).mono hle le_rfl)
        ((ih j s).mono hle le_rfl)
  -- The gap between a table and the value of the policy of its episode, and the decrease of one
  -- entry in a backup.
  set D : ℕ → ℕ → Ω → S → ℝ := fun k j ω s =>
    W k ω j s - finiteHorizonPolicyValue M 1 (π k ω) j s with hD
  set g : ℕ → ℕ → Ω → S → ℝ := fun k j ω s => W k ω j s - bellman M 1 (W k ω (j - 1)) s
    with hg
  have hDm : ∀ k j s, Measurable[ℱ (k * H)] fun ω => D k j ω s := fun k j s =>
    (hmeasW k j s).sub (measurable_policyValue (hπ k) j s)
  have hgm : ∀ k j s, Measurable[ℱ (k * H)] fun ω => g k j ω s := fun k j s =>
    (hmeasW k j s).sub (measurable_bellman (fun y => hmeasW k (j - 1) y) s)
  have hDb : ∀ k j ω s, j ≤ H → |D k j ω s| ≤ Bt + H * R := fun k j ω s hj => by
    have h1 := hW k ω j s hj
    have h2 := abs_policyValue_le hM (π k ω) j s
    have h3 : (j : ℝ) * R ≤ H * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hR0
    calc |D k j ω s| ≤ |W k ω j s| + |finiteHorizonPolicyValue M 1 (π k ω) j s| := abs_sub _ _
      _ ≤ Bt + H * R := by linarith
  have hgb : ∀ k j ω s, 1 ≤ j → j ≤ H → |g k j ω s| ≤ Bt + (R + Bt) := fun k j ω s hj1 hj =>
    calc |g k j ω s| ≤ |W k ω j s| + |bellman M 1 (W k ω (j - 1)) s| := abs_sub _ _
      _ ≤ Bt + (R + Bt) := add_le_add (hW k ω j s hj)
          (abs_bellman_le hM (fun y => hW k ω (j - 1) y (by omega)) s)
  have hcomp : ∀ n (F : S → Ω → ℝ), (∀ s, Measurable (F s)) →
      Measurable fun ω => F (X n ω) ω := fun n F hF =>
    measurable_apply_of_finite (fun s => ℱ.le n _ (hX n s)) hF
  have hDi : ∀ k j n, j ≤ H → Integrable (fun ω => D k j ω (X n ω)) μ := fun k j n hj =>
    integrable_of_abs_le (hcomp n _ fun s => (hDm k j s).mono (ℱ.le _) le_rfl)
      fun ω => hDb k j ω _ hj
  have hgi : ∀ k j n, 1 ≤ j → j ≤ H → Integrable (fun ω => g k j ω (X n ω)) μ :=
    fun k j n hj1 hj => integrable_of_abs_le
      (hcomp n _ fun s => (hgm k j s).mono (ℱ.le _) le_rfl) fun ω => hgb k j ω _ hj1 hj
  have hPi : ∀ k j n, j + 1 ≤ H → Integrable (fun ω =>
      ∑ y, M.prob (X n ω) (π k ω (j + 1) (X n ω)) y * D k j ω y) μ := fun k j n hj =>
    integrable_of_abs_le (hcomp n (fun s ω => ∑ y, M.prob s (π k ω (j + 1) s) y * D k j ω y)
      fun s => Finset.measurable_sum _ fun y _ =>
        (measurable_apply_of_finite (fun a => ℱ.le _ _ (hπ k (j + 1) s a))
          (F := fun a _ => M.prob s a y) fun _ => measurable_const).mul
          ((hDm k j y).mono (ℱ.le _) le_rfl))
      fun ω => abs_sum_prob_le hM (fun y => hDb k j ω y (by omega)) _ _
  -- The gap with one more remaining step is the decrease of the entry plus the expected gap.
  have hrec : ∀ k ω j s, j + 1 ≤ H → D k (j + 1) ω s =
      g k (j + 1) ω s + ∑ y, M.prob s (π k ω (j + 1) s) y * D k j ω y := by
    intro k ω j s hj
    have hgr := hgreedy k ω (j + 1) s (by omega) hj
    simp only [Nat.add_sub_cancel] at hgr
    simp only [hD, hg, Nat.add_sub_cancel]
    rw [← hgr]
    change _ - qValue M 1 (finiteHorizonPolicyValue M 1 (π k ω) j) s (π k ω (j + 1) s) = _
    simp only [qValue, one_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  -- Along one episode, the expected gap is the expected sum of the decreases.
  have hepisode : ∀ k j, j ≤ H → ∫ ω, D k j ω (X (k * H + (H - j)) ω) ∂μ =
      ∑ i ∈ Finset.range j, ∫ ω, g k (i + 1) ω (X (k * H + (H - (i + 1))) ω) ∂μ := by
    intro k j
    induction j with
    | zero =>
      intro _
      have h : (fun ω => D k 0 ω (X (k * H + (H - 0)) ω)) = fun _ => 0 := funext fun ω => by
        simp only [hD, hzero]
        exact sub_zero 0
      rw [h, integral_zero, Finset.range_zero, Finset.sum_empty]
    | succ j ih =>
      intro hj
      have hpt : (fun ω => D k (j + 1) ω (X (k * H + (H - (j + 1))) ω)) = fun ω =>
          g k (j + 1) ω (X (k * H + (H - (j + 1))) ω) +
            ∑ y, M.prob (X (k * H + (H - (j + 1))) ω)
              (π k ω (j + 1) (X (k * H + (H - (j + 1))) ω)) y * D k j ω y :=
        funext fun ω => hrec k ω j _ hj
      rw [hpt, integral_add (hgi k (j + 1) _ (by omega) hj) (hPi k j _ hj),
        Finset.sum_range_succ, add_comm]
      congr 1
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have h : ∀ ω y, D k 0 ω y = 0 := fun ω y => by
          simp only [hD, hzero]
          exact sub_zero 0
        simp [h]
      · rw [← ih (by omega)]
        have hnext := integral_next (μ := μ) (ℱ := ℱ) (X := X) (n := k * H + (H - (j + 1)))
          (p := fun ω y => M.prob (X (k * H + (H - (j + 1))) ω)
            (π k ω (j + 1) (X (k * H + (H - (j + 1))) ω)) y)
          (f := D k j) (fun y => hX _ y) (fun y => by
            have h := hmarkov k (H - (j + 1)) y (by omega)
            rw [show H - (H - (j + 1)) = j + 1 by omega] at h
            exact h)
          (fun y => (hDm k j y).mono (ℱ.mono (by omega)) le_rfl)
          (fun ω y => hDb k j ω y (by omega))
        rw [show k * H + (H - j) = k * H + (H - (j + 1)) + 1 by omega]
        exact hnext.symm
  -- Over the episodes, the decreases telescope.
  have hpath : ∀ ω, ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range H,
      g k (i + 1) ω (X (k * H + (H - (i + 1))) ω) =
      ∑ i ∈ Finset.range H, ∑ s, (W₀ (i + 1) s - W K ω (i + 1) s) := by
    intro ω
    have hk : ∀ k, ∀ i ∈ Finset.range H, g k (i + 1) ω (X (k * H + (H - (i + 1))) ω) =
        ∑ s, (W k ω (i + 1) s - W (k + 1) ω (i + 1) s) := by
      intro k i hi
      have hi' := Finset.mem_range.1 hi
      have hup := hupdate k ω (H - (i + 1)) (by omega)
      rw [show H - (H - (i + 1)) = i + 1 by omega, Nat.add_sub_cancel] at hup
      rw [Finset.sum_eq_single (X (k * H + (H - (i + 1))) ω)]
      · simp only [hg, Nat.add_sub_cancel]
        rw [hup]
      · intro s _ hs
        rw [hkeep k ω (i + 1) s fun i' hi'' hj hXs => hs ?_, sub_self]
        rw [← hXs, show i' = H - (i + 1) by omega]
      · simp
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl (hk k), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_range_sub' (fun k => W k ω (i + 1) s), hW₀]
  -- The loss of an episode is at most the gap of its table.
  have hloss : ∀ k ω, finiteHorizonValue M 1 H (X (k * H) ω) -
      finiteHorizonPolicyValue M 1 (π k ω) H (X (k * H) ω) ≤
        D k H ω (X (k * H + (H - H)) ω) := fun k ω => by
    simp only [hD, Nat.sub_self, add_zero]
    linarith [hoptk k ω H le_rfl (X (k * H) ω)]
  have hlossi : ∀ k, Integrable (fun ω => finiteHorizonValue M 1 H (X (k * H) ω) -
      finiteHorizonPolicyValue M 1 (π k ω) H (X (k * H) ω)) μ := fun k =>
    integrable_of_abs_le (hcomp (k * H) (fun s ω => finiteHorizonValue M 1 H s -
      finiteHorizonPolicyValue M 1 (π k ω) H s) fun s => measurable_const.sub
        ((measurable_policyValue (hπ k) H s).mono (ℱ.le _) le_rfl))
      (C := H * R + H * R) fun ω => (abs_sub _ _).trans (add_le_add
        (abs_finiteHorizonValue_le hM H _) (abs_policyValue_le hM (π k ω) H _))
  have hWKi : ∀ i, i ≤ H → ∀ s, Integrable (fun ω => W K ω i s) μ := fun i hi s =>
    integrable_of_abs_le ((hmeasW K i s).mono (ℱ.le _) le_rfl) fun ω => hW K ω i s hi
  calc ∑ k ∈ Finset.range K, ∫ ω, (finiteHorizonValue M 1 H (X (k * H) ω) -
        finiteHorizonPolicyValue M 1 (π k ω) H (X (k * H) ω)) ∂μ
      ≤ ∑ k ∈ Finset.range K, ∫ ω, D k H ω (X (k * H + (H - H)) ω) ∂μ :=
        Finset.sum_le_sum fun k _ => integral_mono (hlossi k) (hDi k H _ le_rfl) (hloss k)
    _ = ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range H,
          ∫ ω, g k (i + 1) ω (X (k * H + (H - (i + 1))) ω) ∂μ :=
        Finset.sum_congr rfl fun k _ => hepisode k H le_rfl
    _ = ∑ k ∈ Finset.range K,
          ∫ ω, ∑ i ∈ Finset.range H, g k (i + 1) ω (X (k * H + (H - (i + 1))) ω) ∂μ :=
        Finset.sum_congr rfl fun k _ => (integral_finsetSum _ fun i hi =>
          hgi k (i + 1) _ (by omega) (Finset.mem_range.1 hi)).symm
    _ = ∫ ω, ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range H,
          g k (i + 1) ω (X (k * H + (H - (i + 1))) ω) ∂μ :=
        (integral_finsetSum _ fun k _ => integrable_finsetSum _ fun i hi =>
          hgi k (i + 1) _ (by omega) (Finset.mem_range.1 hi)).symm
    _ = ∫ ω, ∑ i ∈ Finset.range H, ∑ s, (W₀ (i + 1) s - W K ω (i + 1) s) ∂μ :=
        integral_congr_ae (Eventually.of_forall hpath)
    _ ≤ ∫ ω, ∑ i ∈ Finset.range H, ∑ s,
          (W₀ (i + 1) s - finiteHorizonValue M 1 (i + 1) s) ∂μ := by
        refine integral_mono (integrable_finsetSum _ fun i hi => integrable_finsetSum _
          fun s _ => (integrable_const _).sub (hWKi (i + 1) (Finset.mem_range.1 hi) s))
          (integrable_const _) fun ω => Finset.sum_le_sum fun i hi =>
            Finset.sum_le_sum fun s _ => ?_
        linarith [hoptk K ω (i + 1) (Finset.mem_range.1 hi) s]
    _ = _ := by rw [integral_const]; simp

end Cslib.Algorithms.Lean.MarkovDecision.RealTimeDP
