/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ApproximateValueIteration
public import MathlibExt.Probability.HoeffdingBounded

/-!
# Value iteration with sampled updates (phased Q-learning)

For a finite discounted Markov decision process with `0 ≤ γ < 1`, rewards in `[0, (1 - γ) B]` and
a start `V₀` with values in `[0, B]`, empirical value iteration draws, at each iteration `k`, `m`
next states `Y k s a j` from `p(s, a, ·)` for every pair `(s, a)`, and sets
`V (k + 1) s = max_a (r(s, a) + γ (1/m) ∑_j V k (Y k s a j))`. The draws of one pair are
independent, and those of iteration `k` are independent of the draws of earlier iterations.

* `empiricalValueIteration_bound`: for `ε ≥ 0`, with probability at least
  `1 - 2 K |S| |A| exp (-2 m ε² / B²)`, for every `k ≤ K`,
  `‖V* - V k‖∞ ≤ γ^k ‖V* - V₀‖∞ + (1 - γ^k) γ ε / (1 - γ)`, and every policy greedy for `V k`
  under the exact Bellman operator loses at most `2 γ / (1 - γ)` times that. On the same event,
  for every `k < K`, every policy that maximizes the sampled action values
  `r(s, a) + γ (1/m) ∑_j V k (Y k s a j)` loses at most `2 / (1 - γ)` times the bound for
  `V (k + 1)`.
* `empiricalValueIteration_sampleSize`: if `log (2 B / η) ≤ (1 - γ) K` and
  `2 γ² B² log (2 K |S| |A| / δ) ≤ m η² (1 - γ)²`, then with probability at least `1 - δ`,
  `‖V* - V K‖∞ ≤ η`, and a policy that maximizes the sampled action values of the last iteration
  loses at most `2 η / (1 - γ)`. Both come from the `K m |S| |A|` draws alone.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

-- An average of numbers in `[0, B]` lies in `[0, B]`.
private lemma avg_mem {m : ℕ} {B : ℝ} (hB : 0 ≤ B) {x : Fin m → ℝ}
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ B) : 0 ≤ (1 / m : ℝ) * ∑ j, x j ∧ (1 / m : ℝ) * ∑ j, x j ≤ B := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hB]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ (hx j).1), ?_⟩
  calc (1 / m : ℝ) * ∑ j, x j ≤ (1 / m : ℝ) * ∑ _j : Fin m, B :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ (hx j).2) (by positivity)
    _ = B := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

-- Two maxima over the actions differ by at most a bound on the differences of the terms.
omit [Fintype S] in
private lemma abs_sup'_sub_sup'_le {f g : A → ℝ} {c : ℝ} (h : ∀ a, |f a - g a| ≤ c) :
    |univ.sup' univ_nonempty f - univ.sup' univ_nonempty g| ≤ c := by
  rw [abs_le]
  constructor
  · have : univ.sup' univ_nonempty g ≤ univ.sup' univ_nonempty f + c :=
      sup'_le _ _ fun a _ ↦ by
        linarith [(abs_le.1 (h a)).1, le_sup' f (mem_univ a)]
    linarith
  · have : univ.sup' univ_nonempty f ≤ univ.sup' univ_nonempty g + c :=
      sup'_le _ _ fun a _ ↦ by
        linarith [(abs_le.1 (h a)).2, le_sup' g (mem_univ a)]
    linarith

-- The iterate `V k` is a function, with values in `[0, B]`, of the draws before iteration `k`.
omit [Fintype S] in
private lemma exists_rep {Ω : Type*} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {B : ℝ}
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - γ) * B) {V₀ : S → ℝ}
    (hV₀ : ∀ s, 0 ≤ V₀ s ∧ V₀ s ≤ B) {m : ℕ} (Y : ℕ → S → A → Fin m → Ω → S)
    (V : ℕ → Ω → S → ℝ) (hV0 : ∀ ω, V 0 ω = V₀)
    (hstep : ∀ k ω s, V (k + 1) ω s = univ.sup' univ_nonempty
      (fun a ↦ M.reward s a + γ * ((1 / m : ℝ) * ∑ j, V k ω (Y k s a j ω)))) (k : ℕ) :
    ∃ Φ : (Fin k → S → A → Fin m → S) → S → ℝ,
      (∀ ω, V k ω = Φ (fun i s a j ↦ Y i s a j ω)) ∧ ∀ π s, 0 ≤ Φ π s ∧ Φ π s ≤ B := by
  induction k with
  | zero => exact ⟨fun _ ↦ V₀, fun ω ↦ hV0 ω, fun _ s ↦ hV₀ s⟩
  | succ k ih =>
    obtain ⟨Φ, hΦ, hb⟩ := ih
    refine ⟨fun π s ↦ univ.sup' univ_nonempty (fun a ↦ M.reward s a + γ * ((1 / m : ℝ) *
      ∑ j, Φ (fun i ↦ π (Fin.castSucc i)) (π (Fin.last k) s a j))), fun ω ↦ ?_, fun π s ↦ ?_⟩
    · funext s
      rw [hstep, hΦ]
      rfl
    · obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
      have hB : 0 ≤ B := by
        have h := hr s a₀
        nlinarith [h.1, h.2]
      have havg : ∀ a, 0 ≤ (1 / m : ℝ) * ∑ j, Φ (fun i ↦ π (Fin.castSucc i)) (π (Fin.last k) s a j)
          ∧ (1 / m : ℝ) * ∑ j, Φ (fun i ↦ π (Fin.castSucc i)) (π (Fin.last k) s a j) ≤ B :=
        fun a ↦ avg_mem hB fun j ↦ hb _ _
      constructor
      · refine le_trans ?_ (le_sup' (fun a ↦ M.reward s a + γ * ((1 / m : ℝ) *
          ∑ j, Φ (fun i ↦ π (Fin.castSucc i)) (π (Fin.last k) s a j))) (mem_univ a₀))
        exact add_nonneg (hr s a₀).1 (mul_nonneg hγ0 (havg a₀).1)
      · refine sup'_le _ _ fun a _ ↦ ?_
        have h1 := (hr s a).2
        have h2 := mul_le_mul_of_nonneg_left (havg a).2 hγ0
        linarith

-- With rewards in `[0, (1 - γ) B]`, the optimal value lies in `[0, B]`.
private lemma optimalValue_mem [Nonempty S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {B : ℝ} (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - γ) * B) (s : S) :
    0 ≤ optimalValue M γ hM hγ0 hγ1 s ∧ optimalValue M γ hM hγ0 hγ1 s ≤ B := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  have hfix : ∀ s, bellman M γ Vs s = Vs s := fun s ↦ congrFun (bellman_optimalValue hM hγ0 hγ1) s
  obtain ⟨s₁, -, hs₁⟩ := exists_max_image univ Vs univ_nonempty
  obtain ⟨s₂, -, hs₂⟩ := exists_min_image univ Vs univ_nonempty
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  have hP : ∀ t a, ∑ y, M.prob t a y * Vs y ≤ Vs s₁ := fun t a ↦
    calc ∑ y, M.prob t a y * Vs y ≤ ∑ y, M.prob t a y * Vs s₁ :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hs₁ y (mem_univ y)) (hM.1 _ _ _)
      _ = Vs s₁ := by rw [← sum_mul, hM.2, one_mul]
  have hP' : ∀ t a, Vs s₂ ≤ ∑ y, M.prob t a y * Vs y := fun t a ↦
    calc Vs s₂ = ∑ y, M.prob t a y * Vs s₂ := by rw [← sum_mul, hM.2, one_mul]
      _ ≤ ∑ y, M.prob t a y * Vs y :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hs₂ y (mem_univ y)) (hM.1 _ _ _)
  have hup : Vs s₁ ≤ B := by
    have h : bellman M γ Vs s₁ ≤ (1 - γ) * B + γ * Vs s₁ := sup'_le _ _ fun a _ ↦ by
      simp only [qValue]
      linarith [(hr s₁ a).2, mul_le_mul_of_nonneg_left (hP s₁ a) hγ0]
    rw [hfix] at h
    nlinarith
  have hlow : 0 ≤ Vs s₂ := by
    have h : qValue M γ Vs s₂ a₀ ≤ bellman M γ Vs s₂ := le_sup' _ (mem_univ a₀)
    rw [hfix] at h
    simp only [qValue] at h
    nlinarith [(hr s₂ a₀).1, mul_le_mul_of_nonneg_left (hP' s₂ a₀) hγ0]
  exact ⟨hlow.trans (hs₂ s (mem_univ s)), (hs₁ s (mem_univ s)).trans hup⟩

-- A policy whose Bellman update of `W` is within `d` of the optimal update loses at most
-- `(2 γ ‖V* - W‖∞ + d) / (1 - γ)`.
private lemma dist_optimalValue_policyValue_le_of_ge (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (W : S → ℝ) (π : S → A) {d : ℝ} (hd : 0 ≤ d)
    (hπ : ∀ s, bellman M γ W s - d ≤ policyBellman M γ π W s) :
    dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
      (2 * γ * dist (optimalValue M γ hM hγ0 hγ1) W + d) / (1 - γ) := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  set Vπ := policyValue M γ hM hγ0 hγ1 π with hVπ
  have h1γ : 0 < 1 - γ := by linarith
  have hT := (bellman_contracting hM hγ0 hγ1).dist_le_mul Vs W
  have hTπ := (policyBellman_contracting hM hγ0 hγ1 π).dist_le_mul W Vπ
  rw [Real.coe_toNNReal γ hγ0] at hT hTπ
  have hW : dist W Vπ ≤ dist Vs W + dist Vs Vπ := by
    simpa only [dist_comm W Vs] using dist_triangle W Vs Vπ
  have hpt : ∀ s, |Vs s - Vπ s| ≤ γ * dist Vs W + d + γ * (dist Vs W + dist Vs Vπ) := by
    intro s
    have h0 := policyValue_le_optimalValue hM hγ0 hγ1 π s
    have e1 : bellman M γ Vs s = Vs s := congrFun (bellman_optimalValue hM hγ0 hγ1) s
    have e2 : policyBellman M γ π Vπ s = Vπ s :=
      congrFun (policyBellman_policyValue hM hγ0 hγ1 π) s
    have h1 : |bellman M γ Vs s - bellman M γ W s| ≤ γ * dist Vs W := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist _ _ s).trans hT
    have h2 : |policyBellman M γ π W s - policyBellman M γ π Vπ s| ≤ γ * dist W Vπ := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist _ _ s).trans hTπ
    rw [abs_of_nonneg (sub_nonneg.2 h0)]
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).2, hπ s, mul_le_mul_of_nonneg_left hW hγ0]
  have hd' : dist Vs Vπ ≤ γ * dist Vs W + d + γ * (dist Vs W + dist Vs Vπ) :=
    (dist_pi_le_iff (add_nonneg (add_nonneg (mul_nonneg hγ0 dist_nonneg) hd)
      (mul_nonneg hγ0 (add_nonneg dist_nonneg dist_nonneg)))).2 fun s ↦ by
        rw [Real.dist_eq]
        exact hpt s
  rw [le_div_iff₀ h1γ]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace S] [MeasurableSingletonClass S]

-- The mean of a function of a draw with law `p` is the `p`-average of the function.
omit [Fintype A] [Nonempty A] in
private lemma integral_comp_eq_sum {X : Ω → S} (hX : Measurable X) {p : S → ℝ}
    (hp : ∀ y, μ.real (X ⁻¹' {y}) = p y) (v : S → ℝ) :
    ∫ ω, v (X ω) ∂μ = ∑ y, p y * v y := by
  rw [← integral_map hX.aemeasurable (measurable_of_countable v).aestronglyMeasurable,
    integral_fintype (Integrable.of_finite)]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, map_measureReal_apply hX (measurableSet_singleton y), hp]

-- Hoeffding's inequality for the empirical average of a fixed function in `[0, B]`.
omit [Nonempty A] in
private lemma measureReal_dev_le {m : ℕ} {X : Fin m → Ω → S} (hX : ∀ j, Measurable (X j))
    (hI : iIndepFun X μ) {p : S → ℝ} (hp : ∀ j y, μ.real (X j ⁻¹' {y}) = p y) {B : ℝ}
    (v : S → ℝ) (hv : ∀ y, 0 ≤ v y ∧ v y ≤ B) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real ((fun ω j ↦ X j ω) ⁻¹'
        {x : Fin m → S | ε ≤ |(1 / m : ℝ) * ∑ j, v (x j) - ∑ y, p y * v y|}) ≤
      2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
    linarith [measureReal_le_one (μ := μ) (s := (fun ω (j : Fin 0) ↦ X j ω) ⁻¹'
      {x : Fin 0 → S | ε ≤ |(1 / (0 : ℕ) : ℝ) * ∑ j, v (x j) - ∑ y, p y * v y|})]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hmean : ∀ j, μ[fun ω ↦ v (X j ω)] = ∑ y, p y * v y := fun j ↦
    integral_comp_eq_sum (hX j) (hp j) v
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
    (hI.comp (fun _ ↦ v) (fun _ ↦ measurable_of_countable v))
    (fun j ↦ ((measurable_of_countable v).comp (hX j)).aemeasurable) (a := 0) (b := B)
    (fun j ↦ Filter.Eventually.of_forall fun ω ↦ hv (X j ω)) hε
  simp only [Function.comp_apply, hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sub_zero] at h
  rw [show (1 / m : ℝ) * (m * ∑ y, p y * v y) = ∑ y, p y * v y by field_simp] at h
  exact h

-- The same bound for the random iterate `V k`, which is independent of the fresh draws.
private lemma measureReal_dev_iterate_le (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {B : ℝ}
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - γ) * B) {V₀ : S → ℝ}
    (hV₀ : ∀ s, 0 ≤ V₀ s ∧ V₀ s ≤ B) {m : ℕ} {Y : ℕ → S → A → Fin m → Ω → S}
    (hY : ∀ k s a j, Measurable (Y k s a j))
    (hlaw : ∀ k s a j y, μ.real (Y k s a j ⁻¹' {y}) = M.prob s a y)
    (hiid : ∀ k s a, iIndepFun (Y k s a) μ)
    (hfresh : ∀ k s a, IndepFun (fun ω j ↦ Y k s a j ω)
      (fun ω (i : Fin k) s' a' j ↦ Y i s' a' j ω) μ)
    {V : ℕ → Ω → S → ℝ} (hV0 : ∀ ω, V 0 ω = V₀)
    (hstep : ∀ k ω s, V (k + 1) ω s = univ.sup' univ_nonempty
      (fun a ↦ M.reward s a + γ * ((1 / m : ℝ) * ∑ j, V k ω (Y k s a j ω))))
    (k : ℕ) (s : S) (a : A) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(1 / m : ℝ) * ∑ j, V k ω (Y k s a j ω) -
        ∑ y, M.prob s a y * V k ω y|} ≤ 2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2) := by
  classical
  obtain ⟨Φ, hΦ, hb⟩ := exists_rep hγ0 hγ1 hr hV₀ Y V hV0 hstep k
  set past : Ω → Fin k → S → A → Fin m → S := fun ω i s' a' j ↦ Y i s' a' j ω with hpast
  set row : Ω → Fin m → S := fun ω j ↦ Y k s a j ω with hrow
  set D : (Fin k → S → A → Fin m → S) → Set (Fin m → S) := fun π ↦
    {x | ε ≤ |(1 / m : ℝ) * ∑ j, Φ π (x j) - ∑ y, M.prob s a y * Φ π y|} with hD
  have hpastm : Measurable past :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun s' ↦
      Measurable.of_eval fun a' ↦ Measurable.of_eval fun j ↦ hY i s' a' j
  have hsub : {ω | ε ≤ |(1 / m : ℝ) * ∑ j, V k ω (Y k s a j ω) -
      ∑ y, M.prob s a y * V k ω y|} ⊆ ⋃ π, row ⁻¹' D π ∩ past ⁻¹' {π} := by
    intro ω hω
    refine Set.mem_iUnion.2 ⟨past ω, ?_, rfl⟩
    change ε ≤ |(1 / m : ℝ) * ∑ j, Φ (past ω) (Y k s a j ω) -
      ∑ y, M.prob s a y * Φ (past ω) y|
    rw [← hΦ ω]
    exact hω
  have hterm : ∀ π, μ.real (row ⁻¹' D π ∩ past ⁻¹' {π}) ≤
      2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2) * μ.real (past ⁻¹' {π}) := by
    intro π
    have hind := (hfresh k s a).measure_inter_preimage_eq_mul (D π) {π}
      (Set.toFinite _).measurableSet (measurableSet_singleton π)
    rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    exact mul_le_mul_of_nonneg_right
      (measureReal_dev_le (hY k s a) (hiid k s a) (hlaw k s a) (Φ π) (hb π) hε)
      measureReal_nonneg
  have hsum : ∑ π, μ.real (past ⁻¹' {π}) = 1 := by
    rw [sum_measureReal_preimage_singleton univ fun π _ ↦
      hpastm (measurableSet_singleton π), coe_univ, Set.preimage_univ, probReal_univ]
  calc _ ≤ μ.real (⋃ π, row ⁻¹' D π ∩ past ⁻¹' {π}) := measureReal_mono hsub
    _ ≤ ∑ π, μ.real (row ⁻¹' D π ∩ past ⁻¹' {π}) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ π, 2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2) * μ.real (past ⁻¹' {π}) :=
      sum_le_sum fun π _ ↦ hterm π
    _ = 2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2) := by rw [← mul_sum, hsum, mul_one]

/-- **Value iteration with sampled updates.** Let $M$ be a Markov decision process with finitely
many states (at least one) and finitely many actions (at least one), rewards
$r(s, a) \in [0, (1 - \gamma) B]$ and transition probabilities $p(s, a, y)$ that are nonnegative
and sum to $1$ over $y$, and let $0 \le \gamma < 1$. Let $V^*$ be the optimal value,
$V^\pi$ the value of a map $\pi$ from states to actions, $T$ the Bellman operator,
$T_\pi$ the Bellman operator of $\pi$ and $\|V\|_\infty = \max_s |V(s)|$. Let $m$ be a natural
number and, on a probability space, let $Y_k(s, a, j)$ for $k \in \mathbb{N}$, states $s$,
actions $a$ and $j = 1, \dots, m$ be random states such that each $Y_k(s, a, j)$ has law
$p(s, a, \cdot)$, the $m$ draws $Y_k(s, a, 1), \dots, Y_k(s, a, m)$ are independent, and they
are, as a family, independent of all the draws $Y_i$ with $i < k$. Let $V_0$ be a function on
the states with values in $[0, B]$ and
$V_{k+1}(s) = \max_a \big( r(s, a) + \gamma \frac1m \sum_{j=1}^m V_k(Y_k(s, a, j)) \big)$
(with $\frac10 = 0$). Then for every $K$ and every $\varepsilon \ge 0$, with probability at least
$1 - 2 K |S| |A| \exp(-2 m \varepsilon^2 / B^2)$, for every $k \le K$:
$$\|V^* - V_k\|_\infty \le \gamma^k \|V^* - V_0\|_\infty +
  (1 - \gamma^k) \frac{\gamma \varepsilon}{1 - \gamma},$$
and every $\pi$ with $T_\pi V_k = T V_k$ satisfies $\|V^* - V^\pi\|_\infty \le \frac{2 \gamma}{1 -
\gamma}$ times the right-hand side; and for every $k < K$, every $\pi$ that maximizes in every
state the sampled action values $r(s, a) + \gamma \frac1m \sum_{j=1}^m V_k(Y_k(s, a, j))$
satisfies
$$\|V^* - V^\pi\|_\infty \le \frac{2}{1 - \gamma} \Big( \gamma^{k+1} \|V^* - V_0\|_\infty +
  (1 - \gamma^{k+1}) \frac{\gamma \varepsilon}{1 - \gamma} \Big).$$

Source: derived here, following the proof sketch for phased Q-learning in M. Kearns and S. Singh,
*Finite-sample convergence rates for Q-learning and indirect algorithms*, Advances in Neural
Information Processing Systems 11, MIT Press, 1999, Section 5, equations (5) and (7)–(10) and
the regret bound after them, p. 1001 (read), which gives the factors $\gamma$,
$\gamma / (1 - \gamma)$ and $2 / (1 - \gamma)$ but leaves its sample-size constants unspecified;
its initial-error term $\gamma^\ell$ is replaced here by $\gamma^k \|V^* - V_0\|_\infty$, since
$\gamma^\ell$ fails for its rewards in $[0, 1]$ started from $0$. Background: W. B. Haskell,
R. Jain and D. Kalathil, *Empirical dynamic programming*, Mathematics of Operations Research
41(2), 402–429, 2016 (not read; unverified). -/
theorem empiricalValueIteration_bound [Nonempty S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {B : ℝ} (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - γ) * B)
    {V₀ : S → ℝ} (hV₀ : ∀ s, 0 ≤ V₀ s ∧ V₀ s ≤ B) {m : ℕ} (Y : ℕ → S → A → Fin m → Ω → S)
    (hY : ∀ k s a j, Measurable (Y k s a j))
    (hlaw : ∀ k s a j y, μ.real (Y k s a j ⁻¹' {y}) = M.prob s a y)
    (hiid : ∀ k s a, iIndepFun (Y k s a) μ)
    (hfresh : ∀ k s a, IndepFun (fun ω j ↦ Y k s a j ω)
      (fun ω (i : Fin k) s' a' j ↦ Y i s' a' j ω) μ)
    (V : ℕ → Ω → S → ℝ) (hV0 : ∀ ω, V 0 ω = V₀)
    (hstep : ∀ k ω s, V (k + 1) ω s = univ.sup' univ_nonempty
      (fun a ↦ M.reward s a + γ * ((1 / m : ℝ) * ∑ j, V k ω (Y k s a j ω))))
    (K : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - 2 * K * Fintype.card S * Fintype.card A * Real.exp (-2 * m * ε ^ 2 / B ^ 2) ≤
      μ.real {ω | (∀ k ≤ K,
        dist (optimalValue M γ hM hγ0 hγ1) (V k ω) ≤
          γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) V₀ + (1 - γ ^ k) * (γ * ε / (1 - γ)) ∧
        ∀ π : S → A, policyBellman M γ π (V k ω) = bellman M γ (V k ω) →
          dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
            2 * γ / (1 - γ) * (γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) V₀ +
              (1 - γ ^ k) * (γ * ε / (1 - γ)))) ∧
        ∀ k < K, ∀ π : S → A, (∀ s a, M.reward s a + γ * ((1 / m : ℝ) *
            ∑ j, V k ω (Y k s a j ω)) ≤ M.reward s (π s) + γ * ((1 / m : ℝ) *
            ∑ j, V k ω (Y k s (π s) j ω))) →
          dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
            2 / (1 - γ) * (γ ^ (k + 1) * dist (optimalValue M γ hM hγ0 hγ1) V₀ +
              (1 - γ ^ (k + 1)) * (γ * ε / (1 - γ)))} := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  set dev : ℕ → S → A → Ω → ℝ := fun k s a ω ↦
    |(1 / m : ℝ) * ∑ j, V k ω (Y k s a j ω) - ∑ y, M.prob s a y * V k ω y| with hdev
  set bad : Set Ω := ⋃ q : Fin K × S × A, {ω | ε ≤ dev q.1 q.2.1 q.2.2 ω} with hbad
  -- The bad event has small probability.
  have hbadle : μ.real bad ≤
      2 * K * Fintype.card S * Fintype.card A * Real.exp (-2 * m * ε ^ 2 / B ^ 2) := by
    calc μ.real bad ≤ ∑ q : Fin K × S × A, μ.real {ω | ε ≤ dev q.1 q.2.1 q.2.2 ω} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _q : Fin K × S × A, 2 * Real.exp (-2 * m * ε ^ 2 / B ^ 2) :=
          sum_le_sum fun q _ ↦ measureReal_dev_iterate_le hγ0 hγ1 hr hV₀ hY hlaw hiid hfresh
            hV0 hstep q.1 q.2.1 q.2.2 hε
      _ = _ := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
  -- Off the bad event, every step is within `γ ε` of the Bellman update.
  have hgood : badᶜ ⊆ {ω | (∀ k ≤ K,
      dist Vs (V k ω) ≤ γ ^ k * dist Vs V₀ + (1 - γ ^ k) * (γ * ε / (1 - γ)) ∧
      ∀ π : S → A, policyBellman M γ π (V k ω) = bellman M γ (V k ω) →
        dist Vs (policyValue M γ hM hγ0 hγ1 π) ≤
          2 * γ / (1 - γ) * (γ ^ k * dist Vs V₀ + (1 - γ ^ k) * (γ * ε / (1 - γ)))) ∧
      ∀ k < K, ∀ π : S → A, (∀ s a, M.reward s a + γ * ((1 / m : ℝ) *
          ∑ j, V k ω (Y k s a j ω)) ≤ M.reward s (π s) + γ * ((1 / m : ℝ) *
          ∑ j, V k ω (Y k s (π s) j ω))) →
        dist Vs (policyValue M γ hM hγ0 hγ1 π) ≤
          2 / (1 - γ) * (γ ^ (k + 1) * dist Vs V₀ + (1 - γ ^ (k + 1)) * (γ * ε / (1 - γ)))} := by
    intro ω hω
    have hsmall : ∀ k < K, ∀ s a, dev k s a ω < ε := by
      intro k hk s a
      by_contra h
      exact hω (Set.mem_iUnion.2 ⟨(⟨k, hk⟩, s, a), le_of_not_gt h⟩)
    -- Every sampled action value is within `γ ε` of the exact one.
    have hqdev : ∀ k < K, ∀ s a, |qValue M γ (V k ω) s a - (M.reward s a + γ * ((1 / m : ℝ) *
        ∑ j, V k ω (Y k s a j ω)))| ≤ γ * ε := by
      intro k hk s a
      have h := hsmall k hk s a
      simp only [hdev] at h
      have e : qValue M γ (V k ω) s a - (M.reward s a + γ * ((1 / m : ℝ) *
          ∑ j, V k ω (Y k s a j ω))) = γ * (∑ y, M.prob s a y * V k ω y -
          (1 / m : ℝ) * ∑ j, V k ω (Y k s a j ω)) := by
        simp only [qValue]
        ring
      rw [e, abs_mul, abs_of_nonneg hγ0, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h.le hγ0
    have hstepdist : ∀ k < K, dist (bellman M γ (V k ω)) (V (k + 1) ω) ≤ γ * ε := by
      intro k hk
      refine (dist_pi_le_iff (mul_nonneg hγ0 hε)).2 fun s ↦ ?_
      rw [Real.dist_eq, hstep]
      exact abs_sup'_sub_sup'_le fun a ↦ hqdev k hk s a
    -- Continue with exact value iteration after `K`, and use the bound for approximate value
    -- iteration.
    set W : ℕ → S → ℝ := fun n ↦ if n ≤ K then V n ω else (bellman M γ)^[n - K] (V K ω) with hW
    have hWstep : ∀ n, dist (bellman M γ (W n)) (W (n + 1)) ≤ γ * ε := by
      intro n
      by_cases hn : n + 1 ≤ K
      · simp only [hW, hn, show n ≤ K by omega, ↓reduceIte]
        exact hstepdist n (by omega)
      · have e : W (n + 1) = bellman M γ (W n) := by
          simp only [hW, hn, ↓reduceIte]
          by_cases hn' : n ≤ K
          · have hnK : n = K := by omega
            subst hnK
            simp
          · simp only [hn', ↓reduceIte]
            rw [show n + 1 - K = (n - K) + 1 by omega, Function.iterate_succ_apply']
        rw [e, dist_self]
        exact mul_nonneg hγ0 hε
    have hA : ∀ k ≤ K, dist Vs (V k ω) ≤
        γ ^ k * dist Vs V₀ + (1 - γ ^ k) * (γ * ε / (1 - γ)) := by
      intro k hk
      have hWk : W k = V k ω := by simp [hW, hk]
      have hW0 : W 0 = V₀ := by simp [hW, hV0]
      have h1 := dist_optimalValue_approximateValueIteration_le hM hγ0 hγ1 hWstep k
      rwa [hWk, hW0] at h1
    have h1γ : 0 < 1 - γ := by linarith
    refine ⟨fun k hk ↦ ⟨hA k hk, fun π hπ ↦ ?_⟩, fun k hk π hπ ↦ ?_⟩
    · exact (dist_optimalValue_policyValue_le_of_greedy hM hγ0 hγ1 (V k ω) π hπ).trans
        (mul_le_mul_of_nonneg_left (hA k hk) (div_nonneg (by linarith) (by linarith)))
    -- A policy of the sampled action values is greedy up to `2 γ ε`.
    have hge : ∀ s, bellman M γ (V k ω) s - 2 * (γ * ε) ≤ policyBellman M γ π (V k ω) s := by
      intro s
      have hle : bellman M γ (V k ω) s ≤ policyBellman M γ π (V k ω) s + 2 * (γ * ε) :=
        sup'_le _ _ fun a _ ↦ by
          have h1 := (abs_le.1 (hqdev k hk s a)).2
          have h2 := (abs_le.1 (hqdev k hk s (π s))).1
          have h3 := hπ s a
          change qValue M γ (V k ω) s a ≤ qValue M γ (V k ω) s (π s) + 2 * (γ * ε)
          linarith
      linarith
    have h1 := dist_optimalValue_policyValue_le_of_ge hM hγ0 hγ1 (V k ω) π
      (mul_nonneg zero_le_two (mul_nonneg hγ0 hε)) hge
    have h2 := mul_le_mul_of_nonneg_left (hA k hk.le) (mul_nonneg zero_le_two hγ0)
    calc dist Vs (policyValue M γ hM hγ0 hγ1 π)
        ≤ (2 * γ * dist Vs (V k ω) + 2 * (γ * ε)) / (1 - γ) := h1
      _ ≤ (2 * γ * (γ ^ k * dist Vs V₀ + (1 - γ ^ k) * (γ * ε / (1 - γ))) + 2 * (γ * ε)) /
          (1 - γ) := div_le_div_of_nonneg_right (by linarith) h1γ.le
      _ = 2 / (1 - γ) * (γ ^ (k + 1) * dist Vs V₀ + (1 - γ ^ (k + 1)) * (γ * ε / (1 - γ))) := by
          field_simp
          ring
  have hcover : μ.real Set.univ ≤ μ.real bad + μ.real badᶜ := by
    rw [← Set.union_compl_self bad]
    exact measureReal_union_le _ _
  rw [probReal_univ] at hcover
  calc _ ≤ 1 - μ.real bad := by linarith
    _ ≤ μ.real badᶜ := by linarith
    _ ≤ _ := measureReal_mono hgood

/-- **Number of samples for empirical value iteration.** In the setting of the previous theorem
(a finite Markov decision process, $0 \le \gamma < 1$, rewards in $[0, (1 - \gamma) B]$, a start
$V_0$ with values in $[0, B]$, and $m$ draws for every pair at every iteration, independent
within a pair and independent of the earlier iterations), assume $B > 0$ and $m > 0$, and let
$\eta > 0$ and $\delta > 0$. If the number of iterations $K$ and the number of draws $m$ satisfy
$$\log \frac{2 B}{\eta} \le (1 - \gamma) K \quad\text{and}\quad
  2 \gamma^2 B^2 \log \frac{2 K |S| |A|}{\delta} \le m \eta^2 (1 - \gamma)^2,$$
then with probability at least $1 - \delta$, $\|V^* - V_K\|_\infty \le \eta$, every $\pi$ with
$T_\pi V_K = T V_K$ satisfies $\|V^* - V^\pi\|_\infty \le \frac{2 \gamma \eta}{1 - \gamma}$, and,
if $K \ge 1$, every $\pi$ that maximizes in every state the sampled action values
$r(s, a) + \gamma \frac1m \sum_{j=1}^m V_{K-1}(Y_{K-1}(s, a, j))$ of the last iteration satisfies
$\|V^* - V^\pi\|_\infty \le \frac{2 \eta}{1 - \gamma}$. The iterate $V_K$ and this last policy
are computed from the $K m |S| |A|$ draws alone.

Source: derived here, after M. Kearns and S. Singh, *Finite-sample convergence rates for
Q-learning and indirect algorithms*, Advances in Neural Information Processing Systems 11, MIT
Press, 1999, Theorem 1, second item, p. 1000 (read), which states an order of magnitude for the
number of calls without constants. -/
theorem empiricalValueIteration_sampleSize [Nonempty S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {B : ℝ} (hB : 0 < B)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - γ) * B)
    {V₀ : S → ℝ} (hV₀ : ∀ s, 0 ≤ V₀ s ∧ V₀ s ≤ B) {m : ℕ} (hm : 0 < m)
    (Y : ℕ → S → A → Fin m → Ω → S) (hY : ∀ k s a j, Measurable (Y k s a j))
    (hlaw : ∀ k s a j y, μ.real (Y k s a j ⁻¹' {y}) = M.prob s a y)
    (hiid : ∀ k s a, iIndepFun (Y k s a) μ)
    (hfresh : ∀ k s a, IndepFun (fun ω j ↦ Y k s a j ω)
      (fun ω (i : Fin k) s' a' j ↦ Y i s' a' j ω) μ)
    (V : ℕ → Ω → S → ℝ) (hV0 : ∀ ω, V 0 ω = V₀)
    (hstep : ∀ k ω s, V (k + 1) ω s = univ.sup' univ_nonempty
      (fun a ↦ M.reward s a + γ * ((1 / m : ℝ) * ∑ j, V k ω (Y k s a j ω))))
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) {K : ℕ} (hK : Real.log (2 * B / η) ≤ (1 - γ) * K)
    (hmK : 2 * γ ^ 2 * B ^ 2 * Real.log (2 * K * Fintype.card S * Fintype.card A / δ) ≤
      m * η ^ 2 * (1 - γ) ^ 2) :
    1 - δ ≤ μ.real {ω | dist (optimalValue M γ hM hγ0 hγ1) (V K ω) ≤ η ∧
      (∀ π : S → A, policyBellman M γ π (V K ω) = bellman M γ (V K ω) →
        dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
          2 * γ * η / (1 - γ)) ∧
      ∀ k, k + 1 = K → ∀ π : S → A, (∀ s a, M.reward s a + γ * ((1 / m : ℝ) *
          ∑ j, V k ω (Y k s a j ω)) ≤ M.reward s (π s) + γ * ((1 / m : ℝ) *
          ∑ j, V k ω (Y k s (π s) j ω))) →
        dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
          2 * η / (1 - γ)} := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  set N : ℝ := 2 * K * Fintype.card S * Fintype.card A with hN
  set L := Real.log (N / δ) with hL
  set ε := B * Real.sqrt (L / (2 * m)) with hεdef
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1γ : 0 < 1 - γ := by linarith
  have hN0 : 0 ≤ N := by positivity
  have hε0 : 0 ≤ ε := mul_nonneg hB.le (Real.sqrt_nonneg _)
  -- The probability of the bad event is at most `δ`.
  have hprob : N * Real.exp (-2 * m * ε ^ 2 / B ^ 2) ≤ δ := by
    rcases le_or_gt 0 L with hL0 | hL0
    · have hε2 : ε ^ 2 = B ^ 2 * (L / (2 * m)) := by
        rw [hεdef, mul_pow, Real.sq_sqrt (div_nonneg hL0 (by positivity))]
      have he : -2 * m * ε ^ 2 / B ^ 2 = -L := by
        rw [hε2]
        field_simp
      rw [he]
      rcases eq_or_lt_of_le hN0 with hN' | hN'
      · rw [← hN', zero_mul]
        exact hδ.le
      · rw [hL, Real.exp_neg, Real.exp_log (div_pos hN' hδ), inv_div]
        field_simp
        exact le_refl _
    · have hsq : Real.sqrt (L / (2 * m)) = 0 :=
        Real.sqrt_eq_zero'.2 (div_nonpos_of_nonpos_of_nonneg hL0.le (by positivity))
      have hε' : ε = 0 := by rw [hεdef, hsq, mul_zero]
      rw [hε', show (-2 * m * (0 : ℝ) ^ 2 / B ^ 2) = 0 by ring, Real.exp_zero, mul_one]
      rcases eq_or_lt_of_le hN0 with hN' | hN'
      · rw [← hN']
        exact hδ.le
      · have := (Real.log_neg_iff (div_pos hN' hδ)).1 hL0
        rw [div_lt_one hδ] at this
        exact this.le
  -- The two parts of the error are each at most `η / 2`.
  have hd0 : dist Vs V₀ ≤ B := by
    refine (dist_pi_le_iff hB.le).2 fun s ↦ ?_
    rw [Real.dist_eq, abs_le]
    have h1 := optimalValue_mem hM hγ0 hγ1 hr s
    have h2 := hV₀ s
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hγK : γ ^ K * B ≤ η / 2 := by
    have h1 : γ ^ K ≤ Real.exp ((γ - 1) * K) := by
      calc γ ^ K ≤ Real.exp (γ - 1) ^ K :=
            pow_le_pow_left₀ hγ0 (by linarith [Real.add_one_le_exp (γ - 1)]) K
        _ = Real.exp ((γ - 1) * K) := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : Real.exp ((γ - 1) * K) ≤ η / (2 * B) := by
      rw [← Real.exp_log (show 0 < η / (2 * B) by positivity)]
      apply Real.exp_le_exp.2
      have e : Real.log (η / (2 * B)) = -Real.log (2 * B / η) := by
        rw [← Real.log_inv, inv_div]
      rw [e]
      linarith
    calc γ ^ K * B ≤ η / (2 * B) * B := mul_le_mul_of_nonneg_right (h1.trans h2) hB.le
      _ = η / 2 := by field_simp
  have hγε : γ * ε / (1 - γ) ≤ η / 2 := by
    rw [div_le_iff₀ h1γ]
    have hsq : (γ * ε) ^ 2 ≤ (η / 2 * (1 - γ)) ^ 2 := by
      rw [hεdef, mul_pow, mul_pow, Real.sq_sqrt']
      rcases le_or_gt 0 L with hL0 | hL0
      · rw [max_eq_left (div_nonneg hL0 (by positivity))]
        rw [show γ ^ 2 * (B ^ 2 * (L / (2 * m))) = 2 * γ ^ 2 * B ^ 2 * L / (4 * m) by
          field_simp; ring]
        rw [div_le_iff₀ (by positivity)]
        have : 2 * γ ^ 2 * B ^ 2 * L ≤ m * η ^ 2 * (1 - γ) ^ 2 := hmK
        nlinarith
      · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hL0.le (by positivity))]
        simp only [mul_zero]
        positivity
    exact (pow_le_pow_iff_left₀ (mul_nonneg hγ0 hε0) (by positivity) two_ne_zero).1 hsq
  -- Conclude from the bound of the previous theorem.
  have hmain := empiricalValueIteration_bound hM hγ0 hγ1 hr hV₀ Y hY hlaw hiid hfresh V hV0
    hstep K hε0
  refine le_trans ?_ (le_trans hmain (measureReal_mono fun ω hω ↦ ?_))
  · change 1 - δ ≤ 1 - N * Real.exp (-2 * m * ε ^ 2 / B ^ 2)
    linarith
  obtain ⟨h1, h2⟩ := hω.1 K le_rfl
  have hbound : γ ^ K * dist Vs V₀ + (1 - γ ^ K) * (γ * ε / (1 - γ)) ≤ η := by
    have hγK1 : γ ^ K ≤ 1 := pow_le_one₀ hγ0 hγ1.le
    have hγK0 : 0 ≤ γ ^ K := pow_nonneg hγ0 K
    have e1 : γ ^ K * dist Vs V₀ ≤ γ ^ K * B := mul_le_mul_of_nonneg_left hd0 hγK0
    have e2 : (1 - γ ^ K) * (γ * ε / (1 - γ)) ≤ 1 * (η / 2) :=
      mul_le_mul (by linarith) hγε (div_nonneg (mul_nonneg hγ0 hε0) h1γ.le) zero_le_one
    linarith
  refine ⟨h1.trans hbound, fun π hπ ↦ (h2 π hπ).trans ?_, fun k hk π hπ ↦ ?_⟩
  · calc 2 * γ / (1 - γ) * (γ ^ K * dist Vs V₀ + (1 - γ ^ K) * (γ * ε / (1 - γ)))
        ≤ 2 * γ / (1 - γ) * η :=
          mul_le_mul_of_nonneg_left hbound (div_nonneg (by linarith) h1γ.le)
      _ = 2 * γ * η / (1 - γ) := by ring
  · have h3 := hω.2 k (by omega) π hπ
    rw [hk] at h3
    calc _ ≤ _ := h3
      _ ≤ 2 / (1 - γ) * η := mul_le_mul_of_nonneg_left hbound (div_nonneg zero_le_two h1γ.le)
      _ = 2 * η / (1 - γ) := by ring

end Cslib.Algorithms.Lean.MarkovDecision
