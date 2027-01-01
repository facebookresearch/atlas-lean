/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.GenerativeModel
public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import CSLibExt.Algorithms.Lean.MDP.SimulationLemmaQ
public import MathlibExt.Probability.Concentration.Bernstein

/-!
# Planning with a generative model: a variance-aware sample bound

A generative model draws `n` independent next states from each state-action pair of a finite
discounted Markov decision process `M` with rewards in `[0, 1]`, and the optimal action values
`Q̂*` of the empirical model `M̂` (`empiricalMDP`) estimate those `Q*` of `M`.

* `norm_optimalQ_sub_optimalQ_le_of_variance`: if at each pair the deviation `(P - P̂) V*` is at
  most `c` times the standard deviation of `V*` under the empirical row plus `d`, then
  `‖Q̂* - Q*‖ ≤ (c / 2 √((1 + γ) / (1 - γ)) + γ d) / (1 - γ - γ c)`.
* `measureReal_norm_optimalQ_empiricalMDP_sub_le`: let `L = log (3 |S| |A| / δ)`. If
  `8 γ² L ≤ n (1 - γ)²`, then with probability at least `1 - δ`,
  `‖Q̂* - Q*‖ ≤ 2 √(L / (n (1 - γ)³)) + 8 γ L / (n (1 - γ)²)`. For `ε² (1 - γ) ≤ 1`,
  `n ≥ 16 L / (ε² (1 - γ)³)` samples per pair give the accuracy `ε`.

## Implementation notes

The difference `Q* - Q̂*` lies between the discounted sums of the noise `(P - P̂) V*` along the
optimal policies of the two models (`stateActionKernel`, `mrpValue`). The standard deviation of
`V*` under a row is at most that of the values of the policy plus their distance, which is solved
for. The discounted sum of the standard deviations of the values `Q` of a deterministic policy is
bounded without random returns: `u = Q (1 / (1 - γ) - Q) + γ / (4 (1 - γ)²)` satisfies
`γ² Var + γ P u ≤ u`, and `√v ≤ τ / 2 + v / (2 τ)`. The empirical Bernstein inequality is proved
from Bernstein's inequality (`bernstein_one_sided`) for the mean and for the squared deviations,
with the square-root step of Audibert, Munos and Szepesvári.

## References

* [M. Gheshlaghi Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
  reinforcement learning with a generative model*, Machine Learning 91(3), 325–349,
  2013][azar2013minimax] (read in the authors' copy of 27 pages: Lemmas 3–9, pp. 10–15).
* [J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using variance
  estimates in multi-armed bandits*, Theoretical Computer Science 410(19), 1876–1902,
  2009][audibert2009exploration] (read in the authors' copy: Theorem 1 and its proof in
  Section A.3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Matrix

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open StochasticPolicy

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ### Two inequalities for standard deviations -/

-- `√v ≤ τ / 2 + v / (2 τ)` for `v ≥ 0` and `τ > 0`.
private theorem sqrt_le_half_add {v : ℝ} (hv : 0 ≤ v) {τ : ℝ} (hτ : 0 < τ) :
    Real.sqrt v ≤ τ / 2 + v / (2 * τ) := by
  have h := sq_nonneg (Real.sqrt v - τ)
  rw [sub_sq, Real.sq_sqrt hv] at h
  rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg v]

-- The standard deviation of `f` under weights `p` summing to `1` exceeds that of `g` by at most a
-- uniform bound on `f - g`.
private theorem sqrt_var_le {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (f g : ι → ℝ) {e : ℝ} (he : ∀ i, |f i - g i| ≤ e) :
    Real.sqrt (∑ i, p i * (f i - ∑ j, p j * f j) ^ 2) ≤
      Real.sqrt (∑ i, p i * (g i - ∑ j, p j * g j) ^ 2) + e := by
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he i₀)
  set u : ι → ℝ := fun i => g i - ∑ j, p j * g j
  set v : ι → ℝ := fun i => (f i - g i) - ∑ j, p j * (f j - g j)
  have hfu : ∀ i, f i - ∑ j, p j * f j = u i + v i := fun i => by
    simp only [u, v, mul_sub, sum_sub_distrib]
    ring
  set Au := ∑ i, p i * u i ^ 2
  set Av := ∑ i, p i * v i ^ 2
  have hAu : 0 ≤ Au := sum_nonneg fun i _ => mul_nonneg (hp0 i) (sq_nonneg _)
  have hAv : 0 ≤ Av := sum_nonneg fun i _ => mul_nonneg (hp0 i) (sq_nonneg _)
  -- the variance of `f - g` is at most its second moment, hence at most `e²`
  have hAve : Av ≤ e ^ 2 := by
    set m := ∑ j, p j * (f j - g j)
    have h1 : Av = ∑ i, p i * (f i - g i) ^ 2 - m ^ 2 := by
      have : Av = ∑ i, (p i * (f i - g i) ^ 2 - 2 * m * (p i * (f i - g i)) + m ^ 2 * p i) :=
        sum_congr rfl fun i _ => by simp only [v]; ring
      rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hp1]
      ring
    have h2 : ∑ i, p i * (f i - g i) ^ 2 ≤ ∑ i, p i * e ^ 2 := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by
        have := he i
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2) (hp0 i)
    rw [← sum_mul, hp1, one_mul] at h2
    nlinarith [sq_nonneg m]
  -- the Cauchy–Schwarz inequality for the cross term
  have hCS : (∑ i, p i * (u i * v i)) ^ 2 ≤ Au * Av := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (p i) * u i)
      (fun i => Real.sqrt (p i) * v i)
    have e1 : ∀ i, Real.sqrt (p i) * u i * (Real.sqrt (p i) * v i) = p i * (u i * v i) :=
      fun i => by
        have := Real.mul_self_sqrt (hp0 i)
        calc _ = (Real.sqrt (p i) * Real.sqrt (p i)) * (u i * v i) := by ring
          _ = _ := by rw [this]
    have e2 : ∀ i (w : ℝ), (Real.sqrt (p i) * w) ^ 2 = p i * w ^ 2 := fun i w => by
      rw [mul_pow, Real.sq_sqrt (hp0 i)]
    simp only [e1, e2] at h
    exact h
  have hcross : ∑ i, p i * (u i * v i) ≤ Real.sqrt Au * Real.sqrt Av := by
    rw [← Real.sqrt_mul hAu]
    calc ∑ i, p i * (u i * v i) ≤ |∑ i, p i * (u i * v i)| := le_abs_self _
      _ = Real.sqrt ((∑ i, p i * (u i * v i)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (Au * Av) := Real.sqrt_le_sqrt hCS
  have hsum : ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 ≤ (Real.sqrt Au + Real.sqrt Av) ^ 2 := by
    have : ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 = Au + 2 * ∑ i, p i * (u i * v i) + Av := by
      simp only [hfu, Au, Av, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this, add_sq, Real.sq_sqrt hAu, Real.sq_sqrt hAv]
    nlinarith
  have hsAv : Real.sqrt Av ≤ e := by
    rw [show e = Real.sqrt (e ^ 2) from (Real.sqrt_sq he0).symm]
    exact Real.sqrt_le_sqrt hAve
  calc Real.sqrt (∑ i, p i * (f i - ∑ j, p j * f j) ^ 2)
      ≤ Real.sqrt ((Real.sqrt Au + Real.sqrt Av) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt Au + Real.sqrt Av :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ ≤ Real.sqrt Au + e := by linarith

/-! ### Deterministic policies of a model -/

section Policies

variable [Nonempty A] [DecidableEq S] [DecidableEq A]

-- The next-state variance of a function `V` of the states under the row of the pair `p`.
private noncomputable def nextVar (M : MDP S A ℝ) (V : S → ℝ) (p : S × A) : ℝ :=
  ∑ y, M.prob p.1 p.2 y * (V y - ∑ z, M.prob p.1 p.2 z * V z) ^ 2

omit [Nonempty A] [DecidableEq S] [DecidableEq A] in
-- The matrix of a deterministic policy on state-action pairs averages the values at the next
-- state and the action of the policy.
private theorem sum_stateActionKernel_ofDet (M : MDP S A ℝ) (π : S → A) (p : S × A)
    (f : S × A → ℝ) :
    ∑ q, stateActionKernel M (ofDet π) p q * f q = ∑ y, M.prob p.1 p.2 y * f (y, π y) := by
  classical
  simp only [stateActionKernel, Fintype.sum_prod_type, ofDet_prob]
  refine sum_congr rfl fun y _ => ?_
  simp [mul_ite, ite_mul]

-- The action values of the deterministic policy `π` in the model `M`.
private noncomputable def detQ {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : S → A) : S × A → ℝ :=
  mrpValue (stateActionKernel M (ofDet π)) (stateActionKernel_mem hM (ofDet π)) hγ0 hγ1
    fun p => M.reward p.1 p.2

variable {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

omit [Nonempty A] in
-- The Bellman equation of the action values of a deterministic policy.
private theorem detQ_eq (π : S → A) (p : S × A) :
    detQ hM hγ0 hγ1 π p =
      M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * detQ hM hγ0 hγ1 π (y, π y) := by
  rw [detQ, mrpValue_eq, sum_stateActionKernel_ofDet]

omit [Nonempty A] in
-- With rewards in `[0, 1]`, action values lie in `[0, 1 / (1 - γ)]`.
private theorem detQ_mem (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) (π : S → A)
    (p : S × A) : 0 ≤ detQ hM hγ0 hγ1 π p ∧ detQ hM hγ0 hγ1 π p ≤ 1 / (1 - γ) := by
  refine ⟨mrpValue_nonneg (stateActionKernel_mem hM (ofDet π)) hγ0 hγ1
    (c := fun q => M.reward q.1 q.2) (fun q => (hr01 q.1 q.2).1) p, ?_⟩
  have h := mrpValue_mono (stateActionKernel_mem hM (ofDet π)) hγ0 hγ1
    (c := fun q => M.reward q.1 q.2) (d := fun _ => 1) (fun q => (hr01 q.1 q.2).2)
  rw [mrpValue_const] at h
  exact h p

omit [DecidableEq S] [DecidableEq A] in
-- The optimal action values satisfy their Bellman equation.
private theorem optimalQ_apply (p : S × A) :
    optimalQ M γ hM hγ0 hγ1 p =
      M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * qMax (optimalQ M γ hM hγ0 hγ1) y :=
  (congrFun (qBellman_optimalQ hM hγ0 hγ1) p).symm

omit [Fintype S] [DecidableEq S] [DecidableEq A] in
-- A function `Q` on pairs has a greedy policy.
private theorem exists_greedy (Q : S × A → ℝ) : ∃ π : S → A, ∀ s, Q (s, π s) = qMax Q s := by
  have h : ∀ s, ∃ a, qMax Q s = Q (s, a) := fun s => by
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun b => Q (s, b)
    exact ⟨a, ha⟩
  choose π hπ using h
  exact ⟨π, fun s => (hπ s).symm⟩

omit [Fintype S] [DecidableEq S] [DecidableEq A] in
-- An action value is at most the state maximum.
private theorem le_qMax (Q : S × A → ℝ) (s : S) (a : A) : Q (s, a) ≤ qMax Q s :=
  Finset.le_sup' (fun b => Q (s, b)) (Finset.mem_univ a)

omit [Nonempty A] in
-- **Total variance.** With rewards in `[0, 1]`, the discounted sum of the next-state standard
-- deviations of the values of a deterministic policy, along that policy, is at most
-- `√((1 + γ) / (1 - γ)) / (2 (1 - γ))`: `u = Q (1/(1 - γ) - Q) + γ / (4 (1 - γ)²)` satisfies
-- `γ² var + γ P u ≤ u`.
private theorem mul_mrpValue_sqrt_nextVar_le
    (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) (π : S → A) (p : S × A) :
    γ * mrpValue (stateActionKernel M (ofDet π)) (stateActionKernel_mem hM (ofDet π)) hγ0 hγ1
        (fun q => Real.sqrt (nextVar M (fun y => detQ hM hγ0 hγ1 π (y, π y)) q)) p ≤
      Real.sqrt ((1 + γ) / (1 - γ)) / 2 / (1 - γ) := by
  set K := stateActionKernel M (ofDet π)
  have hK := stateActionKernel_mem hM (ofDet π)
  set b := 1 / (1 - γ) with hbdef
  have h1γ : 0 < 1 - γ := by linarith
  have hb : b * (1 - γ) = 1 := by rw [hbdef]; field_simp
  have hb0 : 0 < b := by positivity
  set Q := detQ hM hγ0 hγ1 π
  have hQ := detQ_mem hM hγ0 hγ1 hr01 π
  set V : S → ℝ := fun y => Q (y, π y)
  set var : S × A → ℝ := fun q => nextVar M V q
  have hvar0 : ∀ q, 0 ≤ var q := fun q =>
    sum_nonneg fun y _ => mul_nonneg (hM.1 _ _ _) (sq_nonneg _)
  set z : S × A → ℝ := fun q => Q q * (b - Q q) + γ * b ^ 2 / 4
  -- the discounted sum of the squared deviations is at most `(1 + γ) b² / 4`
  have hz : mrpValue K hK hγ0 hγ1 (fun q => γ ^ 2 * var q) ≤ z :=
    mrpValue_le hK hγ0 hγ1 fun q => by
      rw [sum_stateActionKernel_ofDet]
      set m := ∑ y, M.prob q.1 q.2 y * V y
      set A2 := ∑ y, M.prob q.1 q.2 y * V y ^ 2
      have hP1 : ∑ y, M.prob q.1 q.2 y = 1 := hM.2 _ _
      have hvarq : var q = A2 - m ^ 2 := by
        have : var q = ∑ y, (M.prob q.1 q.2 y * V y ^ 2 - 2 * m * (M.prob q.1 q.2 y * V y) +
            m ^ 2 * M.prob q.1 q.2 y) := sum_congr rfl fun y _ => by ring
        rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hP1]
        ring
      have hPz : ∑ y, M.prob q.1 q.2 y * z (y, π y) = b * m - A2 + γ * b ^ 2 / 4 := by
        have : ∑ y, M.prob q.1 q.2 y * z (y, π y) = ∑ y, (b * (M.prob q.1 q.2 y * V y) -
            M.prob q.1 q.2 y * V y ^ 2 + γ * b ^ 2 / 4 * M.prob q.1 q.2 y) :=
          sum_congr rfl fun y _ => by simp only [z, V]; ring
        rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hP1]
        ring
      have hU : b * m - A2 ≤ b ^ 2 / 4 := by
        have : b * m - A2 = ∑ y, M.prob q.1 q.2 y * (V y * (b - V y)) := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun y _ => by ring
        rw [this]
        have hpt : ∀ y, V y * (b - V y) ≤ b ^ 2 / 4 := fun y => by
          nlinarith [sq_nonneg (V y - b / 2)]
        calc ∑ y, M.prob q.1 q.2 y * (V y * (b - V y)) ≤ ∑ y, M.prob q.1 q.2 y * (b ^ 2 / 4) :=
              sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) (hM.1 _ _ _)
          _ = b ^ 2 / 4 := by rw [← sum_mul, hP1, one_mul]
      have hm0 : 0 ≤ m := sum_nonneg fun y _ => mul_nonneg (hM.1 _ _ _) (hQ _).1
      have hmb : m ≤ b := by
        calc m ≤ ∑ y, M.prob q.1 q.2 y * b :=
              sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hQ _).2 (hM.1 _ _ _)
          _ = b := by rw [← sum_mul, hP1, one_mul]
      have hQq : Q q = M.reward q.1 q.2 + γ * m := detQ_eq hM hγ0 hγ1 π q
      obtain ⟨hr0, hr1⟩ := hr01 q.1 q.2
      set r := M.reward q.1 q.2
      have hγb : γ * b = b - 1 := by linarith
      have hy : γ * m ≤ b - 1 := by rw [← hγb]; exact mul_le_mul_of_nonneg_left hmb hγ0
      have key : z q - (γ ^ 2 * var q + γ * (b * m - A2 + γ * b ^ 2 / 4)) =
          r * (b - 1 - γ * m) + r * (1 - r) + (1 - r) * (γ * m) +
            γ * (1 - γ) * (b ^ 2 / 4 - (b * m - A2)) + γ * m * (b * (1 - γ) - 1) := by
        simp only [z, hQq, hvarq]
        ring
      rw [hb, sub_self, mul_zero, add_zero] at key
      rw [hPz]
      nlinarith [mul_nonneg hr0 (sub_nonneg.2 hy), mul_nonneg hr0 (sub_nonneg.2 hr1),
        mul_nonneg (sub_nonneg.2 hr1) (mul_nonneg hγ0 hm0),
        mul_nonneg (mul_nonneg hγ0 h1γ.le) (sub_nonneg.2 hU)]
  have hzle : ∀ q, z q ≤ (1 + γ) * b ^ 2 / 4 := fun q => by
    simp only [z]
    nlinarith [sq_nonneg (Q q - b / 2)]
  -- the square root of the variance, by `√v ≤ τ / 2 + v / (2 τ)`
  set τ := Real.sqrt ((1 + γ) / (1 - γ)) / 2
  have hτ : 0 < τ := by
    have : 0 < (1 + γ) / (1 - γ) := by positivity
    positivity
  have hτ2 : 4 * τ ^ 2 = (1 + γ) * b := by
    simp only [τ, div_pow, Real.sq_sqrt (show 0 ≤ (1 + γ) / (1 - γ) by positivity), hbdef]
    field_simp
    norm_num
  have hpt : (fun q => γ * Real.sqrt (var q)) ≤
      (fun _ => τ / 2) + (1 / (2 * τ)) • fun q => γ ^ 2 * var q := fun q => by
    have h := sqrt_le_half_add (mul_nonneg (sq_nonneg γ) (hvar0 q)) hτ
    rw [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ0] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc γ * Real.sqrt (var q) ≤ τ / 2 + γ ^ 2 * var q / (2 * τ) := h
      _ = τ / 2 + 1 / (2 * τ) * (γ ^ 2 * var q) := by ring
  have hmono := mrpValue_mono hK hγ0 hγ1 hpt
  rw [mrpValue_add, mrpValue_smul, mrpValue_const] at hmono
  have hsm : mrpValue K hK hγ0 hγ1 (fun q => γ * Real.sqrt (var q)) =
      γ • mrpValue K hK hγ0 hγ1 (fun q => Real.sqrt (var q)) := by
    rw [← mrpValue_smul]
    rfl
  rw [hsm] at hmono
  have hp := hmono p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
  have hzp := (hz p).trans (hzle p)
  calc γ * mrpValue K hK hγ0 hγ1 (fun q => Real.sqrt (var q)) p
      ≤ τ / 2 / (1 - γ) + 1 / (2 * τ) * mrpValue K hK hγ0 hγ1 (fun q => γ ^ 2 * var q) p := hp
    _ ≤ τ / 2 / (1 - γ) + 1 / (2 * τ) * ((1 + γ) * b ^ 2 / 4) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hzp (by positivity : (0 : ℝ) ≤ 1 / (2 * τ)))
    _ = τ / (1 - γ) := by
        have e : (1 + γ) * b ^ 2 / 4 = τ ^ 2 * b := by linear_combination (-b / 4) * hτ2
        rw [e]
        simp only [hbdef]
        field_simp
        ring

/-! ### The deterministic bound -/

omit [DecidableEq S] [DecidableEq A] in
/-- **Action values of two models whose transitions differ by a variance-sized amount.** Let
$S$ and $A$ be finite sets ($A$ nonempty), and let $M$ and $\hat M$ be two finite Markov decision
processes on them with the same rewards $r(s, a) \in [0, 1]$ and transition probabilities
$p(s, a, y)$ and $\hat p(s, a, y)$. Let $0 \le \gamma < 1$, let $Q^*$ and $\hat Q^*$ be the
optimal action values of $M$ and $\hat M$, and let $V^*(y) = \max_b Q^*(y, b)$. Write
$\hat m(s, a) = \sum_y \hat p(s, a, y) V^*(y)$ and
$\hat\sigma^2(s, a) = \sum_y \hat p(s, a, y) \bigl(V^*(y) - \hat m(s, a)\bigr)^2$ for the mean and
the variance of $V^*$ under the row of $(s, a)$ in $\hat M$. Suppose that $c, d \ge 0$ satisfy
$\gamma c < 1 - \gamma$ and, for every pair $(s, a)$,
$$\Bigl|\sum_y \bigl(p(s, a, y) - \hat p(s, a, y)\bigr) V^*(y)\Bigr| \le c\, \hat\sigma(s, a) + d.$$
Then
$$\max_{s, a} |\hat Q^*(s, a) - Q^*(s, a)| \le
  \frac{\frac c2 \sqrt{\frac{1 + \gamma}{1 - \gamma}} + \gamma d}{1 - \gamma - \gamma c},$$
where the maximum over no pairs is $0$.

Source: derived here. The comparison of the errors with the noise along the optimal policies of
the two models is Lemma 3 of [M. Gheshlaghi Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds
on the sample complexity of reinforcement learning with a generative model*, Machine Learning
91(3), 325–349, 2013][azar2013minimax], read in the authors' copy; the bound on the discounted sum
of the next-state standard deviations replaces their Lemmas 7 and 8, which use the variance of
the discounted return. -/
theorem norm_optimalQ_sub_optimalQ_le_of_variance {M M' : MDP S A ℝ} (hM : M.Stochastic)
    (hM' : M'.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : M'.reward = M.reward)
    (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcγ : γ * c < 1 - γ)
    (hdev : ∀ s a, |∑ y, (M.prob s a y - M'.prob s a y) * qMax (optimalQ M γ hM hγ0 hγ1) y| ≤
      c * Real.sqrt (∑ y, M'.prob s a y * (qMax (optimalQ M γ hM hγ0 hγ1) y -
        ∑ z, M'.prob s a z * qMax (optimalQ M γ hM hγ0 hγ1) z) ^ 2) + d) :
    ‖optimalQ M' γ hM' hγ0 hγ1 - optimalQ M γ hM hγ0 hγ1‖ ≤
      (c / 2 * Real.sqrt ((1 + γ) / (1 - γ)) + γ * d) / (1 - γ - γ * c) := by
  classical
  have h1γ : 0 < 1 - γ := by linarith
  have hden : 0 < 1 - γ - γ * c := by linarith
  set Qs := optimalQ M γ hM hγ0 hγ1
  set Qh := optimalQ M' γ hM' hγ0 hγ1
  set Vs := qMax Qs
  set τ := Real.sqrt ((1 + γ) / (1 - γ)) / 2
  have hτ0 : 0 ≤ τ := by positivity
  set X := (c / 2 * Real.sqrt ((1 + γ) / (1 - γ)) + γ * d) / (1 - γ - γ * c)
  have hX : X = (c * τ + γ * d) / (1 - γ - γ * c) := by simp only [X, τ]; ring
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hr' : ∀ p : S × A, M'.reward p.1 p.2 = M.reward p.1 p.2 := fun p => by rw [hr]
  obtain ⟨πs, hπs⟩ := exists_greedy Qs
  obtain ⟨πh, hπh⟩ := exists_greedy Qh
  set Δ : S × A → ℝ := fun p => ∑ y, (M.prob p.1 p.2 y - M'.prob p.1 p.2 y) * Vs y
  have hΔ : ∀ p, Δ p = ∑ y, M.prob p.1 p.2 y * Vs y - ∑ y, M'.prob p.1 p.2 y * Vs y :=
    fun p => by simp only [Δ, sub_mul, sum_sub_distrib]
  -- the noise along a deterministic policy `π` of `M'`, against the error of its values
  have hnoise : ∀ (π : S → A) {e : ℝ}, 0 ≤ e →
      (∀ y, |Vs y - detQ hM' hγ0 hγ1 π (y, π y)| ≤ e) → ∀ p,
      γ * |mrpValue (stateActionKernel M' (ofDet π)) (stateActionKernel_mem hM' (ofDet π))
        hγ0 hγ1 Δ p| ≤ (c * τ + γ * (c * e + d)) / (1 - γ) := by
    intro π e he hπe p
    set K := stateActionKernel M' (ofDet π)
    have hK := stateActionKernel_mem hM' (ofDet π)
    set σ : S × A → ℝ :=
      fun q => Real.sqrt (nextVar M' (fun y => detQ hM' hγ0 hγ1 π (y, π y)) q)
    set g : S × A → ℝ := fun q => c * σ q + (c * e + d)
    have hg : ∀ q, |Δ q| ≤ g q := fun q => by
      have h1 := hdev q.1 q.2
      have h2 := sqrt_var_le (fun y => hM'.1 q.1 q.2 y) (hM'.2 q.1 q.2) Vs
        (fun y => detQ hM' hγ0 hγ1 π (y, π y)) hπe
      calc |Δ q| ≤ c * Real.sqrt (∑ y, M'.prob q.1 q.2 y *
            (Vs y - ∑ z, M'.prob q.1 q.2 z * Vs z) ^ 2) + d := h1
        _ ≤ c * (σ q + e) + d := by gcongr; exact h2
        _ = g q := by simp only [g]; ring
    have hup := mrpValue_mono hK hγ0 hγ1 (c := Δ) (d := g) fun q => (le_abs_self _).trans (hg q)
    have hlo := mrpValue_mono hK hγ0 hγ1 (c := -Δ) (d := g) fun q =>
      (neg_le_abs (Δ q)).trans (hg q)
    rw [mrpValue_neg] at hlo
    have hgv : mrpValue K hK hγ0 hγ1 g = c • mrpValue K hK hγ0 hγ1 σ +
        fun _ => (c * e + d) / (1 - γ) := by
      rw [← mrpValue_const hK hγ0 hγ1, ← mrpValue_smul, ← mrpValue_add]
      rfl
    have habs : |mrpValue K hK hγ0 hγ1 Δ p| ≤ c * mrpValue K hK hγ0 hγ1 σ p +
        (c * e + d) / (1 - γ) := by
      have h1 := hup p
      have h2 := hlo p
      rw [hgv] at h1 h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h1 h2
      exact abs_le.2 ⟨by linarith, h1⟩
    have htv := mul_mrpValue_sqrt_nextVar_le hM' hγ0 hγ1 (by rwa [hr]) π p
    calc γ * |mrpValue K hK hγ0 hγ1 Δ p| ≤
          γ * (c * mrpValue K hK hγ0 hγ1 σ p + (c * e + d) / (1 - γ)) :=
          mul_le_mul_of_nonneg_left habs hγ0
      _ = c * (γ * mrpValue K hK hγ0 hγ1 σ p) + γ * (c * e + d) / (1 - γ) := by ring
      _ ≤ c * (τ / (1 - γ)) + γ * (c * e + d) / (1 - γ) := by gcongr
      _ = (c * τ + γ * (c * e + d)) / (1 - γ) := by ring
  -- along the optimal policy of `M`: `Q* - Q̂^{π*} = γ (I - γ P̂^{π*})⁻¹ Δ`
  set Ks := stateActionKernel M' (ofDet πs)
  have hKs := stateActionKernel_mem hM' (ofDet πs)
  set Qps := detQ hM' hγ0 hγ1 πs
  have hQs : ∀ p : S × A, Qs p = M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * Vs y :=
    optimalQ_apply hM hγ0 hγ1
  have hQh : ∀ p : S × A, Qh p = M.reward p.1 p.2 + γ * ∑ y, M'.prob p.1 p.2 y * qMax Qh y :=
    fun p => by rw [← hr' p]; exact optimalQ_apply hM' hγ0 hγ1 p
  have hQps : ∀ p : S × A,
      Qps p = M.reward p.1 p.2 + γ * ∑ y, M'.prob p.1 p.2 y * Qps (y, πs y) :=
    fun p => by rw [← hr' p]; exact detQ_eq hM' hγ0 hγ1 πs p
  have hR1 : Qs - Qps = γ • mrpValue Ks hKs hγ0 hγ1 Δ := by
    rw [← mrpValue_smul]
    refine eq_mrpValue hKs hγ0 hγ1 fun p => ?_
    rw [sum_stateActionKernel_ofDet]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hQs p, hQps p, hΔ p]
    have e1 : ∀ y, M'.prob p.1 p.2 y * (Qs (y, πs y) - Qps (y, πs y)) =
        M'.prob p.1 p.2 y * Vs y - M'.prob p.1 p.2 y * Qps (y, πs y) := fun y => by
      rw [hπs y]; ring
    simp only [e1, sum_sub_distrib]
    ring
  -- `Q̂^{π*} ≤ Q̂*`
  have hR2 : Qps ≤ Qh := mrpValue_le hKs hγ0 hγ1 fun p => by
    rw [sum_stateActionKernel_ofDet, hQh p, ← hr' p]
    have : ∑ y, M'.prob p.1 p.2 y * Qh (y, πs y) ≤ ∑ y, M'.prob p.1 p.2 y * qMax Qh y :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_qMax Qh y (πs y)) (hM'.1 _ _ _)
    nlinarith
  -- along the optimal policy of `M'`: `Q* - Q̂* ≥ γ (I - γ P̂^{π̂})⁻¹ Δ`
  set Kh := stateActionKernel M' (ofDet πh)
  have hKh := stateActionKernel_mem hM' (ofDet πh)
  have hR3 : γ • mrpValue Kh hKh hγ0 hγ1 Δ ≤ Qs - Qh := by
    rw [← mrpValue_smul]
    refine mrpValue_le hKh hγ0 hγ1 fun p => ?_
    rw [sum_stateActionKernel_ofDet]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hQs p, hQh p, hΔ p]
    have : ∑ y, M'.prob p.1 p.2 y * (Qs (y, πh y) - Qh (y, πh y)) ≤
        ∑ y, M'.prob p.1 p.2 y * Vs y - ∑ y, M'.prob p.1 p.2 y * qMax Qh y := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun y _ => ?_
      rw [hπh y, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith [le_qMax Qs y (πh y)]) (hM'.1 _ _ _)
    nlinarith
  -- `Q̂^{π̂} = Q̂*`
  have hR4 : Qh = detQ hM' hγ0 hγ1 πh := eq_mrpValue hKh hγ0 hγ1 fun p => by
    rw [sum_stateActionKernel_ofDet, hQh p, hr' p]
    simp only [hπh]
  -- the error of `Q̂^{π*}`
  set e1 := ‖Qs - Qps‖
  have he1 : e1 ≤ X := by
    have hpt : ∀ p, |(Qs - Qps) p| ≤ (c * τ + γ * (c * e1 + d)) / (1 - γ) := fun p => by
      rw [hR1, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hγ0]
      refine hnoise πs (norm_nonneg _) (fun y => ?_) p
      have h := norm_le_pi_norm (Qs - Qps) (y, πs y)
      rw [Real.norm_eq_abs, Pi.sub_apply, hπs y] at h
      exact h
    have hle : e1 ≤ (c * τ + γ * (c * e1 + d)) / (1 - γ) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => by
        rw [Real.norm_eq_abs]; exact hpt p
    rw [hX, le_div_iff₀ hden]
    rw [le_div_iff₀ h1γ] at hle
    nlinarith
  -- the error of `Q̂*`
  set e2 := ‖Qs - Qh‖
  have hpt2 : ∀ p, |(Qs - Qh) p| ≤ max X ((c * τ + γ * (c * e2 + d)) / (1 - γ)) := fun p => by
    have hlow := hnoise πh (norm_nonneg (Qs - Qh)) (fun y => ?_) p
    · have h3 := hR3 p
      simp only [Pi.smul_apply, smul_eq_mul] at h3
      have hup : (Qs - Qh) p ≤ X := by
        have h4 : (Qs - Qh) p ≤ (Qs - Qps) p := by
          simp only [Pi.sub_apply]; linarith [hR2 p]
        exact h4.trans ((le_abs_self _).trans ((norm_le_pi_norm (Qs - Qps) p).trans he1 |>.trans'
          (by rw [Real.norm_eq_abs])))
      have hlo : -((c * τ + γ * (c * e2 + d)) / (1 - γ)) ≤ (Qs - Qh) p := by
        have := neg_abs_le (mrpValue Kh hKh hγ0 hγ1 Δ p)
        nlinarith [mul_le_mul_of_nonneg_left this hγ0]
      rw [abs_le]
      constructor
      · linarith [le_max_right X ((c * τ + γ * (c * e2 + d)) / (1 - γ))]
      · linarith [le_max_left X ((c * τ + γ * (c * e2 + d)) / (1 - γ))]
    · rw [← hR4]
      have h := abs_qMax_sub_le (fun q => by
        have := norm_le_pi_norm (Qs - Qh) q
        rwa [Real.norm_eq_abs, Pi.sub_apply] at this) y
      rw [← hπh y] at h
      exact h
  have he2 : e2 ≤ max X ((c * τ + γ * (c * e2 + d)) / (1 - γ)) :=
    (pi_norm_le_iff_of_nonneg (le_max_of_le_left hX0)).2 fun p => by
      rw [Real.norm_eq_abs]; exact hpt2 p
  rw [norm_sub_rev]
  rcases le_total ((c * τ + γ * (c * e2 + d)) / (1 - γ)) X with h | h
  · exact he2.trans (max_le le_rfl h)
  · rw [max_eq_right h] at he2
    rw [hX, le_div_iff₀ hden]
    rw [le_div_iff₀ h1γ] at he2
    nlinarith

end Policies

/-! ### An empirical Bernstein inequality -/

section EmpiricalBernstein

-- The square-root step: from `D ≤ σ w + b w² / 3` and `σ² ≤ V + D² + b σ w + b² w² / 3` with
-- `σ ≤ b / 2`, `D ≤ √V w + 2 b w²`.
private theorem le_sqrt_mul_add_of_le {b σ V w D : ℝ} (hb : 0 < b) (hσ0 : 0 ≤ σ)
    (hσb : σ ≤ b / 2) (hV : 0 ≤ V) (hw : 0 ≤ w) (hD0 : 0 ≤ D)
    (hD1 : D ≤ σ * w + b * w ^ 2 / 3)
    (hD2 : σ ^ 2 ≤ V + D ^ 2 + b * σ * w + b ^ 2 * w ^ 2 / 3) :
    D ≤ Real.sqrt V * w + 2 * b * w ^ 2 := by
  by_contra hcon
  push Not at hcon
  set v := Real.sqrt V
  have hv0 : 0 ≤ v := Real.sqrt_nonneg V
  have hvV : v ^ 2 = V := Real.sq_sqrt hV
  have h1 : w * (v + 5 / 3 * b * w) < w * σ := by nlinarith
  have hw0 : 0 < w := by
    rcases hw.eq_or_lt with h | h
    · rw [← h] at h1; simp at h1
    · exact h
  have h2 : v + 5 / 3 * b * w < σ := lt_of_mul_lt_mul_left h1 hw
  have hbw : 0 < 5 / 3 * b * w := by positivity
  have hσpos : 0 < σ := by linarith
  have h3 : 5 / 3 * b * w * σ < σ ^ 2 - V := by
    rw [← hvV]
    have e : σ ^ 2 - v ^ 2 = (σ - v) * (σ + v) := by ring
    rw [e]
    calc 5 / 3 * b * w * σ < (σ - v) * σ := mul_lt_mul_of_pos_right (by linarith) hσpos
      _ ≤ (σ - v) * (σ + v) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hDsq : D ^ 2 ≤ (σ * w + b * w ^ 2 / 3) ^ 2 := pow_le_pow_left₀ hD0 hD1 2
  -- `(2/3) b w σ < w² (σ + b w / 3)² + b² w² / 3`, and divide by `w`
  have h4 : w * (2 / 3 * b * σ) < w * (w * (σ + b * w / 3) ^ 2 + b ^ 2 * w / 3) := by
    nlinarith
  have h5 : 2 / 3 * b * σ < w * (σ + b * w / 3) ^ 2 + b ^ 2 * w / 3 :=
    lt_of_mul_lt_mul_left h4 hw
  -- `t = b w < 3 σ / 5`
  set t := b * w
  have ht0 : 0 < t := by positivity
  have ht : t < 3 / 5 * σ := by nlinarith
  have h6 : 2 / 3 * b ^ 2 * σ < t * (σ + t / 3) ^ 2 + b ^ 2 * t / 3 := by
    have := mul_lt_mul_of_pos_left h5 hb
    nlinarith
  have h7 : t * (σ + t / 3) ^ 2 < 3 / 5 * σ * (σ + σ / 5) ^ 2 := by
    have hA : (σ + t / 3) ^ 2 < (σ + σ / 5) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    calc t * (σ + t / 3) ^ 2 ≤ t * (σ + σ / 5) ^ 2 := by nlinarith
      _ < 3 / 5 * σ * (σ + σ / 5) ^ 2 := by
          apply mul_lt_mul_of_pos_right ht; positivity
  have h8 : b ^ 2 * t / 3 < b ^ 2 * σ / 5 := by nlinarith
  nlinarith

-- Bernstein's inequality at the level `n (s w + M w² / 3)`, `w² = 2 x / n`: the probability is at
-- most `exp (-x)`.
private theorem measureReal_le_sum_le_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {M s x : ℝ} (hM : 0 < M) (hs : 0 ≤ s)
    (hx : 0 < x) {Y : Fin n → Ω → ℝ} (hY : iIndepFun Y μ) (hYm : ∀ i, Measurable (Y i))
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0) (hbdd : ∀ i ω, |Y i ω| ≤ M)
    (hvar : ∀ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ s ^ 2) :
    μ.real {ω | n * (s * Real.sqrt (2 * x / n) + M * (2 * x / n) / 3) ≤ ∑ i, Y i ω} ≤
      Real.exp (-x) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set w := Real.sqrt (2 * x / n)
  have hw2 : w ^ 2 = 2 * x / n := Real.sq_sqrt (by positivity)
  have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
  set t := n * (s * w + M * (2 * x / n) / 3)
  have ht : 0 < t := by positivity
  rcases hs.eq_or_lt with hs0 | hs0
  · -- the variables vanish almost surely
    have h0 : ∀ i, ∀ᵐ ω ∂μ, Y i ω = 0 := fun i => by
      have hint : Integrable (fun ω => Y i ω ^ 2) μ :=
        Integrable.of_bound ((hYm i).pow_const 2).aestronglyMeasurable (M ^ 2)
          (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbdd i ω) 2)
      have hz : ∫ ω, Y i ω ^ 2 ∂μ = 0 := le_antisymm (by simpa [← hs0] using hvar i)
        (integral_nonneg fun ω => sq_nonneg _)
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (Y i ω)) hint).1 hz]
        with ω hω
      simpa using hω
    have hnull : μ {ω | t ≤ ∑ i, Y i ω} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_all_iff.2 h0] with ω hω
      simp only [hω, sum_const_zero, not_le]
      exact ht
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · have hV : 0 < n * s ^ 2 := by positivity
    have h := bernstein_one_sided hM hV ht hY hYm hmean (fun i => ae_of_all _ (hbdd i))
      (by
        calc ∑ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ ∑ _i : Fin n, s ^ 2 := sum_le_sum fun i _ => hvar i
          _ = n * s ^ 2 := by simp)
    refine h.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    rw [le_div_iff₀ (by positivity)]
    have hx' : x = n * w ^ 2 / 2 := by rw [hw2]; field_simp
    have key : t ^ 2 - x * (2 * (n * s ^ 2 + M * t / 3)) = n ^ 2 * s * M * w ^ 3 / 3 := by
      simp only [t]
      rw [← hw2, hx']
      ring
    nlinarith [show 0 ≤ n ^ 2 * s * M * w ^ 3 / 3 by positivity]

-- **Empirical Bernstein inequality.** For `n` independent variables with values in `[0, b]`,
-- common mean `m₀` and common variance `σ²`, with probability at least `1 - 3 e^{-x}` the
-- empirical mean deviates from `m₀` by at most `√(2 V x / n) + 4 b x / n`, where `V` is the
-- empirical variance (with the factor `1 / n`).
private theorem measureReal_abs_avg_sub_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {b x m₀ σ : ℝ} (hb : 0 < b) (hx : 0 < x)
    {X : Fin n → Ω → ℝ} (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hXb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ b) (hmean : ∀ i, ∫ ω, X i ω ∂μ = m₀) (hσ0 : 0 ≤ σ)
    (hvar : ∀ i, ∫ ω, (X i ω - m₀) ^ 2 ∂μ = σ ^ 2) :
    μ.real {ω | Real.sqrt (2 * ((1 / n) * ∑ i, (X i ω - (1 / n) * ∑ j, X j ω) ^ 2) * x / n) +
      4 * b * x / n < |(1 / n) * ∑ i, X i ω - m₀|} ≤ 3 * Real.exp (-x) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hint : ∀ i, Integrable (X i) μ := fun i =>
    Integrable.of_bound (hXm i).aestronglyMeasurable b (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hXb i ω).1]; exact (hXb i ω).2)
  have hint2 : ∀ i, Integrable (fun ω => (X i ω - m₀) ^ 2) μ := fun i =>
    Integrable.of_bound (((hXm i).sub measurable_const).pow_const 2).aestronglyMeasurable
      ((b + |m₀|) ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
        rw [abs_of_nonneg (hXb i ω).1]
        linarith [(hXb i ω).2])
  -- the mean lies in `[0, b]` and the variance is at most `b² / 4`
  obtain ⟨i₀⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hm0 : 0 ≤ m₀ := by rw [← hmean i₀]; exact integral_nonneg fun ω => (hXb i₀ ω).1
  have hmb : m₀ ≤ b := by
    rw [← hmean i₀]
    calc ∫ ω, X i₀ ω ∂μ ≤ ∫ _ω, b ∂μ :=
          integral_mono (hint i₀) (integrable_const b) fun ω => (hXb i₀ ω).2
      _ = b := by simp
  have hσb : σ ≤ b / 2 := by
    have h1 : σ ^ 2 ≤ b * m₀ - m₀ ^ 2 := by
      rw [← hvar i₀]
      calc ∫ ω, (X i₀ ω - m₀) ^ 2 ∂μ ≤ ∫ ω, ((b - 2 * m₀) * X i₀ ω + m₀ ^ 2) ∂μ :=
            integral_mono (hint2 i₀) (((hint i₀).const_mul _).add (integrable_const _))
              fun ω => by
                have := hXb i₀ ω
                nlinarith
        _ = b * m₀ - m₀ ^ 2 := by
            rw [integral_add ((hint i₀).const_mul _) (integrable_const _), integral_const_mul,
              hmean i₀]
            simp only [integral_const, probReal_univ, one_smul]
            ring
    nlinarith [sq_nonneg (m₀ - b / 2)]
  set w := Real.sqrt (2 * x / n)
  have hw2 : w ^ 2 = 2 * x / n := Real.sq_sqrt (by positivity)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  -- the three Bernstein events
  have hE1 := measureReal_le_sum_le_exp hn hb hσ0 hx (Y := fun i ω => X i ω - m₀)
    (hX.comp (fun _ y => y - m₀) fun _ => measurable_id.sub_const _)
    (fun i => (hXm i).sub_const _)
    (fun i => by rw [integral_sub (hint i) (integrable_const _), hmean i]; simp)
    (fun i ω => by rw [abs_le]; constructor <;> linarith [hXb i ω])
    (fun i => (hvar i).le)
  have hE2 := measureReal_le_sum_le_exp hn hb hσ0 hx (Y := fun i ω => m₀ - X i ω)
    (hX.comp (fun _ y => m₀ - y) fun _ => measurable_const.sub measurable_id)
    (fun i => measurable_const.sub (hXm i))
    (fun i => by rw [integral_sub (integrable_const _) (hint i), hmean i]; simp)
    (fun i ω => by rw [abs_le]; constructor <;> linarith [hXb i ω])
    (fun i => by
      have : ∀ ω, (m₀ - X i ω) ^ 2 = (X i ω - m₀) ^ 2 := fun ω => by ring
      simp only [this]; exact (hvar i).le)
  have hE3 := measureReal_le_sum_le_exp hn (pow_pos hb 2) (mul_nonneg hb.le hσ0) hx
    (Y := fun i ω => σ ^ 2 - (X i ω - m₀) ^ 2)
    (hX.comp (fun _ y => σ ^ 2 - (y - m₀) ^ 2) fun _ =>
      measurable_const.sub ((measurable_id.sub_const _).pow_const 2))
    (fun i => measurable_const.sub (((hXm i).sub_const _).pow_const 2))
    (fun i => by rw [integral_sub (integrable_const _) (hint2 i), hvar i]; simp)
    (fun i ω => by
      have h1 := hXb i ω
      have h2 : (X i ω - m₀) ^ 2 ≤ b ^ 2 := by nlinarith
      have h3 : σ ^ 2 ≤ b ^ 2 := by nlinarith
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (X i ω - m₀), sq_nonneg σ])
    (fun i => by
      calc ∫ ω, (σ ^ 2 - (X i ω - m₀) ^ 2) ^ 2 ∂μ ≤
            ∫ ω, (σ ^ 4 + (b ^ 2 - 2 * σ ^ 2) * (X i ω - m₀) ^ 2) ∂μ :=
            integral_mono
              (Integrable.of_bound ((measurable_const.sub (((hXm i).sub_const _).pow_const
                2)).pow_const 2).aestronglyMeasurable ((σ ^ 2 + (b + |m₀|) ^ 2) ^ 2)
                (ae_of_all _ fun ω => by
                  rw [Real.norm_eq_abs, abs_pow]
                  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
                  rw [abs_of_nonneg (sq_nonneg σ), abs_of_nonneg (sq_nonneg _)]
                  have : |X i ω - m₀| ≤ b + |m₀| := by
                    refine (abs_sub _ _).trans ?_
                    rw [abs_of_nonneg (hXb i ω).1]; linarith [(hXb i ω).2]
                  nlinarith [abs_nonneg (X i ω - m₀), sq_abs (X i ω - m₀)]))
              ((integrable_const _).add ((hint2 i).const_mul _)) fun ω => by
                have h1 := hXb i ω
                have h2 : (X i ω - m₀) ^ 2 ≤ b ^ 2 := by nlinarith
                nlinarith [sq_nonneg (X i ω - m₀), mul_nonneg (sq_nonneg (X i ω - m₀))
                  (sub_nonneg.2 h2)]
        _ = σ ^ 4 + (b ^ 2 - 2 * σ ^ 2) * σ ^ 2 := by
            rw [integral_add (integrable_const _) ((hint2 i).const_mul _), integral_const_mul,
              hvar i]
            simp
        _ ≤ (b * σ) ^ 2 := by nlinarith [sq_nonneg σ])
  -- outside the three events, the square-root step gives the bound
  have hsub : {ω | Real.sqrt (2 * ((1 / n) * ∑ i, (X i ω - (1 / n) * ∑ j, X j ω) ^ 2) * x / n) +
      4 * b * x / n < |(1 / n) * ∑ i, X i ω - m₀|} ⊆
      ({ω | n * (σ * w + b * (2 * x / n) / 3) ≤ ∑ i, (X i ω - m₀)} ∪
        {ω | n * (σ * w + b * (2 * x / n) / 3) ≤ ∑ i, (m₀ - X i ω)}) ∪
        {ω | n * (b * σ * w + b ^ 2 * (2 * x / n) / 3) ≤ ∑ i, (σ ^ 2 - (X i ω - m₀) ^ 2)} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hω
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    set xb := (1 / (n : ℝ)) * ∑ i, X i ω
    set V := (1 / (n : ℝ)) * ∑ i, (X i ω - xb) ^ 2
    have hsum1 : ∑ i, (X i ω - m₀) = n * (xb - m₀) := by
      simp only [xb, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hsum2 : ∑ i, (m₀ - X i ω) = n * (m₀ - xb) := by
      simp only [xb, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hsum3 : ∑ i, (σ ^ 2 - (X i ω - m₀) ^ 2) = n * (σ ^ 2 - (V + (xb - m₀) ^ 2)) := by
      have e : ∀ i, (X i ω - m₀) ^ 2 =
          (X i ω - xb) ^ 2 + 2 * (xb - m₀) * (X i ω - xb) + (xb - m₀) ^ 2 := fun i => by ring
      have hc : ∑ i, (X i ω - xb) = 0 := by
        simp only [xb, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
      simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, hc, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, V]
      field_simp
      ring
    rw [hsum1] at h1
    rw [hsum2] at h2
    rw [hsum3] at h3
    have hD1 : |xb - m₀| ≤ σ * w + b * w ^ 2 / 3 := by
      rw [hw2, abs_le]; constructor
      · nlinarith
      · nlinarith
    have hD2 : σ ^ 2 ≤ V + |xb - m₀| ^ 2 + b * σ * w + b ^ 2 * w ^ 2 / 3 := by
      rw [sq_abs, hw2]; nlinarith
    have hV0 : 0 ≤ V := by positivity
    have h := le_sqrt_mul_add_of_le hb hσ0 hσb hV0 hw0 (abs_nonneg _) hD1 hD2
    have e1 : Real.sqrt V * w = Real.sqrt (2 * V * x / n) := by
      rw [← Real.sqrt_mul hV0]
      congr 1
      ring
    rw [e1, hw2] at h
    have : 2 * b * (2 * x / n) = 4 * b * x / n := by ring
    linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ μ.real {ω | n * (σ * w + b * (2 * x / n) / 3) ≤ ∑ i, (X i ω - m₀)} +
        μ.real {ω | n * (σ * w + b * (2 * x / n) / 3) ≤ ∑ i, (m₀ - X i ω)} +
        μ.real {ω | n * (b * σ * w + b ^ 2 * (2 * x / n) / 3) ≤
          ∑ i, (σ ^ 2 - (X i ω - m₀) ^ 2)} := add_le_add_left (measureReal_union_le _ _) _
    _ ≤ Real.exp (-x) + Real.exp (-x) + Real.exp (-x) := by
        gcongr
    _ = 3 * Real.exp (-x) := by ring

end EmpiricalBernstein

/-! ### Sampling -/

section Sampling

-- The arithmetic of the bound: under `8 γ² L ≤ n (1 - γ)²`, with `c = √(2 L / n)` and
-- `d = 4 L / (n (1 - γ))`, `γ c < 1 - γ` and the deterministic bound is at most
-- `2 √(L / (n (1 - γ)³)) + 8 γ L / (n (1 - γ)²)`.
private theorem bound_le {γ L n : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hL : 0 ≤ L) (hn : 0 < n)
    (h8 : 8 * γ ^ 2 * L ≤ n * (1 - γ) ^ 2) :
    γ * Real.sqrt (2 * L / n) < 1 - γ ∧
      (Real.sqrt (2 * L / n) / 2 * Real.sqrt ((1 + γ) / (1 - γ)) +
          γ * (4 * L / (n * (1 - γ)))) / (1 - γ - γ * Real.sqrt (2 * L / n)) ≤
        2 * Real.sqrt (L / (n * (1 - γ) ^ 3)) + 8 * γ * L / (n * (1 - γ) ^ 2) := by
  have h1γ : 0 < 1 - γ := by linarith
  set c := Real.sqrt (2 * L / n)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 2 * L / n := Real.sq_sqrt (by positivity)
  have hγc : γ * c ≤ (1 - γ) / 2 := by
    have h : (γ * c) ^ 2 ≤ ((1 - γ) / 2) ^ 2 := by
      rw [mul_pow, hc2, div_pow, mul_div_assoc', div_le_div_iff₀ hn (by norm_num)]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h
  refine ⟨by linarith, ?_⟩
  set s2 := Real.sqrt ((1 + γ) / (1 - γ))
  have hs2 : s2 ^ 2 = (1 + γ) / (1 - γ) := Real.sq_sqrt (by positivity)
  have hs20 : 0 ≤ s2 := Real.sqrt_nonneg _
  have hden : (1 - γ) / 2 ≤ 1 - γ - γ * c := by linarith
  have hnum0 : 0 ≤ c / 2 * s2 + γ * (4 * L / (n * (1 - γ))) := by positivity
  calc (c / 2 * s2 + γ * (4 * L / (n * (1 - γ)))) / (1 - γ - γ * c)
      ≤ (c / 2 * s2 + γ * (4 * L / (n * (1 - γ)))) / ((1 - γ) / 2) :=
        div_le_div_of_nonneg_left hnum0 (by positivity) hden
    _ = c * s2 / (1 - γ) + 8 * γ * L / (n * (1 - γ) ^ 2) := by
        field_simp
        ring
    _ ≤ 2 * Real.sqrt (L / (n * (1 - γ) ^ 3)) + 8 * γ * L / (n * (1 - γ) ^ 2) := by
        gcongr
        have hB0 : 0 ≤ 2 * Real.sqrt (L / (n * (1 - γ) ^ 3)) := by positivity
        refine (pow_le_pow_iff_left₀ (by positivity) hB0 two_ne_zero).1 ?_
        rw [div_pow, mul_pow, mul_pow, hc2, hs2, Real.sq_sqrt (by positivity)]
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith [mul_nonneg hL hγ0]

-- The arithmetic of the sample size: `n ≥ 16 L / (ε² (1 - γ)³)` with `ε² (1 - γ) ≤ 1` gives
-- `8 γ² L ≤ n (1 - γ)²` and a bound at most `ε`.
private theorem sampleSize_le {γ L n ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hL : 0 ≤ L)
    (hn : 0 < n) (hε : 0 < ε) (hε1 : ε ^ 2 * (1 - γ) ≤ 1) (hεn : 16 * L ≤ n * ε ^ 2 * (1 - γ) ^ 3) :
    8 * γ ^ 2 * L ≤ n * (1 - γ) ^ 2 ∧
      2 * Real.sqrt (L / (n * (1 - γ) ^ 3)) + 8 * γ * L / (n * (1 - γ) ^ 2) ≤ ε := by
  have h1γ : 0 < 1 - γ := by linarith
  have hγ1' : γ ≤ 1 := hγ1.le
  have h16 : 16 * L ≤ n * (1 - γ) ^ 2 := by
    have : n * ε ^ 2 * (1 - γ) ^ 3 ≤ n * (1 - γ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hε1 (show 0 ≤ n * (1 - γ) ^ 2 by positivity)
      nlinarith
    linarith
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ hγ0 hγ1' : γ ^ 2 ≤ 1) hL], ?_⟩
  have hq : L / (n * (1 - γ) ^ 3) ≤ ε ^ 2 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hs : Real.sqrt (L / (n * (1 - γ) ^ 3)) ≤ ε / 4 := by
    rw [show ε / 4 = Real.sqrt ((ε / 4) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hεγ : (1 - γ) * ε ≤ 1 := by
    have h : ((1 - γ) * ε) ^ 2 ≤ 1 ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).1 h
  have h2 : 8 * γ * L / (n * (1 - γ) ^ 2) = 8 * γ * (1 - γ) * (L / (n * (1 - γ) ^ 3)) := by
    field_simp
  rw [h2]
  have h3 : 8 * γ * (1 - γ) * (L / (n * (1 - γ) ^ 3)) ≤ 8 * γ * (1 - γ) * (ε ^ 2 / 16) :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hεγ (show 0 ≤ γ * ε by positivity)]

variable [Nonempty A] [DecidableEq S] {n : ℕ}

omit [Fintype A] [Nonempty A] in
-- An average of values of the samples is an average under their empirical frequencies.
private theorem sum_empFreq_mul (x : Fin n → S) (f : S → ℝ) :
    ∑ y, empFreq x y * f y = (1 / (n : ℝ)) * ∑ i, f (x i) := by
  simp_rw [empFreq_eq_avg, mul_assoc, ← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace S] [MeasurableSingletonClass S]

omit [Fintype A] [Nonempty A] [DecidableEq S] in
-- The mean of a function of a variable with values in a finite set.
private theorem integral_comp_eq_sum {Y : Ω → S} (hY : Measurable Y) (f : S → ℝ) :
    ∫ ω, f (Y ω) ∂μ = ∑ y, μ.real (Y ⁻¹' {y}) * f y := by
  rw [← integral_map hY.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun y _ => ?_
  rw [map_measureReal_apply hY (measurableSet_singleton y), smul_eq_mul]

/-- **Planning with a generative model: a variance-aware sample bound.** Let $S$ and $A$ be
finite sets ($A$ nonempty), $M$ a finite Markov decision process on them with rewards
$r(s, a) \in [0, 1]$ and transition probabilities $p(s, a, y)$, and $0 \le \gamma < 1$. On a
probability space, for each pair $(s, a)$ let $Y_1(s, a), \dots, Y_n(s, a)$ ($n \ge 1$) be
independent random states with $P(Y_i(s, a) = y) = p(s, a, y)$; nothing is assumed about samples
of different pairs. Let $\hat M$ be the model with the same rewards and the empirical transition
probabilities $\hat p(s, a, y) = \#\{i : Y_i(s, a) = y\} / n$, and let $Q^*$ and $\hat Q^*$ be
the optimal action values of $M$ and $\hat M$. For $\delta > 0$ let
$L = \log(3 |S| |A| / \delta)$, with $\log 0 = 0$.
1. If $8 \gamma^2 L \le n (1 - \gamma)^2$, then with probability at least $1 - \delta$,
   $$\max_{s, a} |\hat Q^*(s, a) - Q^*(s, a)| \le 2 \sqrt{\frac{L}{n (1 - \gamma)^3}} +
     \frac{8 \gamma L}{n (1 - \gamma)^2}.$$
2. If $0 < \varepsilon$, $\varepsilon^2 (1 - \gamma) \le 1$ and
   $n \ge 16 L / (\varepsilon^2 (1 - \gamma)^3)$, then with probability at least $1 - \delta$,
   $\max_{s, a} |\hat Q^*(s, a) - Q^*(s, a)| \le \varepsilon$.

The maximum over no pairs is $0$.

Source: derived here. Background: this is the order of the bound on $\|Q^* - \hat Q^*\|$ in
Lemma 9 of [M. Gheshlaghi Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample
complexity of reinforcement learning with a generative model*, Machine Learning 91(3), 325–349,
2013][azar2013minimax], read in the authors' copy, which uses Bernstein's inequality with the
true variance and Hoeffding's inequality to transfer it to the empirical model; here an empirical
Bernstein inequality in the form of Theorem 1 of [J.-Y. Audibert, R. Munos and Cs. Szepesvári,
*Exploration–exploitation tradeoff using variance estimates in multi-armed bandits*, Theoretical
Computer Science 410(19), 1876–1902, 2009][audibert2009exploration], read in the authors' copy,
with the constant $4$ in place of $3$, is proved from Bernstein's inequality and applied to the
empirical model directly. -/
theorem measureReal_norm_optimalQ_empiricalMDP_sub_le (M : MDP S A ℝ) (hM : M.Stochastic)
    (X : S → A → Fin n → Ω → S) (hX : ∀ s a i, Measurable (X s a i))
    (hI : ∀ s a, iIndepFun (X s a) μ)
    (hp : ∀ s a i y, μ.real (X s a i ⁻¹' {y}) = M.prob s a y) (hn : 0 < n) {γ δ L : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1)
    (hδ : 0 < δ) (hL : L = Real.log (3 * Fintype.card S * Fintype.card A / δ)) :
    (8 * γ ^ 2 * L ≤ n * (1 - γ) ^ 2 →
      1 - δ ≤ μ.real {ω | ‖optimalQ (empiricalMDP M fun s a i => X s a i ω) γ
        (empiricalMDP_stochastic M _ hn) hγ0 hγ1 - optimalQ M γ hM hγ0 hγ1‖ ≤
          2 * Real.sqrt (L / (n * (1 - γ) ^ 3)) + 8 * γ * L / (n * (1 - γ) ^ 2)}) ∧
    ∀ ε, 0 < ε → ε ^ 2 * (1 - γ) ≤ 1 → 16 * L ≤ n * ε ^ 2 * (1 - γ) ^ 3 →
      1 - δ ≤ μ.real {ω | ‖optimalQ (empiricalMDP M fun s a i => X s a i ω) γ
        (empiricalMDP_stochastic M _ hn) hγ0 hγ1 - optimalQ M γ hM hγ0 hγ1‖ ≤ ε} := by
  classical
  have h1γ : 0 < 1 - γ := by linarith
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set Qs := optimalQ M γ hM hγ0 hγ1
  set E : ℝ → Set Ω := fun B => {ω | ‖optimalQ (empiricalMDP M fun s a i => X s a i ω) γ
    (empiricalMDP_stochastic M _ hn) hγ0 hγ1 - Qs‖ ≤ B}
  have hEmono : ∀ {B B'}, B ≤ B' → E B ⊆ E B' := fun h ω hω => le_trans hω h
  -- with `δ < 1`, `L ≥ 0`
  have hL0 : δ < 1 → 0 ≤ L := fun hδ1 => by
    rw [hL]
    rcases isEmpty_or_nonempty S with hS | hS
    · simp
    · apply Real.log_nonneg
      rw [le_div_iff₀ hδ]
      have h1 : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
      have h2 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
      nlinarith
  have hmain : 8 * γ ^ 2 * L ≤ n * (1 - γ) ^ 2 →
      1 - δ ≤ μ.real (E (2 * Real.sqrt (L / (n * (1 - γ) ^ 3)) +
        8 * γ * L / (n * (1 - γ) ^ 2))) := by
    intro h8
    rcases le_or_gt 1 δ with hδ1 | hδ1
    · linarith [measureReal_nonneg (μ := μ) (s := E (2 * Real.sqrt (L / (n * (1 - γ) ^ 3)) +
        8 * γ * L / (n * (1 - γ) ^ 2)))]
    have hL0' := hL0 hδ1
    rcases isEmpty_or_nonempty S with hS | hS
    · -- without states the error is `0`
      have huniv : E (2 * Real.sqrt (L / (n * (1 - γ) ^ 3)) + 8 * γ * L / (n * (1 - γ) ^ 2)) =
          Set.univ := by
        ext ω
        simp only [E, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [Subsingleton.elim (_ - Qs) 0, norm_zero]
        positivity
      rw [huniv, probReal_univ]
      linarith
    -- the main case
    set N : ℝ := (Fintype.card S : ℝ) * Fintype.card A
    have hN : 1 ≤ N := by
      have h1 : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
      have h2 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
      nlinarith
    have hLpos : 0 < L := by
      rw [hL]
      apply Real.log_pos
      rw [lt_div_iff₀ hδ]
      have : 3 * (Fintype.card S : ℝ) * Fintype.card A = 3 * N := by ring
      rw [this]
      nlinarith
    set b := 1 / (1 - γ)
    have hb : 0 < b := by positivity
    set Vs := qMax Qs
    -- `V*` takes values in `[0, b]`
    have hVs : ∀ y, 0 ≤ Vs y ∧ Vs y ≤ b := by
      obtain ⟨πs, hπs⟩ := exists_greedy Qs
      have hQs : Qs = detQ hM hγ0 hγ1 πs :=
        eq_mrpValue (stateActionKernel_mem hM (ofDet πs)) hγ0 hγ1 fun p => by
          have h : Qs p = M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * Vs y :=
            optimalQ_apply hM hγ0 hγ1 p
          rw [sum_stateActionKernel_ofDet, h]
          simp only [hπs]
          rfl
      intro y
      have h := detQ_mem hM hγ0 hγ1 hr01 πs (y, πs y)
      rw [← hQs, hπs y] at h
      exact h
    set m₀ : S → A → ℝ := fun s a => ∑ y, M.prob s a y * Vs y
    set σ : S → A → ℝ := fun s a => Real.sqrt (∑ y, M.prob s a y * (Vs y - m₀ s a) ^ 2)
    set B : S → A → Set Ω := fun s a => {ω | Real.sqrt (2 * ((1 / n) *
      ∑ i, (Vs (X s a i ω) - (1 / n) * ∑ j, Vs (X s a j ω)) ^ 2) * L / n) + 4 * b * L / n <
        |(1 / n) * ∑ i, Vs (X s a i ω) - m₀ s a|}
    have hVm : Measurable Vs := measurable_of_finite Vs
    have hBm : ∀ s a, MeasurableSet (B s a) := fun s a => by
      have hf : ∀ i, Measurable fun ω => Vs (X s a i ω) := fun i => hVm.comp (hX s a i)
      exact measurableSet_lt (by fun_prop) (by fun_prop)
    have hB : ∀ s a, μ.real (B s a) ≤ 3 * Real.exp (-L) := fun s a =>
      measureReal_abs_avg_sub_gt_le hn hb hLpos (X := fun i ω => Vs (X s a i ω))
        ((hI s a).comp (fun _ => Vs) fun _ => hVm) (fun i => hVm.comp (hX s a i))
        (fun i ω => hVs _)
        (fun i => by
          rw [integral_comp_eq_sum (hX s a i) Vs]
          exact sum_congr rfl fun y _ => by rw [hp])
        (Real.sqrt_nonneg _)
        (fun i => by
          rw [integral_comp_eq_sum (hX s a i) (fun y => (Vs y - m₀ s a) ^ 2),
            Real.sq_sqrt (sum_nonneg fun y _ => mul_nonneg (hM.1 _ _ _) (sq_nonneg _))]
          exact sum_congr rfl fun y _ => by rw [hp])
    set bad := ⋃ p : S × A, B p.1 p.2
    have hbadm : MeasurableSet bad := MeasurableSet.iUnion fun p => hBm p.1 p.2
    have hbad : μ.real bad ≤ δ := by
      have hexp : Real.exp (-L) = δ / (3 * N) := by
        rw [hL, Real.exp_neg, Real.exp_log (by positivity), inv_div]
        congr 1
        ring
      calc μ.real bad ≤ ∑ p : S × A, μ.real (B p.1 p.2) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _p : S × A, 3 * Real.exp (-L) := sum_le_sum fun p _ => hB p.1 p.2
        _ = δ := by
            rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, hexp]
            push_cast
            field_simp
            rfl
    rw [← sub_nonneg] at hbad
    calc 1 - δ ≤ 1 - μ.real bad := by linarith
      _ = μ.real badᶜ := (probReal_compl_eq_one_sub hbadm).symm
      _ ≤ _ := measureReal_mono fun ω hω => ?_
    -- on the good event, the deterministic bound applies
    simp only [bad, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω
    set x : S → A → Fin n → S := fun s a i => X s a i ω
    set M' := empiricalMDP M x
    have hM' := empiricalMDP_stochastic M x hn
    set c := Real.sqrt (2 * L / n)
    set d := 4 * L / (n * (1 - γ))
    obtain ⟨hcγ, hbound⟩ := bound_le hγ0 hγ1 hLpos.le hn' h8
    have hdev : ∀ s a, |∑ y, (M.prob s a y - M'.prob s a y) * qMax Qs y| ≤
        c * Real.sqrt (∑ y, M'.prob s a y * (qMax Qs y - ∑ z, M'.prob s a z * qMax Qs z) ^ 2) +
          d := fun s a => by
      have h := hω (s, a)
      simp only [B, Set.mem_ofPred_eq, not_lt] at h
      have e1 : ∑ y, M'.prob s a y * Vs y = (1 / n) * ∑ i, Vs (X s a i ω) :=
        sum_empFreq_mul (x s a) Vs
      have e2 : ∑ y, M'.prob s a y * (Vs y - ∑ z, M'.prob s a z * Vs z) ^ 2 =
          (1 / n) * ∑ i, (Vs (X s a i ω) - (1 / n) * ∑ j, Vs (X s a j ω)) ^ 2 := by
        rw [e1]
        exact sum_empFreq_mul (x s a) fun y => (Vs y - (1 / n) * ∑ j, Vs (X s a j ω)) ^ 2
      have e3 : ∑ y, (M.prob s a y - M'.prob s a y) * Vs y =
          m₀ s a - (1 / n) * ∑ i, Vs (X s a i ω) := by
        rw [← e1]
        simp only [m₀, sub_mul, sum_sub_distrib]
      rw [e3, e2, abs_sub_comm]
      have e4 : Real.sqrt (2 * ((1 / n) * ∑ i, (Vs (X s a i ω) -
          (1 / n) * ∑ j, Vs (X s a j ω)) ^ 2) * L / n) = c * Real.sqrt ((1 / n) *
            ∑ i, (Vs (X s a i ω) - (1 / n) * ∑ j, Vs (X s a j ω)) ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        ring
      have e5 : 4 * b * L / n = d := by simp only [b, d]; field_simp
      rw [e4, e5] at h
      exact h
    have h := norm_optimalQ_sub_optimalQ_le_of_variance hM hM' hγ0 hγ1 rfl hr01
      (Real.sqrt_nonneg _) (by positivity) hcγ hdev
    exact h.trans hbound
  refine ⟨hmain, fun ε hε hε1 hεn => ?_⟩
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · linarith [measureReal_nonneg (μ := μ) (s := E ε)]
  obtain ⟨h8, hle⟩ := sampleSize_le hγ0 hγ1 (hL0 hδ1) hn' hε hε1 hεn
  exact (hmain h8).trans (measureReal_mono (hEmono hle))

end Sampling

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
