/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess

/-!
# The value in the average model

The transition probabilities of a process are often uncertain: several models are plausible. The
simplest plan uses their average. Is the value of a policy in the average model the average of its
values?

Fix a policy. A model is then a Markov reward process on a finite set of states $S$, with rewards
$c(s)$, a discount $0 \le \gamma < 1$ and a row-stochastic transition matrix $P$; $V_P$ is its
value, the unique solution of $V_P(s) = c(s) + \gamma \sum_{s'} P(s, s') V_P(s')$. Let the models
$P_\omega$ be indexed by a finite set, with weights $\mu(\omega) \ge 0$ summing to $1$. The average
of the values is $\sum_\omega \mu(\omega) V_{P_\omega}(s)$, and the average model is
$\bar P = \sum_\omega \mu(\omega) P_\omega$.

* `meanModel`, `meanModel_mem_rowStochastic`, `meanValue`: the average model, which is
  row-stochastic, and the average of the values.
* `productWeight`, `rowModel`, `rowModel_mem_rowStochastic`, `productWeight_nonneg_sum`,
  `meanModel_rowModel`, `meanValue_rowModel_eq`: if the rows of different states are chosen
  independently, and every model moves only to states of smaller height except for end states of
  reward $0$, then the average of the values is the value in the average model.
* `aliveModel`, `aliveModel_mem_rowStochastic`, `mrpValue_aliveModel`, `meanModel_aliveModel`,
  `mrpValue_meanModel_aliveModel`, `mrpValue_meanModel_aliveModel_le`,
  `mrpValue_meanModel_aliveModel_lt`: a state with reward $r \ge 0$ that is kept with probability
  $p$, and otherwise left for an end state, has the value $r/(1 - \gamma p)$; the value
  $r/(1 - \gamma \bar p)$ in the average model is at most the average value, strictly when $r > 0$,
  $\gamma > 0$ and $p$ is not constant on the models of positive weight.
* `goalModel`, `goalModel_mem_rowStochastic`, `mrpValue_goalModel`, `meanModel_goalModel`,
  `mrpValue_meanModel_goalModel`, `meanValue_goalModel_le`, `meanValue_goalModel_lt`: a state with
  reward $0$ that is left with probability $x$ for a goal of value $G \ge 0$ at every step has the
  value $\gamma x G/(1 - \gamma(1 - x))$; the average value is at most the value in the average
  model, strictly when $G > 0$, $\gamma > 0$ and $x$ is not constant on the models of positive
  weight.
* `twoStepModel`, `twoStepModel_mem_rowStochastic`, `meanValue_twoStepModel`: two steps that succeed
  with the same probability $p$, without a way back: the average value is $\gamma^2$ times the mean
  of $p^2$, the value in the average model is $\gamma^2$ times the square of the mean of $p$.
* `waitOrCash`, `stochastic_waitOrCash`, `waitOrCash_ranking`: two policies of one decision process
  whose order is reversed by the average model.

**Reading.** Planning with the average of the plausible models is exact for a fixed policy when no
situation can come back and what is unknown in different situations is independent. When a situation
can come back, the average model can undervalue the chance to go on for ever (for a reward
$r \ge 0$, as in the example of staying alive) and overvalue repeated attempts at a goal (of value
$G \ge 0$, as in the example of trying a goal): for two equally likely models with the probability
$0$ or $1$ and $\gamma = 9/10$, the average value of staying alive with $r = 1$ is $11/2$ against
$20/11$ in the average model, and the average value of trying a goal is $9/20$ times $G$ against
$9/11$ times $G$. Without independence the average model can also be wrong without a way back. The
policy with the larger value in the average model can have the smaller average value. Not claimed:
learning during the plan, the best policy for the average value, how to compute it, continuous
states.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.AverageModel

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex Matrix
  Finset

variable {S : Type*} [Fintype S] [DecidableEq S] {Ω : Type*} [Fintype Ω]

/-- **Average model.** For matrices $P_\omega$ on a finite set of states, indexed by $\omega$ in a
finite set, and real weights $\mu(\omega)$, the matrix $\bar P = \sum_\omega \mu(\omega) P_\omega$.

Source: introduced here. -/
def meanModel (μ : Ω → ℝ) (P : Ω → Matrix S S ℝ) : Matrix S S ℝ :=
  ∑ ω, μ ω • P ω

/-- **For weights $\mu(\omega) \ge 0$ summing to $1$ and row-stochastic models $P_\omega$ on a
finite set of states, the average model is row-stochastic.** Let $\mu(\omega) \ge 0$ be weights with
$\sum_\omega \mu(\omega) = 1$, for $\omega$ in a finite set, and let every $P_\omega$ be a
row-stochastic matrix on a finite set of states. Then $\bar P = \sum_\omega \mu(\omega) P_\omega$
has nonnegative entries and rows summing to $1$.

Source: derived here. -/
theorem meanModel_mem_rowStochastic {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {P : Ω → Matrix S S ℝ} (hP : ∀ ω, P ω ∈ rowStochastic ℝ S) :
    meanModel μ P ∈ rowStochastic ℝ S := by
  rw [mem_rowStochastic_iff_sum]
  have hentry : ∀ i j, meanModel μ P i j = ∑ ω, μ ω * P ω i j := by
    intro i j
    simp [meanModel, Matrix.sum_apply]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [hentry]
    exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hμ0 ω)
      ((mem_rowStochastic_iff_sum.1 (hP ω)).1 i j)
  · simp only [hentry]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (mem_rowStochastic_iff_sum.1 (hP _)).2 i, mul_one, hμ1]

/-- **Average of the values.** For row-stochastic models $P_\omega$ on a finite set of states,
indexed by $\omega$ in a finite set, real weights $\mu(\omega)$, $0 \le \gamma < 1$, real rewards
$c$ and a state $s$, the number $\sum_\omega \mu(\omega) V_{P_\omega}(s)$, where $V_P$ is the value
of the Markov reward process with transition matrix $P$, reward $c$ and discount $\gamma$.

Source: introduced here. -/
noncomputable def meanValue (μ : Ω → ℝ) (P : Ω → Matrix S S ℝ)
    (hP : ∀ ω, P ω ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : S → ℝ)
    (s : S) : ℝ :=
  ∑ ω, μ ω * mrpValue (P ω) (hP ω) hγ0 hγ1 c s

/-! ### Independent rows without a way back -/

/-- **Weight of a choice of rows.** For a finite set of states $S$, finite sets $I_s$ of candidate
rows with real weights $w_s(i)$, and a choice $\sigma$ of one candidate $\sigma(s) \in I_s$ for
every state $s$, the product $\prod_s w_s(\sigma(s))$. For weights that are nonnegative and sum to
$1$ in each state, it is the probability of $\sigma$ when the rows of different states are chosen
independently.

Source: introduced here. -/
def productWeight {ι : S → Type*} (w : ∀ s, ι s → ℝ) (σ : ∀ s, ι s) : ℝ :=
  ∏ s, w s (σ s)

/-- **Model of a choice of rows.** For candidate rows $Q_s(i) : S \to \mathbb{R}$, $i \in I_s$, and
a choice $\sigma$, the matrix whose row $s$ is $Q_s(\sigma(s))$.

Source: introduced here. -/
def rowModel {ι : S → Type*} (Q : ∀ s, ι s → S → ℝ) (σ : ∀ s, ι s) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ Q s (σ s) s'

variable {ι : S → Type*} [∀ s, Fintype (ι s)]

omit [∀ s, Fintype (ι s)] in
/-- **If every candidate row is a probability vector, the model of every choice of rows is
row-stochastic.** Let $Q_s(i)$ be candidate rows on a finite set of states with $Q_s(i)(s') \ge 0$
and $\sum_{s'} Q_s(i)(s') = 1$. Then for every choice $\sigma$ the matrix with rows $Q_s(\sigma(s))$
is row-stochastic.

Source: derived here. -/
theorem rowModel_mem_rowStochastic {Q : ∀ s, ι s → S → ℝ}
    (hQ : ∀ s i, (∀ s', 0 ≤ Q s i s') ∧ ∑ s', Q s i s' = 1) (σ : ∀ s, ι s) :
    rowModel Q σ ∈ rowStochastic ℝ S := by
  rw [mem_rowStochastic_iff_sum]
  exact ⟨fun s s' ↦ (hQ s (σ s)).1 s', fun s ↦ (hQ s (σ s)).2⟩

/-- **For weights that are nonnegative and sum to $1$ in each state, the weights of the choices of
rows are nonnegative and sum to $1$.** Let $w_s(i) \ge 0$ with $\sum_i w_s(i) = 1$ for every state
$s$ of a finite set. Then $\prod_s w_s(\sigma(s)) \ge 0$ for every choice $\sigma$, and these
products sum to $1$ over all choices.

Source: derived here. -/
theorem productWeight_nonneg_sum {w : ∀ s, ι s → ℝ} (hw0 : ∀ s i, 0 ≤ w s i)
    (hw1 : ∀ s, ∑ i, w s i = 1) :
    (∀ σ, 0 ≤ productWeight w σ) ∧ ∑ σ, productWeight w σ = 1 := by
  refine ⟨fun σ ↦ Finset.prod_nonneg fun s _ ↦ hw0 s (σ s), ?_⟩
  simp only [productWeight]
  rw [← Fintype.prod_sum]
  simp [hw1]

/-- Under the product weight, the choice at one state is independent of every function of the
choices that does not depend on the choice at that state. -/
private theorem sum_productWeight_mul {w : ∀ s, ι s → ℝ} (hw1 : ∀ s, ∑ i, w s i = 1) (s : S)
    (g : ι s → ℝ) (F : (∀ u, ι u) → ℝ) (hF : ∀ σ i, F (Function.update σ s i) = F σ) :
    ∑ σ, productWeight w σ * (g (σ s) * F σ) =
      (∑ i, w s i * g i) * ∑ σ, productWeight w σ * F σ := by
  set e := Equiv.piSplitAt s ι
  have hs : ∀ i τ, (e.symm (i, τ)) s = i := fun i τ ↦ by simp [e, Equiv.piSplitAt_symm_apply]
  have hW : ∀ i τ, productWeight w (e.symm (i, τ)) =
      w s i * ∏ u : {u // u ≠ s}, w u (τ u) := by
    intro i τ
    rw [productWeight, Fintype.prod_eq_mul_prod_subtype_ne _ s, hs]
    congr 1
    refine Fintype.prod_congr _ _ fun u ↦ ?_
    simp [e, Equiv.piSplitAt_symm_apply, u.2]
  have hFi : ∀ i j τ, F (e.symm (i, τ)) = F (e.symm (j, τ)) := by
    intro i j τ
    have : e.symm (i, τ) = Function.update (e.symm (j, τ)) s i := by
      funext u
      by_cases hu : u = s
      · subst hu
        simp [e, Equiv.piSplitAt_symm_apply]
      · simp [e, Equiv.piSplitAt_symm_apply, hu]
    rw [this, hF]
  set A : ι s → ℝ := fun i ↦ ∑ τ, (∏ u : {u // u ≠ s}, w u (τ u)) * F (e.symm (i, τ))
  have hA : ∀ i j, A i = A j := fun i j ↦ Finset.sum_congr rfl fun τ _ ↦ by rw [hFi i j τ]
  have hsplit : ∀ φ : (∀ u, ι u) → ℝ, ∑ σ, φ σ = ∑ i, ∑ τ, φ (e.symm (i, τ)) := by
    intro φ
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp e.symm φ).symm
  rw [hsplit, hsplit]
  have hL : ∀ i, ∑ τ, productWeight w (e.symm (i, τ)) * (g ((e.symm (i, τ)) s) *
      F (e.symm (i, τ))) = w s i * g i * A i := by
    intro i
    simp only [A, Finset.mul_sum, hW, hs]
    exact Finset.sum_congr rfl fun τ _ ↦ by ring
  have hR : ∀ i, ∑ τ, productWeight w (e.symm (i, τ)) * F (e.symm (i, τ)) = w s i * A i := by
    intro i
    simp only [A, Finset.mul_sum, hW]
    exact Finset.sum_congr rfl fun τ _ ↦ by ring
  simp only [hL, hR]
  have hconst : ∀ i, ∑ j, w s j * A j = A i := fun i ↦ by
    simp_rw [hA _ i]
    rw [← Finset.sum_mul, hw1, one_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hconst i]

/-- **For weights summing to $1$ in each state, row $s$ of the average model of independently chosen
rows is the average of the candidate rows of $s$.** Let $w_s(i)$ be real weights with
$\sum_i w_s(i) = 1$ for every state $s$ of a finite set, and $Q_s(i)$ candidate rows. Then the entry
$(s, s')$ of the average, with the weights $\prod_u w_u(\sigma(u))$, of the models of the choices
$\sigma$ is $\sum_i w_s(i) Q_s(i)(s')$.

Source: derived here. -/
theorem meanModel_rowModel {w : ∀ s, ι s → ℝ} (hw1 : ∀ s, ∑ i, w s i = 1)
    (Q : ∀ s, ι s → S → ℝ) (s s' : S) :
    meanModel (productWeight w) (rowModel Q) s s' = ∑ i, w s i * Q s i s' := by
  have h := sum_productWeight_mul hw1 s (fun i ↦ Q s i s') (fun _ ↦ 1) fun _ _ ↦ rfl
  simp only [mul_one] at h
  rw [show ∑ σ, productWeight w σ = 1 by
    simp only [productWeight]; rw [← Fintype.prod_sum]; simp [hw1], mul_one] at h
  simp only [meanModel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rowModel,
    Matrix.of_apply]
  exact h

/-- **For a fixed policy, if the rows of different states are chosen independently and every model
moves only to states of smaller height except for end states of reward $0$, then the average of the
values is the value in the average model.** Let $S$ be a finite set of states, $c$ real rewards and
$0 \le \gamma < 1$. For every state $s$ let $Q_s(i)$, $i \in I_s$ finite, be candidate rows that are
probability vectors, with weights $w_s(i) \ge 0$ summing to $1$; a model chooses one candidate
$\sigma(s)$ for every state, with the probability $\prod_s w_s(\sigma(s))$, so that the rows of
different states are chosen independently. Let $h : S \to \mathbb{N}$ be a height such that for
every state $s$ either every candidate row of $s$ puts mass only on states of smaller height, or $s$
is an end state: $c(s) = 0$ and every candidate row of $s$ stays in $s$. Then for every state $s$,

$$\sum_\sigma \Bigl(\prod_u w_u(\sigma(u))\Bigr) V_{P_\sigma}(s) = V_{\bar P}(s),$$

where $P_\sigma$ is the model of the choice $\sigma$ and $\bar P$ the average model, whose row $s$
is $\sum_i w_s(i) Q_s(i)$.

Source: derived here. -/
theorem meanValue_rowModel_eq {w : ∀ s, ι s → ℝ} (hw0 : ∀ s i, 0 ≤ w s i)
    (hw1 : ∀ s, ∑ i, w s i = 1) {Q : ∀ s, ι s → S → ℝ}
    (hQ : ∀ s i, (∀ s', 0 ≤ Q s i s') ∧ ∑ s', Q s i s' = 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {c : S → ℝ} (h : S → ℕ)
    (hh : ∀ s, (∀ i s', Q s i s' ≠ 0 → h s' < h s) ∨ (c s = 0 ∧ ∀ i, Q s i = Pi.single s 1))
    (s : S) :
    meanValue (productWeight w) (rowModel Q) (rowModel_mem_rowStochastic hQ) hγ0 hγ1 c s =
      mrpValue (meanModel (productWeight w) (rowModel Q))
        (meanModel_mem_rowStochastic (productWeight_nonneg_sum hw0 hw1).1
          (productWeight_nonneg_sum hw0 hw1).2 (rowModel_mem_rowStochastic hQ)) hγ0 hγ1 c s := by
  set hP := rowModel_mem_rowStochastic hQ
  set V : (∀ u, ι u) → S → ℝ := fun σ ↦ mrpValue (rowModel Q σ) (hP σ) hγ0 hγ1 c
  have hbell : ∀ σ t, V σ t = c t + γ * ∑ t', Q t (σ t) t' * V σ t' := by
    intro σ t
    have := mrpValue_eq (hP σ) hγ0 hγ1 c t
    simpa [V, rowModel] using this
  have hend : ∀ σ t, c t = 0 → (∀ i, Q t i = Pi.single t 1) → V σ t = 0 := by
    intro σ t hc hQt
    have h := hbell σ t
    rw [hc, hQt (σ t)] at h
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, zero_add] at h
    have : (1 - γ) * V σ t = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact h1
  have hloc : ∀ k t, h t = k → ∀ σ τ : (∀ u, ι u), (∀ u, h u ≤ k → σ u = τ u) →
      V σ t = V τ t := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht σ τ hστ
      rcases hh t with hdown | ⟨hc, hQt⟩
      · rw [hbell σ t, hbell τ t, hστ t ht.le]
        congr 2
        refine Finset.sum_congr rfl fun t' _ ↦ ?_
        by_cases hq : Q t (τ t) t' = 0
        · rw [hq, zero_mul, zero_mul]
        · have hlt := hdown (τ t) t' hq
          rw [ih (h t') (by omega) t' rfl σ τ fun u hu ↦ hστ u (by omega)]
      · rw [hend σ t hc hQt, hend τ t hc hQt]
  set W := productWeight w
  obtain ⟨hW0, hW1⟩ := productWeight_nonneg_sum hw0 hw1
  set M : S → ℝ := fun t ↦ ∑ σ, W σ * V σ t
  have hM : ∀ t, M t = c t + γ * ∑ t', meanModel W (rowModel Q) t t' * M t' := by
    intro t
    rcases hh t with hdown | ⟨hc, hQt⟩
    · have hterm : ∀ t', ∑ σ, W σ * (Q t (σ t) t' * V σ t') =
          meanModel W (rowModel Q) t t' * M t' := by
        intro t'
        rw [meanModel_rowModel hw1]
        by_cases hlt : h t' < h t
        · refine sum_productWeight_mul hw1 t (fun i ↦ Q t i t') (fun σ ↦ V σ t') fun σ i ↦ ?_
          refine hloc (h t') t' rfl _ _ fun u hu ↦ ?_
          have hut : u ≠ t := by
            rintro rfl
            omega
          exact Function.update_of_ne hut _ _
        · have hz : ∀ i, Q t i t' = 0 := fun i ↦ by
            by_contra hne
            exact hlt (hdown i t' hne)
          simp [hz]
      calc M t = ∑ σ, W σ * (c t + γ * ∑ t', Q t (σ t) t' * V σ t') :=
            Finset.sum_congr rfl fun σ _ ↦ by rw [hbell σ t]
        _ = c t * ∑ σ, W σ + γ * ∑ t', ∑ σ, W σ * (Q t (σ t) t' * V σ t') := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1
            · exact Finset.sum_congr rfl fun σ _ ↦ by ring
            · exact Finset.sum_congr rfl fun t' _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
        _ = c t + γ * ∑ t', meanModel W (rowModel Q) t t' * M t' := by
            rw [hW1, mul_one]
            simp only [hterm]
    · have hMt : M t = 0 := Finset.sum_eq_zero fun σ _ ↦ by rw [hend σ t hc hQt, mul_zero]
      have hrow : ∀ t', meanModel W (rowModel Q) t t' = Pi.single (M := fun _ ↦ ℝ) t 1 t' := by
        intro t'
        rw [meanModel_rowModel hw1]
        simp only [hQt]
        rw [← Finset.sum_mul, hw1, one_mul]
      simp only [hrow, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, hMt, hc, mul_zero, add_zero]
  exact congrFun (eq_mrpValue _ hγ0 hγ1 hM) s

/-! ### Staying alive -/

omit [∀ s, Fintype (ι s)] in
/-- Equal matrices have equal values. -/
private theorem mrpValue_congr {P P' : Matrix S S ℝ} (hPP : P = P') (hP : P ∈ rowStochastic ℝ S)
    (hP' : P' ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : S → ℝ) :
    mrpValue P hP hγ0 hγ1 c = mrpValue P' hP' hγ0 hγ1 c := by
  subst hPP
  rfl

omit [Fintype S] [DecidableEq S] [∀ s, Fintype (ι s)] in
/-- The mean of inverses is at least the inverse of the mean, with the gap written exactly. -/
private theorem sum_inv_sub_inv {μ : Ω → ℝ} (hμ1 : ∑ ω, μ ω = 1) {a : Ω → ℝ}
    (ha : ∀ ω, 0 < a ω) (hb : 0 < ∑ ω, μ ω * a ω) :
    ∑ ω, μ ω * (a ω)⁻¹ - (∑ ω, μ ω * a ω)⁻¹ =
      ∑ ω, μ ω * ((∑ ω', μ ω' * a ω') - a ω) ^ 2 / (a ω * (∑ ω', μ ω' * a ω') ^ 2) := by
  set b := ∑ ω, μ ω * a ω
  have hkey : ∀ ω, (a ω)⁻¹ - b⁻¹ = (b - a ω) / b ^ 2 + (b - a ω) ^ 2 / (a ω * b ^ 2) := by
    intro ω
    have := (ha ω).ne'
    field_simp
    ring
  have hlin : ∑ ω, μ ω * ((b - a ω) / b ^ 2) = 0 := by
    simp_rw [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hμ1, one_mul]
    simp [b]
  calc ∑ ω, μ ω * (a ω)⁻¹ - b⁻¹ = ∑ ω, μ ω * ((a ω)⁻¹ - b⁻¹) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul]
    _ = ∑ ω, μ ω * ((b - a ω) / b ^ 2) + ∑ ω, μ ω * ((b - a ω) ^ 2 / (a ω * b ^ 2)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ ↦ by rw [hkey]; ring
    _ = ∑ ω, μ ω * (b - a ω) ^ 2 / (a ω * b ^ 2) := by
        rw [hlin, zero_add]
        exact Finset.sum_congr rfl fun ω _ ↦ by ring

omit [Fintype S] [DecidableEq S] [∀ s, Fintype (ι s)] in
/-- The inverse of a mean of positive numbers is at most the mean of their inverses, strictly
when some number of positive weight differs from the mean. -/
private theorem inv_sum_le_sum_inv {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {a : Ω → ℝ} (ha : ∀ ω, 0 < a ω) :
    0 < ∑ ω, μ ω * a ω ∧ (∑ ω, μ ω * a ω)⁻¹ ≤ ∑ ω, μ ω * (a ω)⁻¹ ∧
      ((∃ ω, 0 < μ ω ∧ a ω ≠ ∑ ω', μ ω' * a ω') →
        (∑ ω, μ ω * a ω)⁻¹ < ∑ ω, μ ω * (a ω)⁻¹) := by
  have hb : 0 < ∑ ω, μ ω * a ω := by
    obtain ⟨ω₀, -, hω₀⟩ : ∃ ω ∈ Finset.univ, 0 < μ ω := by
      by_contra hne
      have : ∑ ω, μ ω ≤ 0 := Finset.sum_nonpos fun ω _ ↦
        not_lt.1 fun h ↦ hne ⟨ω, Finset.mem_univ ω, h⟩
      linarith
    exact lt_of_lt_of_le (mul_pos hω₀ (ha ω₀)) (Finset.single_le_sum
      (f := fun ω ↦ μ ω * a ω) (fun ω _ ↦ mul_nonneg (hμ0 ω) (ha ω).le) (Finset.mem_univ ω₀))
  have hgap := sum_inv_sub_inv hμ1 ha hb
  have hnn : ∀ ω, 0 ≤ μ ω * ((∑ ω', μ ω' * a ω') - a ω) ^ 2 /
      (a ω * (∑ ω', μ ω' * a ω') ^ 2) := fun ω ↦ by
    have := ha ω
    have := hμ0 ω
    positivity
  refine ⟨hb, ?_, fun ⟨ω₀, hμω, hne⟩ ↦ ?_⟩
  · have := Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) ↦ hnn ω
    linarith
  · have hpos : 0 < μ ω₀ * ((∑ ω', μ ω' * a ω') - a ω₀) ^ 2 /
        (a ω₀ * (∑ ω', μ ω' * a ω') ^ 2) := by
      have h1 : 0 < ((∑ ω', μ ω' * a ω') - a ω₀) ^ 2 := by
        have : (∑ ω', μ ω' * a ω') - a ω₀ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
        positivity
      have := ha ω₀
      have : 0 < (∑ ω', μ ω' * a ω') ^ 2 := by positivity
      exact div_pos (mul_pos hμω h1) (mul_pos (ha ω₀) this)
    have := lt_of_lt_of_le hpos (Finset.single_le_sum (fun ω _ ↦ hnn ω) (Finset.mem_univ ω₀))
    linarith

/-- **Staying alive.** For a real $p$, the matrix on the states $0$ and $1$ with the rows
$(p, 1 - p)$ and $(0, 1)$. The entries are defined for any real parameter; they are transition
probabilities only for parameters in $[0, 1]$: then the state $0$ is kept with probability $p$ and
moves to the end state $1$ with probability $1 - p$; the end state stays where it is.

Source: introduced here. -/
def aliveModel (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p, 1 - p; 0, 1]

/-- **For $0 \le p \le 1$, the matrix of staying alive is row-stochastic.** For $0 \le p \le 1$ the
matrix with rows $(p, 1 - p)$ and $(0, 1)$ has nonnegative entries and rows summing to $1$.

Source: derived here. -/
theorem aliveModel_mem_rowStochastic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    aliveModel p ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [aliveModel] <;> linarith
  · fin_cases i <;> simp [aliveModel, Fin.sum_univ_two]

/-- **For $0 \le \gamma < 1$, staying alive with probability $p$ and the reward $r$ has the value
$r/(1 - \gamma p)$.** Let $p$ be a real such that the matrix of staying alive is row-stochastic
($0 \le p \le 1$), let $0 \le \gamma < 1$ and $r$ real. With the reward $r$ in the state $0$ and $0$
in the end state, the value of the state $0$ is $r/(1 - \gamma p)$.

Source: derived here. -/
theorem mrpValue_aliveModel {p : ℝ} (hp : aliveModel p ∈ rowStochastic ℝ (Fin 2)) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : ℝ) :
    mrpValue (aliveModel p) hp hγ0 hγ1 ![r, 0] 0 = r / (1 - γ * p) := by
  have hp1 : p ≤ 1 := by
    have := (mem_rowStochastic_iff_sum.1 hp).1 0 1
    simp [aliveModel] at this
    linarith
  have hden : 0 < 1 - γ * p := by nlinarith
  have h := eq_mrpValue hp hγ0 hγ1 (c := ![r, 0]) (V := ![r / (1 - γ * p), 0]) fun t ↦ by
    fin_cases t
    · simp [aliveModel, Fin.sum_univ_two]
      field_simp
      ring
    · simp [aliveModel, Fin.sum_univ_two]
  rw [← h]
  rfl

/-- **For weights summing to $1$, the average of the models of staying alive is the model of the
weighted parameter.** Let $\mu(\omega)$ be real weights with $\sum_\omega \mu(\omega) = 1$ and
$p(\omega)$ reals. Then the average, with the weights $\mu$, of the matrices of staying alive with
the parameters $p(\omega)$ is the matrix of staying alive with the weighted parameter
$\sum_\omega \mu(\omega) p(\omega)$, a probability only when it lies in $[0, 1]$.

Source: derived here. -/
theorem meanModel_aliveModel {μ : Ω → ℝ} (hμ1 : ∑ ω, μ ω = 1) (p : Ω → ℝ) :
    meanModel μ (fun ω ↦ aliveModel (p ω)) = aliveModel (∑ ω, μ ω * p ω) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [meanModel, aliveModel, Matrix.sum_apply, mul_sub, Finset.sum_sub_distrib, hμ1]

/-- **For weights summing to $1$ and $0 \le \gamma < 1$, the value of staying alive in the average
model is $r/(1 - \gamma \bar p)$, with $\bar p$ the mean probability.** Let $\mu(\omega)$ be real
weights with $\sum_\omega \mu(\omega) = 1$, $p(\omega)$ reals such that the average model is
row-stochastic, $0 \le \gamma < 1$ and $r$ real. Then the value of the state $0$ in the average
model is $r/(1 - \gamma \bar p)$ with $\bar p = \sum_\omega \mu(\omega) p(\omega)$.

Source: derived here. -/
theorem mrpValue_meanModel_aliveModel {μ : Ω → ℝ} (hμ1 : ∑ ω, μ ω = 1) {p : Ω → ℝ}
    (hpm : meanModel μ (fun ω ↦ aliveModel (p ω)) ∈ rowStochastic ℝ (Fin 2)) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : ℝ) :
    mrpValue (meanModel μ fun ω ↦ aliveModel (p ω)) hpm hγ0 hγ1 ![r, 0] 0 =
      r / (1 - γ * ∑ ω, μ ω * p ω) := by
  have hm := meanModel_aliveModel hμ1 p
  rw [mrpValue_congr hm hpm (hm ▸ hpm), mrpValue_aliveModel]

/-- **For weights $\mu(\omega) \ge 0$ summing to $1$, probabilities $0 \le p(\omega) \le 1$ of
staying alive, $0 \le \gamma < 1$ and a reward $r \ge 0$, the value in the average model is at most
the average of the values.** Let $\mu(\omega) \ge 0$ be weights with $\sum_\omega \mu(\omega) = 1$,
for $\omega$ in a finite set, and let the state $0$ be kept with probability $p(\omega) \in [0, 1]$
in the model $\omega$, and otherwise left for an end state of reward $0$. Let $0 \le \gamma < 1$ and
$r \ge 0$ the reward of the state $0$. Then, with $\bar p = \sum_\omega \mu(\omega) p(\omega)$,

$$\frac{r}{1 - \gamma \bar p} \le \sum_\omega \mu(\omega) \frac{r}{1 - \gamma p(\omega)},$$

so the average model undervalues the chance to go on for ever.

Source: derived here. -/
theorem mrpValue_meanModel_aliveModel_le {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) {p : Ω → ℝ} (hp : ∀ ω, aliveModel (p ω) ∈ rowStochastic ℝ (Fin 2))
    (hpm : meanModel μ (fun ω ↦ aliveModel (p ω)) ∈ rowStochastic ℝ (Fin 2)) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {r : ℝ} (hr : 0 ≤ r) :
    mrpValue (meanModel μ fun ω ↦ aliveModel (p ω)) hpm hγ0 hγ1 ![r, 0] 0 ≤
      meanValue μ (fun ω ↦ aliveModel (p ω)) hp hγ0 hγ1 ![r, 0] 0 := by
  have hp01 : ∀ ω, 0 ≤ p ω ∧ p ω ≤ 1 := fun ω ↦ by
    have h0 : 0 ≤ p ω := by
      simpa [aliveModel] using (mem_rowStochastic_iff_sum.1 (hp ω)).1 0 0
    have h1 : 0 ≤ 1 - p ω := by
      simpa [aliveModel] using (mem_rowStochastic_iff_sum.1 (hp ω)).1 0 1
    exact ⟨h0, by linarith⟩
  set m := ∑ ω, μ ω * p ω
  have hm := meanModel_aliveModel hμ1 p
  rw [mrpValue_congr hm hpm (hm ▸ hpm), mrpValue_aliveModel]
  simp only [meanValue, mrpValue_aliveModel]
  have ha : ∀ ω, 0 < 1 - γ * p ω := fun ω ↦ by nlinarith [hp01 ω]
  obtain ⟨-, hle, -⟩ := inv_sum_le_sum_inv hμ0 hμ1 ha
  have hsum : ∑ ω, μ ω * (1 - γ * p ω) = 1 - γ * m := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hμ1, m, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun ω _ ↦ by ring)
  rw [hsum] at hle
  calc r / (1 - γ * m) = r * (1 - γ * m)⁻¹ := div_eq_mul_inv _ _
    _ ≤ r * ∑ ω, μ ω * (1 - γ * p ω)⁻¹ := mul_le_mul_of_nonneg_left hle hr
    _ = ∑ ω, μ ω * (r / (1 - γ * p ω)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ ↦ by ring

/-- **For weights $\mu(\omega) \ge 0$ summing to $1$, probabilities $0 \le p(\omega) \le 1$ of
staying alive, $0 < \gamma < 1$, a reward $r > 0$ and some model of positive weight whose
probability differs from the mean, the value in the average model is less than the average of the
values.** Let $\mu(\omega) \ge 0$ be weights with $\sum_\omega \mu(\omega) = 1$, for $\omega$ in a
finite set, and let the state $0$ be kept with probability $p(\omega) \in [0, 1]$ in the model
$\omega$, and otherwise left for an end state of reward $0$. Let $0 < \gamma < 1$ and $r > 0$ the
reward of the state $0$, let $\bar p = \sum_\omega \mu(\omega) p(\omega)$, and assume that
$\mu(\omega) > 0$ and $p(\omega) \ne \bar p$ for some $\omega$. Then

$$\frac{r}{1 - \gamma \bar p} < \sum_\omega \mu(\omega) \frac{r}{1 - \gamma p(\omega)}.$$

Source: derived here. -/
theorem mrpValue_meanModel_aliveModel_lt {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) {p : Ω → ℝ} (hp : ∀ ω, aliveModel (p ω) ∈ rowStochastic ℝ (Fin 2))
    (hpm : meanModel μ (fun ω ↦ aliveModel (p ω)) ∈ rowStochastic ℝ (Fin 2)) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {r : ℝ} (hr : 0 < r)
    (hvar : ∃ ω, 0 < μ ω ∧ p ω ≠ ∑ ω', μ ω' * p ω') :
    mrpValue (meanModel μ fun ω ↦ aliveModel (p ω)) hpm hγ0.le hγ1 ![r, 0] 0 <
      meanValue μ (fun ω ↦ aliveModel (p ω)) hp hγ0.le hγ1 ![r, 0] 0 := by
  have hp01 : ∀ ω, 0 ≤ p ω ∧ p ω ≤ 1 := fun ω ↦ by
    have h0 : 0 ≤ p ω := by
      simpa [aliveModel] using (mem_rowStochastic_iff_sum.1 (hp ω)).1 0 0
    have h1 : 0 ≤ 1 - p ω := by
      simpa [aliveModel] using (mem_rowStochastic_iff_sum.1 (hp ω)).1 0 1
    exact ⟨h0, by linarith⟩
  set m := ∑ ω, μ ω * p ω
  have hm := meanModel_aliveModel hμ1 p
  rw [mrpValue_congr hm hpm (hm ▸ hpm), mrpValue_aliveModel]
  simp only [meanValue, mrpValue_aliveModel]
  have ha : ∀ ω, 0 < 1 - γ * p ω := fun ω ↦ by nlinarith [hp01 ω]
  have hsum : ∑ ω, μ ω * (1 - γ * p ω) = 1 - γ * m := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hμ1, m, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun ω _ ↦ by ring)
  obtain ⟨-, -, hlt⟩ := inv_sum_le_sum_inv hμ0 hμ1 ha
  have hlt' := hlt (by
    obtain ⟨ω, hμω, hne⟩ := hvar
    refine ⟨ω, hμω, ?_⟩
    rw [hsum]
    intro heq
    exact hne (mul_left_cancel₀ hγ0.ne' (by linarith)))
  rw [hsum] at hlt'
  calc r / (1 - γ * m) = r * (1 - γ * m)⁻¹ := div_eq_mul_inv _ _
    _ < r * ∑ ω, μ ω * (1 - γ * p ω)⁻¹ := mul_lt_mul_of_pos_left hlt' hr
    _ = ∑ ω, μ ω * (r / (1 - γ * p ω)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ ↦ by ring

/-! ### Reaching a goal -/

/-- **Trying a goal.** For a real $x$, the matrix on the states $0$, $1$ and $2$ with the rows
$(1 - x, x, 0)$, $(0, 0, 1)$ and $(0, 0, 1)$. The entries are defined for any real parameter; they
are transition probabilities only for parameters in $[0, 1]$: then the state $0$ moves to the goal
$1$ with probability $x$ and is kept with probability $1 - x$; the goal moves to the end state $2$,
which stays where it is.

Source: introduced here. -/
def goalModel (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - x, x, 0; 0, 0, 1; 0, 0, 1]

/-- **For $0 \le x \le 1$, the matrix of trying a goal is row-stochastic.** For $0 \le x \le 1$ the
matrix with rows $(1 - x, x, 0)$, $(0, 0, 1)$ and $(0, 0, 1)$ has nonnegative entries and rows
summing to $1$.

Source: derived here. -/
theorem goalModel_mem_rowStochastic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    goalModel x ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [goalModel] <;> linarith
  · fin_cases i <;> simp [goalModel, Fin.sum_univ_three]

/-- **For $0 \le \gamma < 1$, trying a goal of value $G$ with probability $x$ at every step has the
value $\gamma x G/(1 - \gamma(1 - x))$.** Let $x$ be a real such that the matrix of trying a goal is
row-stochastic ($0 \le x \le 1$), let $0 \le \gamma < 1$ and $G$ real. With the reward $G$ in the
goal and $0$ elsewhere, the value of the state $0$ is $\gamma x G/(1 - \gamma(1 - x))$.

Source: derived here. -/
theorem mrpValue_goalModel {x : ℝ} (hx : goalModel x ∈ rowStochastic ℝ (Fin 3)) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (G : ℝ) :
    mrpValue (goalModel x) hx hγ0 hγ1 ![0, G, 0] 0 = γ * x * G / (1 - γ * (1 - x)) := by
  have hx1 : x ≤ 1 := by
    have := (mem_rowStochastic_iff_sum.1 hx).1 0 0
    simp [goalModel] at this
    linarith
  have hx0 : 0 ≤ x := by
    have := (mem_rowStochastic_iff_sum.1 hx).1 0 1
    simpa [goalModel] using this
  have hden : 0 < 1 - γ * (1 - x) := by nlinarith
  have h := eq_mrpValue hx hγ0 hγ1 (c := ![0, G, 0])
    (V := ![γ * x * G / (1 - γ * (1 - x)), G, 0]) fun t ↦ by
    fin_cases t
    · simp [goalModel, Fin.sum_univ_three]
      field_simp
      ring
    · simp [goalModel, Fin.sum_univ_three]
    · simp [goalModel, Fin.sum_univ_three]
  rw [← h]
  rfl

/-- **For weights summing to $1$, the average of the models of trying a goal is the model of the
weighted parameter.** Let $\mu(\omega)$ be real weights with $\sum_\omega \mu(\omega) = 1$ and
$x(\omega)$ reals. Then the average, with the weights $\mu$, of the matrices of trying a goal with
the parameters $x(\omega)$ is the matrix of trying a goal with the weighted parameter
$\sum_\omega \mu(\omega) x(\omega)$, a probability only when it lies in $[0, 1]$.

Source: derived here. -/
theorem meanModel_goalModel {μ : Ω → ℝ} (hμ1 : ∑ ω, μ ω = 1) (x : Ω → ℝ) :
    meanModel μ (fun ω ↦ goalModel (x ω)) = goalModel (∑ ω, μ ω * x ω) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [meanModel, goalModel, Matrix.sum_apply, mul_sub, Finset.sum_sub_distrib, hμ1]

/-- The value of trying the goal is the goal value minus a multiple of an inverse. -/
private theorem goal_value_eq {x γ G : ℝ} (hden : 0 < 1 - γ + γ * x) :
    γ * x * G / (1 - γ * (1 - x)) = G - G * (1 - γ) * (1 - γ + γ * x)⁻¹ := by
  have : 1 - γ * (1 - x) = 1 - γ + γ * x := by ring
  rw [this]
  field_simp
  ring

/-- **For weights summing to $1$ and $0 \le \gamma < 1$, the value of trying a goal in the average
model is $\gamma \bar x G/(1 - \gamma(1 - \bar x))$, with $\bar x$ the mean probability.** Let
$\mu(\omega)$ be real weights with $\sum_\omega \mu(\omega) = 1$, $x(\omega)$ reals such that the
average model is row-stochastic, $0 \le \gamma < 1$ and $G$ real. Then the value of the state $0$ in
the average model is $\gamma \bar x G/(1 - \gamma(1 - \bar x))$ with
$\bar x = \sum_\omega \mu(\omega) x(\omega)$.

Source: derived here. -/
theorem mrpValue_meanModel_goalModel {μ : Ω → ℝ} (hμ1 : ∑ ω, μ ω = 1) {x : Ω → ℝ}
    (hxm : meanModel μ (fun ω ↦ goalModel (x ω)) ∈ rowStochastic ℝ (Fin 3)) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (G : ℝ) :
    mrpValue (meanModel μ fun ω ↦ goalModel (x ω)) hxm hγ0 hγ1 ![0, G, 0] 0 =
      γ * (∑ ω, μ ω * x ω) * G / (1 - γ * (1 - ∑ ω, μ ω * x ω)) := by
  have hm := meanModel_goalModel hμ1 x
  rw [mrpValue_congr hm hxm (hm ▸ hxm), mrpValue_goalModel]

/-- **For weights $\mu(\omega) \ge 0$ summing to $1$, probabilities $0 \le x(\omega) \le 1$ of
reaching a goal of value $G \ge 0$ at every step, and $0 \le \gamma < 1$, the average of the values
is at most the value in the average model.** Let $\mu(\omega) \ge 0$ be weights with
$\sum_\omega \mu(\omega) = 1$, for $\omega$ in a finite set, and let the state $0$ of reward $0$ be
left for a goal of value $G \ge 0$ with probability $x(\omega) \in [0, 1]$ at every step in the
model $\omega$. Let $0 \le \gamma < 1$. Then, with $\bar x = \sum_\omega \mu(\omega) x(\omega)$,

$$\sum_\omega \mu(\omega) \frac{\gamma x(\omega) G}{1 - \gamma(1 - x(\omega))}
  \le \frac{\gamma \bar x G}{1 - \gamma(1 - \bar x)},$$

so the average model overvalues repeated attempts at a goal.

Source: derived here. -/
theorem meanValue_goalModel_le {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {x : Ω → ℝ} (hx0 : ∀ ω, 0 ≤ x ω) (hx : ∀ ω, goalModel (x ω) ∈ rowStochastic ℝ (Fin 3))
    (hxm : meanModel μ (fun ω ↦ goalModel (x ω)) ∈ rowStochastic ℝ (Fin 3)) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {G : ℝ} (hG : 0 ≤ G) :
    meanValue μ (fun ω ↦ goalModel (x ω)) hx hγ0 hγ1 ![0, G, 0] 0 ≤
      mrpValue (meanModel μ fun ω ↦ goalModel (x ω)) hxm hγ0 hγ1 ![0, G, 0] 0 := by
  set m := ∑ ω, μ ω * x ω
  have hm := meanModel_goalModel hμ1 x
  rw [mrpValue_congr hm hxm (hm ▸ hxm), mrpValue_goalModel]
  simp only [meanValue, mrpValue_goalModel]
  have ha : ∀ ω, 0 < 1 - γ + γ * x ω := fun ω ↦ by nlinarith [hx0 ω]
  have hsum : ∑ ω, μ ω * (1 - γ + γ * x ω) = 1 - γ + γ * m := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ1, one_mul, m,
      Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun ω _ ↦ by ring)
  obtain ⟨hpos, hle, -⟩ := inv_sum_le_sum_inv hμ0 hμ1 ha
  rw [hsum] at hle hpos
  rw [goal_value_eq hpos]
  simp only [fun ω ↦ goal_value_eq (x := x ω) (G := G) (ha ω)]
  have hc : 0 ≤ G * (1 - γ) := mul_nonneg hG (by linarith)
  have : ∑ ω, μ ω * (G - G * (1 - γ) * (1 - γ + γ * x ω)⁻¹) =
      G - G * (1 - γ) * ∑ ω, μ ω * (1 - γ + γ * x ω)⁻¹ := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun ω _ ↦ by ring)
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hle hc]

/-- **For weights $\mu(\omega) \ge 0$ summing to $1$, probabilities $0 \le x(\omega) \le 1$ of
reaching a goal of value $G > 0$, $0 < \gamma < 1$ and some model of positive weight whose
probability differs from the mean, the average of the values is less than the value in the average
model.** Let $\mu(\omega) \ge 0$ be weights with $\sum_\omega \mu(\omega) = 1$, for $\omega$ in a
finite set, and let the state $0$ of reward $0$ be left for a goal of value $G > 0$ with probability
$x(\omega) \in [0, 1]$ at every step in the model $\omega$. Let $0 < \gamma < 1$, let
$\bar x = \sum_\omega \mu(\omega) x(\omega)$, and assume that $\mu(\omega) > 0$ and
$x(\omega) \ne \bar x$ for some $\omega$. Then

$$\sum_\omega \mu(\omega) \frac{\gamma x(\omega) G}{1 - \gamma(1 - x(\omega))}
  < \frac{\gamma \bar x G}{1 - \gamma(1 - \bar x)}.$$

Source: derived here. -/
theorem meanValue_goalModel_lt {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {x : Ω → ℝ} (hx0 : ∀ ω, 0 ≤ x ω) (hx : ∀ ω, goalModel (x ω) ∈ rowStochastic ℝ (Fin 3))
    (hxm : meanModel μ (fun ω ↦ goalModel (x ω)) ∈ rowStochastic ℝ (Fin 3)) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {G : ℝ} (hG : 0 < G)
    (hvar : ∃ ω, 0 < μ ω ∧ x ω ≠ ∑ ω', μ ω' * x ω') :
    meanValue μ (fun ω ↦ goalModel (x ω)) hx hγ0.le hγ1 ![0, G, 0] 0 <
      mrpValue (meanModel μ fun ω ↦ goalModel (x ω)) hxm hγ0.le hγ1 ![0, G, 0] 0 := by
  set m := ∑ ω, μ ω * x ω
  have hm := meanModel_goalModel hμ1 x
  rw [mrpValue_congr hm hxm (hm ▸ hxm), mrpValue_goalModel]
  simp only [meanValue, mrpValue_goalModel]
  have ha : ∀ ω, 0 < 1 - γ + γ * x ω := fun ω ↦ by nlinarith [hx0 ω]
  have hsum : ∑ ω, μ ω * (1 - γ + γ * x ω) = 1 - γ + γ * m := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ1, one_mul, m,
      Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun ω _ ↦ by ring)
  obtain ⟨hpos, -, hlt⟩ := inv_sum_le_sum_inv hμ0 hμ1 ha
  have hlt' := hlt (by
    obtain ⟨ω, hμω, hne⟩ := hvar
    refine ⟨ω, hμω, ?_⟩
    rw [hsum]
    intro heq
    exact hne (mul_left_cancel₀ hγ0.ne' (by linarith)))
  rw [hsum] at hlt' hpos
  rw [goal_value_eq hpos]
  simp only [fun ω ↦ goal_value_eq (x := x ω) (G := G) (ha ω)]
  have hc : 0 < G * (1 - γ) := mul_pos hG (by linarith)
  have : ∑ ω, μ ω * (G - G * (1 - γ) * (1 - γ + γ * x ω)⁻¹) =
      G - G * (1 - γ) * ∑ ω, μ ω * (1 - γ + γ * x ω)⁻¹ := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun ω _ ↦ by ring)
  rw [this]
  nlinarith [mul_lt_mul_of_pos_left hlt' hc]

/-! ### Two steps with the same unknown probability -/

/-- **Two steps.** For a real $p$, the matrix on the states $0$, $1$, $2$ and $3$ with the rows
$(0, p, 0, 1 - p)$, $(0, 0, p, 1 - p)$, $(0, 0, 0, 1)$ and $(0, 0, 0, 1)$. The entries are defined
for any real parameter; they are transition probabilities only for parameters in $[0, 1]$: then $0$
moves to $1$ and $1$ to $2$ with probability $p$, and each of them to the end state $3$ otherwise;
$2$ moves to the end state, which stays where it is. No nonterminal state can recur.

Source: introduced here. -/
def twoStepModel (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, p, 0, 1 - p; 0, 0, p, 1 - p; 0, 0, 0, 1; 0, 0, 0, 1]

/-- **For $0 \le p \le 1$, the matrix of two steps is row-stochastic.** For $0 \le p \le 1$ the
matrix of two steps has nonnegative entries and rows summing to $1$.

Source: derived here. -/
theorem twoStepModel_mem_rowStochastic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoStepModel p ∈ rowStochastic ℝ (Fin 4) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [twoStepModel] <;> linarith
  · fin_cases i <;> simp [twoStepModel, Fin.sum_univ_four]

/-- The value of the start of the two steps is `γ² p²`. -/
private theorem mrpValue_twoStepModel {p : ℝ} (hp : twoStepModel p ∈ rowStochastic ℝ (Fin 4))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    mrpValue (twoStepModel p) hp hγ0 hγ1 ![0, 0, 1, 0] 0 = γ ^ 2 * p ^ 2 := by
  have h := eq_mrpValue hp hγ0 hγ1 (c := ![0, 0, 1, 0]) (V := ![γ ^ 2 * p ^ 2, γ * p, 1, 0])
    fun t ↦ by
    fin_cases t
    · simp [twoStepModel, Fin.sum_univ_four]
      ring
    all_goals simp [twoStepModel, Fin.sum_univ_four]
  rw [← h]
  rfl

omit [Fintype S] [DecidableEq S] [∀ s, Fintype (ι s)] in
/-- The average of the two-step models is the two-step model of the mean. -/
private theorem meanModel_twoStepModel {μ : Ω → ℝ} (hμ1 : ∑ ω, μ ω = 1) (p : Ω → ℝ) :
    meanModel μ (fun ω ↦ twoStepModel (p ω)) = twoStepModel (∑ ω, μ ω * p ω) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [meanModel, twoStepModel, Matrix.sum_apply, mul_sub, Finset.sum_sub_distrib, hμ1]

/-- **For weights summing to $1$, $0 \le \gamma < 1$, and two steps that succeed with the same
probability $p(\omega)$ in each model, the average value is $\gamma^2$ times the mean of $p^2$ and
the value in the average model is $\gamma^2$ times the square of the mean of $p$.** Let
$\mu(\omega)$ be real weights with $\sum_\omega \mu(\omega) = 1$, let the model $\omega$ be the
matrix of two steps with probability $p(\omega)$, row-stochastic, as is the average model, let
$0 \le \gamma < 1$, and let the reward be $1$ in the state $2$ and $0$ elsewhere. Then the average
value of the state $0$ is $\gamma^2 \sum_\omega \mu(\omega) p(\omega)^2$, and its value in the
average model is $\gamma^2 \bigl(\sum_\omega \mu(\omega) p(\omega)\bigr)^2$. The two rows share one
parameter. The two values differ by $\gamma^2$ times
$\sum_\omega \mu(\omega) p(\omega)^2 - \bigl(\sum_\omega \mu(\omega) p(\omega)\bigr)^2$. For
nonnegative weights this difference is $\gamma^2$ times the variance of $p$; the rows are dependent
if $p$ varies on the positive support.

Source: derived here. -/
theorem meanValue_twoStepModel {μ : Ω → ℝ} (hμ1 : ∑ ω, μ ω = 1) {p : Ω → ℝ}
    (hp : ∀ ω, twoStepModel (p ω) ∈ rowStochastic ℝ (Fin 4))
    (hpm : meanModel μ (fun ω ↦ twoStepModel (p ω)) ∈ rowStochastic ℝ (Fin 4)) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    meanValue μ (fun ω ↦ twoStepModel (p ω)) hp hγ0 hγ1 ![0, 0, 1, 0] 0 =
        γ ^ 2 * ∑ ω, μ ω * p ω ^ 2 ∧
      mrpValue (meanModel μ fun ω ↦ twoStepModel (p ω)) hpm hγ0 hγ1 ![0, 0, 1, 0] 0 =
        γ ^ 2 * (∑ ω, μ ω * p ω) ^ 2 := by
  have hm := meanModel_twoStepModel hμ1 p
  refine ⟨?_, ?_⟩
  · simp only [meanValue, mrpValue_twoStepModel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ ↦ by ring
  · rw [mrpValue_congr hm hpm (hm ▸ hpm), mrpValue_twoStepModel]

/-! ### Two policies ranked in the wrong order -/

/-- **Wait or cash in.** For a real $p$, the decision process with the states $0$ and $1$ and the
actions true (wait) and false (cash in): in the state $0$, waiting pays $1$ and keeps the state $0$
with probability $p$, otherwise moves to the end state $1$; cashing in pays $3$ and moves to the end
state; the end state pays $0$ and stays where it is. The entries are defined for any real parameter
$p$; they are transition probabilities only for $p \in [0, 1]$.

Source: introduced here. -/
def waitOrCash (p : ℝ) : MDP (Fin 2) Bool ℝ where
  reward s a := if s = 0 then (if a then 1 else 3) else 0
  prob s a s' := if s = 0 then (if a then ![p, 1 - p] s' else ![0, 1] s') else ![0, 1] s'

/-- **For $0 \le p \le 1$, the decision process of waiting or cashing in has stochastic
transitions.** For $0 \le p \le 1$ every transition probability of the process is nonnegative, and
they sum to $1$ in every state and for every action.

Source: derived here. -/
theorem stochastic_waitOrCash {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (waitOrCash p).Stochastic := by
  refine ⟨fun s a s' ↦ ?_, fun s a ↦ ?_⟩
  · fin_cases s <;> cases a <;> fin_cases s' <;> simp [waitOrCash] <;> linarith
  · fin_cases s <;> cases a <;> simp [waitOrCash, Fin.sum_univ_two]

/-- The values of waiting and of cashing in. -/
private theorem policyValue_waitOrCash {p : ℝ} (hp : (waitOrCash p).Stochastic) (hp1 : p ≤ 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    policyValue (waitOrCash p) γ hp hγ0 hγ1 (fun _ ↦ true) 0 = 1 / (1 - γ * p) ∧
      policyValue (waitOrCash p) γ hp hγ0 hγ1 (fun _ ↦ false) 0 = 3 := by
  have hden : 0 < 1 - γ * p := by nlinarith
  refine ⟨?_, ?_⟩
  · have h := eq_policyValue_of_policyBellman_eq hp hγ0 hγ1 (fun _ ↦ true)
      (V := ![1 / (1 - γ * p), 0]) (by
        funext t
        fin_cases t
        · simp [policyBellman, qValue, waitOrCash, Fin.sum_univ_two]
          field_simp
          ring
        · simp [policyBellman, qValue, waitOrCash, Fin.sum_univ_two])
    rw [← h]
    rfl
  · have h := eq_policyValue_of_policyBellman_eq hp hγ0 hγ1 (fun _ ↦ false)
      (V := ![3, 0]) (by
        funext t
        fin_cases t <;> simp [policyBellman, qValue, waitOrCash, Fin.sum_univ_two])
    rw [← h]
    rfl

/-- **For two equally likely models in which waiting keeps the state $0$ with probability $0$ or
$1$, and $\gamma = 9/10$, waiting has the larger average value, $11/2 > 3$, but the smaller value in
the average model, $20/11 < 3$.** Let the two models be the processes of waiting or cashing in with
$p = 0$ and $p = 1$, each with weight $1/2$, so that the average model is the process with
$p = 1/2$, and let $\gamma = 9/10$. Then at the state $0$ the policy that always waits has the
average value $11/2$ and the value $20/11$ in the average model, and the policy that always cashes
in has the value $3$ in both. So the policy with the larger value in the average model has the
smaller average value.

Source: derived here. -/
theorem waitOrCash_ranking (h₀ : (waitOrCash 0).Stochastic) (h₁ : (waitOrCash 1).Stochastic)
    (hm : (waitOrCash (1 / 2)).Stochastic) (hγ0 : (0 : ℝ) ≤ 9 / 10) (hγ1 : (9 / 10 : ℝ) < 1) :
    (∀ s a s', (waitOrCash (1 / 2)).prob s a s' =
      (1 / 2) * (waitOrCash 0).prob s a s' + (1 / 2) * (waitOrCash 1).prob s a s') ∧
    (1 / 2) * policyValue (waitOrCash 0) (9 / 10) h₀ hγ0 hγ1 (fun _ ↦ true) 0 +
        (1 / 2) * policyValue (waitOrCash 1) (9 / 10) h₁ hγ0 hγ1 (fun _ ↦ true) 0 = 11 / 2 ∧
    (1 / 2) * policyValue (waitOrCash 0) (9 / 10) h₀ hγ0 hγ1 (fun _ ↦ false) 0 +
        (1 / 2) * policyValue (waitOrCash 1) (9 / 10) h₁ hγ0 hγ1 (fun _ ↦ false) 0 = 3 ∧
    policyValue (waitOrCash (1 / 2)) (9 / 10) hm hγ0 hγ1 (fun _ ↦ true) 0 = 20 / 11 ∧
    policyValue (waitOrCash (1 / 2)) (9 / 10) hm hγ0 hγ1 (fun _ ↦ false) 0 = 3 := by
  obtain ⟨h0w, h0c⟩ := policyValue_waitOrCash h₀ (by norm_num) hγ0 hγ1
  obtain ⟨h1w, h1c⟩ := policyValue_waitOrCash h₁ le_rfl hγ0 hγ1
  obtain ⟨hmw, hmc⟩ := policyValue_waitOrCash hm (by norm_num) hγ0 hγ1
  refine ⟨fun s a s' ↦ ?_, ?_, ?_, ?_, hmc⟩
  · fin_cases s <;> cases a <;> fin_cases s' <;> simp [waitOrCash] <;> norm_num
  · rw [h0w, h1w]
    norm_num
  · rw [h0c, h1c]
    norm_num
  · rw [hmw]
    norm_num

end Cslib.Algorithms.Lean.MarkovDecision.AverageModel
