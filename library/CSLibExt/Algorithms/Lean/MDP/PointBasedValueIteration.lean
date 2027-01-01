/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PartiallyObservable

/-!
# Value iteration on beliefs and point-based value iteration

For a finite partially observable Markov decision process (`POMDP`), the Bellman operator on
beliefs is written here for beliefs that are not normalised,
`(H V) b = max_a (∑ s, b s * r s a + γ * ∑ o, V (τ a o b))` with
`τ a o b y = q a y o * ∑ s, b s * p s a y`, so that no division by the probability of an
observation is needed. A finite set `Γ` of vectors gives the value `V_Γ b = max_{α ∈ Γ} ⟨α, b⟩`.

* `beliefBellman_alphaValue`: for `0 ≤ γ` and a nonempty finite set `Γ`, `H V_Γ = V_{Γ'}` for the
  exact backup `Γ'` of `Γ`, so every iterate of value iteration from `V_Γ` is the largest of
  finitely many linear functions of the belief; `V_Γ` is positively homogeneous, and `H` is a
  `γ`-contraction for the largest difference over beliefs on positively homogeneous functions.
* `alphaValue_pointBased_le`: for `0 ≤ γ < 1`, point-based value iteration, which keeps at each step
  only vectors of the exact backup that are best at the points of a finite set `B`, started from a
  nonempty set of vectors with entries in `[R₀ / (1 - γ), R₁ / (1 - γ)]`, stays below exact value
  iteration from the same set and within `(R₁ - R₀) δ (1 - γ ^ n) / (1 - γ) ^ 2` of it on beliefs
  after `n` steps, where every belief is within `δ` of `B` in the `1`-norm and the rewards lie in
  `[R₀, R₁]`.

## References

* J. Pineau, G. Gordon and S. Thrun, *Point-based value iteration: An anytime algorithm for POMDPs*,
  Proceedings of the 18th International Joint Conference on Artificial Intelligence (IJCAI 2003),
  1025–1031.
* R. D. Smallwood and E. J. Sondik, *The Optimal Control of Partially Observable Markov Processes
  over a Finite Horizon*, Operations Research 21(5) (1973), 1071–1088 (not read; unverified).
* E. J. Sondik, *The Optimal Control of Partially Observable Markov Processes*, PhD thesis, Stanford
  University, 1971 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

universe u

variable {S A O : Type u} [Fintype S] [Fintype A] [Nonempty A] [Fintype O]

/-! ### Definitions -/

/-- **Bellman operator of a finite POMDP on beliefs that are not normalised.** Let $S$, $\mathcal A$
and $O$ be finite sets of states, actions and observations, $\mathcal A$ nonempty, with real rewards
$r(s, a)$ and real numbers $p(y \mid s, a)$ and $q(o \mid a, y)$, the transition and observation
probabilities, and let $\gamma$ be real. For an action $a$, an observation $o$ and a real vector $b$
indexed by $S$, let $\tau_{a,o} b$ be the vector $y \mapsto q(o \mid a, y) \sum_s b(s)\, p(y \mid s,
a)$. For a real function $V$ on these vectors, $(HV)(b) = \max_a \bigl( \sum_s b(s)\, r(s, a) +
\gamma \sum_o V(\tau_{a,o} b) \bigr)$. When $p$ and $q$ are probabilities and $b$ is a belief,
$\tau_{a,o} b$ is the belief after $a$ and $o$, not normalised, and its total mass is the
probability of observing $o$.

Source: J. Pineau, G. Gordon and S. Thrun, *Point-based value iteration: An anytime algorithm for
POMDPs*, Proceedings of the 18th International Joint Conference on Artificial Intelligence (IJCAI
2003), 1025–1031, Eq. (3), the Bellman equation on normalised beliefs; adapted: written for vectors
that are not normalised, so that no division by the probability of an observation is needed. -/
noncomputable def beliefBellman (M : POMDP S A O ℝ) (γ : ℝ) (V : (S → ℝ) → ℝ) (b : S → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun a =>
    ∑ s, b s * M.reward s a + γ * ∑ o, V fun y => M.obs a y o * ∑ s, b s * M.prob s a y

/-- **Value of a finite set of vectors on the states.** Let $S$ be a finite set and $\Gamma$ a
finite set of real vectors indexed by $S$. For a real vector $b$ indexed by $S$, $V_\Gamma(b) =
\max_{\alpha \in \Gamma} \sum_s \alpha(s)\, b(s)$, and $V_\Gamma(b) = 0$ when $\Gamma$ is empty.

Source: values given by finite sets of vectors, as in J. Pineau, G. Gordon and S. Thrun,
*Point-based value iteration: An anytime algorithm for POMDPs*, Proceedings of the 18th
International Joint Conference on Artificial Intelligence (IJCAI 2003), 1025–1031, and, for the
optimal values of finite horizon, R. D. Smallwood and E. J. Sondik, *The Optimal Control of
Partially Observable Markov Processes over a Finite Horizon*, Operations Research 21(5) (1973),
1071–1088 (not read; unverified); the value $0$ for the empty set is introduced here. -/
noncomputable def alphaValue (Γ : Finset (S → ℝ)) (b : S → ℝ) : ℝ :=
  if h : Γ.Nonempty then Γ.sup' h fun α => ∑ s, α s * b s else 0

/-- **Exact backup of a finite set of vectors in a finite POMDP.** Let $S$, $\mathcal A$ and $O$ be
finite sets of states, actions and observations, $\mathcal A$ nonempty, with real rewards $r(s, a)$
and real numbers $p(y \mid s, a)$ and $q(o \mid a, y)$, the transition and observation
probabilities, and let $\gamma$ be real. For a finite set $\Gamma$ of real vectors indexed by $S$,
its exact backup $\Gamma'$ is the set of the vectors $s \mapsto r(s, a) + \gamma \sum_o \sum_y p(y
\mid s, a)\, q(o \mid a, y)\, \alpha_o(y)$, for every action $a$ and every choice of a vector
$\alpha_o \in \Gamma$ for each observation $o$. It is empty when $\Gamma$ is empty and $O$ is
nonempty.

Source: J. Pineau, G. Gordon and S. Thrun, *Point-based value iteration: An anytime algorithm for
POMDPs*, Proceedings of the 18th International Joint Conference on Artificial Intelligence (IJCAI
2003), 1025–1031, the exact backup, Eq. (4) with the construction (5)–(7). -/
noncomputable def exactBackup [DecidableEq O] (M : POMDP S A O ℝ) (γ : ℝ) (Γ : Finset (S → ℝ)) :
    Finset (S → ℝ) := by
  classical
  exact (univ : Finset (A × (O → Γ))).image fun p s =>
    M.reward s p.1 + γ * ∑ o, ∑ y, M.prob s p.1 y * M.obs p.1 y o * (p.2 o : S → ℝ) y

/-! ### Vectors and their values -/

omit [Fintype A] [Nonempty A] [Fintype O] in
-- Scaling the belief scales the pairing.
private theorem pairing_smul (α b : S → ℝ) (c : ℝ) :
    ∑ s, α s * (c • b) s = c * ∑ s, α s * b s := by
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

omit [Fintype A] [Nonempty A] [Fintype O] in
-- A vector of the set is at most the value of the set.
private theorem le_alphaValue {Γ : Finset (S → ℝ)} {α : S → ℝ} (hα : α ∈ Γ) (b : S → ℝ) :
    ∑ s, α s * b s ≤ alphaValue Γ b := by
  have hΓ : Γ.Nonempty := ⟨α, hα⟩
  simp only [alphaValue, hΓ, ↓reduceDIte]
  exact le_sup' (fun α => ∑ s, α s * b s) hα

omit [Fintype A] [Nonempty A] [Fintype O] in
-- A nonempty set has a vector attaining its value.
private theorem exists_alphaValue_eq {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) (b : S → ℝ) :
    ∃ α ∈ Γ, alphaValue Γ b = ∑ s, α s * b s := by
  obtain ⟨α, hα, h⟩ := exists_mem_eq_sup' hΓ fun α => ∑ s, α s * b s
  exact ⟨α, hα, by simp only [alphaValue, hΓ, ↓reduceDIte, h]⟩

omit [Fintype A] [Nonempty A] [Fintype O] in
-- The value of a set is at most `c` when every vector of the nonempty set is.
private theorem alphaValue_le {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) {b : S → ℝ} {c : ℝ}
    (h : ∀ α ∈ Γ, ∑ s, α s * b s ≤ c) : alphaValue Γ b ≤ c := by
  obtain ⟨α, hα, he⟩ := exists_alphaValue_eq hΓ b
  rw [he]
  exact h α hα

omit [Fintype A] [Nonempty A] [Fintype O] in
-- The value of a set is positively homogeneous.
private theorem alphaValue_smul (Γ : Finset (S → ℝ)) (b : S → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    alphaValue Γ (c • b) = c * alphaValue Γ b := by
  rcases Γ.eq_empty_or_nonempty with rfl | hΓ
  · simp [alphaValue]
  refine le_antisymm (alphaValue_le hΓ fun α hα => ?_) ?_
  · rw [pairing_smul]
    exact mul_le_mul_of_nonneg_left (le_alphaValue hα b) hc
  · obtain ⟨α, hα, he⟩ := exists_alphaValue_eq hΓ b
    rw [he, ← pairing_smul]
    exact le_alphaValue hα _

omit [Nonempty A] in
-- The vectors of the exact backup.
private theorem mem_exactBackup [DecidableEq O] {M : POMDP S A O ℝ} {γ : ℝ}
    {Γ : Finset (S → ℝ)} {α : S → ℝ} :
    α ∈ exactBackup M γ Γ ↔ ∃ (a : A) (f : O → Γ), (fun s =>
      M.reward s a + γ * ∑ o, ∑ y, M.prob s a y * M.obs a y o * (f o : S → ℝ) y) = α := by
  classical
  simp only [exactBackup, mem_image, mem_univ, true_and, Prod.exists]

omit [Fintype A] [Nonempty A] in
-- The pairing of a backed-up vector with a belief.
private theorem pairing_backup (M : POMDP S A O ℝ) (γ : ℝ) (a : A) (f : O → S → ℝ)
    (b : S → ℝ) :
    ∑ s, (M.reward s a + γ * ∑ o, ∑ y, M.prob s a y * M.obs a y o * f o y) * b s =
      ∑ s, b s * M.reward s a +
        γ * ∑ o, ∑ y, f o y * (M.obs a y o * ∑ s, b s * M.prob s a y) := by
  simp only [add_mul, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun s _ => mul_comm _ _
  · simp only [mul_assoc, ← mul_sum, sum_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun s _ => by ring

-- The exact backup of a nonempty set is nonempty.
private theorem exactBackup_nonempty [DecidableEq O] (M : POMDP S A O ℝ) (γ : ℝ)
    {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) : (exactBackup M γ Γ).Nonempty := by
  obtain ⟨α, hα⟩ := hΓ
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨_, mem_exactBackup (M := M) (γ := γ) (Γ := Γ).2 ⟨a, fun _ => ⟨α, hα⟩, rfl⟩⟩

-- The Bellman operator maps the value of a nonempty set to the value of its exact backup.
private theorem beliefBellman_alphaValue_eq [DecidableEq O] (M : POMDP S A O ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) (b : S → ℝ) :
    beliefBellman M γ (alphaValue Γ) b = alphaValue (exactBackup M γ Γ) b := by
  refine le_antisymm (sup'_le _ _ fun a _ => ?_)
    (alphaValue_le (exactBackup_nonempty M γ hΓ) fun β hβ => ?_)
  · -- for each observation, a vector of the set that is best at the next belief
    have hch : ∀ o, ∃ α ∈ Γ, alphaValue Γ (fun y => M.obs a y o * ∑ s, b s * M.prob s a y) =
        ∑ y, α y * (M.obs a y o * ∑ s, b s * M.prob s a y) := fun o =>
      exists_alphaValue_eq hΓ _
    choose g hg hge using hch
    have hmem := mem_exactBackup (M := M) (γ := γ) (Γ := Γ).2 ⟨a, fun o => ⟨g o, hg o⟩, rfl⟩
    refine le_trans (le_of_eq ?_) (le_alphaValue hmem b)
    rw [pairing_backup]
    simp only [hge]
  · obtain ⟨a, f, rfl⟩ := mem_exactBackup.1 hβ
    rw [pairing_backup]
    refine le_trans ?_ (le_sup' (fun a => ∑ s, b s * M.reward s a + γ * ∑ o, alphaValue Γ
      fun y => M.obs a y o * ∑ s, b s * M.prob s a y) (mem_univ a))
    have := mul_le_mul_of_nonneg_left (sum_le_sum fun o (_ : o ∈ univ) =>
      le_alphaValue (f o).2 fun y => M.obs a y o * ∑ s, b s * M.prob s a y) hγ
    linarith

-- A one-sided bound for the Bellman operator on beliefs: for positively homogeneous `V` and `W`
-- with `V - W ≤ d` on beliefs, `H V - H W ≤ γ d` on beliefs.
private theorem beliefBellman_le_add (M : POMDP S A O ℝ) (hM : M.Stochastic) {γ : ℝ}
    (hγ : 0 ≤ γ) {V W : (S → ℝ) → ℝ}
    (hV : ∀ (c : ℝ) (b : S → ℝ), 0 ≤ c → (∀ s, 0 ≤ b s) → V (c • b) = c * V b)
    (hW : ∀ (c : ℝ) (b : S → ℝ), 0 ≤ c → (∀ s, 0 ≤ b s) → W (c • b) = c * W b) {d : ℝ}
    (hd : ∀ b : S → ℝ, (∀ s, 0 ≤ b s) → ∑ s, b s = 1 → V b - W b ≤ d)
    {b : S → ℝ} (hb0 : ∀ s, 0 ≤ b s) (hb1 : ∑ s, b s = 1) :
    beliefBellman M γ V b ≤ beliefBellman M γ W b + γ * d := by
  refine sup'_le _ _ fun a _ => ?_
  set τ : O → S → ℝ := fun o y => M.obs a y o * ∑ s, b s * M.prob s a y with hτ
  have hτ0 : ∀ o y, 0 ≤ τ o y := fun o y =>
    mul_nonneg (hM.2.1 a y o) (sum_nonneg fun s _ => mul_nonneg (hb0 s) (hM.1.1 s a y))
  -- the probabilities of the observations sum to one
  have hmass : ∑ o, ∑ y, τ o y = 1 := by
    simp only [τ]
    rw [sum_comm]
    calc ∑ y, ∑ o, M.obs a y o * ∑ s, b s * M.prob s a y
        = ∑ y, ∑ s, b s * M.prob s a y :=
          sum_congr rfl fun y _ => by rw [← sum_mul, hM.2.2 a y, one_mul]
      _ = ∑ s, b s := by
          rw [sum_comm]
          exact sum_congr rfl fun s _ => by rw [← mul_sum, hM.1.2 s a, mul_one]
      _ = 1 := hb1
  -- each observation contributes at most its probability times `d`
  have hstep : ∀ o, V (τ o) - W (τ o) ≤ (∑ y, τ o y) * d := by
    intro o
    have hm0 : 0 ≤ ∑ y, τ o y := sum_nonneg fun y _ => hτ0 o y
    rcases hm0.eq_or_lt with hm | hm
    · have hz : τ o = (0 : ℝ) • τ o := by
        funext y
        have := (sum_eq_zero_iff_of_nonneg fun y _ => hτ0 o y).1 hm.symm y (mem_univ y)
        simp [this]
      rw [← hm, zero_mul, hz, hV 0 _ le_rfl (hτ0 o), hW 0 _ le_rfl (hτ0 o)]
      simp
    · set m := ∑ y, τ o y
      have hn0 : ∀ y, 0 ≤ (m⁻¹ • τ o) y := fun y => mul_nonneg (inv_nonneg.2 hm.le) (hτ0 o y)
      have hn1 : ∑ y, (m⁻¹ • τ o) y = 1 := by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
        exact inv_mul_cancel₀ hm.ne'
      have hsplit : τ o = m • (m⁻¹ • τ o) := by
        rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
      have hd' := hd _ hn0 hn1
      rw [hsplit, hV m _ hm.le hn0, hW m _ hm.le hn0, ← mul_sub]
      exact mul_le_mul_of_nonneg_left hd' hm.le
  have hsum : ∑ o, V (τ o) ≤ ∑ o, W (τ o) + d := by
    calc ∑ o, V (τ o) = ∑ o, W (τ o) + ∑ o, (V (τ o) - W (τ o)) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun o _ => by ring
      _ ≤ ∑ o, W (τ o) + ∑ o, (∑ y, τ o y) * d := by gcongr with o; exact hstep o
      _ = ∑ o, W (τ o) + d := by rw [← sum_mul, hmass, one_mul]
  have hle : ∑ s, b s * M.reward s a + γ * ∑ o, W (τ o) ≤ beliefBellman M γ W b :=
    le_sup' (fun a => ∑ s, b s * M.reward s a + γ * ∑ o, W fun y =>
      M.obs a y o * ∑ s, b s * M.prob s a y) (mem_univ a)
  have := mul_le_mul_of_nonneg_left hsum hγ
  rw [mul_add] at this
  linarith

/-! ### Exact value iteration on finitely many vectors -/

/-- **Value iteration on beliefs keeps finitely many vectors.** Let $S$, $\mathcal A$ and $O$ be
finite sets of states, actions and observations, $\mathcal A$ nonempty, with real rewards $r(s, a)$,
transition probabilities $p(y \mid s, a)$ and observation probabilities $q(o \mid a, y)$, the
probability of observing $o$ when the action $a$ has led to the state $y$; both families are
nonnegative and sum to one over $y$ and over $o$. Let $\gamma \ge 0$. A belief is a vector $b$ on
the states with nonnegative entries summing to one. For an action $a$, an observation $o$ and a
vector $b$ on the states, let $\tau_{a,o} b$ be the vector
$y \mapsto q(o \mid a, y) \sum_s b(s)\, p(y \mid s, a)$: for a belief $b$ it is the belief after $a$
and $o$, not normalised, and its total mass is the probability of observing $o$ after $a$. For a
real function $V$ on vectors let
$(HV)(b) = \max_a \bigl( \sum_s b(s)\, r(s, a) + \gamma \sum_o V(\tau_{a,o} b) \bigr)$. For a finite
set $\Gamma$ of vectors let $V_\Gamma(b) = \max_{\alpha \in \Gamma} \sum_s \alpha(s) b(s)$ ($0$ when
$\Gamma$ is empty), and let its exact backup $\Gamma'$ be the set of the vectors
$s \mapsto r(s, a) + \gamma \sum_o \sum_y p(y \mid s, a)\, q(o \mid a, y)\, \alpha_o(y)$, for every
action $a$ and every choice of a vector $\alpha_o \in \Gamma$ for each observation $o$.
Then:
1. if $\Gamma$ is nonempty, then $\Gamma'$ is nonempty and $H V_\Gamma = V_{\Gamma'}$ on all
   vectors;
2. if $\Gamma$ is nonempty and $\Gamma_0 = \Gamma$, $\Gamma_{k+1} = \Gamma_k'$, then
   $H^n V_\Gamma = V_{\Gamma_n}$ for every $n$: every iterate of value iteration from $V_\Gamma$
   is the largest of finitely many linear functions of the belief;
3. $V_\Gamma(c\, b) = c\, V_\Gamma(b)$ for every $c \ge 0$ and every vector $b$;
4. if $V$ and $W$ satisfy $V(c\, b) = c\, V(b)$ and $W(c\, b) = c\, W(b)$ for every $c \ge 0$ and
   every vector $b$ with nonnegative entries, and $|V(b) - W(b)| \le d$ for every belief $b$,
   then $|(HV)(b) - (HW)(b)| \le \gamma d$ for every belief $b$.

For a function $V$ as in item 4 and an observation of positive probability,
$V(\tau_{a,o} b)$ is that probability times $V$ at the normalised belief, so $H$ is the Bellman
operator of the process on beliefs; observations of probability zero contribute $V(0) = 0$, and
no division is needed. For $\gamma < 1$, item 4 says that $H$ is a $\gamma$-contraction for the
largest difference over beliefs.

Source: J. Pineau, G. Gordon and S. Thrun, *Point-based value iteration: An anytime algorithm for
POMDPs*, Proceedings of the 18th International Joint Conference on Artificial Intelligence (IJCAI
2003), 1025–1031. For values given by finite sets of vectors, the formula of item 1 is their exact
backup, Eq. (4) with the construction (5)–(7), which already pairs the vectors with the vectors
$\tau_{a,o} b$ that are not normalised; item 4 is the contraction their proof of Theorem 1 uses.
That the optimal values of finite horizon are piecewise linear and convex, given by finitely many
vectors, the form of item 2, is known from R. D. Smallwood and E. J. Sondik, *The Optimal Control of
Partially Observable Markov Processes over a Finite Horizon*, Operations Research 21(5) (1973),
1071–1088 (not read; unverified) and E. J. Sondik, *The Optimal Control of Partially Observable
Markov Processes*, PhD thesis, Stanford University, 1971 (not read; unverified), to which Pineau,
Gordon and Thrun credit it. Derived here: the operator $H$ on every function of vectors that are not
normalised, and its agreement with the Bellman equation on normalised beliefs, their Eq. (3), on
positively homogeneous functions, observations of probability zero included; item 3 and the setting
of item 4, with their proofs. -/
theorem beliefBellman_alphaValue [DecidableEq O] (M : POMDP S A O ℝ) (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) :
    (∀ Γ : Finset (S → ℝ), Γ.Nonempty → (exactBackup M γ Γ).Nonempty ∧
      beliefBellman M γ (alphaValue Γ) = alphaValue (exactBackup M γ Γ)) ∧
    (∀ Γ : Finset (S → ℝ), Γ.Nonempty → ∀ n : ℕ,
      (beliefBellman M γ)^[n] (alphaValue Γ) = alphaValue ((exactBackup M γ)^[n] Γ)) ∧
    (∀ (Γ : Finset (S → ℝ)) (c : ℝ) (b : S → ℝ), 0 ≤ c →
      alphaValue Γ (c • b) = c * alphaValue Γ b) ∧
    ∀ (V W : (S → ℝ) → ℝ) (d : ℝ),
      (∀ (c : ℝ) (b : S → ℝ), 0 ≤ c → (∀ s, 0 ≤ b s) → V (c • b) = c * V b) →
      (∀ (c : ℝ) (b : S → ℝ), 0 ≤ c → (∀ s, 0 ≤ b s) → W (c • b) = c * W b) →
      (∀ b : S → ℝ, (∀ s, 0 ≤ b s) → ∑ s, b s = 1 → |V b - W b| ≤ d) →
      ∀ b : S → ℝ, (∀ s, 0 ≤ b s) → ∑ s, b s = 1 →
        |beliefBellman M γ V b - beliefBellman M γ W b| ≤ γ * d := by
  have h1 : ∀ Γ : Finset (S → ℝ), Γ.Nonempty → (exactBackup M γ Γ).Nonempty ∧
      beliefBellman M γ (alphaValue Γ) = alphaValue (exactBackup M γ Γ) := fun Γ hΓ =>
    ⟨exactBackup_nonempty M γ hΓ, funext fun b => beliefBellman_alphaValue_eq M hγ0 hΓ b⟩
  refine ⟨h1, fun Γ hΓ n => ?_, fun Γ c b hc => alphaValue_smul Γ b hc,
    fun V W d hV hW hd b hb0 hb1 => ?_⟩
  · have key : ∀ n, ((exactBackup M γ)^[n] Γ).Nonempty ∧
        (beliefBellman M γ)^[n] (alphaValue Γ) = alphaValue ((exactBackup M γ)^[n] Γ) := by
      intro n
      induction n with
      | zero => exact ⟨hΓ, rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2]
        exact h1 _ ih.1
    exact (key n).2
  · have hup := beliefBellman_le_add M hM hγ0 hV hW
      (fun b hb0 hb1 => (le_abs_self _).trans (hd b hb0 hb1)) hb0 hb1
    have hlo := beliefBellman_le_add M hM hγ0 hW hV
      (fun b hb0 hb1 => (le_abs_self _).trans ((abs_sub_comm (W b) (V b)).trans_le (hd b hb0 hb1)))
      hb0 hb1
    rw [abs_le]
    constructor <;> linarith

/-! ### Point-based value iteration -/

omit [Nonempty A] in
-- Backed-up vectors keep their entries in `[R₀ / (1 - γ), R₁ / (1 - γ)]`.
private theorem exactBackup_bounds [DecidableEq O] (M : POMDP S A O ℝ) (hM : M.Stochastic)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {R₀ R₁ : ℝ}
    (hR : ∀ s a, R₀ ≤ M.reward s a ∧ M.reward s a ≤ R₁) {Γ : Finset (S → ℝ)}
    (hΓ : ∀ α ∈ Γ, ∀ s, R₀ / (1 - γ) ≤ α s ∧ α s ≤ R₁ / (1 - γ)) :
    ∀ α ∈ exactBackup M γ Γ, ∀ s, R₀ / (1 - γ) ≤ α s ∧ α s ≤ R₁ / (1 - γ) := by
  intro α hα s
  obtain ⟨a, f, rfl⟩ := mem_exactBackup.1 hα
  have h1γ : 0 < 1 - γ := by linarith
  have hw : ∑ o, ∑ y, M.prob s a y * M.obs a y o = 1 := by
    rw [sum_comm]
    simp only [← mul_sum, hM.2.2, mul_one]
    exact hM.1.2 s a
  have hw0 : ∀ o y, 0 ≤ M.prob s a y * M.obs a y o := fun o y =>
    mul_nonneg (hM.1.1 s a y) (hM.2.1 a y o)
  have hconst : ∀ c : ℝ, ∑ o, ∑ y, M.prob s a y * M.obs a y o * c = c := fun c => by
    simp only [← sum_mul, hw, one_mul]
  have hlo : R₀ / (1 - γ) ≤ ∑ o, ∑ y, M.prob s a y * M.obs a y o * (f o : S → ℝ) y := by
    calc R₀ / (1 - γ) = ∑ o, ∑ y, M.prob s a y * M.obs a y o * (R₀ / (1 - γ)) := (hconst _).symm
      _ ≤ _ := sum_le_sum fun o _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hΓ _ (f o).2 y).1 (hw0 o y)
  have hhi : ∑ o, ∑ y, M.prob s a y * M.obs a y o * (f o : S → ℝ) y ≤ R₁ / (1 - γ) := by
    calc _ ≤ ∑ o, ∑ y, M.prob s a y * M.obs a y o * (R₁ / (1 - γ)) :=
          sum_le_sum fun o _ => sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hΓ _ (f o).2 y).2 (hw0 o y)
      _ = R₁ / (1 - γ) := hconst _
  have hL : R₀ + γ * (R₀ / (1 - γ)) = R₀ / (1 - γ) := by field_simp; ring
  have hU : R₁ + γ * (R₁ / (1 - γ)) = R₁ / (1 - γ) := by field_simp; ring
  have h3 := mul_le_mul_of_nonneg_left hlo hγ0
  have h4 := mul_le_mul_of_nonneg_left hhi hγ0
  have h5 := hR s a
  constructor <;> simp only <;> linarith

omit [Fintype A] [Nonempty A] [Fintype O] in
-- Keeping, for each point of `B`, a vector best at that point loses at most `(U - L) δ` at every
-- belief within `δ` of `B`, when all vectors have entries in `[L, U]`.
private theorem alphaValue_prune {Λ Γ' B : Finset (S → ℝ)} {L U δ : ℝ} (hΛ : Λ.Nonempty)
    (hsub : Γ' ⊆ Λ) (hbound : ∀ α ∈ Λ, ∀ s, L ≤ α s ∧ α s ≤ U) (hLU : L ≤ U)
    (hbest : ∀ b ∈ B, ∃ α ∈ Γ', ∀ β ∈ Λ, ∑ s, β s * b s ≤ ∑ s, α s * b s)
    {b' : S → ℝ} (hb' : ∃ b ∈ B, ∑ s, |b' s - b s| ≤ δ) :
    alphaValue Γ' b' ≤ alphaValue Λ b' ∧ alphaValue Λ b' ≤ alphaValue Γ' b' + (U - L) * δ := by
  obtain ⟨b, hbB, hbd⟩ := hb'
  obtain ⟨α, hαΓ', hαbest⟩ := hbest b hbB
  refine ⟨alphaValue_le ⟨α, hαΓ'⟩ fun β hβ => le_alphaValue (hsub hβ) b', ?_⟩
  obtain ⟨α', hα'Λ, he⟩ := exists_alphaValue_eq hΛ b'
  rw [he]
  have h1 := hαbest α' hα'Λ
  have h2 := le_alphaValue hαΓ' b'
  have hexp : ∑ s, α' s * b' s - ∑ s, α s * b' s =
      ∑ s, (α' s - α s) * (b' s - b s) + (∑ s, α' s * b s - ∑ s, α s * b s) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  have hcross : ∑ s, (α' s - α s) * (b' s - b s) ≤ (U - L) * δ := by
    calc ∑ s, (α' s - α s) * (b' s - b s) ≤ ∑ s, (U - L) * |b' s - b s| :=
          sum_le_sum fun s _ => by
            have ha' := hbound α' hα'Λ s
            have ha := hbound α (hsub hαΓ') s
            have hd : |α' s - α s| ≤ U - L := abs_le.2 ⟨by linarith, by linarith⟩
            calc (α' s - α s) * (b' s - b s) ≤ |(α' s - α s) * (b' s - b s)| := le_abs_self _
              _ = |α' s - α s| * |b' s - b s| := abs_mul _ _
              _ ≤ (U - L) * |b' s - b s| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      _ = (U - L) * ∑ s, |b' s - b s| := by rw [mul_sum]
      _ ≤ (U - L) * δ := mul_le_mul_of_nonneg_left hbd (by linarith)
  linarith

/-- **Point-based value iteration.** Let $S$, $\mathcal A$ and $O$ be finite sets of states, actions
and observations, $\mathcal A$ nonempty, with real rewards $r(s, a)$, transition probabilities
$p(y \mid s, a)$ and observation probabilities $q(o \mid a, y)$, the probability of observing $o$
when the action $a$ has led to the state $y$; both families are nonnegative and sum to one over $y$
and over $o$. A belief is a vector $b$ on the states with nonnegative entries summing to one. For an
action $a$, an observation $o$ and a vector $b$ on the states, let $\tau_{a,o} b$ be the vector
$y \mapsto q(o \mid a, y) \sum_s b(s)\, p(y \mid s, a)$: for a belief $b$ it is the belief after $a$
and $o$, not normalised, and its total mass is the probability of observing $o$ after $a$. For a
real function $V$ on vectors let
$(HV)(b) = \max_a \bigl( \sum_s b(s)\, r(s, a) + \gamma \sum_o V(\tau_{a,o} b) \bigr)$. For a finite
set $\Gamma$ of vectors let $V_\Gamma(b) = \max_{\alpha \in \Gamma} \sum_s \alpha(s) b(s)$ ($0$ when
$\Gamma$ is empty), and let its exact backup $\Gamma'$ be the set of the vectors
$s \mapsto r(s, a) + \gamma \sum_o \sum_y p(y \mid s, a)\, q(o \mid a, y)\, \alpha_o(y)$, for every
action $a$ and every choice of a vector $\alpha_o \in \Gamma$ for each observation $o$.

Let $0 \le \gamma < 1$, and let the rewards lie in $[R_0, R_1]$. Let $B$ be a finite set of vectors
and $\delta$ a real such that every belief $b'$ has a point $b \in B$ with
$\sum_s |b'(s) - b(s)| \le \delta$. Let $\Gamma_0, \Gamma_1, \dots$ be finite sets of vectors with
$\Gamma_0$ nonempty and every entry of every vector of $\Gamma_0$ in
$[R_0 / (1 - \gamma), R_1 / (1 - \gamma)]$, such that for every $n$, $\Gamma_{n+1}$ is a subset of
the exact backup $\Gamma_n'$ that contains, for every $b \in B$, a vector of $\Gamma_n'$ best at
$b$: $\sum_s \alpha(s) b(s) \ge \sum_s \beta(s) b(s)$ for every $\beta \in \Gamma_n'$. For
instance, $\Gamma_{n+1}$ keeps one best vector for each point of $B$. Then for every $n$ and every
belief $b$,
$0 \le (H^n V_{\Gamma_0})(b) - V_{\Gamma_n}(b) \le
(R_1 - R_0)\, \delta\, (1 - \gamma^n) / (1 - \gamma)^2$,
where $H^n V_{\Gamma_0}$ is exact value iteration from the same initial set.

Source: J. Pineau, G. Gordon and S. Thrun, *Point-based value iteration: An anytime algorithm for
POMDPs*, Proceedings of the 18th International Joint Conference on Artificial Intelligence (IJCAI
2003), 1025–1031, Section 3.3, Lemma 1 and Theorem 1. Their Theorem 1 bounds the error by $(R_1 -
R_0)\, \delta / (1 - \gamma)^2$, with $\delta$ the largest distance from a belief to $B$. Derived
here: the factor $1 - \gamma^n$, the lower bound $0$, the hypothesis on the entries of $\Gamma_0$,
which makes the bound on the entries that their Lemma 1 uses hold at every step, and the larger sets
$\Gamma_{n+1}$. -/
theorem alphaValue_pointBased_le [DecidableEq O] (M : POMDP S A O ℝ) (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {R₀ R₁ δ : ℝ}
    (hR : ∀ s a, R₀ ≤ M.reward s a ∧ M.reward s a ≤ R₁) {B : Finset (S → ℝ)}
    (hB : ∀ b' : S → ℝ, (∀ s, 0 ≤ b' s) → ∑ s, b' s = 1 → ∃ b ∈ B, ∑ s, |b' s - b s| ≤ δ)
    {Γ : ℕ → Finset (S → ℝ)} (hΓ0 : (Γ 0).Nonempty)
    (hΓ0R : ∀ α ∈ Γ 0, ∀ s, R₀ / (1 - γ) ≤ α s ∧ α s ≤ R₁ / (1 - γ))
    (hsub : ∀ n, Γ (n + 1) ⊆ exactBackup M γ (Γ n))
    (hbest : ∀ n, ∀ b ∈ B, ∃ α ∈ Γ (n + 1), ∀ β ∈ exactBackup M γ (Γ n),
      ∑ s, β s * b s ≤ ∑ s, α s * b s)
    (n : ℕ) (b : S → ℝ) (hb0 : ∀ s, 0 ≤ b s) (hb1 : ∑ s, b s = 1) :
    0 ≤ (beliefBellman M γ)^[n] (alphaValue (Γ 0)) b - alphaValue (Γ n) b ∧
      (beliefBellman M γ)^[n] (alphaValue (Γ 0)) b - alphaValue (Γ n) b ≤
        (R₁ - R₀) * δ * (1 - γ ^ n) / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := by linarith
  -- there is a state, and a point of `B`
  have hS : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hb1
  obtain ⟨s₀⟩ := hS
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀, hb₀B, -⟩ := hB b hb0 hb1
  have hLU : R₀ / (1 - γ) ≤ R₁ / (1 - γ) :=
    div_le_div_of_nonneg_right ((hR s₀ a₀).1.trans (hR s₀ a₀).2) h1γ.le
  -- every point-based set is nonempty, with entries in the reward interval divided by `1 - γ`
  have hinv : ∀ k, (Γ k).Nonempty ∧ ∀ α ∈ Γ k, ∀ s, R₀ / (1 - γ) ≤ α s ∧ α s ≤ R₁ / (1 - γ) := by
    intro k
    induction k with
    | zero => exact ⟨hΓ0, hΓ0R⟩
    | succ k ih =>
      obtain ⟨α, hα, -⟩ := hbest k b₀ hb₀B
      exact ⟨⟨α, hα⟩, fun α hα s =>
        exactBackup_bounds M hM hγ0 hγ1 hR ih.2 α (hsub k hα) s⟩
  have hhom : ∀ (Λ : Finset (S → ℝ)) (c : ℝ) (b : S → ℝ), 0 ≤ c → (∀ s, 0 ≤ b s) →
      alphaValue Λ (c • b) = c * alphaValue Λ b := fun Λ c b hc _ => alphaValue_smul Λ b hc
  have hX : ∀ k, ((exactBackup M γ)^[k] (Γ 0)).Nonempty := by
    intro k
    induction k with
    | zero => exact hΓ0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact exactBackup_nonempty M γ ih
  rw [(beliefBellman_alphaValue M hM hγ0).2.1 (Γ 0) hΓ0 n]
  set c : ℕ → ℝ := fun k => (R₁ - R₀) * δ * (1 - γ ^ k) / (1 - γ) ^ 2 with hc
  suffices H : ∀ k, ∀ b : S → ℝ, (∀ s, 0 ≤ b s) → ∑ s, b s = 1 →
      0 ≤ alphaValue ((exactBackup M γ)^[k] (Γ 0)) b - alphaValue (Γ k) b ∧
        alphaValue ((exactBackup M γ)^[k] (Γ 0)) b - alphaValue (Γ k) b ≤ c k from
    H n b hb0 hb1
  intro k
  induction k with
  | zero => intro b _ _; simp [c]
  | succ k ih =>
    intro b' hb0' hb1'
    rw [Function.iterate_succ_apply',
      ← beliefBellman_alphaValue_eq M hγ0 (hX k) b']
    have hHW := beliefBellman_alphaValue_eq M hγ0 (hinv k).1 b'
    have hup := beliefBellman_le_add M hM hγ0 (hhom ((exactBackup M γ)^[k] (Γ 0))) (hhom (Γ k))
      (d := c k)
      (fun b hb0 hb1 => (ih b hb0 hb1).2) hb0' hb1'
    have hlo := beliefBellman_le_add M hM hγ0 (hhom (Γ k)) (hhom ((exactBackup M γ)^[k] (Γ 0)))
      (d := 0)
      (fun b hb0 hb1 => by linarith [(ih b hb0 hb1).1]) hb0' hb1'
    have hpr := alphaValue_prune (exactBackup_nonempty M γ (hinv k).1) (hsub k)
      (exactBackup_bounds M hM hγ0 hγ1 hR (hinv k).2) hLU (hbest k) (hB b' hb0' hb1')
    rw [hHW] at hup hlo
    have hrec : γ * c k + (R₁ / (1 - γ) - R₀ / (1 - γ)) * δ = c (k + 1) := by
      simp only [c, pow_succ]
      field_simp
      ring
    rw [mul_zero, add_zero] at hlo
    constructor <;> linarith [hpr.1, hpr.2]

end Cslib.Algorithms.Lean.MarkovDecision
