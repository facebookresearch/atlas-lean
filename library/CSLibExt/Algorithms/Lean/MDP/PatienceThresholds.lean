/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Geometry.Polytope.GaleEvenness

/-!
# When patience pays: exact discount thresholds

How patient must an agent be before the far-sighted choice is optimal, and how often can the best
choice change as the discount grows? In a decision process with one choice at the start between two
deterministic paths and a discount $0 \le \gamma < 1$, a deterministic stationary policy is optimal
exactly when it picks a path whose discounted value is at least that of the other path. Waiting $m$
steps for a reward of $1$ forever is optimal against a reward of $1$ now exactly when $\gamma^m +
\gamma \ge 1$; the threshold lies between $1 - (\ln m)/m$ and $1 - 1/m$ for $m \ge 4$. For every $k$
different numbers in $(0, 1)$ there are two paths whose better one changes exactly at these numbers,
with a tie at each.

* `step`: the moves of the process: from the start, action $b$ enters path $b$ at position $1$; on
  a path the position grows by $1$ up to $n + 1$, where it stays.
* `twoPaths`: the decision process with rewards $r_b(i)$ at the positions $i \le n$ of path $b$
  (and $r_b(0)$ at the start for action $b$) and reward $c_b$ forever at the end of path $b$.
* `pathValue`: the discounted value $\sum_{t \le n} \gamma^t r_b(t) + \gamma^{n+1} c_b/(1 - \gamma)$
  of path $b$.
* `twoPaths_stochastic`: the transition probabilities are nonnegative and sum to $1$.
* `optimal_iff`: for $0 \le \gamma < 1$, a deterministic stationary policy is optimal exactly when
  the path it picks at the start has a value at least that of the other path.
* `waitRewards`, `waitTails`: "now" (reward $1$, then $0$ forever) and "wait" (rewards $0$ for
  $n + 1$ steps, then $1$ forever).
* `wait_optimal_iff`: waiting is optimal exactly when $\gamma^{n+1} + \gamma \ge 1$, and taking the
  reward now exactly when $\gamma^{n+1} + \gamma \le 1$.
* `exists_threshold`: for $m \ge 1$ there is $g \in (0, 1)$ with $g^m + g = 1$, and
  $1 \le \gamma^m + \gamma$ exactly when $\gamma \ge g$, for $\gamma \ge 0$; moreover
  $g \ge 1 - (\ln m)/m$ for $m \ge 3$ and $g \le 1 - 1/m$ for $m \ge 4$.
* `prod_sub_pos_iff`: for $\gamma$ different from $\rho_1, \dots, \rho_k$, the product
  $\prod_i (\gamma - \rho_i)$ is positive exactly when an even number of the $\rho_i$ exceed
  $\gamma$; a corollary of the sign rule
  `MathlibExt.Geometry.Polytope.neg_one_pow_mul_prod_sub_pos`.
* `exists_switching`: for every $k$ real numbers $\rho_1, \dots, \rho_k$ there are rewards in
  $[0, 1]$ on two paths of $k + 1$ steps such that the first path is optimal exactly when
  $\prod_i (\gamma - \rho_i) \ge 0$ and the second exactly when $\prod_i (\gamma - \rho_i) \le 0$.

**Reading.** Waiting one step is worth it from $\gamma = 1/2$ on, and two steps from
$\gamma = (\sqrt5 - 1)/2$ on (tests); a wait of $m \ge 3$ steps needs a discount of at least
$1 - (\ln m)/m$. With $0 < \rho_1 < \dots < \rho_k < 1$, the better path changes at each $\rho_i$,
$k$ times, and both paths are optimal at each $\rho_i$.
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.PatienceThresholds

variable (n : ℕ)

/-- **The moves of the process with two paths.** The states are the start and the pairs
$(b, i)$ of a path $b$ and a position $i \in \{0, \dots, n + 1\}$. From the start, the action $b$
leads to $(b, 1)$; from $(b, i)$ every action leads to $(b, i + 1)$ if $i \le n$, and $(b, n + 1)$
stays where it is.

Source: introduced here as notation. -/
def step : Option (Bool × Fin (n + 2)) → Bool → Option (Bool × Fin (n + 2))
  | none, a => some (a, 1)
  | some (b, i), _ => some (b, if h : i.val ≤ n then ⟨i.val + 1, by omega⟩ else i)

/-- **The decision process with one choice between two paths.** For rewards $r_b(t)$ and end
rewards $c_b$, $b \in \{\text{false}, \text{true}\}$, the deterministic process with the moves
above: the action $b$ at the start gives $r_b(0)$; the state $(b, i)$ gives $r_b(i)$ if $i \le n$
and $c_b$ if $i = n + 1$, whatever the action. The transition probability is $1$ to the next state
and $0$ elsewhere.

Source: introduced here as notation. -/
noncomputable def twoPaths (r : Bool → ℕ → ℝ) (c : Bool → ℝ) :
    MDP (Option (Bool × Fin (n + 2))) Bool ℝ where
  reward s a := match s with
    | none => r a 0
    | some (b, i) => if i.val ≤ n then r b i else c b
  prob s a s' := if s' = step n s a then 1 else 0

/-- **Discounted value of a path.** For a discount $\gamma$, rewards $r_b(t)$ and an end reward
$c_b$, it is $\sum_{t \le n} \gamma^t r_b(t) + \gamma^{n+1} c_b/(1 - \gamma)$, with $x/0 = 0$ when
$\gamma = 1$.

Source: introduced here as notation. -/
noncomputable def pathValue (γ : ℝ) (r : Bool → ℕ → ℝ) (c : Bool → ℝ) (b : Bool) : ℝ :=
  ∑ t ∈ range (n + 1), γ ^ t * r b t + γ ^ (n + 1) * c b / (1 - γ)

/-- **The process with two paths is stochastic.** For all rewards and end rewards, the transition
probabilities of the process with one choice between two paths of $n + 1$ steps are nonnegative
and sum to $1$ over the next state.

Source: derived here, with its proof. -/
theorem twoPaths_stochastic (r : Bool → ℕ → ℝ) (c : Bool → ℝ) : (twoPaths n r c).Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [twoPaths]
    split_ifs <;> norm_num
  · simp [twoPaths]

/-! ### Values of the paths -/

variable {n}

-- One step of the process: the reward plus the discounted value of the next state.
private theorem qValue_twoPaths (r : Bool → ℕ → ℝ) (c : Bool → ℝ) (γ : ℝ)
    (V : Option (Bool × Fin (n + 2)) → ℝ) (s : Option (Bool × Fin (n + 2))) (a : Bool) :
    qValue (twoPaths n r c) γ V s a = (twoPaths n r c).reward s a + γ * V (step n s a) := by
  simp [qValue, twoPaths, ite_mul]

-- The value of path `b` from position `i`.
private noncomputable def posValue (γ : ℝ) (r : Bool → ℕ → ℝ) (c : Bool → ℝ) (b : Bool)
    (i : ℕ) : ℝ :=
  ∑ t ∈ Ico i (n + 1), γ ^ (t - i) * r b t + γ ^ (n + 1 - i) * c b / (1 - γ)

private theorem posValue_zero (γ : ℝ) (r : Bool → ℕ → ℝ) (c : Bool → ℝ) (b : Bool) :
    posValue (n := n) γ r c b 0 = pathValue n γ r c b := by
  simp only [posValue, pathValue, Nat.Ico_zero_eq_range, Nat.sub_zero]

private theorem posValue_step (γ : ℝ) (r : Bool → ℕ → ℝ) (c : Bool → ℝ) (b : Bool) {i : ℕ}
    (hi : i ≤ n) :
    posValue (n := n) γ r c b i = r b i + γ * posValue (n := n) γ r c b (i + 1) := by
  simp only [posValue]
  rw [sum_eq_sum_Ico_succ_bot (by omega : i < n + 1), Nat.sub_self, pow_zero, one_mul,
    mul_add, mul_sum, show n + 1 - i = n + 1 - (i + 1) + 1 by omega, pow_succ]
  have h : ∑ t ∈ Ico (i + 1) (n + 1), γ ^ (t - i) * r b t =
      ∑ t ∈ Ico (i + 1) (n + 1), γ * (γ ^ (t - (i + 1)) * r b t) := by
    refine sum_congr rfl fun t ht => ?_
    rw [mem_Ico] at ht
    rw [show t - i = t - (i + 1) + 1 by omega, pow_succ]
    ring
  rw [h]
  ring

private theorem posValue_last (γ : ℝ) (r : Bool → ℕ → ℝ) (c : Bool → ℝ) (b : Bool) :
    posValue (n := n) γ r c b (n + 1) = c b / (1 - γ) := by
  simp [posValue]

-- The value of a deterministic stationary policy.
private noncomputable def policyCand (γ : ℝ) (r : Bool → ℕ → ℝ) (c : Bool → ℝ)
    (σ : Option (Bool × Fin (n + 2)) → Bool) : Option (Bool × Fin (n + 2)) → ℝ
  | none => posValue (n := n) γ r c (σ none) 0
  | some (b, i) => posValue (n := n) γ r c b i

-- The optimal value.
private noncomputable def optimalCand (γ : ℝ) (r : Bool → ℕ → ℝ) (c : Bool → ℝ) :
    Option (Bool × Fin (n + 2)) → ℝ
  | none => univ.sup' univ_nonempty fun a => posValue (n := n) γ r c a 0
  | some (b, i) => posValue (n := n) γ r c b i

-- At every state, the reward plus the discounted next value does not depend on the action and is
-- the value of the path from that state.
private theorem path_step (r : Bool → ℕ → ℝ) (c : Bool → ℝ) {γ : ℝ} (hγ1 : γ < 1) (b : Bool)
    (i : Fin (n + 2)) (V : Option (Bool × Fin (n + 2)) → ℝ)
    (hV : ∀ (b' : Bool) (j : Fin (n + 2)), V (some (b', j)) = posValue (n := n) γ r c b' j)
    (a : Bool) :
    qValue (twoPaths n r c) γ V (some (b, i)) a = posValue (n := n) γ r c b i := by
  rw [qValue_twoPaths]
  simp only [twoPaths, step]
  by_cases hi : i.val ≤ n
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
    rw [hV, posValue_step γ r c b hi]
  · have hi' : i.val = n + 1 := by omega
    simp only [hi, ↓reduceIte, ↓reduceDIte]
    rw [hV, hi', posValue_last]
    have : (1 : ℝ) - γ ≠ 0 := by linarith
    field_simp
    ring

private theorem start_step (r : Bool → ℕ → ℝ) (c : Bool → ℝ) (γ : ℝ)
    (V : Option (Bool × Fin (n + 2)) → ℝ)
    (hV : ∀ (b' : Bool) (j : Fin (n + 2)), V (some (b', j)) = posValue (n := n) γ r c b' j)
    (a : Bool) :
    qValue (twoPaths n r c) γ V none a = posValue (n := n) γ r c a 0 := by
  rw [qValue_twoPaths]
  simp only [twoPaths, step]
  rw [hV, posValue_step γ r c a (Nat.zero_le n)]
  simp

variable (n)

/-- **For $0 \le \gamma < 1$, a deterministic stationary policy is optimal exactly when it picks a
path of largest discounted value.** Let $0 \le \gamma < 1$ and let $\sigma$ be a deterministic
stationary policy of the process with one choice at the start between two paths of $n + 1$ steps,
with rewards $r_b(t)$ and end rewards $c_b$. Its value equals the optimal value at every state
exactly when $V(\lnot\sigma(\text{start})) \le V(\sigma(\text{start}))$, where $V(b) = \sum_{t \le
n} \gamma^t r_b(t) + \gamma^{n+1} c_b/(1 - \gamma)$ is the discounted value of path $b$.

Source: derived here, with its proof. -/
theorem optimal_iff (r : Bool → ℕ → ℝ) (c : Bool → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : Option (Bool × Fin (n + 2)) → Bool) :
    policyValue (twoPaths n r c) γ (twoPaths_stochastic n r c) hγ0 hγ1 σ =
        optimalValue (twoPaths n r c) γ (twoPaths_stochastic n r c) hγ0 hγ1 ↔
      pathValue n γ r c (!σ none) ≤ pathValue n γ r c (σ none) := by
  have hP : policyCand (n := n) γ r c σ =
      policyValue (twoPaths n r c) γ (twoPaths_stochastic n r c) hγ0 hγ1 σ := by
    refine eq_policyValue_of_policyBellman_eq _ hγ0 hγ1 σ (funext fun s => ?_)
    rcases s with _ | ⟨b, i⟩
    · exact start_step r c γ _ (fun _ _ => rfl) (σ none)
    · exact path_step r c hγ1 b i _ (fun _ _ => rfl) _
  have hO : optimalCand (n := n) γ r c =
      optimalValue (twoPaths n r c) γ (twoPaths_stochastic n r c) hγ0 hγ1 := by
    refine eq_optimalValue_of_bellman_eq _ hγ0 hγ1 (funext fun s => ?_)
    rcases s with _ | ⟨b, i⟩
    · simp only [bellman]
      exact sup'_congr univ_nonempty rfl fun a _ => start_step r c γ _ (fun _ _ => rfl) a
    · simp only [bellman]
      rw [sup'_congr univ_nonempty rfl fun a _ => path_step r c hγ1 b i _ (fun _ _ => rfl) a,
        sup'_const]
      rfl
  rw [← hP, ← hO, ← posValue_zero, ← posValue_zero]
  constructor
  · intro h
    have h0 := congrFun h none
    simp only [policyCand, optimalCand] at h0
    rw [h0]
    exact le_sup' (fun a => posValue (n := n) γ r c a 0) (mem_univ _)
  · intro h
    funext s
    rcases s with _ | ⟨b, i⟩
    · simp only [policyCand, optimalCand]
      refine le_antisymm (le_sup' (fun a => posValue (n := n) γ r c a 0) (mem_univ _))
        (sup'_le _ _ fun a _ => ?_)
      cases ha : σ none <;> cases a <;> simp_all
    · rfl

/-- **Rewards of "now" and "wait".** On the path false ("now") the reward is $1$ at the start
and $0$ afterwards; on the path true ("wait") the rewards are $0$ along the path.

Source: introduced here as notation. -/
def waitRewards : Bool → ℕ → ℝ := fun b t => if b then 0 else if t = 0 then 1 else 0

/-- **End rewards of "now" and "wait".** The end reward is $1$ on the path true ("wait") and $0$
on the path false ("now").

Source: introduced here as notation. -/
def waitTails : Bool → ℝ := fun b => if b then 1 else 0

/-- **For $0 \le \gamma < 1$, a deterministic stationary policy that waits $n + 1$ steps for a
reward of $1$ forever, instead of taking a reward of $1$ now, is optimal exactly when
$\gamma^{n+1} + \gamma \ge 1$.** Let $0 \le \gamma < 1$ and consider the process with one choice at
the start between "now" (reward $1$, then $0$ forever) and "wait" (rewards $0$ for $n + 1$ steps,
then $1$ forever). For every deterministic stationary policy $\sigma$:

1. if $\sigma$ waits, it is optimal exactly when $1 \le \gamma^{n+1} + \gamma$;
2. if $\sigma$ takes the reward now, it is optimal exactly when $\gamma^{n+1} + \gamma \le 1$.

Source: derived here, with its proof. -/
theorem wait_optimal_iff {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : Option (Bool × Fin (n + 2)) → Bool) :
    (σ none = true →
      (policyValue (twoPaths n waitRewards waitTails) γ (twoPaths_stochastic n _ _) hγ0 hγ1 σ =
          optimalValue (twoPaths n waitRewards waitTails) γ (twoPaths_stochastic n _ _) hγ0 hγ1 ↔
        1 ≤ γ ^ (n + 1) + γ)) ∧
    (σ none = false →
      (policyValue (twoPaths n waitRewards waitTails) γ (twoPaths_stochastic n _ _) hγ0 hγ1 σ =
          optimalValue (twoPaths n waitRewards waitTails) γ (twoPaths_stochastic n _ _) hγ0 hγ1 ↔
        γ ^ (n + 1) + γ ≤ 1)) := by
  have hpos : (0 : ℝ) < 1 - γ := by linarith
  have hw : pathValue n γ waitRewards waitTails true = γ ^ (n + 1) / (1 - γ) := by
    simp [pathValue, waitRewards, waitTails]
  have hnow : pathValue n γ waitRewards waitTails false = 1 := by
    simp [pathValue, waitRewards, waitTails]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [optimal_iff, h, Bool.not_true, hw, hnow, le_div_iff₀ hpos]
    constructor <;> intro h' <;> linarith
  · rw [optimal_iff, h, Bool.not_false, hw, hnow, div_le_iff₀ hpos]
    constructor <;> intro h' <;> linarith

/-- **The threshold of patience for a wait of $m$ steps lies between $1 - (\ln m)/m$ and $1 - 1/m$
for $m \ge 4$.** For every $m \ge 1$ there is $g$ with:

1. $0 < g < 1$ and $g^m + g = 1$;
2. for every $\gamma \ge 0$, $1 \le \gamma^m + \gamma$ exactly when $g \le \gamma$;
3. $1 - (\ln m)/m \le g$ if $m \ge 3$;
4. $g \le 1 - 1/m$ if $m \ge 4$.

Source: derived here, with its proof. -/
theorem exists_threshold (m : ℕ) (hm : 1 ≤ m) :
    ∃ g : ℝ, 0 < g ∧ g < 1 ∧ g ^ m + g = 1 ∧
      (∀ γ : ℝ, 0 ≤ γ → (1 ≤ γ ^ m + γ ↔ g ≤ γ)) ∧
      (3 ≤ m → 1 - Real.log m / m ≤ g) ∧ (4 ≤ m → g ≤ 1 - 1 / m) := by
  have hm0 : m ≠ 0 := by omega
  have hmono : ∀ x y : ℝ, 0 ≤ x → x < y → x ^ m + x < y ^ m + y := fun x y hx hxy =>
    add_lt_add_of_le_of_lt (pow_le_pow_left₀ hx hxy.le m) hxy
  have hcont : ContinuousOn (fun γ : ℝ => γ ^ m + γ) (Set.Icc 0 1) :=
    ((continuous_pow m).add continuous_id).continuousOn
  obtain ⟨g, ⟨hg0, hg1⟩, hg⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont
    (show (1 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ m + 0) ((1 : ℝ) ^ m + 1) by
      simp only [zero_pow hm0, one_pow]
      constructor <;> norm_num)
  simp only at hg
  have hg0' : 0 < g := by
    rcases hg0.eq_or_lt with h | h
    · subst h
      simp [zero_pow hm0] at hg
    · exact h
  have hg1' : g < 1 := by
    rcases hg1.eq_or_lt with h | h
    · subst h
      norm_num at hg
    · exact h
  have hiff : ∀ γ : ℝ, 0 ≤ γ → (1 ≤ γ ^ m + γ ↔ g ≤ γ) := by
    intro γ hγ
    constructor
    · intro h
      by_contra h'
      push Not at h'
      linarith [hmono γ g hγ h']
    · intro h
      rcases h.eq_or_lt with h' | h'
      · rw [← h', hg]
      · linarith [hmono g γ hg0'.le h']
  refine ⟨g, hg0', hg1', hg, hiff, fun hm3 => ?_, fun hm4 => ?_⟩
  · -- `(1 - log m / m)^m ≤ 1/m < log m / m`.
    have hmpos : (0 : ℝ) < m := by positivity
    have hlog1 : 1 < Real.log m := by
      rw [Real.lt_log_iff_exp_lt hmpos]
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      linarith [Real.exp_one_lt_d9]
    have hlogm : Real.log m ≤ m := (Real.log_le_sub_one_of_pos hmpos).trans (by linarith)
    have hy0 : 0 ≤ 1 - Real.log m / m := by
      rw [sub_nonneg, div_le_one hmpos]
      exact hlogm
    by_contra h
    push Not at h
    have hle := (hiff _ hy0).2 h.le
    have hpow : (1 - Real.log m / m) ^ m ≤ 1 / m := by
      refine (Real.one_sub_div_pow_le_exp_neg hlogm).trans (le_of_eq ?_)
      rw [Real.exp_neg, Real.exp_log hmpos, one_div]
    have : 1 / (m : ℝ) < Real.log m / m := div_lt_div_of_pos_right hlog1 hmpos
    linarith
  · -- `(1 - 1/m)^m ≥ (1 - 1/m)/e ≥ 1/m` for `m ≥ 4`.
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have hj : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
    have hjpos : (0 : ℝ) < j := by linarith
    have hz : 1 - 1 / ((j + 1 : ℕ) : ℝ) = j / (j + 1) := by
      push_cast
      field_simp
      ring
    rw [hz]
    refine (hiff _ (by positivity)).1 ?_
    -- `(1 + 1/j)^j ≤ e`.
    have hexp : (1 + 1 / (j : ℝ)) ^ j ≤ Real.exp 1 := by
      have h1 : 1 + 1 / (j : ℝ) ≤ Real.exp (1 / j) := by
        linarith [Real.add_one_le_exp (1 / (j : ℝ))]
      calc (1 + 1 / (j : ℝ)) ^ j ≤ Real.exp (1 / j) ^ j :=
            pow_le_pow_left₀ (by positivity) h1 j
        _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul]
            congr 1
            field_simp
    have hq : (j : ℝ) / (j + 1) = 1 / (1 + 1 / j) := by
      field_simp
    have hpowj : 1 / 3 ≤ ((j : ℝ) / (j + 1)) ^ j := by
      rw [hq, div_pow, one_pow, one_div_le_one_div (by norm_num) (by positivity)]
      linarith [Real.exp_one_lt_d9]
    have hfrac : (j : ℝ) / (j + 1) = 1 - 1 / (j + 1) := by
      field_simp
      ring
    rw [pow_succ]
    have hz0 : (0 : ℝ) ≤ j / (j + 1) := by positivity
    have : 1 / ((j : ℝ) + 1) ≤ 1 / 3 * (j / (j + 1)) := by
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hpowj hz0]

/-- **A product of differences is positive exactly when an even number of the numbers exceed
$\gamma$.** For real numbers $\rho_1, \dots, \rho_k$ and a real number $\gamma$ different from
all of them, $\prod_i (\gamma - \rho_i) > 0$ exactly when the number of indices $i$ with
$\gamma < \rho_i$ is even.

Source: a corollary, for the set of all indices, of the sign rule of this library: if $\tau$
differs from every $t_i$, $i \in S$, then $\prod_{i \in S} (\tau - t_i)$ has the sign
$(-1)^m$, where $m$ is the number of $i \in S$ with $t_i > \tau$. Derived here: this form. -/
theorem prod_sub_pos_iff {k : ℕ} (ρ : Fin k → ℝ) {γ : ℝ} (hγ : ∀ i, γ ≠ ρ i) :
    0 < ∏ i, (γ - ρ i) ↔ Even (univ.filter fun i => γ < ρ i).card := by
  have h := MathlibExt.Geometry.Polytope.neg_one_pow_mul_prod_sub_pos univ ρ (τ := γ)
    fun i _ => (hγ i).symm
  rcases Nat.even_or_odd (univ.filter fun i => γ < ρ i).card with he | ho
  · rw [he.neg_one_pow, one_mul] at h
    exact ⟨fun _ => he, fun _ => h⟩
  · rw [ho.neg_one_pow, neg_one_mul, neg_pos] at h
    exact ⟨fun hp => absurd hp (not_lt.2 h.le), fun he => absurd ho (Nat.not_odd_iff_even.2 he)⟩

/-- **For every $k$ real numbers $\rho_i$ there are two paths with rewards in $[0, 1]$ such that,
for $0 \le \gamma < 1$, a deterministic stationary policy that picks the first is optimal exactly
when $\prod_i (\gamma - \rho_i) \ge 0$, and one that picks the second exactly when $\prod_i
(\gamma - \rho_i) \le 0$.** For every $k \in \mathbb{N}$ and real numbers $\rho_1, \dots, \rho_k$
there are rewards $r_b(t) \in [0, 1]$ on two paths of $k + 1$ steps with end rewards $0$ such that,
for every $0 \le \gamma < 1$ and every deterministic stationary policy $\sigma$ of the process with
one choice at the start between them:

1. if $\sigma$ picks the first path (true), it is optimal exactly when
   $0 \le \prod_i (\gamma - \rho_i)$;
2. if $\sigma$ picks the second path (false), it is optimal exactly when
   $\prod_i (\gamma - \rho_i) \le 0$.

Source: derived here, with its proof. -/
theorem exists_switching (k : ℕ) (ρ : Fin k → ℝ) :
    ∃ r : Bool → ℕ → ℝ, (∀ b t, 0 ≤ r b t ∧ r b t ≤ 1) ∧
      ∀ {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : Option (Bool × Fin (k + 2)) → Bool),
        (σ none = true →
          (policyValue (twoPaths k r fun _ => 0) γ (twoPaths_stochastic k _ _) hγ0 hγ1 σ =
              optimalValue (twoPaths k r fun _ => 0) γ (twoPaths_stochastic k _ _) hγ0 hγ1 ↔
            0 ≤ ∏ i, (γ - ρ i))) ∧
        (σ none = false →
          (policyValue (twoPaths k r fun _ => 0) γ (twoPaths_stochastic k _ _) hγ0 hγ1 σ =
              optimalValue (twoPaths k r fun _ => 0) γ (twoPaths_stochastic k _ _) hγ0 hγ1 ↔
            ∏ i, (γ - ρ i) ≤ 0)) := by
  classical
  set p : Polynomial ℝ := ∏ i, (Polynomial.X - Polynomial.C (ρ i)) with hp
  have hmonic : p.Monic := Polynomial.monic_prod_X_sub_C ρ univ
  have hdeg : p.natDegree = k := by
    rw [hp, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (ρ i)]
    simp
  have hlead : p.coeff k = 1 := by
    rw [← hdeg]
    exact hmonic.coeff_natDegree
  set M := (range (k + 1)).sup' nonempty_range_add_one fun t => |p.coeff t| with hM
  have hM1 : 1 ≤ M := by
    have := le_sup' (fun t => |p.coeff t|) (mem_range.2 (Nat.lt_succ_self k) : k ∈ range (k + 1))
    rw [hlead, abs_one] at this
    exact this
  have hMpos : 0 < M := by linarith
  have hcoeff : ∀ t, |p.coeff t| ≤ M := by
    intro t
    by_cases ht : t ≤ k
    · exact le_sup' (fun t => |p.coeff t|) (mem_range.2 (by omega))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
      linarith
  let r : Bool → ℕ → ℝ := fun b t =>
    if b then max (p.coeff t / M) 0 else max (-(p.coeff t / M)) 0
  have hr : ∀ b t, 0 ≤ r b t ∧ r b t ≤ 1 := by
    intro b t
    have h : |p.coeff t / M| ≤ 1 := by
      rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]
      exact hcoeff t
    have h' := abs_le.1 h
    cases b
    · exact ⟨le_max_right _ _, max_le (by linarith) zero_le_one⟩
    · exact ⟨le_max_right _ _, max_le h'.2 zero_le_one⟩
  refine ⟨r, hr, fun {γ} hγ0 hγ1 σ => ?_⟩
  have hdiff : pathValue k γ r (fun _ => 0) true - pathValue k γ r (fun _ => 0) false =
      (∏ i, (γ - ρ i)) / M := by
    have heval : Polynomial.eval γ p = ∏ i, (γ - ρ i) := by
      simp [hp, Polynomial.eval_prod]
    rw [← heval, Polynomial.eval_eq_sum_range' (by omega : p.natDegree < k + 1), sum_div]
    simp only [pathValue, mul_zero, zero_div, add_zero, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [r, ↓reduceIte, Bool.false_eq_true]
    rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
    ring
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [optimal_iff, h, Bool.not_true, ← sub_nonneg, hdiff, le_div_iff₀ hMpos, zero_mul]
  · rw [optimal_iff, h, Bool.not_false, ← sub_nonpos, hdiff, div_le_iff₀ hMpos, zero_mul]

end Cslib.Algorithms.Lean.MarkovDecision.PatienceThresholds
