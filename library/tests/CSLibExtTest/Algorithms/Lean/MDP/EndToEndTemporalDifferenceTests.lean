/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.EndToEndTemporalDifference
import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for temporal differences with learned features and weights

* The value of a chain with one state, from the uniqueness of the solution of its Bellman equation.
* One state and one feature with numbers: the derivative of the value, the bound on the weight, the
  bound $4 e^{-3t}$ on the energy and the limit $6$.
* $\gamma = 0$: the flow does not increase the weighted squared error of a least-squares fit.
* Two states: stationary weights are in detailed balance, so the energy of the error with respect to
  the value of the Markov reward process does not increase.
* The conserved matrix in a direction $u$, for an arbitrary error signal.
* Zero features and zero weights: a flow that never moves, with a constant energy.
* Opposite feature and weight with one state: the value never comes close to $V^*$.
* An explicit flow without excess, $\varphi = w = 1 / \sqrt{2t + 1}$, with energy
  $1 / (2(2t + 1)^2)$.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.EndToEndTemporalDifference

open Cslib.Algorithms.Lean.MarkovDecision.EndToEndTD
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (mrpValue mrpValue_eq eq_mrpValue)
open Filter Topology Set

-- the identity matrix is reversible for every law
private theorem one_reversible {S : Type*} [DecidableEq S] (d : S → ℝ) :
    ∀ x y, d x * (1 : Matrix S S ℝ) x y = d y * (1 : Matrix S S ℝ) y x := by
  intro x y
  by_cases hxy : x = y
  · rw [hxy]
  · rw [Matrix.one_apply_ne hxy, Matrix.one_apply_ne (Ne.symm hxy), mul_zero, mul_zero]

/-- **The value of the chain with one state, reward $3$ and $\gamma = 1/2$ is $6$.** For one state
that the chain keeps with probability $1$, reward $3$ and discount $1/2$, the value of the Markov
reward process is $6$, the solution of $V = 3 + V / 2$, by `eq_mrpValue`. -/
theorem value_of_one_state :
    mrpValue (1 : Matrix Unit Unit ℝ) (Matrix.rowStochastic ℝ Unit).one_mem
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) (fun _ => 3) =
      fun _ => 6 :=
  (eq_mrpValue _ _ _ fun s => by simp; norm_num).symm

/-- **One state and one feature with numbers.** For one state with weight $1$ that the chain keeps
with probability $1$, reward $3$ and discount $1/2$, so that $V^* = 6$, take a temporal-difference
flow of a feature $\varphi$ and a weight $w$ with $\varphi(0) = 1$ and $w(0) = 2$; the flow is taken
as a hypothesis. The temporal-difference error at time $0$ is $3 + 1 - 2 = 2$, so by
`hasDerivWithinAt_value` the value has the derivative $4 \cdot 2 + 1 \cdot 2 = 10$ at $0$. With
$u = 1$ the excess is $c = 2^2 - 1^2 = 3$, so by `energy_le_exp_of_gap` $w(t)^2 \ge 3$ (item 1), the
energy, $4$ at time $0$, is at most $4 e^{-3t}$ (item 2), and $V(t) \to 6$ (item 3). -/
theorem one_state_with_numbers {Φ : ℝ → Matrix Unit Unit ℝ} {w : ℝ → Unit → ℝ}
    (h : IsJointFlow (fun t => tdError (fun _ => 1) 1 (fun _ => 3) (1 / 2)
      ((Φ t).mulVec (w t))) Φ w)
    (hΦ0 : Φ 0 () () = 1) (hw0 : w 0 () = 2) :
    HasDerivWithinAt (fun u => (Φ u).mulVec (w u) ()) 10 (Ici 0) 0 ∧
    (∀ t, 0 ≤ t → 3 ≤ w t () ^ 2) ∧
    (∀ t, 0 ≤ t → energy (fun _ => 1) 1 (1 / 2) ((Φ t).mulVec (w t) - fun _ => 6) ≤
      Real.exp (-(3 * t)) * 4) ∧
    Tendsto (fun t => (Φ t).mulVec (w t) ()) atTop (𝓝 6) := by
  have hV : ∀ s : Unit, (fun _ => (6 : ℝ)) s =
      (fun _ => (3 : ℝ)) s + 1 / 2 * ∑ s', (1 : Matrix Unit Unit ℝ) s s' * (fun _ => 6) s' := by
    intro s
    simp
    norm_num
  have hgap := energy_le_exp_of_gap (c := 3) (m := 1) (one_reversible _)
    (Matrix.rowStochastic ℝ Unit).one_mem (by norm_num) (by norm_num) zero_le_one
    (fun _ => le_rfl) hV h (fun _ => 1) (by simp) (by norm_num)
    (by simp [hΦ0, hw0]; norm_num)
  refine ⟨(hasDerivWithinAt_value h le_rfl ()).congr_deriv ?_, fun t ht => ?_,
    fun t ht => ?_, by simpa using hgap.2.2 (by norm_num) one_pos ()⟩
  · simp [tdError, Matrix.mulVec, dotProduct, hΦ0, hw0]
    norm_num
  · simpa using hgap.1 t ht
  · have h1 := hgap.2.1 t ht
    have h2 : energy (fun _ => 1) 1 (1 / 2) ((Φ 0).mulVec (w 0) - fun _ => 6) = 4 := by
      simp [energy, Matrix.mulVec, dotProduct, hΦ0, hw0]
      norm_num
    rw [h2, show 2 * 3 * (1 - 1 / 2) * 1 * t = 3 * t by ring] at h1
    exact h1

/-- **At $\gamma = 0$ the weighted squared error of a least-squares fit does not increase along any
temporal-difference flow of features and weights.** For finite sets of states and features, weights
$d$, rewards $r$, $\gamma = 0$ and the identity matrix as $P$, which is in detailed balance with
every weights, $V^* = r$ solves $V^* = r + \gamma P V^*$ and the energy of $V - r$ is $\frac12
\sum_s d(s) (V(s) - r(s))^2$. By `energy_antitone_of_reversible`, item 2, $\sum_s d(s) (V(t)(s) -
r(s))^2$ is nonincreasing on $[0, \infty)$ along every temporal-difference flow of features and
weights. -/
theorem least_squares_at_zero_discount {S K : Type*} [Fintype S] [Fintype K] [DecidableEq S]
    {d r : S → ℝ} {Φ : ℝ → Matrix S K ℝ} {w : ℝ → K → ℝ}
    (h : IsJointFlow (fun t => tdError d 1 r 0 ((Φ t).mulVec (w t))) Φ w) :
    AntitoneOn (fun t => ∑ s, d s * ((Φ t).mulVec (w t) s - r s) ^ 2) (Ici 0) := by
  have hanti := (energy_antitone_of_reversible (Vstar := r) (one_reversible d)
    (fun s => by simp) h).2
  intro a ha b hb hab
  have := hanti ha hb hab
  simp only [energy, zero_mul, sub_zero, Pi.sub_apply] at this
  have e : ∀ t, ∑ s, d s * ((Φ t).mulVec (w t) s - r s) ^ 2 =
      2 * (1 / 2 * ∑ s, d s * ((Φ t).mulVec (w t) s - r s) * ((Φ t).mulVec (w t) s - r s)) :=
    fun t => by rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]; exact
      Finset.sum_congr rfl fun s _ => by ring
  dsimp only
  rw [e b, e a]
  linarith

/-- **A chain on two states is in detailed balance with its stationary weights.** If $P$ is a
$2 \times 2$ matrix with nonnegative entries and rows that sum to $1$, and
$\sum_x d(x) P(x, y) = d(y)$ for every $y$, then $d(x) P(x, y) = d(y) P(y, x)$ for all $x$ and $y$.
-/
theorem two_states_reversible {d : Fin 2 → ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin 2)) (hd : ∀ y, ∑ x, d x * P x y = d y) :
    ∀ x y, d x * P x y = d y * P y x := by
  have h0 := Matrix.sum_row_of_mem_rowStochastic hP 0
  have h1 := hd 0
  simp only [Fin.sum_univ_two] at h0 h1
  intro x y
  fin_cases x <;> fin_cases y
  · rfl
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    linear_combination d 0 * h0 - h1
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    linear_combination h1 - d 0 * h0
  · rfl

/-- **On two states with stationary weights the energy of the error with respect to the value does
not increase along any temporal-difference flow of features and weights.** For a $2 \times 2$ matrix
$P$ with nonnegative entries and rows that sum to $1$, weights $d$ with $\sum_x d(x) P(x, y) = d(y)$
for every $y$, rewards $r$ and $0 \le \gamma < 1$, let $V^*$ be the value of the Markov reward
process, which solves its Bellman equation by `mrpValue_eq`. Along every temporal-difference flow of
features and weights the energy of $V - V^*$ is nonincreasing on $[0, \infty)$, by
`two_states_reversible` and `energy_antitone_of_reversible`, item 2. -/
theorem two_states_energy_antitone {d r : Fin 2 → ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ}
    {K : Type*} [Fintype K] (hP : P ∈ Matrix.rowStochastic ℝ (Fin 2))
    (hd : ∀ y, ∑ x, d x * P x y = d y) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {Φ : ℝ → Matrix (Fin 2) K ℝ} {w : ℝ → K → ℝ}
    (h : IsJointFlow (fun t => tdError d P r γ ((Φ t).mulVec (w t))) Φ w) :
    AntitoneOn (fun t => energy d P γ ((Φ t).mulVec (w t) - mrpValue P hP hγ0 hγ1 r)) (Ici 0) :=
  (energy_antitone_of_reversible (two_states_reversible hP hd)
    (fun s => mrpValue_eq hP hγ0 hγ1 r s) h).2

/-- **Item 3 of `gram_sub_outer_eq` with a vector $u$.** For one state, two features and an
arbitrary error signal, a joint flow of features and weights with $\Phi_{s0}(0) = 1$ and
$w_0(0) = 2$, taken as a hypothesis, has $w_0(t)^2 \ge 2^2 - 1^2 = 3$ for every $t \ge 0$: take
$u = (1, 0)$. -/
theorem gram_in_a_direction {δ : ℝ → Unit → ℝ} {Φ : ℝ → Matrix Unit (Fin 2) ℝ}
    {w : ℝ → Fin 2 → ℝ} (h : IsJointFlow δ Φ w) (hΦ0 : Φ 0 () 0 = 1) (hw0 : w 0 0 = 2)
    (t : ℝ) (ht : 0 ≤ t) : 3 ≤ w t 0 ^ 2 := by
  have := (gram_sub_outer_eq h ht).2.2 ![1, 0]
  simp [Fin.sum_univ_two, hΦ0, hw0] at this
  linarith

/-- **Zero features and zero weights form a temporal-difference flow, and every such flow from zero
keeps its energy.** For all finite sets of states and features and all $d$, $P$, $r$ and $\gamma$,
zero features and zero weights at all times form a temporal-difference flow of features and weights.
For one state with weight $1$ that the chain keeps with probability $1$, reward $1$ and discount
$1/2$, so that $V^* = 2$, every temporal-difference flow with $\Phi(0) = 0$ and $w(0) = 0$ has, by
`flow_stays_zero`, energy of $V(t) - V^*$ equal to $1$ for every $t \ge 0$. -/
theorem zero_start_stays {S K : Type*} [Fintype S] [Fintype K] {d r : S → ℝ}
    {P : Matrix S S ℝ} {γ : ℝ} :
    IsJointFlow (fun t => tdError d P r γ (((fun _ => 0) : ℝ → Matrix S K ℝ) t |>.mulVec
      ((fun _ => 0 : ℝ → K → ℝ) t))) (fun _ => 0 : ℝ → Matrix S K ℝ) (fun _ => 0) ∧
    ∀ {Φ : ℝ → Matrix Unit Unit ℝ} {w : ℝ → Unit → ℝ},
      IsJointFlow (fun t => tdError (fun _ => 1) 1 (fun _ => 1) (1 / 2)
        ((Φ t).mulVec (w t))) Φ w → Φ 0 = 0 → w 0 = 0 → ∀ t, 0 ≤ t →
      energy (fun _ => 1) 1 (1 / 2) ((Φ t).mulVec (w t) - fun _ => 2) = 1 := by
  refine ⟨fun t _ => ⟨fun j => ?_, fun s j => ?_⟩, fun h hΦ hw t ht => ?_⟩
  · simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  · simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  · obtain ⟨h1, h2⟩ := flow_stays_zero h hΦ hw t ht
    simp [energy, h1, h2]
    norm_num

/-- **`one_state_value_stays_nonpos` with numbers.** For one state with weight $1$ that the chain
keeps with probability $1$, reward $1$ and discount $1/2$, so that $V^* = 2$, a temporal-difference
flow with $\varphi(0) = 1$ and $w(0) = -1$, taken as a hypothesis, has $V(t) \le 0$ and
$|V(t) - 2| \ge 2$ for every $t \ge 0$ (items 2 and 3). The excess with $u = 1$ is
$(-1)^2 - 1^2 = 0$. -/
theorem opposite_start_one_state {Φ : ℝ → Matrix Unit Unit ℝ} {w : ℝ → Unit → ℝ}
    (h : IsJointFlow (fun t => tdError (fun _ => 1) 1 (fun _ => 1) (1 / 2)
      ((Φ t).mulVec (w t))) Φ w)
    (hΦ0 : Φ 0 () () = 1) (hw0 : w 0 () = -1) (t : ℝ) (ht : 0 ≤ t) :
    (Φ t).mulVec (w t) () ≤ 0 ∧ 2 ≤ |(Φ t).mulVec (w t) () - 2| := by
  obtain ⟨-, h1, h2⟩ := one_state_value_stays_nonpos h (by rw [hΦ0, hw0]; norm_num) t ht
  exact ⟨h1, h2 2 (by norm_num)⟩

/-- **An explicit temporal-difference flow of features and weights without excess.** For one state
with weight $1$, reward $0$, $\gamma = 0$ and the identity matrix as $P$, the curves
$\varphi(t) = w(t) = 1 / \sqrt{2t + 1}$ form a temporal-difference flow of features and weights, and
for every $t \ge 0$ the value is $V(t) = 1 / (2t + 1)$ and the energy of $V(t) - 0$ is
$1 / (2(2t + 1)^2)$. The excess with $u = 1$ is $w(0)^2 - \varphi(0)^2 = 0$. -/
theorem explicit_solution_without_gap :
    IsJointFlow (fun t => tdError (fun _ => 1) 1 (fun _ => 0) 0
        ((Matrix.of fun (_ _ : Unit) => (√(2 * t + 1))⁻¹).mulVec fun _ => (√(2 * t + 1))⁻¹))
      (fun u => Matrix.of fun (_ _ : Unit) => (√(2 * u + 1))⁻¹)
      (fun u _ => (√(2 * u + 1))⁻¹) ∧
    ∀ t, 0 ≤ t →
      (Matrix.of fun (_ _ : Unit) => (√(2 * t + 1))⁻¹).mulVec (fun _ => (√(2 * t + 1))⁻¹) () =
        1 / (2 * t + 1) ∧
      energy (fun _ => 1) 1 0 ((Matrix.of fun (_ _ : Unit) => (√(2 * t + 1))⁻¹).mulVec
        (fun _ => (√(2 * t + 1))⁻¹) - fun _ => 0) = 1 / (2 * (2 * t + 1) ^ 2) := by
  have hsq : ∀ t : ℝ, 0 ≤ t → (√(2 * t + 1))⁻¹ * (√(2 * t + 1))⁻¹ = 1 / (2 * t + 1) := by
    intro t ht
    rw [← mul_inv, Real.mul_self_sqrt (by linarith), one_div]
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun u => (√(2 * u + 1))⁻¹)
      (-(1 / (2 * t + 1)) * (√(2 * t + 1))⁻¹) (Ici 0) t := by
    intro t ht
    have hpos : 0 < 2 * t + 1 := by linarith
    have h1 : HasDerivAt (fun u => 2 * u + 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
    have h3 := HasDerivAt.inv (h1.sqrt hpos.ne') (Real.sqrt_pos.2 hpos).ne'
    refine h3.hasDerivWithinAt.congr_deriv ?_
    have hs := Real.sqrt_pos.2 hpos
    rw [Real.sq_sqrt hpos.le]
    field_simp
  refine ⟨fun t ht => ⟨fun j => ?_, fun s j => ?_⟩, fun t ht => ⟨?_, ?_⟩⟩
  · refine (hd t ht).congr_deriv ?_
    simp [tdError, Matrix.mulVec, dotProduct, hsq t ht]
    ring
  · refine (hd t ht).congr_deriv ?_
    simp [tdError, Matrix.mulVec, dotProduct, hsq t ht]
  · simp [Matrix.mulVec, dotProduct, hsq t ht]
  · have hpos : 0 < 2 * t + 1 := by linarith
    simp [energy, Matrix.mulVec, dotProduct, hsq t ht]
    field_simp

end CSLibExtTest.Algorithms.Lean.MDP.EndToEndTemporalDifference
