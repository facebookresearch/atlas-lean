/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.BaumWelchForwardBackward
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring

/-!
# Single-sweep expected counts for Baum-Welch

Churbanov and Winters-Hilt (*Implementing EM and Viterbi algorithms for Hidden Markov Model in
linear memory*, BMC Bioinformatics 9 (2008) 224) compute the expected transition and emission
counts of Baum-Welch in one sweep along the observations, from the counts of the previous time
alone. This module does so for the hidden Markov models of `Sequence/HiddenMarkov.lean`.

Main definitions and results:

* `transPathSum`, `emitPathSum`: the weighted path sums `t_{i,j}(t, m)` and `e_i(γ, t, m)`, the
  path weight times the number of `i → j` transitions, or of emissions of `γ` from `i`, summed
  over the state paths ending in `m`; `transPathSum_succ`, `emitPathSum_succ`: their forward
  recurrences (Eqs. (3)–(6) and Theorem 1).
* `transCount_eq_sum_transPathSum`, `emitCount_eq_sum_emitPathSum`: the expected counts of
  `Sequence/BaumWelch.lean` are the path sums at the last time over the likelihood;
  `emStep_trans_eq`, `emStep_emit_eq`: the Baum-Welch step on one sequence normalizes the path
  sums.
* `scaledBackward`, `scaledTransBack`, `scaledEmitBack`: the scaled backward sweep (Figure 2, with
  the scaling factor that Appendix A derives and the corrected start of the emission counts);
  `scaledBackward_eq`, `inv_sum_backward_succ`, `sum_scaledTransBack`, `sum_scaledEmitBack`: its
  scaling relationships (Appendix A, Theorems 2–4); `emStep_trans_eq_scaled`,
  `emStep_emit_eq_scaled`, `emStep_init_eq_scaled`, `emStep_init_eq`: the Baum-Welch step from
  the scaled counts, initial weights included.
* `transSweepM`, `emitSweepM`: the single sweeps over a sparse topology in the cost monad
  `TimeM`, with their values (`transSweepM_ret`, `emitSweepM_ret`) and operation counts
  (`transSweepM_time`, `emitSweepM_time`, `transSweepM_time_le`, `emitSweepM_time_le`).
* `baumWelch_singleSweep`: **all of the above in one statement**.

Time is indexed from `0`: the observation `o_{t+1}` and the time `t + 1` of the source are `x t`
and `t` here. The backward-sweep quantities are indexed, like `backward`, by the number `k` of
steps after the time `t`, so the backward sweep over `x 0, …, x T` uses the indices with
`k + t = T`.

## Cost model

`transSweepM` and `emitSweepM` count real operations: each addition and each multiplication costs
one operation, while reading weights, observations and table entries, choosing the value of an
indicator, and filling the tables are free. A sum over the predecessors of a state is accumulated
from `0`, at one multiplication and one addition per term. These are counts of arithmetic
operations, not bit complexity or wall time; memory is not counted.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Sequence.BaumWelch

open Cslib.MachineLearning.Sequence.HiddenMarkov
open Cslib.MachineLearning.LatentVariable.ExpectationMaximization
open Cslib.Algorithms.Lean (TimeM)

variable {S O : Type*} [Fintype S] [DecidableEq S] [DecidableEq O]

/-! ## Weighted path sums and their forward recurrences -/

section PathSums

variable (h : HMM S O ℝ) (x : ℕ → O)

/-- **Transition-count path sums of a hidden Markov model.** Let $h$ be a hidden Markov model
with a finite set of states $S$ and real weights, and let $x_0, x_1, \dots$ be observations. For
states $i, j, m$ and $t \in \mathbb{N}$, the transition-count path sum is

$$t_{i,j}(t, m) = \sum_{z} p_t(z)\, n_{i,j}(z),$$

the sum running over the state paths $z = (z_0, \dots, z_t) \in S^{t+1}$ with $z_t = m$, where
$p_t(z)$ is the joint weight of $z$ and $x_0, \dots, x_t$ and $n_{i,j}(z)$ is the number of
$k < t$ with $z_k = i$ and $z_{k+1} = j$.

Source: Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Methods, the definition of
$t_{i,j}(t, m)$ before Eq. (3); the source's time $t + 1$ and observations $o_1, \dots, o_{t+1}$
are the time $t$ and $x_0, \dots, x_t$ here. -/
def transPathSum (i j : S) (t : ℕ) (m : S) : ℝ :=
  ∑ z : Fin (t + 1) → S, if z (Fin.last t) = m then pathProb h x t z * pTrans t z i j else 0

/-- **Emission-count path sums of a hidden Markov model.** Let $h$ be a hidden Markov model with
a finite set of states $S$ and real weights, and let $x_0, x_1, \dots$ be observations. For states
$i, m$, a symbol $\gamma$ and $t \in \mathbb{N}$, the emission-count path sum is

$$e_i(\gamma, t, m) = \sum_{z} p_t(z)\, c_{i,\gamma}(z),$$

the sum running over the state paths $z = (z_0, \dots, z_t) \in S^{t+1}$ with $z_t = m$, where
$p_t(z)$ is the joint weight of $z$ and $x_0, \dots, x_t$ and $c_{i,\gamma}(z)$ is the number of
$k \le t$ with $z_k = i$ and $x_k = \gamma$.

Source: Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Methods, the definition of
$e_i(\gamma, t, m)$ before Eq. (5); the source's time $t + 1$ and observations
$o_1, \dots, o_{t+1}$ are the time $t$ and $x_0, \dots, x_t$ here. -/
def emitPathSum (i : S) (γ : O) (t : ℕ) (m : S) : ℝ :=
  ∑ z : Fin (t + 1) → S, if z (Fin.last t) = m then pathProb h x t z * pEmit t x z i γ else 0

omit [Fintype S] [DecidableEq O] in
private theorem pTrans_snoc (t : ℕ) (z : Fin (t + 1) → S) (s i j : S) :
    pTrans (t + 1) (Fin.snoc z s : Fin (t + 2) → S) i j =
      pTrans t z i j + if z (Fin.last t) = i ∧ s = j then 1 else 0 := by
  rw [pTrans, pTrans, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]

omit [Fintype S] in
private theorem pEmit_snoc (t : ℕ) (z : Fin (t + 1) → S) (s i : S) (γ : O) :
    pEmit (t + 1) x (Fin.snoc z s : Fin (t + 2) → S) i γ =
      pEmit t x z i γ + (if i = s then 1 else 0) * (if γ = x (t + 1) then 1 else 0) := by
  rw [pEmit, pEmit, Fin.sum_univ_castSucc, ite_zero_mul_ite_zero, mul_one]
  congr 1
  · simp [Fin.snoc_castSucc]
  · rw [Fin.snoc_last, Fin.val_last]
    exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

omit [DecidableEq O] in
theorem transPathSum_zero (i j m : S) : transPathSum h x i j 0 m = 0 := by
  simp [transPathSum, pTrans]

omit [DecidableEq O] in
theorem transPathSum_succ (i j : S) (t : ℕ) (m : S) :
    transPathSum h x i j (t + 1) m =
      forward h x t i * h.trans i m * h.emit m (x (t + 1)) * (if m = j then 1 else 0) +
        ∑ n, transPathSum h x i j t n * h.trans n m * h.emit m (x (t + 1)) := by
  have hL : transPathSum h x i j (t + 1) m = ∑ z : Fin (t + 1) → S,
      pathProb h x t z * h.trans (z (Fin.last t)) m * h.emit m (x (t + 1)) *
        (pTrans t z i j + if z (Fin.last t) = i ∧ m = j then 1 else 0) := by
    rw [transPathSum, sum_snoc]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Fin.snoc_last, pathProb_snoc, pTrans_snoc]
    rw [Finset.sum_ite_eq']
    simp
  have hR : ∑ n, transPathSum h x i j t n * h.trans n m * h.emit m (x (t + 1)) =
      ∑ z : Fin (t + 1) → S, pathProb h x t z * pTrans t z i j * h.trans (z (Fin.last t)) m *
        h.emit m (x (t + 1)) := by
    simp only [transPathSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  have hF : forward h x t i * h.trans i m * h.emit m (x (t + 1)) * (if m = j then 1 else 0) =
      ∑ z : Fin (t + 1) → S, if z (Fin.last t) = i then
        pathProb h x t z * h.trans i m * h.emit m (x (t + 1)) * (if m = j then 1 else 0)
      else 0 := by
    rw [forward_eq]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [hL, hR, hF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z (Fin.last t) = i <;> by_cases hm : m = j <;> simp [hz, hm] <;> ring

theorem emitPathSum_zero (i : S) (γ : O) (m : S) :
    emitPathSum h x i γ 0 m =
      forward h x 0 m * (if i = m then 1 else 0) * (if γ = x 0 then 1 else 0) := by
  rw [emitPathSum, ← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply, uniqueElim_const, pathProb, pEmit, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, Fin.val_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    forward]
  rw [mul_assoc (h.init m * h.emit m (x 0)), ite_zero_mul_ite_zero, mul_one]
  congr 1
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

theorem emitPathSum_succ (i : S) (γ : O) (t : ℕ) (m : S) :
    emitPathSum h x i γ (t + 1) m =
      forward h x (t + 1) m * (if i = m then 1 else 0) * (if γ = x (t + 1) then 1 else 0) +
        ∑ n, emitPathSum h x i γ t n * h.trans n m * h.emit m (x (t + 1)) := by
  have hL : emitPathSum h x i γ (t + 1) m = ∑ z : Fin (t + 1) → S,
      pathProb h x t z * h.trans (z (Fin.last t)) m * h.emit m (x (t + 1)) *
        (pEmit t x z i γ + (if i = m then 1 else 0) * (if γ = x (t + 1) then 1 else 0)) := by
    rw [emitPathSum, sum_snoc]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Fin.snoc_last, pathProb_snoc, pEmit_snoc]
    rw [Finset.sum_ite_eq']
    simp
  have hR : ∑ n, emitPathSum h x i γ t n * h.trans n m * h.emit m (x (t + 1)) =
      ∑ z : Fin (t + 1) → S, pathProb h x t z * pEmit t x z i γ * h.trans (z (Fin.last t)) m *
        h.emit m (x (t + 1)) := by
    simp only [emitPathSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  have hF : forward h x (t + 1) m = ∑ z : Fin (t + 1) → S,
      pathProb h x t z * h.trans (z (Fin.last t)) m * h.emit m (x (t + 1)) := by
    rw [forward_eq, sum_snoc]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Fin.snoc_last, pathProb_snoc]
    rw [Finset.sum_ite_eq']
    simp
  rw [hL, hR, hF, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

omit [DecidableEq O] in
theorem sum_transPathSum (i j : S) (T : ℕ) :
    ∑ m, transPathSum h x i j T m = ∑ z : Fin (T + 1) → S, pathProb h x T z * pTrans T z i j := by
  simp only [transPathSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem sum_emitPathSum (i : S) (γ : O) (T : ℕ) :
    ∑ m, emitPathSum h x i γ T m = ∑ z : Fin (T + 1) → S, pathProb h x T z * pEmit T x z i γ := by
  simp only [emitPathSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq]
  simp

end PathSums

omit [DecidableEq O] in
theorem sum_transPathSum_eq_zero (h : HMM S O ℝ) (x : ℕ → O) (i j : S) (T : ℕ)
    (hij : h.trans i j = 0) : ∑ m, transPathSum h x i j T m = 0 := by
  rw [sum_transPathSum]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hc : pTrans T z i j = 0
  · rw [hc, mul_zero]
  · obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hk' : z k.castSucc = i ∧ z k.succ = j := by
      by_contra hn
      simp [hn] at hk
    rw [HiddenMarkov.pathProb_eq_prod,
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk'.1, hk'.2, hij])]
    ring

omit [DecidableEq O] in
private theorem sum_filter_sum_transPathSum (h : HMM S O ℝ) (x : ℕ → O) (i : S) (T : ℕ) :
    ∑ j' ∈ Finset.univ.filter (h.trans i · ≠ 0), ∑ m, transPathSum h x i j' T m =
      ∑ j', ∑ m, transPathSum h x i j' T m :=
  Finset.sum_filter_of_ne fun j' _ hne h0 => hne (sum_transPathSum_eq_zero h x i j' T h0)

/-! ## The Baum-Welch update from the path sums -/

section Update

variable [Fintype O]

omit [DecidableEq O] in
theorem transCount_eq_sum_transPathSum (T : ℕ) {N : ℕ} (xs : Fin N → ℕ → O)
    (h : ValidHMM S O) (i j : S) :
    transCount T xs h i j =
      ∑ n, (∑ m, transPathSum h.1 (xs n) i j T m) / likelihood h.1 (xs n) T := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sum_transPathSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [post, posterior, marginal_joint, joint]
  ring

theorem emitCount_eq_sum_emitPathSum (T : ℕ) {N : ℕ} (xs : Fin N → ℕ → O)
    (h : ValidHMM S O) (i : S) (γ : O) :
    emitCount T xs h i γ =
      ∑ n, (∑ m, emitPathSum h.1 (xs n) i γ T m) / likelihood h.1 (xs n) T := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sum_emitPathSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [post, posterior, marginal_joint, joint]
  ring

omit [DecidableEq S] [DecidableEq O] in
private theorem likelihood_pos_of_valid (h : ValidHMM S O) (x : ℕ → O) (T : ℕ) :
    0 < likelihood h.1 x T := by
  have := nonempty_of_valid h
  exact Finset.sum_pos (fun z _ => joint_pos T h x z) Finset.univ_nonempty

omit [DecidableEq S] [DecidableEq O] in
private theorem backward_pos_of_valid (h : ValidHMM S O) (x : ℕ → O) :
    ∀ k t s, 0 < backward h.1 x k t s
  | 0, _, _ => one_pos
  | k + 1, t, s => by
      have := nonempty_of_valid h
      exact Finset.sum_pos (fun s' _ => mul_pos (mul_pos (h.2.trans_pos _ _) (h.2.emit_pos _ _))
        (backward_pos_of_valid h x k (t + 1) s')) Finset.univ_nonempty

theorem emStep_trans_eq (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x)
    (h : ValidHMM S O) (i j : S) :
    (emStep T (fun _ => x) hx h).1.trans i j =
      (∑ m, transPathSum h.1 x i j T m) /
        ∑ j' ∈ Finset.univ.filter (h.1.trans i · ≠ 0), ∑ m, transPathSum h.1 x i j' T m := by
  have hL := (likelihood_pos_of_valid h x T).ne'
  rw [sum_filter_sum_transPathSum]
  change transCount T (fun _ => x) h i j / ∑ j', transCount T (fun _ => x) h i j' = _
  simp only [transCount_eq_sum_transPathSum, Fin.sum_univ_one]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hL]

theorem emStep_emit_eq (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x)
    (h : ValidHMM S O) (i : S) (γ : O) :
    (emStep T (fun _ => x) hx h).1.emit i γ =
      (∑ m, emitPathSum h.1 x i γ T m) / ∑ γ', ∑ m, emitPathSum h.1 x i γ' T m := by
  have hL := (likelihood_pos_of_valid h x T).ne'
  change emitCount T (fun _ => x) h i γ / ∑ γ', emitCount T (fun _ => x) h i γ' = _
  simp only [emitCount_eq_sum_emitPathSum, Fin.sum_univ_one]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hL]

theorem emStep_init_eq (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x)
    (h : ValidHMM S O) (i : S) :
    (emStep T (fun _ => x) hx h).1.init i =
      forward h.1 x 0 i * backward h.1 x T 0 i /
        ∑ i', forward h.1 x 0 i' * backward h.1 x T 0 i' := by
  change initCount T (fun _ => x) h i / ((1 : ℕ) : ℝ) = _
  rw [initCount_eq, Fin.sum_univ_one, Nat.cast_one, div_one]
  have := likelihood_eq_sum_forward_mul_backward h.1 x 0 T
  rw [zero_add] at this
  rw [this]

end Update

/-! ## The scaled backward sweep -/

section Backward

variable (h : HMM S O ℝ) (x : ℕ → O)

/-- **Scaled backward variables of a hidden Markov model.** Let $h$ be a hidden Markov model with
a finite set of states $S$, real transition weights $a(s, s')$ and real emission weights
$b(s, o)$, and let $x_0, x_1, \dots$ be observations. The scaled backward variables
$\tilde\beta_k(t, m)$, for $k, t \in \mathbb{N}$ and $m \in S$, are defined by recursion on $k$:
$\tilde\beta_0(t, m) = 1/|S|$ and

$$\tilde\beta_{k+1}(t, m) = d_k(t)\, \bar\beta_k(t, m),$$

where $\bar\beta_k(t, m) = \sum_{j \in S} a(m, j)\, b(j, x_{t+1})\, \tilde\beta_k(t + 1, j)$ and
$d_k(t) = 1/\sum_{i \in S} \bar\beta_k(t, i)$, a quotient by $0$ being read as $0$.

Source: Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Figure 2, lines 3, 12, 13
and 22, with $d_k(t) = 1/\sum_i \bar\beta_k(t, i)$ as the proof of Theorem 2 in Appendix A derives
it (Figure 2's line 13, like the first line of that proof, prints $\sum_i \beta_t(i)$); the
source's time $t + 1$ is the time $t$ here, and $k$ counts the steps after it. -/
noncomputable def scaledBackward : ℕ → ℕ → S → ℝ
  | 0, _, _ => (Fintype.card S : ℝ)⁻¹
  | k + 1, t, m =>
      (∑ i, ∑ j, h.trans i j * h.emit j (x (t + 1)) * scaledBackward k (t + 1) j)⁻¹ *
        ∑ j, h.trans m j * h.emit j (x (t + 1)) * scaledBackward k (t + 1) j

/-- **Scaled backward transition counts of a hidden Markov model.** Let $h$ be a hidden Markov
model with a finite set of states $S$, real transition weights $a(s, s')$ and real emission
weights $b(s, o)$, let $x_0, x_1, \dots$ be observations, and let $\tilde\beta_k(t, m)$ be the
scaled backward variables, with
$\bar\beta_k(t, m) = \sum_{j \in S} a(m, j)\, b(j, x_{t+1})\, \tilde\beta_k(t + 1, j)$ and
$d_k(t) = 1/\sum_{i \in S} \bar\beta_k(t, i)$, a quotient by $0$ being read as $0$. For states
$i, j$, the scaled backward transition counts $\tilde T_{i,j}(k, t, m)$, for $k, t \in \mathbb{N}$
and $m \in S$, are defined by recursion on $k$: $\tilde T_{i,j}(0, t, m) = 0$ and

$$\tilde T_{i,j}(k + 1, t, m) = d_k(t) \Bigl(\tilde\beta_k(t + 1, j)\, a(m, j)\, b(j, x_{t+1})\,
[i = m] + \sum_{n \in S} a(m, n)\, \tilde T_{i,j}(k, t + 1, n)\, b(n, x_{t+1})\Bigr),$$

where $[i = m]$ is $1$ if $i = m$ and $0$ otherwise.

Source: Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Figure 2, lines 5, 16 and
17, and Appendix A, Theorem 3, with $d_k(t)$ as the proof of Theorem 2 derives it (Figure 2's line
13 prints $\sum_i \beta_t(i)$ for $\sum_i \bar\beta_t(i)$); the source's time $t + 1$ is the time
$t$ here, and $k$ counts the steps after it. -/
noncomputable def scaledTransBack (i j : S) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | k + 1, t, m =>
      (∑ i', ∑ j', h.trans i' j' * h.emit j' (x (t + 1)) * scaledBackward h x k (t + 1) j')⁻¹ *
        (scaledBackward h x k (t + 1) j * h.trans m j * h.emit j (x (t + 1)) *
            (if i = m then 1 else 0) +
          ∑ n, h.trans m n * scaledTransBack i j k (t + 1) n * h.emit n (x (t + 1)))

/-- **Scaled backward emission counts of a hidden Markov model.** Let $h$ be a hidden Markov model
with a finite set of states $S$, real transition weights $a(s, s')$ and real emission weights
$b(s, o)$, let $x_0, x_1, \dots$ be observations, and let $\tilde\beta_k(t, m)$ be the scaled
backward variables, with
$\bar\beta_k(t, m) = \sum_{j \in S} a(m, j)\, b(j, x_{t+1})\, \tilde\beta_k(t + 1, j)$ and
$d_k(t) = 1/\sum_{i \in S} \bar\beta_k(t, i)$, a quotient by $0$ being read as $0$. For a state
$i$ and a symbol $\gamma$, the scaled backward emission counts $\tilde E_i(\gamma, k, t, m)$, for
$k, t \in \mathbb{N}$ and $m \in S$, are defined by recursion on $k$:
$\tilde E_i(\gamma, 0, t, m) = \tilde\beta_0(t, m)\, [i = m]\, [\gamma = x_t]$ and

$$\tilde E_i(\gamma, k + 1, t, m) = d_k(t) \Bigl(\sum_{n \in S} b(n, x_{t+1})\, a(m, n)\,
\tilde E_i(\gamma, k, t + 1, n) + \bar\beta_k(t, m)\, [i = m]\, [\gamma = x_t]\Bigr),$$

where $[P]$ is $1$ if $P$ holds and $0$ otherwise.

Source: Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Figure 2, lines 20 and 21,
and Appendix A, Theorem 4, with $\mathrm{SCORE}(o_t, \gamma) = [\gamma = o_t]$ for discrete
emissions (Table 4) and $d_k(t)$ as the proof of Theorem 2 derives it (Figure 2's line 13 prints
$\sum_i \beta_t(i)$ for $\sum_i \bar\beta_t(i)$). Figure 2's lines 7–8, which set the value at the
last time, are garbled; the value $\tilde\beta_0(t, m)\, [i = m]\, [\gamma = x_t]$ used here is
$D_T E_i(\gamma, T, m)$, for the source's $E_i(\gamma, t, m)$ defined before Figure 2, as Theorem
4's $\tilde E_i = D_t E_i$ gives at the last time. The source's time $t + 1$ is the time $t$ here,
and $k$ counts the steps after it. -/
noncomputable def scaledEmitBack (i : S) (γ : O) : ℕ → ℕ → S → ℝ
  | 0, t, m => scaledBackward h x 0 t m * (if i = m then 1 else 0) * (if γ = x t then 1 else 0)
  | k + 1, t, m =>
      (∑ i', ∑ j', h.trans i' j' * h.emit j' (x (t + 1)) * scaledBackward h x k (t + 1) j')⁻¹ *
        (∑ n, h.emit n (x (t + 1)) * h.trans m n * scaledEmitBack i γ k (t + 1) n +
          (∑ j', h.trans m j' * h.emit j' (x (t + 1)) * scaledBackward h x k (t + 1) j') *
            (if i = m then 1 else 0) * (if γ = x t then 1 else 0))

-- The unscaled backward counts: the same recursions with the backward variables and no scaling.
private def transBack (i j : S) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | k + 1, t, m =>
      backward h x k (t + 1) j * h.trans m j * h.emit j (x (t + 1)) * (if i = m then 1 else 0) +
        ∑ n, h.trans m n * transBack i j k (t + 1) n * h.emit n (x (t + 1))

private def emitBack (i : S) (γ : O) : ℕ → ℕ → S → ℝ
  | 0, t, _m => (if i = _m then 1 else 0) * (if γ = x t then 1 else 0)
  | k + 1, t, m =>
      ∑ n, h.emit n (x (t + 1)) * h.trans m n * emitBack i γ k (t + 1) n +
        backward h x (k + 1) t m * (if i = m then 1 else 0) * (if γ = x t then 1 else 0)

-- The part of `emitBack` that counts the emissions after the first time.
private def emitRest (i : S) (γ : O) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | k + 1, t, m => ∑ n, h.emit n (x (t + 1)) * h.trans m n * emitBack h x i γ k (t + 1) n

private theorem emitBack_eq_emitRest (i : S) (γ : O) : ∀ k t m,
    emitBack h x i γ k t m =
      emitRest h x i γ k t m + backward h x k t m * (if i = m then 1 else 0) *
        (if γ = x t then 1 else 0)
  | 0, t, m => by simp [emitBack, emitRest, backward]
  | k + 1, t, m => rfl

omit [DecidableEq O] in
private theorem transMix (i j : S) : ∀ k t,
    ∑ m, (transPathSum h x i j t m * backward h x k t m +
        forward h x t m * transBack h x i j k t m) =
      ∑ m, transPathSum h x i j (t + k) m
  | 0, t => by simp [backward, transBack]
  | k + 1, t => by
      rw [show t + (k + 1) = t + 1 + k by omega, ← transMix i j k (t + 1)]
      have p1 : ∑ m, transPathSum h x i j t m *
            ∑ n, h.trans m n * h.emit n (x (t + 1)) * backward h x k (t + 1) n =
          ∑ n, (∑ m, transPathSum h x i j t m * h.trans m n * h.emit n (x (t + 1))) *
            backward h x k (t + 1) n := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
      have p2 : ∑ m, forward h x t m * (backward h x k (t + 1) j * h.trans m j *
            h.emit j (x (t + 1)) * (if i = m then 1 else 0)) =
          ∑ n, forward h x t i * h.trans i n * h.emit n (x (t + 1)) * (if n = j then 1 else 0) *
            backward h x k (t + 1) n := by
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have p3 : ∑ m, forward h x t m *
            ∑ n, h.trans m n * transBack h x i j k (t + 1) n * h.emit n (x (t + 1)) =
          ∑ n, (∑ m, forward h x t m * h.trans m n) * h.emit n (x (t + 1)) *
            transBack h x i j k (t + 1) n := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
      calc ∑ m, (transPathSum h x i j t m * backward h x (k + 1) t m +
              forward h x t m * transBack h x i j (k + 1) t m)
          = ∑ m, transPathSum h x i j t m *
                ∑ n, h.trans m n * h.emit n (x (t + 1)) * backward h x k (t + 1) n +
              (∑ m, forward h x t m * (backward h x k (t + 1) j * h.trans m j *
                h.emit j (x (t + 1)) * (if i = m then 1 else 0)) +
              ∑ m, forward h x t m *
                ∑ n, h.trans m n * transBack h x i j k (t + 1) n * h.emit n (x (t + 1))) := by
            simp only [backward, transBack, mul_add, Finset.sum_add_distrib]
        _ = ∑ n, (forward h x t i * h.trans i n * h.emit n (x (t + 1)) * (if n = j then 1 else 0) +
                ∑ m, transPathSum h x i j t m * h.trans m n * h.emit n (x (t + 1))) *
                backward h x k (t + 1) n +
              ∑ n, (∑ m, forward h x t m * h.trans m n) * h.emit n (x (t + 1)) *
                transBack h x i j k (t + 1) n := by
            rw [p1, p2, p3, ← add_assoc, ← Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_congr rfl fun n _ => by ring
        _ = ∑ m, (transPathSum h x i j (t + 1) m * backward h x k (t + 1) m +
              forward h x (t + 1) m * transBack h x i j k (t + 1) m) := by
            simp only [transPathSum_succ, forward, Finset.sum_add_distrib]

private theorem emitMix (i : S) (γ : O) : ∀ k t,
    ∑ m, (emitPathSum h x i γ t m * backward h x k t m + forward h x t m * emitRest h x i γ k t m) =
      ∑ m, emitPathSum h x i γ (t + k) m
  | 0, t => by simp [backward, emitRest]
  | k + 1, t => by
      rw [show t + (k + 1) = t + 1 + k by omega, ← emitMix i γ k (t + 1)]
      have p1 : ∑ m, emitPathSum h x i γ t m *
            ∑ n, h.trans m n * h.emit n (x (t + 1)) * backward h x k (t + 1) n =
          ∑ n, (∑ m, emitPathSum h x i γ t m * h.trans m n * h.emit n (x (t + 1))) *
            backward h x k (t + 1) n := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
      have p2 : ∑ m, forward h x t m *
            ∑ n, h.emit n (x (t + 1)) * h.trans m n * emitBack h x i γ k (t + 1) n =
          ∑ n, (∑ m, forward h x t m * h.trans m n) * h.emit n (x (t + 1)) *
            (if i = n then 1 else 0) * (if γ = x (t + 1) then 1 else 0) *
              backward h x k (t + 1) n +
            ∑ n, (∑ m, forward h x t m * h.trans m n) * h.emit n (x (t + 1)) *
              emitRest h x i γ k (t + 1) n := by
        simp only [emitBack_eq_emitRest h x i γ k (t + 1), Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
      calc ∑ m, (emitPathSum h x i γ t m * backward h x (k + 1) t m +
              forward h x t m * emitRest h x i γ (k + 1) t m)
          = ∑ m, emitPathSum h x i γ t m *
                ∑ n, h.trans m n * h.emit n (x (t + 1)) * backward h x k (t + 1) n +
              ∑ m, forward h x t m *
                ∑ n, h.emit n (x (t + 1)) * h.trans m n * emitBack h x i γ k (t + 1) n := by
            simp only [backward, emitRest, Finset.sum_add_distrib]
        _ = ∑ n, ((∑ m, forward h x t m * h.trans m n) * h.emit n (x (t + 1)) *
                (if i = n then 1 else 0) * (if γ = x (t + 1) then 1 else 0) +
                ∑ m, emitPathSum h x i γ t m * h.trans m n * h.emit n (x (t + 1))) *
                backward h x k (t + 1) n +
              ∑ n, (∑ m, forward h x t m * h.trans m n) * h.emit n (x (t + 1)) *
                emitRest h x i γ k (t + 1) n := by
            rw [p1, p2, ← add_assoc]
            congr 1
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun n _ => by ring
        _ = ∑ m, (emitPathSum h x i γ (t + 1) m * backward h x k (t + 1) m +
              forward h x (t + 1) m * emitRest h x i γ k (t + 1) m) := by
            simp only [emitPathSum_succ, forward, Finset.sum_add_distrib]

omit [DecidableEq O] in
private theorem sum_transBack (i j : S) (T : ℕ) :
    ∑ m, transBack h x i j T 0 m * h.init m * h.emit m (x 0) =
      ∑ m, transPathSum h x i j T m := by
  have := transMix h x i j T 0
  rw [zero_add] at this
  rw [← this]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [transPathSum_zero]
  simp only [forward]
  ring

private theorem sum_emitBack (i : S) (γ : O) (T : ℕ) :
    ∑ m, emitBack h x i γ T 0 m * h.init m * h.emit m (x 0) =
      ∑ m, emitPathSum h x i γ T m := by
  have := emitMix h x i γ T 0
  rw [zero_add] at this
  rw [← this]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [emitBack_eq_emitRest, emitPathSum_zero]
  simp only [forward]
  ring

variable {h x} {T : ℕ}

omit [DecidableEq S] [DecidableEq O] in
theorem scaledBackward_eq (hβ : ∀ k t, k + t = T → ∑ i, backward h x k t i ≠ 0) :
    ∀ k t, k + t = T → ∀ m,
      scaledBackward h x k t m = (∑ i, backward h x k t i)⁻¹ * backward h x k t m
  | 0, t, _, m => by simp [scaledBackward, backward]
  | k + 1, t, hkt, m => by
      have hkt' : k + (t + 1) = T := by omega
      have hbar : ∀ m', ∑ j, h.trans m' j * h.emit j (x (t + 1)) * scaledBackward h x k (t + 1) j =
          (∑ i, backward h x k (t + 1) i)⁻¹ * backward h x (k + 1) t m' := by
        intro m'
        simp only [scaledBackward_eq hβ k (t + 1) hkt', backward, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [scaledBackward]
      simp only [hbar]
      rw [← Finset.mul_sum, mul_inv, inv_inv]
      calc (∑ i, backward h x k (t + 1) i) * (∑ i, backward h x (k + 1) t i)⁻¹ *
            ((∑ i, backward h x k (t + 1) i)⁻¹ * backward h x (k + 1) t m)
          = (∑ i, backward h x (k + 1) t i)⁻¹ * backward h x (k + 1) t m *
              ((∑ i, backward h x k (t + 1) i) * (∑ i, backward h x k (t + 1) i)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (hβ k (t + 1) hkt'), mul_one]

omit [DecidableEq S] [DecidableEq O] in
private theorem sum_trans_scaledBackward (hβ : ∀ k t, k + t = T → ∑ i, backward h x k t i ≠ 0)
    (k t : ℕ) (hkt : k + 1 + t = T) (m : S) :
    ∑ j, h.trans m j * h.emit j (x (t + 1)) * scaledBackward h x k (t + 1) j =
      (∑ i, backward h x k (t + 1) i)⁻¹ * backward h x (k + 1) t m := by
  simp only [scaledBackward_eq hβ k (t + 1) (by omega), backward, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq S] [DecidableEq O] in
theorem inv_sum_backward_succ (hβ : ∀ k t, k + t = T → ∑ i, backward h x k t i ≠ 0) (k t : ℕ)
    (hkt : k + 1 + t = T) :
    (∑ i, backward h x (k + 1) t i)⁻¹ =
      (∑ i, ∑ j, h.trans i j * h.emit j (x (t + 1)) * scaledBackward h x k (t + 1) j)⁻¹ *
        (∑ i, backward h x k (t + 1) i)⁻¹ := by
  simp only [sum_trans_scaledBackward hβ k t hkt]
  rw [← Finset.mul_sum, mul_inv, inv_inv]
  calc (∑ i, backward h x (k + 1) t i)⁻¹
      = (∑ i, backward h x (k + 1) t i)⁻¹ *
          ((∑ i, backward h x k (t + 1) i) * (∑ i, backward h x k (t + 1) i)⁻¹) := by
        rw [mul_inv_cancel₀ (hβ k (t + 1) (by omega)), mul_one]
    _ = _ := by ring

omit [DecidableEq O] in
private theorem scaledTransBack_eq (hβ : ∀ k t, k + t = T → ∑ i, backward h x k t i ≠ 0)
    (i j : S) : ∀ k t, k + t = T → ∀ m, scaledTransBack h x i j k t m =
      (∑ i', backward h x k t i')⁻¹ * transBack h x i j k t m
  | 0, t, _, m => by simp [scaledTransBack, transBack]
  | k + 1, t, hkt, m => by
      have hkt' : k + (t + 1) = T := by omega
      rw [scaledTransBack, transBack]
      simp only [sum_trans_scaledBackward hβ k t hkt]
      simp only [scaledTransBack_eq hβ i j k (t + 1) hkt', scaledBackward_eq hβ k (t + 1) hkt']
      have hs : ∑ n, h.trans m n * ((∑ i', backward h x k (t + 1) i')⁻¹ *
            transBack h x i j k (t + 1) n) * h.emit n (x (t + 1)) =
          (∑ i', backward h x k (t + 1) i')⁻¹ *
            ∑ n, h.trans m n * transBack h x i j k (t + 1) n * h.emit n (x (t + 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hs, ← Finset.mul_sum, mul_inv, inv_inv]
      have hc := mul_inv_cancel₀ (hβ k (t + 1) hkt')
      linear_combination ((∑ i', backward h x (k + 1) t i')⁻¹ *
        (backward h x k (t + 1) j * h.trans m j * h.emit j (x (t + 1)) * (if i = m then 1 else 0) +
          ∑ n, h.trans m n * transBack h x i j k (t + 1) n * h.emit n (x (t + 1)))) * hc

private theorem scaledEmitBack_eq (hβ : ∀ k t, k + t = T → ∑ i, backward h x k t i ≠ 0)
    (i : S) (γ : O) : ∀ k t, k + t = T → ∀ m, scaledEmitBack h x i γ k t m =
      (∑ i', backward h x k t i')⁻¹ * emitBack h x i γ k t m
  | 0, t, _, m => by simp [scaledEmitBack, emitBack, scaledBackward, backward]
  | k + 1, t, hkt, m => by
      have hkt' : k + (t + 1) = T := by omega
      rw [scaledEmitBack, emitBack]
      simp only [sum_trans_scaledBackward hβ k t hkt]
      simp only [scaledEmitBack_eq hβ i γ k (t + 1) hkt']
      have hs : ∑ n, h.emit n (x (t + 1)) * h.trans m n * ((∑ i', backward h x k (t + 1) i')⁻¹ *
            emitBack h x i γ k (t + 1) n) =
          (∑ i', backward h x k (t + 1) i')⁻¹ *
            ∑ n, h.emit n (x (t + 1)) * h.trans m n * emitBack h x i γ k (t + 1) n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hs, ← Finset.mul_sum, mul_inv, inv_inv]
      have hc := mul_inv_cancel₀ (hβ k (t + 1) hkt')
      linear_combination ((∑ i', backward h x (k + 1) t i')⁻¹ *
        (∑ n, h.emit n (x (t + 1)) * h.trans m n * emitBack h x i γ k (t + 1) n +
          backward h x (k + 1) t m * (if i = m then 1 else 0) * (if γ = x t then 1 else 0))) * hc

omit [DecidableEq O] in
theorem sum_scaledTransBack (hβ : ∀ k t, k + t = T → ∑ i, backward h x k t i ≠ 0) (i j : S) :
    ∑ m, scaledTransBack h x i j T 0 m * h.init m * h.emit m (x 0) =
      (∑ i', backward h x T 0 i')⁻¹ * ∑ m, transPathSum h x i j T m := by
  rw [← sum_transBack, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [scaledTransBack_eq hβ i j T 0 rfl]; ring

theorem sum_scaledEmitBack (hβ : ∀ k t, k + t = T → ∑ i, backward h x k t i ≠ 0) (i : S)
    (γ : O) :
    ∑ m, scaledEmitBack h x i γ T 0 m * h.init m * h.emit m (x 0) =
      (∑ i', backward h x T 0 i')⁻¹ * ∑ m, emitPathSum h x i γ T m := by
  rw [← sum_emitBack, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [scaledEmitBack_eq hβ i γ T 0 rfl]; ring

end Backward

section ScaledUpdate

variable [Fintype O]

omit [DecidableEq S] [DecidableEq O] in
private theorem sum_backward_ne_zero_of_valid (h : ValidHMM S O) (x : ℕ → O) (k t : ℕ) :
    ∑ i, backward h.1 x k t i ≠ 0 := by
  have := nonempty_of_valid h
  exact (Finset.sum_pos (fun i _ => backward_pos_of_valid h x k t i) Finset.univ_nonempty).ne'

theorem emStep_trans_eq_scaled (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x)
    (h : ValidHMM S O) (i j : S) :
    (emStep T (fun _ => x) hx h).1.trans i j =
      (∑ m, scaledTransBack h.1 x i j T 0 m * h.1.init m * h.1.emit m (x 0)) /
        ∑ j' ∈ Finset.univ.filter (h.1.trans i · ≠ 0),
          ∑ m, scaledTransBack h.1 x i j' T 0 m * h.1.init m * h.1.emit m (x 0) := by
  have hβ : ∀ k t, k + t = T → ∑ i, backward h.1 x k t i ≠ 0 :=
    fun k t _ => sum_backward_ne_zero_of_valid h x k t
  simp only [sum_scaledTransBack hβ]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (inv_ne_zero (hβ T 0 rfl)), emStep_trans_eq]

theorem emStep_emit_eq_scaled (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x)
    (h : ValidHMM S O) (i : S) (γ : O) :
    (emStep T (fun _ => x) hx h).1.emit i γ =
      (∑ m, scaledEmitBack h.1 x i γ T 0 m * h.1.init m * h.1.emit m (x 0)) /
        ∑ γ', ∑ m, scaledEmitBack h.1 x i γ' T 0 m * h.1.init m * h.1.emit m (x 0) := by
  have hβ : ∀ k t, k + t = T → ∑ i, backward h.1 x k t i ≠ 0 :=
    fun k t _ => sum_backward_ne_zero_of_valid h x k t
  simp only [sum_scaledEmitBack hβ]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (inv_ne_zero (hβ T 0 rfl)), emStep_emit_eq]

theorem emStep_init_eq_scaled (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x)
    (h : ValidHMM S O) (i : S) :
    (emStep T (fun _ => x) hx h).1.init i =
      forward h.1 x 0 i * scaledBackward h.1 x T 0 i /
        ∑ i', forward h.1 x 0 i' * scaledBackward h.1 x T 0 i' := by
  have hβ : ∀ k t, k + t = T → ∑ i, backward h.1 x k t i ≠ 0 :=
    fun k t _ => sum_backward_ne_zero_of_valid h x k t
  have e : ∀ i', forward h.1 x 0 i' * scaledBackward h.1 x T 0 i' =
      (∑ i'', backward h.1 x T 0 i'')⁻¹ * (forward h.1 x 0 i' * backward h.1 x T 0 i') := by
    intro i'
    rw [scaledBackward_eq hβ T 0 rfl]
    ring
  simp only [e]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (inv_ne_zero (hβ T 0 rfl)), emStep_init_eq]

end ScaledUpdate

/-! ## Operation counts of the single sweep -/

section Time

-- `TimeM.bind` with the two value types in different universes, where `do` notation needs one.
private theorem ret_timeBind {α β : Type*} (m : TimeM ℕ α) (f : α → TimeM ℕ β) :
    (TimeM.bind m f).ret = (f m.ret).ret := rfl

private theorem time_timeBind {α β : Type*} (m : TimeM ℕ α) (f : α → TimeM ℕ β) :
    (TimeM.bind m f).time = m.time + (f m.ret).time := rfl

-- Runs `f` at each key of the list `L`, in order, and records each result at its key, starting
-- from the table `g`; the cost is the total cost of the runs.
def tabulateM {κ β : Type*} [DecidableEq κ] (L : List κ) (f : κ → TimeM ℕ β) (g : κ → β) :
    TimeM ℕ (κ → β) :=
  L.foldlM (fun g k => TimeM.bind (f k) fun r => pure (Function.update g k r)) g

theorem tabulateM_time {κ β : Type*} [DecidableEq κ] (L : List κ) (f : κ → TimeM ℕ β)
    (g : κ → β) : (tabulateM L f g).time = (L.map fun k => (f k).time).sum := by
  induction L generalizing g with
  | nil => rfl
  | cons a l ih =>
    have := ih (Function.update g a (f a).ret)
    simp only [tabulateM] at this ⊢
    simp only [List.foldlM_cons, TimeM.time_bind, time_timeBind, ret_timeBind, TimeM.time_pure,
      TimeM.ret_pure, this, List.map_cons, List.sum_cons, add_zero]

theorem tabulateM_ret {κ β : Type*} [DecidableEq κ] (L : List κ) (hL : L.Nodup)
    (f : κ → TimeM ℕ β) (g : κ → β) (k : κ) :
    (tabulateM L f g).ret k = if k ∈ L then (f k).ret else g k := by
  induction L generalizing g with
  | nil => simp [tabulateM]
  | cons a l ih =>
    have hal := List.nodup_cons.1 hL
    have := ih hal.2 (Function.update g a (f a).ret)
    simp only [tabulateM] at this ⊢
    simp only [List.foldlM_cons, TimeM.ret_bind, ret_timeBind, TimeM.ret_pure, this]
    by_cases hk : k = a
    · subst hk
      simp [hal.1]
    · simp [hk]

-- Adds up `f` over the list `L`, at `2` operations per entry: the product that `f` computes and
-- the addition.
def sumM {κ : Type*} (L : List κ) (f : κ → ℝ) : TimeM ℕ ℝ :=
  L.foldlM (fun acc k => do
    TimeM.tick 2
    pure (acc + f k)) 0

private theorem foldlM_sumM {κ : Type*} (L : List κ) (f : κ → ℝ) (a : ℝ) :
    (L.foldlM (fun acc k => do
        TimeM.tick 2
        pure (acc + f k)) a : TimeM ℕ ℝ) = ⟨a + (L.map f).sum, 2 * L.length⟩ := by
  induction L generalizing a with
  | nil => ext <;> simp
  | cons b l ih =>
    rw [List.foldlM_cons]
    ext
    · simp only [TimeM.ret_bind, TimeM.ret_pure, ih, List.map_cons, List.sum_cons]
      ring
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih, List.length_cons]
      ring

theorem sumM_eq {κ : Type*} (L : List κ) (f : κ → ℝ) :
    sumM L f = ⟨(L.map f).sum, 2 * L.length⟩ := by
  rw [sumM, foldlM_sumM, zero_add]

variable (h : HMM S O ℝ) (x : ℕ → O)

-- One entry of the forward recurrence over a sparse topology: given the predecessor sets
-- `pred m`, the forward table `α` at time `t` and a state `m`, computes
-- `(∑ n ∈ pred m, α n * a n m) * b m (x (t + 1))`, at `2 |pred m| + 1` operations.
noncomputable def forwardCellM (pred : S → Finset S) (α : S → ℝ) (t : ℕ) (m : S) :
    TimeM ℕ ℝ := do
  let s ← sumM (pred m).toList fun n => α n * h.trans n m
  TimeM.tick 1
  pure (s * h.emit m (x (t + 1)))

-- One entry of the transition-count recurrence over a sparse topology, at `2 |pred m| + 5`
-- operations.
noncomputable def transCellM (pred : S → Finset S) (α τ : S → ℝ) (i j : S) (t : ℕ) (m : S) :
    TimeM ℕ ℝ := do
  let s ← sumM (pred m).toList fun n => τ n * h.trans n m
  TimeM.tick 5
  pure (α i * h.trans i m * h.emit m (x (t + 1)) * (if m = j then 1 else 0) +
    s * h.emit m (x (t + 1)))

-- One entry of the emission-count recurrence over a sparse topology, at `2 |pred m| + 4`
-- operations; `α` is the forward table at time `t + 1`.
noncomputable def emitCellM (pred : S → Finset S) (α τ : S → ℝ) (i : S) (γ : O) (t : ℕ)
    (m : S) : TimeM ℕ ℝ := do
  let s ← sumM (pred m).toList fun n => τ n * h.trans n m
  TimeM.tick 4
  pure (α m * (if i = m then 1 else 0) * (if γ = x (t + 1) then 1 else 0) +
    s * h.emit m (x (t + 1)))

/-- **Single-sweep transition-count program for a hidden Markov model.** Let $h$ be a hidden
Markov model with a finite set of states $S$ and real initial weights $\pi$, transition weights
$a$ and emission weights $b$, let $x_0, x_1, \dots$ be observations, let $\mathrm{pred}(m)$ be a
finite set of states for each state $m$, and let $P$ be a finite set of pairs of states. For
$T \in \mathbb{N}$, the program is the computation in the cost monad `TimeM` that builds tables
$\alpha_t(m)$ and $\tau_{i,j}(t, m)$, for $(i, j) \in P$, for $t = 0, \dots, T$, each time from
the tables of the time before:

* $\alpha_0(m) = \pi(m)\, b(m, x_0)$, at $1$ operation per state, and $\tau_{i,j}(0, m) = 0$, at
  no cost;
* $\alpha_{t+1}(m) = \bigl(\sum_{n \in \mathrm{pred}(m)} \alpha_t(n)\, a(n, m)\bigr)\,
  b(m, x_{t+1})$, at $2|\mathrm{pred}(m)| + 1$ operations;
* $\tau_{i,j}(t + 1, m) = \alpha_t(i)\, a(i, m)\, b(m, x_{t+1})\, [m = j] +
  \bigl(\sum_{n \in \mathrm{pred}(m)} \tau_{i,j}(t, n)\, a(n, m)\bigr)\, b(m, x_{t+1})$, at
  $2|\mathrm{pred}(m)| + 5$ operations, where $[m = j]$ is $1$ if $m = j$ and $0$ otherwise.

Each sum is accumulated from $0$ at one multiplication and one addition per term, every other
multiplication and addition costs one operation, and reading weights, observations and table
entries is free. The value is the pair of tables $\alpha_T$ and $\tau(T)$, the latter $0$ at the
pairs outside $P$.

Source: Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Methods, Eqs. (3)–(4) and
the forward procedure of Table 2, which the program evaluates; the source's time $t + 1$ is the
time $t$ here. -/
noncomputable def transSweepM (pred : S → Finset S) (P : Finset (S × S)) :
    ℕ → TimeM ℕ ((S → ℝ) × (S × S → S → ℝ))
  | 0 => do
      let α ← tabulateM (Finset.univ : Finset S).toList (fun m => do
        TimeM.tick 1
        pure (h.init m * h.emit m (x 0))) 0
      pure (α, 0)
  | t + 1 => do
      let p ← transSweepM pred P t
      let α ← tabulateM (Finset.univ : Finset S).toList (forwardCellM h x pred p.1 t) 0
      let τ ← tabulateM P.toList (fun q => tabulateM (Finset.univ : Finset S).toList
        (transCellM h x pred p.1 (p.2 q) q.1 q.2 t) 0) 0
      pure (α, τ)

/-- **Single-sweep emission-count program for a hidden Markov model.** Let $h$ be a hidden Markov
model with a finite set of states $S$ and real initial weights $\pi$, transition weights $a$ and
emission weights $b$, let $x_0, x_1, \dots$ be observations, let $\mathrm{pred}(m)$ be a finite
set of states for each state $m$, and let $P$ be a finite set of pairs $(i, \gamma)$ of a state
and a symbol. For $T \in \mathbb{N}$, the program is the computation in the cost monad `TimeM`
that builds tables $\alpha_t(m)$ and $\varepsilon_{i,\gamma}(t, m)$, for $(i, \gamma) \in P$, for
$t = 0, \dots, T$, each time from the tables of the time before:

* $\alpha_0(m) = \pi(m)\, b(m, x_0)$, at $1$ operation per state, and
  $\varepsilon_{i,\gamma}(0, m) = \alpha_0(m)\, [i = m]\, [\gamma = x_0]$, at $2$ operations per
  state and pair;
* $\alpha_{t+1}(m) = \bigl(\sum_{n \in \mathrm{pred}(m)} \alpha_t(n)\, a(n, m)\bigr)\,
  b(m, x_{t+1})$, at $2|\mathrm{pred}(m)| + 1$ operations;
* $\varepsilon_{i,\gamma}(t + 1, m) = \alpha_{t+1}(m)\, [i = m]\, [\gamma = x_{t+1}] +
  \bigl(\sum_{n \in \mathrm{pred}(m)} \varepsilon_{i,\gamma}(t, n)\, a(n, m)\bigr)\,
  b(m, x_{t+1})$, at $2|\mathrm{pred}(m)| + 4$ operations, where $[P]$ is $1$ if $P$ holds and
  $0$ otherwise.

Each sum is accumulated from $0$ at one multiplication and one addition per term, every other
multiplication and addition costs one operation, and reading weights, observations and table
entries is free. The value is the pair of tables $\alpha_T$ and $\varepsilon(T)$, the latter $0$
at the pairs outside $P$.

Source: Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Methods, Eqs. (5)–(6), with
the "=" of Eq. (6) read as "+", and the forward procedure of Table 2, which the program evaluates;
the source's time $t + 1$ is the time $t$ here. -/
noncomputable def emitSweepM (pred : S → Finset S) (P : Finset (S × O)) :
    ℕ → TimeM ℕ ((S → ℝ) × (S × O → S → ℝ))
  | 0 =>
      TimeM.bind (tabulateM (Finset.univ : Finset S).toList (fun m => do
          TimeM.tick 1
          pure (h.init m * h.emit m (x 0))) 0) fun α =>
      TimeM.bind (tabulateM P.toList (fun q => tabulateM (Finset.univ : Finset S).toList
          (fun m => do
            TimeM.tick 2
            pure (α m * (if q.1 = m then 1 else 0) * (if q.2 = x 0 then 1 else 0))) 0) 0)
        fun ε => pure (α, ε)
  | t + 1 =>
      TimeM.bind (emitSweepM pred P t) fun p =>
      TimeM.bind (tabulateM (Finset.univ : Finset S).toList (forwardCellM h x pred p.1 t) 0)
        fun α =>
      TimeM.bind (tabulateM P.toList (fun q => tabulateM (Finset.univ : Finset S).toList
          (emitCellM h x pred α (p.2 q) q.1 q.2 t) 0) 0)
        fun ε => pure (α, ε)

omit [DecidableEq S] [DecidableEq O] in
private theorem sum_pred_eq (pred : S → Finset S) (hpred : ∀ n m, h.trans n m ≠ 0 → n ∈ pred m)
    (v : S → ℝ) (m : S) :
    ((pred m).toList.map fun n => v n * h.trans n m).sum = ∑ n, v n * h.trans n m := by
  rw [Finset.sum_map_toList]
  refine Finset.sum_subset (Finset.subset_univ _) fun n _ hn => ?_
  have : h.trans n m = 0 := by
    by_contra hne
    exact hn (hpred n m hne)
  rw [this, mul_zero]

omit [DecidableEq S] [DecidableEq O] in
private theorem forwardCellM_ret (pred : S → Finset S)
    (hpred : ∀ n m, h.trans n m ≠ 0 → n ∈ pred m) (t : ℕ) (m : S) :
    (forwardCellM h x pred (forward h x t) t m).ret = forward h x (t + 1) m := by
  simp only [forwardCellM, TimeM.ret_bind, TimeM.ret_pure, sumM_eq, sum_pred_eq h pred hpred,
    forward]

omit [Fintype S] [DecidableEq S] [DecidableEq O] in
private theorem forwardCellM_time (pred : S → Finset S) (α : S → ℝ) (t : ℕ) (m : S) :
    (forwardCellM h x pred α t m).time = 2 * (pred m).card + 1 := by
  simp [forwardCellM, sumM_eq]

omit [DecidableEq O] in
theorem transSweepM_ret (pred : S → Finset S) (hpred : ∀ n m, h.trans n m ≠ 0 → n ∈ pred m)
    (P : Finset (S × S)) : ∀ t, (transSweepM h x pred P t).ret.1 = forward h x t ∧
      ∀ q ∈ P, (transSweepM h x pred P t).ret.2 q = transPathSum h x q.1 q.2 t
  | 0 => by
      refine ⟨funext fun m => ?_, fun q _ => funext fun m => ?_⟩
      · simp [transSweepM, tabulateM_ret _ (Finset.nodup_toList _), forward]
      · simp [transSweepM, transPathSum_zero]
  | t + 1 => by
      obtain ⟨h1, h2⟩ := transSweepM_ret pred hpred P t
      refine ⟨funext fun m => ?_, fun q hq => funext fun m => ?_⟩
      · simp only [transSweepM, TimeM.ret_bind, TimeM.ret_pure,
          tabulateM_ret _ (Finset.nodup_toList _), Finset.mem_toList, Finset.mem_univ, ite_true,
          h1, forwardCellM_ret h x pred hpred]
      · simp only [transSweepM, TimeM.ret_bind, TimeM.ret_pure,
          tabulateM_ret _ (Finset.nodup_toList _), Finset.mem_toList, Finset.mem_univ, ite_true,
          hq, h1, h2 q hq, transCellM, sumM_eq, sum_pred_eq h pred hpred, transPathSum_succ,
          Finset.sum_mul]

theorem emitSweepM_ret (pred : S → Finset S) (hpred : ∀ n m, h.trans n m ≠ 0 → n ∈ pred m)
    (P : Finset (S × O)) : ∀ t, (emitSweepM h x pred P t).ret.1 = forward h x t ∧
      ∀ q ∈ P, (emitSweepM h x pred P t).ret.2 q = emitPathSum h x q.1 q.2 t
  | 0 => by
      refine ⟨funext fun m => ?_, fun q hq => funext fun m => ?_⟩
      · simp [emitSweepM, ret_timeBind, tabulateM_ret _ (Finset.nodup_toList _), forward]
      · simp only [emitSweepM, ret_timeBind, TimeM.ret_bind, TimeM.ret_pure,
          tabulateM_ret _ (Finset.nodup_toList _), Finset.mem_toList, Finset.mem_univ, ite_true,
          hq, emitPathSum_zero, forward]
  | t + 1 => by
      obtain ⟨h1, h2⟩ := emitSweepM_ret pred hpred P t
      have hα : (tabulateM (Finset.univ : Finset S).toList
          (forwardCellM h x pred (emitSweepM h x pred P t).ret.1 t) 0).ret = forward h x (t + 1) :=
        funext fun m => by
          simp only [tabulateM_ret _ (Finset.nodup_toList _), Finset.mem_toList, Finset.mem_univ,
            ite_true, h1, forwardCellM_ret h x pred hpred]
      refine ⟨?_, fun q hq => funext fun m => ?_⟩
      · simp only [emitSweepM, ret_timeBind, TimeM.ret_pure, hα]
      · simp only [emitSweepM, ret_timeBind, TimeM.ret_bind, TimeM.ret_pure, hα,
          tabulateM_ret _ (Finset.nodup_toList _), Finset.mem_toList, Finset.mem_univ, ite_true,
          hq, h2 q hq, emitCellM, sumM_eq, sum_pred_eq h pred hpred, emitPathSum_succ,
          Finset.sum_mul]

omit [DecidableEq O] in
theorem transSweepM_time (pred : S → Finset S) (P : Finset (S × S)) : ∀ t,
    (transSweepM h x pred P t).time = Fintype.card S + t * (2 * ∑ m, (pred m).card +
      Fintype.card S + P.card * (2 * ∑ m, (pred m).card + 5 * Fintype.card S))
  | 0 => by
      simp [transSweepM, tabulateM_time, Finset.length_toList]
  | t + 1 => by
      have ih := transSweepM_time pred P t
      simp only [transSweepM, TimeM.time_bind, TimeM.time_pure, tabulateM_time, ih,
        forwardCellM_time, transCellM, sumM_eq, TimeM.time_tick, Finset.sum_map_toList,
        Finset.sum_const, Finset.length_toList, smul_eq_mul]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
      ring

theorem emitSweepM_time (pred : S → Finset S) (P : Finset (S × O)) : ∀ t,
    (emitSweepM h x pred P t).time = Fintype.card S + 2 * Fintype.card S * P.card +
      t * (2 * ∑ m, (pred m).card + Fintype.card S +
        P.card * (2 * ∑ m, (pred m).card + 4 * Fintype.card S))
  | 0 => by
      simp [emitSweepM, time_timeBind, tabulateM_time, Finset.length_toList]
      ring
  | t + 1 => by
      have ih := emitSweepM_time pred P t
      simp only [emitSweepM, time_timeBind, TimeM.time_bind, TimeM.time_pure, tabulateM_time, ih,
        forwardCellM_time, emitCellM, sumM_eq, TimeM.time_tick, Finset.sum_map_toList,
        Finset.sum_const, Finset.length_toList, smul_eq_mul]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
      ring

-- Double counting: the predecessor sets have total size at most `|S| Q_max` when every state is a
-- predecessor of at most `Q_max` states.
omit [DecidableEq O] in
private theorem sum_card_pred_le (pred : S → Finset S) (Qmax : ℕ)
    (hQ : ∀ n, (Finset.univ.filter fun m => n ∈ pred m).card ≤ Qmax) :
    ∑ m, (pred m).card ≤ Fintype.card S * Qmax := by
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Finset.univ)
    (t := Finset.univ) (r := fun n m => n ∈ pred m)
  have hbelow : ∀ m, Finset.univ.bipartiteBelow (fun n m => n ∈ pred m) m = pred m := fun m => by
    ext n
    simp [Finset.bipartiteBelow]
  simp only [hbelow] at hdc
  rw [← hdc]
  calc ∑ n, (Finset.univ.bipartiteAbove (fun n m => n ∈ pred m) n).card
      ≤ Finset.univ.card • Qmax := Finset.sum_le_card_nsmul _ _ _ fun n _ => hQ n
    _ = Fintype.card S * Qmax := by simp

-- The arithmetic behind both bounds: with `E ≤ N Q_max`, `1 ≤ Q` and `1 ≤ Q_max`, each of `N`, `E`,
-- `Q E` and `Q N` is at most `N Q Q_max`.
private theorem le_mul_mul_of_le {N E Q Qmax : ℕ} (hE : E ≤ N * Qmax) (hQ1 : 1 ≤ Qmax)
    (hP : 1 ≤ Q) : N ≤ N * Q * Qmax ∧ E ≤ N * Q * Qmax ∧ Q * E ≤ N * Q * Qmax ∧
      Q * N ≤ N * Q * Qmax := by
  refine ⟨?_, le_trans hE ?_, ?_, ?_⟩
  · calc N = N * 1 * 1 := by ring
      _ ≤ N * Q * Qmax := by gcongr
  · calc N * Qmax = N * 1 * Qmax := by ring
      _ ≤ N * Q * Qmax := by gcongr
  · calc Q * E ≤ Q * (N * Qmax) := by gcongr
      _ = N * Q * Qmax := by ring
  · calc Q * N = N * Q * 1 := by ring
      _ ≤ N * Q * Qmax := by gcongr

omit [DecidableEq O] in
theorem transSweepM_time_le (pred : S → Finset S) (P : Finset (S × S)) (T Qmax : ℕ)
    (hQ : ∀ n, (Finset.univ.filter fun m => n ∈ pred m).card ≤ Qmax) (hQ1 : 1 ≤ Qmax)
    (hP : 1 ≤ P.card) :
    (transSweepM h x pred P T).time ≤ 11 * (T + 1) * Fintype.card S * P.card * Qmax := by
  rw [transSweepM_time]
  have hE := sum_card_pred_le pred Qmax hQ
  set N := Fintype.card S
  set E := ∑ m, (pred m).card
  set Q := P.card
  obtain ⟨h1, h2, h3, h4⟩ := le_mul_mul_of_le hE hQ1 hP
  have hX : 2 * E + N + Q * (2 * E + 5 * N) ≤ 10 * (N * Q * Qmax) := by nlinarith
  calc N + T * (2 * E + N + Q * (2 * E + 5 * N)) ≤ N * Q * Qmax + T * (10 * (N * Q * Qmax)) := by
        gcongr
    _ ≤ 11 * (T + 1) * N * Q * Qmax := by nlinarith [Nat.zero_le (T * (N * Q * Qmax))]

theorem emitSweepM_time_le (pred : S → Finset S) (P : Finset (S × O)) (T Qmax : ℕ)
    (hQ : ∀ n, (Finset.univ.filter fun m => n ∈ pred m).card ≤ Qmax) (hQ1 : 1 ≤ Qmax)
    (hP : 1 ≤ P.card) :
    (emitSweepM h x pred P T).time ≤ 12 * (T + 1) * Fintype.card S * P.card * Qmax := by
  rw [emitSweepM_time]
  have hE := sum_card_pred_le pred Qmax hQ
  set N := Fintype.card S
  set E := ∑ m, (pred m).card
  set Q := P.card
  obtain ⟨h1, h2, h3, h4⟩ := le_mul_mul_of_le hE hQ1 hP
  have hX : 2 * E + N + Q * (2 * E + 4 * N) ≤ 9 * (N * Q * Qmax) := by nlinarith
  have hI : N + 2 * N * Q ≤ 3 * (N * Q * Qmax) := by nlinarith
  calc N + 2 * N * Q + T * (2 * E + N + Q * (2 * E + 4 * N))
      ≤ 3 * (N * Q * Qmax) + T * (9 * (N * Q * Qmax)) := by gcongr
    _ ≤ 12 * (T + 1) * N * Q * Qmax := by nlinarith [Nat.zero_le (T * (N * Q * Qmax))]

end Time

/-! ## The single-sweep theorem -/

/-- **Single-sweep expected-count recurrences for Baum-Welch.** Let $S$ be a finite set of states
and $O$ a finite set of symbols. Consider hidden Markov models on $S$ and $O$ with real initial
weights $\pi(s)$, transition weights $a(s, s')$ and emission weights $b(s, o)$, observations
$x_0, x_1, \dots$ in $O$, forward variables $\alpha_t(m)$ and backward variables $\beta_k(t, m)$
(the weight of $x_{t+1}, \dots, x_{t+k}$ given the state $m$ at time $t$). Write
$t_{i,j}(t, m)$ and $e_i(\gamma, t, m)$ for the transition- and emission-count path sums: over
the state paths $(z_0, \dots, z_t)$ with $z_t = m$, the sums of the joint weight of the path and
$x_0, \dots, x_t$ times the number of $k < t$ with $z_k = i$ and $z_{k+1} = j$, respectively of
$k \le t$ with $z_k = i$ and $x_k = \gamma$. For $T \in \mathbb{N}$ write
$t^{\mathrm{END}}_{i,j} = \sum_m t_{i,j}(T, m)$ and
$e^{\mathrm{END}}_i(\gamma) = \sum_m e_i(\gamma, T, m)$, $\mathrm{out}(i)$ for the set of states
$j$ with $a(i, j) \ne 0$, and $[P]$ for $1$ if $P$ holds and $0$ otherwise. Then:

1. For every model, all states $i, j, m$ and every $t \in \mathbb{N}$, $t_{i,j}(0, m) = 0$ and
   $t_{i,j}(t + 1, m) = \alpha_t(i)\, a(i, m)\, b(m, x_{t+1})\, [m = j] +
   \sum_n t_{i,j}(t, n)\, a(n, m)\, b(m, x_{t+1})$.
2. For every model, all states $i, m$, every symbol $\gamma$ and every $t \in \mathbb{N}$,
   $e_i(\gamma, 0, m) = \alpha_0(m)\, [i = m]\, [\gamma = x_0]$ and
   $e_i(\gamma, t + 1, m) = \alpha_{t+1}(m)\, [i = m]\, [\gamma = x_{t+1}] +
   \sum_n e_i(\gamma, t, n)\, a(n, m)\, b(m, x_{t+1})$.
3. Let $T \ge 1$, let every symbol occur among $x_0, \dots, x_T$, and let the model be valid
   (positive weights, each distribution summing to one). The Baum-Welch step on the one
   sequence $x$, with state paths $(z_0, \dots, z_T)$, has the transition weights
   $t^{\mathrm{END}}_{i,j} / \sum_{j' \in \mathrm{out}(i)} t^{\mathrm{END}}_{i,j'}$ and the
   emission weights $e^{\mathrm{END}}_i(\gamma) / \sum_{\gamma'} e^{\mathrm{END}}_i(\gamma')$.
4. Let $\mathrm{pred}(m)$ be a set of states for each state $m$, $N = |S|$ and
   $E_{\mathrm{pred}} = \sum_m |\mathrm{pred}(m)|$. For every model, every finite set $P$ of pairs
   of states and every $T$, the single-sweep transition program up to time $T$ (a computation in
   the cost monad `TimeM` that charges one operation for each real addition and multiplication)
   uses exactly $N + T\,(2E_{\mathrm{pred}} + N + |P|\,(2E_{\mathrm{pred}} + 5N))$ operations,
   at most
   $11\,(T + 1)\, N\, |P|\, Q_{\max}$ if $|P| \ge 1$ and every state lies in $\mathrm{pred}(m)$
   for at most $Q_{\max} \ge 1$ states $m$; if every $n$ with $a(n, m) \ne 0$ lies in
   $\mathrm{pred}(m)$, it returns $\alpha_T$ and, for each $(i, j) \in P$, $t_{i,j}(T, \cdot)$.
   For every finite set $P$ of pairs $(i, \gamma)$ of a state and a symbol (for instance all $D$
   symbols for each of $E$ states, $|P| = ED$), the single-sweep emission program uses exactly
   $N + 2N|P| + T\,(2E_{\mathrm{pred}} + N + |P|\,(2E_{\mathrm{pred}} + 4N))$ operations, at most
   $12\,(T + 1)\, N\, |P|\, Q_{\max}$ under the same bounds, and under the same condition it
   returns $\alpha_T$ and, for each $(i, \gamma) \in P$, $e_i(\gamma, T, \cdot)$.
5. For every model and every $T$ such that $\sum_i \beta_k(t, i) \ne 0$ whenever $k + t = T$,
   let $D_k(t) = 1/\sum_i \beta_k(t, i)$, and let $\tilde\beta$ be the scaled backward variables,
   with $d_k(t) = 1/\sum_i \sum_j a(i, j)\, b(j, x_{t+1})\, \tilde\beta_k(t + 1, j)$, and
   $\tilde T$ and $\tilde E$ the scaled backward transition and emission counts. Then
   $\tilde\beta_k(t, m) = D_k(t)\, \beta_k(t, m)$ whenever $k + t = T$,
   $D_{k+1}(t) = d_k(t)\, D_k(t + 1)$ whenever $k + 1 + t = T$, and the scaled counts are the
   true counts times $D_T(0)$:
   $\sum_m \tilde T_{i,j}(T, 0, m)\, \pi(m)\, b(m, x_0) = D_T(0)\, t^{\mathrm{END}}_{i,j}$ and
   $\sum_m \tilde E_i(\gamma, T, 0, m)\, \pi(m)\, b(m, x_0) = D_T(0)\, e^{\mathrm{END}}_i(\gamma)$.
6. Under the hypotheses of item 3, the Baum-Welch step has the same transition and emission
   weights as ratios of these scaled counts, normalized as in item 3, and its initial weight of
   $i$ is $\alpha_0(i)\, \tilde\beta_T(0, i) / \sum_{i'} \alpha_0(i')\, \tilde\beta_T(0, i')$,
   which equals $\alpha_0(i)\, \beta_T(0, i) / \sum_{i'} \alpha_0(i')\, \beta_T(0, i')$.

Time is indexed from $0$: the observation $o_{t+1}$ and the time $t + 1$ of the source are
$x_t$ and $t$ here.

Source: Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224: Methods, Eqs. (3)–(6) and
Theorem 1 (items 1 and 2), the estimates after Eqs. (4) and (6) (item 3) and the running times
$O(TNQQ_{\max})$ and $O(TNEDQ_{\max})$ stated there (item 4); Figure 2, Appendix A
(Theorems 2–4) and "Parameters update" (items 5 and 6). -/
theorem baumWelch_singleSweep [Fintype O] :
    (∀ (h : HMM S O ℝ) (x : ℕ → O) (i j m : S), transPathSum h x i j 0 m = 0) ∧
    (∀ (h : HMM S O ℝ) (x : ℕ → O) (i j : S) (t : ℕ) (m : S),
      transPathSum h x i j (t + 1) m =
        forward h x t i * h.trans i m * h.emit m (x (t + 1)) * (if m = j then 1 else 0) +
          ∑ n, transPathSum h x i j t n * h.trans n m * h.emit m (x (t + 1))) ∧
    (∀ (h : HMM S O ℝ) (x : ℕ → O) (i : S) (γ : O) (m : S),
      emitPathSum h x i γ 0 m =
        forward h x 0 m * (if i = m then 1 else 0) * (if γ = x 0 then 1 else 0)) ∧
    (∀ (h : HMM S O ℝ) (x : ℕ → O) (i : S) (γ : O) (t : ℕ) (m : S),
      emitPathSum h x i γ (t + 1) m =
        forward h x (t + 1) m * (if i = m then 1 else 0) * (if γ = x (t + 1) then 1 else 0) +
          ∑ n, emitPathSum h x i γ t n * h.trans n m * h.emit m (x (t + 1))) ∧
    (∀ (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x) (h : ValidHMM S O),
      (∀ i j, (emStep T (fun _ => x) hx h).1.trans i j =
        (∑ m, transPathSum h.1 x i j T m) /
          ∑ j' ∈ Finset.univ.filter (h.1.trans i · ≠ 0), ∑ m, transPathSum h.1 x i j' T m) ∧
      ∀ i γ, (emStep T (fun _ => x) hx h).1.emit i γ =
        (∑ m, emitPathSum h.1 x i γ T m) / ∑ γ', ∑ m, emitPathSum h.1 x i γ' T m) ∧
    (∀ (h : HMM S O ℝ) (x : ℕ → O) (pred : S → Finset S) (P : Finset (S × S)) (T : ℕ),
      ((∀ n m, h.trans n m ≠ 0 → n ∈ pred m) →
        (transSweepM h x pred P T).ret.1 = forward h x T ∧
          ∀ q ∈ P, (transSweepM h x pred P T).ret.2 q = transPathSum h x q.1 q.2 T) ∧
      (transSweepM h x pred P T).time = Fintype.card S + T * (2 * ∑ m, (pred m).card +
        Fintype.card S + P.card * (2 * ∑ m, (pred m).card + 5 * Fintype.card S)) ∧
      ∀ Qmax, (∀ n, (Finset.univ.filter fun m => n ∈ pred m).card ≤ Qmax) → 1 ≤ Qmax →
        1 ≤ P.card →
          (transSweepM h x pred P T).time ≤ 11 * (T + 1) * Fintype.card S * P.card * Qmax) ∧
    (∀ (h : HMM S O ℝ) (x : ℕ → O) (pred : S → Finset S) (P : Finset (S × O)) (T : ℕ),
      ((∀ n m, h.trans n m ≠ 0 → n ∈ pred m) →
        (emitSweepM h x pred P T).ret.1 = forward h x T ∧
          ∀ q ∈ P, (emitSweepM h x pred P T).ret.2 q = emitPathSum h x q.1 q.2 T) ∧
      (emitSweepM h x pred P T).time = Fintype.card S + 2 * Fintype.card S * P.card +
        T * (2 * ∑ m, (pred m).card + Fintype.card S +
          P.card * (2 * ∑ m, (pred m).card + 4 * Fintype.card S)) ∧
      ∀ Qmax, (∀ n, (Finset.univ.filter fun m => n ∈ pred m).card ≤ Qmax) → 1 ≤ Qmax →
        1 ≤ P.card →
          (emitSweepM h x pred P T).time ≤ 12 * (T + 1) * Fintype.card S * P.card * Qmax) ∧
    (∀ (h : HMM S O ℝ) (x : ℕ → O) (T : ℕ), (∀ k t, k + t = T → ∑ i, backward h x k t i ≠ 0) →
      (∀ k t, k + t = T → ∀ m,
        scaledBackward h x k t m = (∑ i, backward h x k t i)⁻¹ * backward h x k t m) ∧
      (∀ k t, k + 1 + t = T → (∑ i, backward h x (k + 1) t i)⁻¹ =
        (∑ i, ∑ j, h.trans i j * h.emit j (x (t + 1)) * scaledBackward h x k (t + 1) j)⁻¹ *
          (∑ i, backward h x k (t + 1) i)⁻¹) ∧
      (∀ i j, ∑ m, scaledTransBack h x i j T 0 m * h.init m * h.emit m (x 0) =
        (∑ i', backward h x T 0 i')⁻¹ * ∑ m, transPathSum h x i j T m) ∧
      ∀ i γ, ∑ m, scaledEmitBack h x i γ T 0 m * h.init m * h.emit m (x 0) =
        (∑ i', backward h x T 0 i')⁻¹ * ∑ m, emitPathSum h x i γ T m) ∧
    ∀ (T : ℕ) (x : ℕ → O) (hx : Rich T fun _ : Fin 1 => x) (h : ValidHMM S O),
      (∀ i j, (emStep T (fun _ => x) hx h).1.trans i j =
        (∑ m, scaledTransBack h.1 x i j T 0 m * h.1.init m * h.1.emit m (x 0)) /
          ∑ j' ∈ Finset.univ.filter (h.1.trans i · ≠ 0),
            ∑ m, scaledTransBack h.1 x i j' T 0 m * h.1.init m * h.1.emit m (x 0)) ∧
      (∀ i γ, (emStep T (fun _ => x) hx h).1.emit i γ =
        (∑ m, scaledEmitBack h.1 x i γ T 0 m * h.1.init m * h.1.emit m (x 0)) /
          ∑ γ', ∑ m, scaledEmitBack h.1 x i γ' T 0 m * h.1.init m * h.1.emit m (x 0)) ∧
      ∀ i, (emStep T (fun _ => x) hx h).1.init i =
          forward h.1 x 0 i * scaledBackward h.1 x T 0 i /
            ∑ i', forward h.1 x 0 i' * scaledBackward h.1 x T 0 i' ∧
        (emStep T (fun _ => x) hx h).1.init i =
          forward h.1 x 0 i * backward h.1 x T 0 i /
            ∑ i', forward h.1 x 0 i' * backward h.1 x T 0 i' :=
  ⟨transPathSum_zero, transPathSum_succ, emitPathSum_zero, emitPathSum_succ,
    fun T x hx h => ⟨emStep_trans_eq T x hx h, emStep_emit_eq T x hx h⟩,
    fun h x pred P T => ⟨fun hpred => transSweepM_ret h x pred hpred P T,
      transSweepM_time h x pred P T,
      fun Qmax hQ hQ1 hP => transSweepM_time_le h x pred P T Qmax hQ hQ1 hP⟩,
    fun h x pred P T => ⟨fun hpred => emitSweepM_ret h x pred hpred P T,
      emitSweepM_time h x pred P T,
      fun Qmax hQ hQ1 hP => emitSweepM_time_le h x pred P T Qmax hQ hQ1 hP⟩,
    fun _ _ _ hβ => ⟨scaledBackward_eq hβ, inv_sum_backward_succ hβ, sum_scaledTransBack hβ,
      sum_scaledEmitBack hβ⟩,
    fun T x hx h => ⟨emStep_trans_eq_scaled T x hx h, emStep_emit_eq_scaled T x hx h,
      fun i => ⟨emStep_init_eq_scaled T x hx h i, emStep_init_eq T x hx h i⟩⟩⟩

end Cslib.MachineLearning.Sequence.BaumWelch
