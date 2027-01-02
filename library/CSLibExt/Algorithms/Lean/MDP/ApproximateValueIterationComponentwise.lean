/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanResidualBound
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius

/-!
# Componentwise bounds for approximate value iteration

For a stochastic finite discounted MDP, the loss of the policies greedy with respect to any
sequence of value estimates is bounded state by state, at every stage, by the inverse of
$I - \gamma P^{\pi_n}$ applied to a discounted combination of the absolute one-step errors and of
the initial error, transported by products of transition matrices; in the limit superior, by the
errors alone.

The proof follows the proof of Lemma 4.1 in [R. Munos, *Performance Bounds in Lp-norm for
Approximate Value Iteration* (§4.1)][munos2007lpavi], with the transition products indexed as in
the proof of Lemma 3 in [R. Munos and Cs. Szepesvári, *Finite-Time Bounds for Fitted Value
Iteration* (Appendix B.1)][munos2008fvi]: bounds on $V^* - V_{k+1}$ from above and from below in
terms of $V^* - V_k$ and $\varepsilon_k$, unrolled by induction; the loss $V^* - V^{\pi_n}$ as a
subsolution of the Markov reward process of $\pi_n$; and $(I - \gamma P^{\pi_n})^{-1}$ as the value
map of that process. The initial-error term tends to $0$, which gives the limit form.

## References

* [R. Munos, *Performance Bounds in Lp-norm for Approximate Value Iteration*][munos2007lpavi]
* [R. Munos and Cs. Szepesvári, *Finite-Time Bounds for Fitted Value Iteration*][munos2008fvi]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open Matrix Simplex Filter Topology
open MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusWanted (mulVec_mono)

variable {S A : Type*} [Fintype S] [DecidableEq S]

section Helpers

variable {M : MDP S A ℝ} {γ : ℝ}

omit [DecidableEq S] in
/-- The difference of two values of a policy's Bellman operator is `γ P^π` applied to the
difference of the arguments. -/
theorem policyBellman_sub_policyBellman (π : S → A) (V W : S → ℝ) :
    policyBellman M γ π V - policyBellman M γ π W = γ • (transitionMatrix M π *ᵥ (V - W)) := by
  funext s
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, policyBellman, qValue, mulVec,
    dotProduct, transitionMatrix, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  ring

omit [DecidableEq S] in
/-- For matrices `A`, `B` with nonnegative entries, `A u - B u ≤ (A + B) |u|`. -/
theorem sub_mulVec_le_add_mulVec_abs {A B : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) (u : S → ℝ) : A *ᵥ u - B *ᵥ u ≤ (A + B) *ᵥ |u| := by
  rw [add_mulVec, sub_eq_add_neg, ← mulVec_neg]
  exact add_le_add (mulVec_mono A hA _ _ (le_abs_self u)) (mulVec_mono B hB _ _ (neg_le_abs u))

/-- For a row-stochastic `R`, the entries of `R |u|` lie between `0` and `∑ i, |u i|`. -/
private theorem mulVec_abs_mem_Icc {R : Matrix S S ℝ} (hR : R ∈ rowStochastic ℝ S) (u : S → ℝ)
    (j : S) : 0 ≤ (R *ᵥ |u|) j ∧ (R *ᵥ |u|) j ≤ ∑ i, |u i| := by
  have hle : ∀ i, |u i| ≤ ∑ i', |u i'| := fun i =>
    Finset.single_le_sum (f := fun i' => |u i'|) (fun i' _ => abs_nonneg _) (Finset.mem_univ i)
  simp only [mulVec, dotProduct, Pi.abs_apply]
  refine ⟨Finset.sum_nonneg fun i _ =>
    mul_nonneg (nonneg_of_mem_rowStochastic hR) (abs_nonneg _), ?_⟩
  calc ∑ i, R j i * |u i| ≤ ∑ i, R j i * ∑ i', |u i'| :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hle i) (nonneg_of_mem_rowStochastic hR)
    _ = ∑ i', |u i'| := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hR j, one_mul]

/-- The product `Q (j + len - 1) * ⋯ * Q j` of a stretch of a sequence of matrices, the identity
when `len = 0`. -/
noncomputable def stageProd (Q : ℕ → Matrix S S ℝ) (j len : ℕ) : Matrix S S ℝ :=
  ((List.range' j len).reverse.map Q).prod

private theorem stageProd_zero (Q : ℕ → Matrix S S ℝ) (j : ℕ) : stageProd Q j 0 = 1 := by
  simp [stageProd]

private theorem stageProd_succ (Q : ℕ → Matrix S S ℝ) (j len : ℕ) :
    stageProd Q j (len + 1) = Q (j + len) * stageProd Q j len := by
  simp [stageProd, List.range'_concat]

/-- **The product of a stretch of a constant sequence of matrices is a power.** For a finite set
$S$, a real matrix $P$ indexed by $S \times S$ and integers $j, n \ge 0$, the product of the $n$
terms from the index $j$ on of the constant sequence $P, P, \dots$ is $P^n$, the identity matrix
when $n = 0$.

Source: derived here. -/
theorem stageProd_const (P : Matrix S S ℝ) (j len : ℕ) :
    stageProd (fun _ => P) j len = P ^ len := by
  induction len with
  | zero => rw [stageProd_zero, pow_zero]
  | succ len ih => rw [stageProd_succ, ih, pow_succ']

private theorem stageProd_mem {Q : ℕ → Matrix S S ℝ} (hQ : ∀ j, Q j ∈ rowStochastic ℝ S)
    (j len : ℕ) : stageProd Q j len ∈ rowStochastic ℝ S := by
  induction len with
  | zero => rw [stageProd_zero]; exact one_mem _
  | succ len ih => rw [stageProd_succ]; exact mul_mem (hQ _) ih

/-- The unrolled form of the recursion `x (n + 1) = γ • (Q n *ᵥ x n) + e n` from `x 0 = x0`. -/
noncomputable def unrolled (Q : ℕ → Matrix S S ℝ) (γ : ℝ) (e : ℕ → S → ℝ) (x0 : S → ℝ)
    (n : ℕ) : S → ℝ :=
  ∑ k ∈ Finset.range n, γ ^ (n - 1 - k) • (stageProd Q (k + 1) (n - 1 - k) *ᵥ e k) +
    γ ^ n • (stageProd Q 0 n *ᵥ x0)

/-- `γ • Q n` applied to the unrolled form, written out. -/
private noncomputable def shifted (Q : ℕ → Matrix S S ℝ) (γ : ℝ) (e : ℕ → S → ℝ) (x0 : S → ℝ)
    (n : ℕ) : S → ℝ :=
  ∑ k ∈ Finset.range n, γ ^ (n - k) • (stageProd Q (k + 1) (n - k) *ᵥ e k) +
    γ ^ (n + 1) • (stageProd Q 0 (n + 1) *ᵥ x0)

private theorem smul_mulVec_unrolled (Q : ℕ → Matrix S S ℝ) (γ : ℝ) (e : ℕ → S → ℝ)
    (x0 : S → ℝ) (n : ℕ) : γ • (Q n *ᵥ unrolled Q γ e x0 n) = shifted Q γ e x0 n := by
  simp only [unrolled, shifted, mulVec_add, mulVec_sum, smul_add, Finset.smul_sum, mulVec_smul,
    smul_smul, mulVec_mulVec]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hk)
    rw [show k + m + 1 - 1 - k = m by omega, show k + m + 1 - k = m + 1 by omega, stageProd_succ,
      show k + 1 + m = k + m + 1 by omega, pow_succ']
  · rw [stageProd_succ, zero_add, pow_succ']

private theorem unrolled_succ (Q : ℕ → Matrix S S ℝ) (γ : ℝ) (e : ℕ → S → ℝ) (x0 : S → ℝ)
    (n : ℕ) : unrolled Q γ e x0 (n + 1) = shifted Q γ e x0 n + e n := by
  simp only [unrolled, shifted, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    one_smul, stageProd_zero, one_mulVec]
  abel

/-- **A recursive upper bound with nonnegative matrices is at most its unrolled form.** Let $S$ be a
finite set, $Q_0, Q_1, \dots$ real matrices indexed by $S \times S$ with nonnegative entries,
$\gamma \ge 0$, and $x_0, x_1, \dots$ and $e_0, e_1, \dots$ vectors in $\mathbb{R}^S$ with $x_{k+1}
\le \gamma Q_k x_k + e_k$ entry by entry for every $k$. Then for every $n \ge 0$, entry by entry,
$$x_n \le \gamma^n Q_{n-1} \cdots Q_0\, x_0 + \sum_{i < n} \gamma^{n-1-i} Q_{n-1} \cdots Q_{i+1}\,
e_i,$$ an empty product being the identity matrix.

Source: derived here. -/
theorem le_unrolled {Q : ℕ → Matrix S S ℝ} (hQ : ∀ j a b, 0 ≤ Q j a b) (hγ0 : 0 ≤ γ)
    (x e : ℕ → S → ℝ) (h : ∀ n, x (n + 1) ≤ γ • (Q n *ᵥ x n) + e n) (n : ℕ) :
    x n ≤ unrolled Q γ e (x 0) n := by
  induction n with
  | zero => simp [unrolled, stageProd_zero]
  | succ n ih =>
    rw [unrolled_succ, ← smul_mulVec_unrolled]
    exact (h n).trans (add_le_add
      (smul_le_smul_of_nonneg_left (mulVec_mono _ (hQ n) _ _ ih) hγ0) le_rfl)

private theorem unrolled_le {Q : ℕ → Matrix S S ℝ} (hQ : ∀ j a b, 0 ≤ Q j a b) (hγ0 : 0 ≤ γ)
    (x e : ℕ → S → ℝ) (h : ∀ n, γ • (Q n *ᵥ x n) + e n ≤ x (n + 1)) (n : ℕ) :
    unrolled Q γ e (x 0) n ≤ x n := by
  induction n with
  | zero => simp [unrolled, stageProd_zero]
  | succ n ih =>
    rw [unrolled_succ, ← smul_mulVec_unrolled]
    exact (add_le_add
      (smul_le_smul_of_nonneg_left (mulVec_mono _ (hQ n) _ _ ih) hγ0) le_rfl).trans (h n)

private theorem shifted_sub_shifted_le {QA QB : ℕ → Matrix S S ℝ}
    (hA : ∀ j, QA j ∈ rowStochastic ℝ S) (hB : ∀ j, QB j ∈ rowStochastic ℝ S) (hγ0 : 0 ≤ γ)
    (e : ℕ → S → ℝ) (x0 : S → ℝ) (n : ℕ) :
    shifted QA γ e x0 n - shifted QB γ e x0 n ≤
      ∑ k ∈ Finset.range n, γ ^ (n - k) •
          ((stageProd QA (k + 1) (n - k) + stageProd QB (k + 1) (n - k)) *ᵥ |e k|) +
        γ ^ (n + 1) • ((stageProd QA 0 (n + 1) + stageProd QB 0 (n + 1)) *ᵥ |x0|) := by
  have key : ∀ (c : ℝ) (j len : ℕ) (u : S → ℝ), 0 ≤ c →
      c • (stageProd QA j len *ᵥ u) - c • (stageProd QB j len *ᵥ u) ≤
        c • ((stageProd QA j len + stageProd QB j len) *ᵥ |u|) := fun c j len u hc => by
    rw [← smul_sub]
    exact smul_le_smul_of_nonneg_left (sub_mulVec_le_add_mulVec_abs
      (fun _ _ => nonneg_of_mem_rowStochastic (stageProd_mem hA j len))
      (fun _ _ => nonneg_of_mem_rowStochastic (stageProd_mem hB j len)) u) hc
  simp only [shifted]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact add_le_add (Finset.sum_le_sum fun k _ => key _ _ _ _ (pow_nonneg hγ0 _))
    (key _ _ _ _ (pow_nonneg hγ0 _))

/-- For a row-stochastic `P` and `0 ≤ γ < 1`, `(1 - γ P)⁻¹ c` is the value of the Markov reward
process with transition matrix `P` and reward `c`. -/
theorem inv_mulVec_eq_mrpValue {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : S → ℝ) :
    (1 - γ • P)⁻¹ *ᵥ c = mrpValue P hP hγ0 hγ1 c := by
  have key : ∀ d, (1 - γ • P) *ᵥ mrpValue P hP hγ0 hγ1 d = d := by
    intro d
    funext s
    have h := mrpValue_eq hP hγ0 hγ1 d s
    rw [sub_mulVec, one_mulVec, smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    linarith
  have hu : IsUnit (1 - γ • P) := mulVec_surjective_iff_isUnit.1 fun d => ⟨_, key d⟩
  conv_lhs => rw [← key c]
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec]

end Helpers

variable [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

/-- **Componentwise bound for approximate value iteration.** Let $M$ be a Markov decision process
with a finite set of states, a finite nonempty set of actions, real rewards $r(x, a)$ and
transition probabilities $p(x, a, y)$ that are nonnegative and sum to $1$ over $y$, and let
$0 \le \gamma < 1$. Write $T$ for its Bellman optimality operator and, for a deterministic
stationary policy $\pi$, $T^\pi$ for its Bellman operator, $P^\pi$ for its transition matrix
$P^\pi(x, y) = p(x, \pi(x), y)$ and $V^\pi$ for its value; $V^*$ is the optimal value. Let
$V_0, V_1, \dots$ be any real functions on the states, $\varepsilon_k = T V_k - V_{k+1}$, $\pi_n$
a policy greedy with respect to $V_n$, that is, with $T^{\pi_n} V_n = T V_n$, and $\pi^*$ a policy
greedy with respect to $V^*$. Then the following two bounds hold, with $\lvert \cdot \rvert$ taken
entry by entry. First, for every $n \ge 0$, componentwise,

$$
\begin{aligned}
V^* - V^{\pi_n} \le (I - \gamma P^{\pi_n})^{-1} \Bigl\{ &\sum_{k=0}^{n-1} \gamma^{n-k}
\Bigl[\bigl(P^{\pi^*}\bigr)^{n-k} + P^{\pi_n} P^{\pi_{n-1}} \cdots P^{\pi_{k+1}}\Bigr]
\lvert \varepsilon_k \rvert \\
&+ \gamma^{n+1} \Bigl[\bigl(P^{\pi^*}\bigr)^{n+1} + P^{\pi_n} P^{\pi_{n-1}} \cdots
P^{\pi_0}\Bigr] \lvert V^* - V_0 \rvert \Bigr\},
\end{aligned}
$$

where the sum is empty for $n = 0$. Second, at every state,

$$
\limsup_{n \to \infty}\, \bigl(V^* - V^{\pi_n}\bigr) \le \limsup_{n \to \infty}\,
(I - \gamma P^{\pi_n})^{-1} \sum_{k=0}^{n-1} \gamma^{n-k} \Bigl[\bigl(P^{\pi^*}\bigr)^{n-k}
+ P^{\pi_n} P^{\pi_{n-1}} \cdots P^{\pi_{k+1}}\Bigr] \lvert \varepsilon_k \rvert,
$$

where both limits superior are taken in $[-\infty, +\infty]$.

Here $I$ is the identity matrix, and $(I - \gamma P^{\pi_n})^{-1}$ is the inverse matrix, with the
inverse of a singular matrix read as $0$.

Source: [R. Munos, *Performance Bounds in Lp-norm for Approximate Value Iteration* (§4.1, Lemma 4.1,
equation (4.1), and its proof, equations (4.2)–(4.4), manuscript pp. 6–7)][munos2007lpavi]; [R.
Munos and Cs. Szepesvári, *Finite-Time Bounds for Fitted Value Iteration* (Appendix B.1, Lemma 3,
equation (20), p. 847, and its proof, equations (21) and (22), pp. 847–848)][munos2008fvi]. Munos
(2007) takes a nonempty finite state space, rewards $r(x, a, y)$ received on the transitions, which
enter only through $\bar r(x, a) = \sum_y p(x, a, y)\, r(x, a, y)$, and the iterates
$V_{n+1} = \mathcal{A} T V_n$ of an approximation operator $\mathcal{A}$. It obtains the second
bound as (4.1) from the first, which it prints as (4.4) with
$P^{\pi_n} P^{\pi_n} P^{\pi_{n-1}} \cdots P^{\pi_1}$ in place of
$P^{\pi_n} P^{\pi_{n-1}} \cdots P^{\pi_0}$ in the last term; the lower bound (4.3) it is built on is
printed with $P^{\pi_n} \cdots P^{\pi_1}$ in place of $P^{\pi_{n-1}} \cdots P^{\pi_0}$. Munos and
Szepesvári (2008) state the first bound with the corrected products, as (20) with $K = n$, for
fitted value iteration on a closed bounded state space in $\mathbb{R}^d$ with finitely many actions,
expected rewards $r(x, a)$ and $0 < \gamma < 1$ (§2, pp. 818–819), and their proof gives the
corrected (4.3) as (22). The statement here takes $V_0, V_1, \dots$ to be any sequence: the argument
uses no special property of the update rule, only $\varepsilon_k = T V_k - V_{k+1}$ together with
the greedy equalities $T^{\pi_k} V_k = T V_k$, and it keeps the initial term in $V_0$. The state
space may also be empty, and $\gamma = 0$ is allowed.
-/
theorem optimalValue_sub_policyValue_le_abs_approxError (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (V : ℕ → S → ℝ) (π : ℕ → S → A)
    (hπ : ∀ n, policyBellman M γ (π n) (V n) = bellman M γ (V n)) (πstar : S → A)
    (hstar : policyBellman M γ πstar (optimalValue M γ hM hγ0 hγ1) =
      bellman M γ (optimalValue M γ hM hγ0 hγ1)) :
    (∀ n, optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 (π n) ≤
      (1 - γ • transitionMatrix M (π n))⁻¹ *ᵥ
        (∑ k ∈ Finset.range n, γ ^ (n - k) •
            ((transitionMatrix M πstar ^ (n - k) +
              ((List.range' (k + 1) (n - k)).reverse.map fun j => transitionMatrix M (π j)).prod) *ᵥ
              |bellman M γ (V k) - V (k + 1)|) +
          γ ^ (n + 1) •
            ((transitionMatrix M πstar ^ (n + 1) +
              ((List.range (n + 1)).reverse.map fun j => transitionMatrix M (π j)).prod) *ᵥ
              |optimalValue M γ hM hγ0 hγ1 - V 0|))) ∧
    ∀ s, limsup (fun n =>
        ((optimalValue M γ hM hγ0 hγ1 - policyValue M γ hM hγ0 hγ1 (π n)) s : EReal)) atTop ≤
      limsup (fun n => (((1 - γ • transitionMatrix M (π n))⁻¹ *ᵥ
        ∑ k ∈ Finset.range n, γ ^ (n - k) •
          ((transitionMatrix M πstar ^ (n - k) +
            ((List.range' (k + 1) (n - k)).reverse.map fun j => transitionMatrix M (π j)).prod) *ᵥ
            |bellman M γ (V k) - V (k + 1)|)) s : EReal)) atTop := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs_def
  set Ps := transitionMatrix M πstar with hPs_def
  set Qπ : ℕ → Matrix S S ℝ := fun j => transitionMatrix M (π j) with hQπ_def
  set ε : ℕ → S → ℝ := fun k => bellman M γ (V k) - V (k + 1) with hε_def
  have hPsm : Ps ∈ rowStochastic ℝ S := transitionMatrix_mem_rowStochastic hM πstar
  have hQm : ∀ j, Qπ j ∈ rowStochastic ℝ S := fun j => transitionMatrix_mem_rowStochastic hM (π j)
  have hVs : policyBellman M γ πstar Vs = Vs := hstar.trans (bellman_optimalValue hM hγ0 hγ1)
  -- one step of the recursion, from above and from below
  have hup : ∀ k, Vs - V (k + 1) ≤ γ • (Ps *ᵥ (Vs - V k)) + ε k := by
    intro k
    have h1 := policyBellman_sub_policyBellman (M := M) (γ := γ) πstar Vs (V k)
    rw [hVs] at h1
    calc Vs - V (k + 1) = (Vs - bellman M γ (V k)) + ε k := by simp only [hε_def]; abel
      _ ≤ (Vs - policyBellman M γ πstar (V k)) + ε k :=
          add_le_add (sub_le_sub_left (policyBellman_le_bellman πstar (V k)) Vs) le_rfl
      _ = γ • (Ps *ᵥ (Vs - V k)) + ε k := by rw [h1]
  have hlow : ∀ k, γ • (Qπ k *ᵥ (Vs - V k)) + ε k ≤ Vs - V (k + 1) := by
    intro k
    have h1 := policyBellman_sub_policyBellman (M := M) (γ := γ) (π k) Vs (V k)
    rw [hπ k] at h1
    have h2 : policyBellman M γ (π k) Vs ≤ Vs :=
      (policyBellman_le_bellman (π k) Vs).trans_eq (bellman_optimalValue hM hγ0 hγ1)
    calc γ • (Qπ k *ᵥ (Vs - V k)) + ε k =
          (policyBellman M γ (π k) Vs - bellman M γ (V k)) + ε k := by rw [← h1]
      _ ≤ (Vs - bellman M γ (V k)) + ε k := add_le_add (sub_le_sub_right h2 _) le_rfl
      _ = Vs - V (k + 1) := by simp only [hε_def]; abel
  -- the unrolled bounds (4.2) and the corrected (4.3)
  have hU : ∀ n, Vs - V n ≤ unrolled (fun _ => Ps) γ ε (Vs - V 0) n := fun n =>
    le_unrolled (Q := fun _ => Ps) (fun _ _ _ => nonneg_of_mem_rowStochastic hPsm) hγ0
      (fun k => Vs - V k) ε hup n
  have hL : ∀ n, unrolled Qπ γ ε (Vs - V 0) n ≤ Vs - V n := fun n =>
    unrolled_le (fun j _ _ => nonneg_of_mem_rowStochastic (hQm j)) hγ0 (fun k => Vs - V k) ε hlow n
  -- item 1, with the inner vector written through `stageProd`
  have item1 : ∀ n, Vs - policyValue M γ hM hγ0 hγ1 (π n) ≤
      mrpValue (Qπ n) (hQm n) hγ0 hγ1
        (∑ k ∈ Finset.range n, γ ^ (n - k) •
            ((Ps ^ (n - k) + stageProd Qπ (k + 1) (n - k)) *ᵥ |ε k|) +
          γ ^ (n + 1) • ((Ps ^ (n + 1) + stageProd Qπ 0 (n + 1)) *ᵥ |Vs - V 0|)) := by
    intro n
    set Vp := policyValue M γ hM hγ0 hγ1 (π n) with hVp_def
    set c : S → ℝ := γ • (Ps *ᵥ (Vs - V n)) - γ • (Qπ n *ᵥ (Vs - V n)) with hc_def
    -- the loss is a subsolution for the reward `c`
    have hD : ∀ s, (Vs - Vp) s ≤ c s + γ * ∑ s', Qπ n s s' * (Vs - Vp) s' := by
      intro s
      have e1 := congrFun (policyBellman_sub_policyBellman (M := M) (γ := γ) πstar Vs (V n)) s
      have e2 := congrFun (policyBellman_sub_policyBellman (M := M) (γ := γ) (π n) (V n) Vp) s
      have f1 := congrFun hVs s
      have f2 := congrFun (policyBellman_policyValue hM hγ0 hγ1 (π n)) s
      have f3 := policyBellman_le_bellman (M := M) (γ := γ) πstar (V n) s
      have f4 := congrFun (hπ n) s
      rw [← hVp_def] at f2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at e1 e2
      change policyBellman M γ πstar Vs s - policyBellman M γ πstar (V n) s =
        γ * ∑ j, Ps s j * (Vs j - V n j) at e1
      change policyBellman M γ (π n) (V n) s - policyBellman M γ (π n) Vp s =
        γ * ∑ j, Qπ n s j * (V n j - Vp j) at e2
      have hsum : γ * ∑ j, Qπ n s j * (V n j - Vp j) =
          γ * ∑ j, Qπ n s j * (Vs j - Vp j) - γ * ∑ j, Qπ n s j * (Vs j - V n j) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg (γ * ·) (Finset.sum_congr rfl fun j _ => by ring)
      simp only [hc_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
      linarith
    -- `c` is below the inner vector
    have hcle : c ≤ ∑ k ∈ Finset.range n, γ ^ (n - k) •
            ((Ps ^ (n - k) + stageProd Qπ (k + 1) (n - k)) *ᵥ |ε k|) +
          γ ^ (n + 1) • ((Ps ^ (n + 1) + stageProd Qπ 0 (n + 1)) *ᵥ |Vs - V 0|) := by
      have h1 : γ • (Ps *ᵥ (Vs - V n)) ≤ shifted (fun _ => Ps) γ ε (Vs - V 0) n := by
        rw [← smul_mulVec_unrolled]
        exact smul_le_smul_of_nonneg_left
          (mulVec_mono _ (fun _ _ => nonneg_of_mem_rowStochastic hPsm) _ _ (hU n)) hγ0
      have h2 : shifted Qπ γ ε (Vs - V 0) n ≤ γ • (Qπ n *ᵥ (Vs - V n)) := by
        rw [← smul_mulVec_unrolled]
        exact smul_le_smul_of_nonneg_left
          (mulVec_mono _ (fun _ _ => nonneg_of_mem_rowStochastic (hQm n)) _ _ (hL n)) hγ0
      have h3 := shifted_sub_shifted_le (QA := fun _ => Ps) (QB := Qπ) (fun _ => hPsm) hQm hγ0 ε
        (Vs - V 0) n
      simp only [stageProd_const] at h3
      exact (sub_le_sub h1 h2).trans h3
    exact (le_mrpValue (hQm n) hγ0 hγ1 hD).trans (mrpValue_mono (hQm n) hγ0 hγ1 hcle)
  -- rewrite `stageProd` and `mrpValue` into the forms of the statement
  have hform : ∀ n, Vs - policyValue M γ hM hγ0 hγ1 (π n) ≤
      (1 - γ • Qπ n)⁻¹ *ᵥ
        (∑ k ∈ Finset.range n, γ ^ (n - k) •
            ((Ps ^ (n - k) + stageProd Qπ (k + 1) (n - k)) *ᵥ |ε k|) +
          γ ^ (n + 1) • ((Ps ^ (n + 1) + stageProd Qπ 0 (n + 1)) *ᵥ |Vs - V 0|)) := by
    intro n
    rw [inv_mulVec_eq_mrpValue (hQm n) hγ0 hγ1]
    exact item1 n
  refine ⟨fun n => ?_, fun s => ?_⟩
  · have h := hform n
    simp only [stageProd, List.range_eq_range'] at h ⊢
    exact h
  · -- item 2: the term in `|V* - V 0|` tends to `0`
    set tail : ℕ → S → ℝ := fun n =>
      γ ^ (n + 1) • ((Ps ^ (n + 1) + stageProd Qπ 0 (n + 1)) *ᵥ |Vs - V 0|) with htail_def
    set B : ℝ := ∑ i, |(Vs - V 0) i| with hB_def
    have htail_le : ∀ n j, |tail n j| ≤ γ ^ (n + 1) * (2 * B) := by
      intro n j
      have h1 := mulVec_abs_mem_Icc (pow_mem hPsm (n + 1)) (Vs - V 0) j
      have h2 := mulVec_abs_mem_Icc (stageProd_mem hQm 0 (n + 1)) (Vs - V 0) j
      have hp : 0 ≤ γ ^ (n + 1) := pow_nonneg hγ0 _
      simp only [htail_def, Pi.smul_apply, smul_eq_mul, add_mulVec, Pi.add_apply]
      rw [abs_of_nonneg (mul_nonneg hp (add_nonneg h1.1 h2.1))]
      exact mul_le_mul_of_nonneg_left (by linarith [h1.2, h2.2]) hp
    have hc0 : Tendsto (fun n => ((1 - γ • Qπ n)⁻¹ *ᵥ tail n) s) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n => γ ^ (n + 1) * (2 * B) / (1 - γ)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).comp
          (tendsto_add_atTop_nat 1)).mul_const (2 * B) |>.div_const (1 - γ)
        simpa using this
      refine squeeze_zero_norm (fun n => ?_) hlim
      rw [Real.norm_eq_abs, inv_mulVec_eq_mrpValue (hQm n) hγ0 hγ1]
      exact abs_mrpValue_le (hQm n) hγ0 hγ1 (htail_le n) s
    have hsplit : ∀ n, ((Vs - policyValue M γ hM hγ0 hγ1 (π n)) s : EReal) ≤
        (((1 - γ • Qπ n)⁻¹ *ᵥ ∑ k ∈ Finset.range n, γ ^ (n - k) •
            ((Ps ^ (n - k) + stageProd Qπ (k + 1) (n - k)) *ᵥ |ε k|)) s : EReal) +
          (((1 - γ • Qπ n)⁻¹ *ᵥ tail n) s : EReal) := by
      intro n
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← Pi.add_apply, ← mulVec_add]
      exact hform n s
    have hc0' : Tendsto (fun n => (((1 - γ • Qπ n)⁻¹ *ᵥ tail n) s : EReal)) atTop (𝓝 0) := by
      have := (continuous_coe_real_ereal.tendsto 0).comp hc0
      rw [EReal.coe_zero] at this
      exact this
    have hlim0 := hc0'.limsup_eq
    calc limsup (fun n => ((Vs - policyValue M γ hM hγ0 hγ1 (π n)) s : EReal)) atTop
        ≤ limsup ((fun n => (((1 - γ • Qπ n)⁻¹ *ᵥ ∑ k ∈ Finset.range n, γ ^ (n - k) •
            ((Ps ^ (n - k) + stageProd Qπ (k + 1) (n - k)) *ᵥ |ε k|)) s : EReal)) +
            fun n => (((1 - γ • Qπ n)⁻¹ *ᵥ tail n) s : EReal)) atTop :=
          limsup_le_limsup (Eventually.of_forall hsplit)
      _ ≤ limsup (fun n => (((1 - γ • Qπ n)⁻¹ *ᵥ ∑ k ∈ Finset.range n, γ ^ (n - k) •
            ((Ps ^ (n - k) + stageProd Qπ (k + 1) (n - k)) *ᵥ |ε k|)) s : EReal)) atTop +
          limsup (fun n => (((1 - γ • Qπ n)⁻¹ *ᵥ tail n) s : EReal)) atTop :=
          EReal.limsup_add_le (Or.inr (by rw [hlim0]; exact EReal.zero_ne_top))
            (Or.inr (by rw [hlim0]; exact EReal.zero_ne_bot))
      _ = _ := by rw [hlim0, add_zero]; rfl

end Cslib.Algorithms.Lean.MarkovDecision
