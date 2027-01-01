/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration

/-!
# Agent-by-agent policy iteration

When an action is a tuple `a = (a 0, …, a (m - 1))` of choices of `m` agents, with `a i` in a
finite set `A i`, standard policy improvement compares all `∏ i, |A i|` actions in every state.
Agent-by-agent policy improvement compares the choices of one agent at a time, `∑ i, |A i|`
in all: from a deterministic policy `μ`, in every state `s` and for `i = 0, …, m - 1` in turn,
the new choice `μ' s i` maximizes `b ↦ Q^μ(s, (μ' s 0, …, μ' s (i - 1), b, μ s (i + 1), …))`,
and keeps `μ s i` if `μ s i` is already a maximizer. Here `Q^μ` is the action value of `μ`.

* `agentByAgent_improvement`: such a step improves the policy, `V^μ ≤ V^μ'`; it changes
  nothing exactly when no single agent can improve on `μ` in any state; and when it changes the
  policy it changes the value.
* `agentByAgent_policyIteration`: repeated from any policy, the steps become constant after at
  most `|S → A|` steps, at a policy that no single agent can improve.

## Implementation notes

The step is taken as a relation between `μ` and `μ'`, written with `let`, so that any choice
among maximizers other than the current one is allowed. The intermediate actions, in which the
first `i` agents have moved, are `fun j => if j < i then μ' s j else μ s j`.

## References

* [D. P. Bertsekas, *Multiagent Rollout Algorithms and Reinforcement Learning*,
  arXiv:1910.00120v3, 2020][bertsekas2020multiagent] (read: Section 4.1).
* [D. P. Bertsekas, *Multiagent Value Iteration Algorithms in Dynamic Programming and
  Reinforcement Learning*, Results in Control and Optimization 1, 100003,
  2020][bertsekas2020multiagentvalue] (read: Section 3).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S : Type*} {m : ℕ} {A : Fin m → Type*}

-- The action in which the first `k` agents have moved: one more agent moving is an update.
private theorem moved_succ {ν ν' : S → (i : Fin m) → A i} (s : S) (i : Fin m) :
    (fun j : Fin m => if (j : ℕ) < (i : ℕ) + 1 then ν' s j else ν s j) =
      Function.update (fun j : Fin m => if j < i then ν' s j else ν s j) i (ν' s i) ∧
    (fun j : Fin m => if (j : ℕ) < (i : ℕ) then ν' s j else ν s j) =
      Function.update (fun j : Fin m => if j < i then ν' s j else ν s j) i (ν s i) := by
  constructor <;> funext j <;> by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj]
    have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    simp only [Fin.lt_def]
    split_ifs <;> first | rfl | omega
  · subst hj; simp
  · rw [Function.update_of_ne hj]
    simp only [Fin.lt_def]

variable [Fintype S] {M : MDP S ((i : Fin m) → A i) ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

-- Along an agent-by-agent step the action values of the intermediate actions increase.
private theorem moved_mono {ν ν' : S → (i : Fin m) → A i} (s : S)
    (h : ∀ i : Fin m, ∀ b, qValue M γ (policyValue M γ hM hγ0 hγ1 ν) s
      (Function.update (fun j : Fin m => if j < i then ν' s j else ν s j) i b) ≤
      qValue M γ (policyValue M γ hM hγ0 hγ1 ν) s
        (Function.update (fun j : Fin m => if j < i then ν' s j else ν s j) i (ν' s i))) :
    Monotone fun k : ℕ => qValue M γ (policyValue M γ hM hγ0 hγ1 ν) s
      (fun j : Fin m => if (j : ℕ) < k then ν' s j else ν s j) := by
  refine monotone_nat_of_le_succ fun k => ?_
  by_cases hk : k < m
  · obtain ⟨h1, h2⟩ := moved_succ (ν := ν) (ν' := ν') s ⟨k, hk⟩
    simp only at h1 h2
    rw [h1, h2]
    exact h ⟨k, hk⟩ _
  · have e : ∀ n ≥ m, (fun j : Fin m => if (j : ℕ) < n then ν' s j else ν s j) = ν' s :=
      fun n hn => funext fun j => by simp only [show (j : ℕ) < n by omega, ↓reduceIte]
    rw [e k (by omega), e (k + 1) (by omega)]

/-- **Agent-by-agent policy improvement.** Let $M$ be a Markov decision process with a finite set
of states $S$, in which an action $a = (a_0, \dots, a_{m-1})$ consists of the choices of $m$
agents, $a_i$ in a set $A_i$, with real rewards $r(s, a)$ and transition
probabilities $P(s, a, y)$ that are nonnegative and sum to $1$ over $y$, and let
$0 \le \gamma < 1$. For a deterministic stationary policy $\mu$ (a map from states to actions)
let $V^\mu$ be its value and $Q^\mu(s, a) = r(s, a) + \gamma \sum_y P(s, a, y) V^\mu(y)$. Let
$\mu'$ be obtained from $\mu$ by one agent-by-agent step: for every state $s$ and every agent
$i$, with $a^{i, b} = (\mu'_0(s), \dots, \mu'_{i-1}(s), b, \mu_{i+1}(s), \dots,
\mu_{m-1}(s))$, the choice $\mu'_i(s)$ maximizes $b \mapsto Q^\mu(s, a^{i, b})$ over $A_i$, and
$\mu'_i(s) = \mu_i(s)$ if $\mu_i(s)$ is a maximizer. Then:

1. $V^\mu(s) \le Q^\mu(s, \mu'(s))$ and $V^\mu(s) \le V^{\mu'}(s)$ for every state $s$;
2. $\mu' = \mu$ if and only if no single agent can improve on $\mu$: for every state $s$,
   every agent $i$ and every $b \in A_i$, $Q^\mu(s, a) \le V^\mu(s)$, where $a$ is $\mu(s)$
   with its $i$-th choice replaced by $b$;
3. if $\mu' \ne \mu$, then $V^{\mu'} \ne V^\mu$.

Source: Section 4.1 of [D. P. Bertsekas, *Multiagent Rollout Algorithms and Reinforcement Learning*,
arXiv:1910.00120v3, 2020][bertsekas2020multiagent] (read: Section 4.1), written there for costs: the
step is the one-agent-at-a-time policy improvement (4.11)–(4.12) (p. 17) with the tie-breaking rule
of Proposition 4.1 (p. 19); item 1 is the monotone decrease inequality (4.14) (p. 20); item 2 is the
definition (4.13) of an agent-by-agent optimal policy (p. 18) with the end of the proof of
Proposition 4.1; and item 3 is the end of that proof, (4.16)–(4.17) (p. 21). The proofs there are
written for $m = 2$. Derived here: the proofs for any number of agents. Background: [D. P.
Bertsekas, *Multiagent Value Iteration Algorithms in Dynamic Programming and Reinforcement
Learning*, Results in Control and Optimization 1, 100003, 2020][bertsekas2020multiagentvalue] (read:
Section 3), Definition 3.1 (agent-by-agent optimality). -/
theorem agentByAgent_improvement (μ μ' : S → (i : Fin m) → A i) :
    let Q : S → ((i : Fin m) → A i) → ℝ := qValue M γ (policyValue M γ hM hγ0 hγ1 μ)
    let pre : Fin m → S → (i : Fin m) → A i := fun i s j => if j < i then μ' s j else μ s j
    (∀ s i, (∀ b, Q s (Function.update (pre i s) i b) ≤
        Q s (Function.update (pre i s) i (μ' s i))) ∧
      ((∀ b, Q s (Function.update (pre i s) i b) ≤ Q s (Function.update (pre i s) i (μ s i))) →
        μ' s i = μ s i)) →
    (∀ s, policyValue M γ hM hγ0 hγ1 μ s ≤ Q s (μ' s)) ∧
    policyValue M γ hM hγ0 hγ1 μ ≤ policyValue M γ hM hγ0 hγ1 μ' ∧
    (μ' = μ ↔ ∀ s i b, Q s (Function.update (μ s) i b) ≤ policyValue M γ hM hγ0 hγ1 μ s) ∧
    (μ' ≠ μ → policyValue M γ hM hγ0 hγ1 μ' ≠ policyValue M γ hM hγ0 hγ1 μ) := by
  intro Q pre hstep
  set V := policyValue M γ hM hγ0 hγ1 μ
  -- `Q s (μ s) = V s`.
  have hQV : ∀ s, Q s (μ s) = V s := fun s =>
    congrFun (policyBellman_policyValue hM hγ0 hγ1 μ) s
  set c : S → ℕ → ℝ := fun s k => Q s (fun j : Fin m => if (j : ℕ) < k then μ' s j else μ s j)
  have hmono : ∀ s, Monotone (c s) := fun s =>
    moved_mono hM hγ0 hγ1 s fun i b => (hstep s i).1 b
  have hc0 : ∀ s, c s 0 = V s := fun s => by
    rw [← hQV s]
    simp only [c, Nat.not_lt_zero, ite_false]
  have hcm : ∀ s, c s m = Q s (μ' s) := fun s => by
    simp only [c]
    congr 1
    funext j
    simp only [j.isLt, ↓reduceIte]
  have h1 : ∀ s, V s ≤ Q s (μ' s) := fun s => by
    rw [← hc0, ← hcm]
    exact hmono s (Nat.zero_le m)
  have h2 : V ≤ policyValue M γ hM hγ0 hγ1 μ' :=
    le_policyValue_of_le_policyBellman hM hγ0 hγ1 μ' fun s => h1 s
  -- The intermediate actions of a step from `μ` to itself are updates of `μ s`.
  have hpre_self : μ' = μ → ∀ s i, pre i s = μ s := fun h s i => by
    funext j
    simp only [pre, h, ite_self]
  refine ⟨h1, h2, ⟨fun h s i b => ?_, fun h => ?_⟩, fun hne hV => hne ?_⟩
  · have hb := (hstep s i).1 b
    rw [hpre_self h s i, h, Function.update_eq_self, hQV s] at hb
    exact hb
  · -- By induction on the agents, each keeps its choice.
    funext s
    have key : ∀ k : ℕ, ∀ i : Fin m, (i : ℕ) < k → μ' s i = μ s i := by
      intro k
      induction k with
      | zero => intro i hi; omega
      | succ k ih =>
        intro i hi
        by_cases hik : (i : ℕ) < k
        · exact ih i hik
        · have hpi : pre i s = μ s := funext fun j => by
            simp only [pre]
            split_ifs with hj
            · exact ih j (by rw [Fin.lt_def] at hj; omega)
            · rfl
          refine (hstep s i).2 fun b => ?_
          rw [hpi, Function.update_eq_self, hQV s]
          exact h s i b
    exact funext fun i => key m i i.isLt
  · -- Equal values force every intermediate comparison to be an equality.
    funext s
    have hend : c s m = c s 0 := by
      rw [hcm, hc0]
      have e : Q s (μ' s) = policyBellman M γ μ' (policyValue M γ hM hγ0 hγ1 μ') s := by
        change qValue M γ V s (μ' s) = qValue M γ (policyValue M γ hM hγ0 hγ1 μ') s (μ' s)
        rw [hV]
      rw [e, policyBellman_policyValue hM hγ0 hγ1 μ', hV]
    funext i
    have hlo := hmono s (Nat.zero_le (i : ℕ))
    have hmid := hmono s (Nat.le_succ (i : ℕ))
    have hhi := hmono s (Nat.succ_le_of_lt i.isLt)
    have heq : c s ((i : ℕ) + 1) = c s i := le_antisymm (by linarith) hmid
    obtain ⟨e1, e2⟩ := moved_succ (ν := μ) (ν' := μ') s i
    have heq' : Q s (Function.update (pre i s) i (μ' s i)) =
        Q s (Function.update (pre i s) i (μ s i)) := by
      have := heq
      simp only [c] at this
      rw [e1, e2] at this
      exact this
    exact (hstep s i).2 fun b => heq' ▸ (hstep s i).1 b

/-- **Agent-by-agent policy iteration stops at a policy that no agent can improve.** Let $M$ be
a Markov decision process with a finite set of states $S$, in which an action
$a = (a_0, \dots, a_{m-1})$ consists of the choices of $m$ agents, $a_i$ in a finite set $A_i$,
with real rewards and transition probabilities that are nonnegative and sum to $1$,
and let $0 \le \gamma < 1$. For a deterministic stationary policy $\mu$ let $V^\mu$ be its value
and $Q^\mu(s, a) = r(s, a) + \gamma \sum_y P(s, a, y) V^\mu(y)$. Let $\mu_0, \mu_1, \dots$ be
deterministic stationary policies such that each $\mu_{k+1}$ is obtained from $\mu_k$ by one
agent-by-agent step: for every state $s$ and every agent $i$, with
$a^{i, b} = (\mu_{k+1, 0}(s), \dots, \mu_{k+1, i-1}(s), b, \mu_{k, i+1}(s), \dots,
\mu_{k, m-1}(s))$, the choice $\mu_{k+1, i}(s)$ maximizes $b \mapsto Q^{\mu_k}(s, a^{i, b})$,
and $\mu_{k+1, i}(s) = \mu_{k, i}(s)$ if $\mu_{k, i}(s)$ is a maximizer. Let $N$ be the number
of deterministic stationary policies, $N = \prod_i |A_i|^{|S|}$. Then:

1. $V^{\mu_k}(s) \le V^{\mu_{k+1}}(s)$ for every $k$ and every state $s$;
2. $\mu_n = \mu_N$ for every $n \ge N$;
3. no single agent can improve on $\mu_N$: for every state $s$, every agent $i$ and every
   $b \in A_i$, $Q^{\mu_N}(s, a) \le V^{\mu_N}(s)$, where $a$ is $\mu_N(s)$ with its $i$-th
   choice replaced by $b$.

Source: Proposition 4.1 (p. 19) of [D. P. Bertsekas, *Multiagent Rollout Algorithms and
Reinforcement Learning*, arXiv:1910.00120v3, 2020][bertsekas2020multiagent] (read: Section 4.1),
written there for costs, with a proof for $m = 2$: the values improve, and after a finite number of
iterations the policies stop changing at an agent-by-agent optimal policy. Derived here: the proof
for any number of agents, and the bound $N$ on the number of steps. -/
theorem agentByAgent_policyIteration [DecidableEq S] [∀ i, Fintype (A i)]
    (μ : ℕ → S → (i : Fin m) → A i) :
    let Q : (S → (i : Fin m) → A i) → S → ((i : Fin m) → A i) → ℝ := fun ν =>
      qValue M γ (policyValue M γ hM hγ0 hγ1 ν)
    let pre : (S → (i : Fin m) → A i) → (S → (i : Fin m) → A i) → Fin m → S →
        (i : Fin m) → A i := fun ν ν' i s j => if j < i then ν' s j else ν s j
    let N := Fintype.card (S → (i : Fin m) → A i)
    (∀ k s i, (∀ b, Q (μ k) s (Function.update (pre (μ k) (μ (k + 1)) i s) i b) ≤
        Q (μ k) s (Function.update (pre (μ k) (μ (k + 1)) i s) i (μ (k + 1) s i))) ∧
      ((∀ b, Q (μ k) s (Function.update (pre (μ k) (μ (k + 1)) i s) i b) ≤
          Q (μ k) s (Function.update (pre (μ k) (μ (k + 1)) i s) i (μ k s i))) →
        μ (k + 1) s i = μ k s i)) →
    (∀ k, policyValue M γ hM hγ0 hγ1 (μ k) ≤ policyValue M γ hM hγ0 hγ1 (μ (k + 1))) ∧
    (∀ n ≥ N, μ n = μ N) ∧
    ∀ s i b, Q (μ N) s (Function.update (μ N s) i b) ≤ policyValue M γ hM hγ0 hγ1 (μ N) s := by
  intro Q pre N hstep
  have hk := fun k => agentByAgent_improvement hM hγ0 hγ1 (μ k) (μ (k + 1)) (hstep k)
  set V : ℕ → S → ℝ := fun k => policyValue M γ hM hγ0 hγ1 (μ k)
  have hVmono : Monotone V := monotone_nat_of_le_succ fun k => (hk k).2.1
  -- Some step changes nothing.
  have hfix : ∃ k < N, μ (k + 1) = μ k := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective fun k : Fin (N + 1) => μ k := by
      refine Function.Injective.of_lt_imp_ne fun a b hab he => ?_
      have hab' : (a : ℕ) < b := hab
      have h1 : V a ≤ V (a + 1) := hVmono (Nat.le_succ _)
      have h2 : V (a + 1) ≤ V b := hVmono hab'
      have h3 : V b = V a := by simp only [V]; rw [he]
      exact (hk a).2.2.2 (hcon a (by omega)) (le_antisymm (h2.trans h3.le) h1)
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨k, hkN, hk1⟩ := hfix
  -- From then on the policies stay at `μ k`, which no agent can improve.
  have hopt : ∀ s i b, Q (μ k) s (Function.update (μ k s) i b) ≤ V k s :=
    ((hk k).2.2.1.1 hk1)
  have hconst : ∀ n ≥ k, μ n = μ k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hn' : ∀ s i b, Q (μ n) s (Function.update (μ n s) i b) ≤ V n s := by
        simp only [V]
        rw [ih]
        exact hopt
      rw [(hk n).2.2.1.2 hn', ih]
  refine ⟨fun k => (hk k).2.1, fun n hn => (hconst n (by omega)).trans
    (hconst N (by omega)).symm, ?_⟩
  rw [hconst N (by omega)]
  exact hopt

end Cslib.Algorithms.Lean.MarkovDecision
