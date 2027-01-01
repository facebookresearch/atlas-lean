/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Which question to try again: the largest probability times value

A learner has a budget of attempts at questions that a verifier checks. An attempt at question
`j` is right with probability `p_j`, independently of the past, and a question is worth `w_j`
once, when it is first solved. A policy (`IsValid`) chooses, from the number `b` of attempts left
and the set `S` of unsolved questions, an unsolved question to try. Its expected value
`policyValue p w π b S` and its probability of solving all of `S` within `b` attempts
`solveAllProb p π b S` are given by their one-step recursions.

* `policyValue_le_greedy`: for `0 ≤ p_j ≤ 1`, a policy that always tries an unsolved question with
  the largest `p_j w_j` (`IsGreedy`) is optimal among these policies, for every budget, whatever the
  ties; the number of attempts left does not enter the rule.
* `exists_isGreedy`: such a policy exists as soon as there is a question, and it can ignore the
  number of attempts left.
* `solveAllProb_eq`: the probability of solving all the questions within the budget is the same
  for every policy.

Both proofs exchange two consecutive attempts. Trying `k` and then `j`, or `j` and then `k`, gives
the same expected reward `p_j w_j + p_k w_k` over the two attempts and the same law of the set of
unsolved questions after them. For the value, an induction on the budget then shows that a
question with the largest `p_j w_j` is a best first choice when the later choices are greedy.

## References

* J. Gittins, K. Glazebrook and R. Weber, *Multi-armed Bandit Allocation Indices*, Wiley, 2011 (not
  read; unverified): index rules for allocating effort among several projects.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.VerifiableRewards.RetryOrder

variable {ι : Type*} [DecidableEq ι]

/-! ### Policies and their values -/

/-- **Expected value of a policy that tries questions again.** Let $\iota$ be a type of questions
with real numbers $p_j$ and $w_j$ for each question $j$, and let a policy $\pi$ choose a question
$\pi(b, S)$ from a number $b$ of attempts left and a finite set $S$ of unsolved questions. Its value
is defined by $V_\pi(0, S) = 0$, $V_\pi(b + 1, \emptyset) = 0$ and, for $S \ne \emptyset$,
$$V_\pi(b + 1, S) = p_j \bigl(w_j + V_\pi(b, S \setminus \{j\})\bigr) + (1 - p_j)\, V_\pi(b, S),
\qquad j = \pi(b + 1, S).$$ When $0 \le p_j \le 1$, the chosen questions are unsolved and an attempt
at $j$ is right with probability $p_j$ independently of the past, it stands for the expected total
value of the questions solved within $b$ attempts, each worth $w_j$ once.

Source: introduced here. -/
noncomputable def policyValue (p w : ι → ℝ) (π : ℕ → Finset ι → ι) : ℕ → Finset ι → ℝ
  | 0, _ => 0
  | b + 1, S =>
    if S.Nonempty then
      p (π (b + 1) S) * (w (π (b + 1) S) + policyValue p w π b (S.erase (π (b + 1) S))) +
        (1 - p (π (b + 1) S)) * policyValue p w π b S
    else 0

/-- **Probability of solving all the questions within the budget.** Let $\iota$ be a type of
questions with real numbers $p_j$ and $w_j$ for each question $j$, and let a policy $\pi$ choose a
question $\pi(b, S)$ from a number $b$ of attempts left and a finite set $S$ of unsolved questions.
Let $P_\pi(0, S) = 1$ if $S = \emptyset$ and $0$ otherwise, $P_\pi(b + 1, \emptyset) = 1$ and, for
$S \ne \emptyset$, $$P_\pi(b + 1, S) = p_j\, P_\pi(b, S \setminus \{j\}) + (1 - p_j)\, P_\pi(b, S),
\qquad j = \pi(b + 1, S).$$ When $0 \le p_j \le 1$, the chosen questions are unsolved and the
attempts are independent, it stands for the probability of solving all the questions of $S$ within
$b$ attempts.

Source: introduced here. -/
noncomputable def solveAllProb (p : ι → ℝ) (π : ℕ → Finset ι → ι) : ℕ → Finset ι → ℝ
  | 0, S => if S = ∅ then 1 else 0
  | b + 1, S =>
    if S.Nonempty then
      p (π (b + 1) S) * solveAllProb p π b (S.erase (π (b + 1) S)) +
        (1 - p (π (b + 1) S)) * solveAllProb p π b S
    else 1

/-- **Policies that try an unsolved question.** A policy $\pi$, which chooses a question $\pi(b, S)$
from a number $b$ of attempts left and a finite set $S$ of questions, is valid if $\pi(b + 1, S) \in
S$ for every $b$ and every nonempty $S$; its choice with no attempt left is not constrained.

Source: introduced here. -/
def IsValid (π : ℕ → Finset ι → ι) : Prop := ∀ b S, S.Nonempty → π (b + 1) S ∈ S

/-- **Greedy policies for probability times value.** For real numbers $p_j$ and $w_j$, a policy
$\pi$ is greedy if it is valid and, for every $b$, every nonempty finite set $S$ and every $j \in
S$, $p_j w_j \le p_{\pi(b+1, S)}\, w_{\pi(b+1, S)}$.

Source: introduced here. -/
def IsGreedy (p w : ι → ℝ) (π : ℕ → Finset ι → ι) : Prop :=
  IsValid π ∧ ∀ b S, S.Nonempty → ∀ j ∈ S, p j * w j ≤ p (π (b + 1) S) * w (π (b + 1) S)

omit [DecidableEq ι] in
/-- **A greedy policy for probability times value exists.** Let $\iota$ be a nonempty type of
questions with real numbers $p_j$ and $w_j$. There is a map $\tau$ from finite sets of questions to
questions such that, for every nonempty finite set $S$, $\tau(S) \in S$ and $p_j w_j \le p_{\tau(S)}
w_{\tau(S)}$ for every $j \in S$: the policy that chooses $\tau(S)$ whatever the number of attempts
left is greedy.

Source: derived here. -/
theorem exists_isGreedy [Nonempty ι] (p w : ι → ℝ) :
    ∃ τ : Finset ι → ι, IsGreedy p w fun _ ↦ τ := by
  choose! f hf using fun (S : Finset ι) (hS : S.Nonempty) ↦
    S.exists_max_image (fun j ↦ p j * w j) hS
  exact ⟨f, fun _ S hS ↦ (hf S hS).1, fun _ S hS j hj ↦ (hf S hS).2 j hj⟩

/-! ### The greedy order is optimal -/

-- The best value: `V*(0, S) = 0`, `V*(b+1, ∅) = 0` and
-- `V*(b+1, S) = max_{j ∈ S} p_j (w_j + V*(b, S \ {j})) + (1 - p_j) V*(b, S)`.
private noncomputable def optValue (p w : ι → ℝ) : ℕ → Finset ι → ℝ
  | 0, _ => 0
  | b + 1, S =>
    if h : S.Nonempty then
      S.sup' h fun j ↦ p j * (w j + optValue p w b (S.erase j)) + (1 - p j) * optValue p w b S
    else 0

-- The value of trying `j` first and then playing the best.
private noncomputable def firstValue (p w : ι → ℝ) (b : ℕ) (S : Finset ι) (j : ι) : ℝ :=
  p j * (w j + optValue p w b (S.erase j)) + (1 - p j) * optValue p w b S

private theorem optValue_succ (p w : ι → ℝ) (b : ℕ) {S : Finset ι} (h : S.Nonempty) :
    optValue p w (b + 1) S = S.sup' h (firstValue p w b S) := by
  simp only [optValue, h, ↓reduceDIte]
  rfl

-- Trying any unsolved question first is at most the best value.
private theorem firstValue_le (p w : ι → ℝ) (b : ℕ) {S : Finset ι} {k : ι} (hk : k ∈ S) :
    firstValue p w b S k ≤ optValue p w (b + 1) S := by
  rw [optValue_succ p w b ⟨k, hk⟩]
  exact le_sup' (firstValue p w b S) hk

-- The exchange: for a question `j` with the largest `p_j w_j` in `S`, trying `j` first is at least
-- as good as trying any other unsolved question first.
private theorem firstValue_le_greedy {p w : ι → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    ∀ b (S : Finset ι) (j : ι), j ∈ S → (∀ i ∈ S, p i * w i ≤ p j * w j) →
      ∀ k ∈ S, firstValue p w b S k ≤ firstValue p w b S j := by
  intro b
  induction b with
  | zero =>
    intro S j _ hj k hk
    simp only [firstValue, optValue]
    linarith [hj k hk]
  | succ b ih =>
    intro S j hjS hj k hkS
    by_cases hkj : k = j
    · rw [hkj]
    -- At level `b + 1`, the best value is attained by any greedy first choice.
    have hopt : ∀ T : Finset ι, ∀ m ∈ T, (∀ i ∈ T, p i * w i ≤ p m * w m) →
        optValue p w (b + 1) T = firstValue p w b T m := by
      intro T m hmT hm
      refine le_antisymm ?_ (firstValue_le p w b hmT)
      rw [optValue_succ p w b ⟨m, hmT⟩]
      exact sup'_le _ _ fun i hi ↦ ih T m hmT hm i hi
    have hjk : j ∈ S.erase k := mem_erase.2 ⟨Ne.symm hkj, hjS⟩
    have hkj' : k ∈ S.erase j := mem_erase.2 ⟨hkj, hkS⟩
    have e1 := hopt (S.erase k) j hjk (fun i hi ↦ hj i (mem_of_mem_erase hi))
    have e2 := hopt S j hjS hj
    have l1 := firstValue_le p w b hkj'
    have l2 := firstValue_le p w b hkS
    have hcomm : (S.erase k).erase j = (S.erase j).erase k := erase_right_comm
    simp only [firstValue] at e1 e2 l1 l2 ⊢
    rw [hcomm] at e1
    set V := optValue p w b
    set U := optValue p w (b + 1)
    have a1 := mul_le_mul_of_nonneg_left l1 (hp j).1
    have a2 := mul_le_mul_of_nonneg_left l2 (by linarith [(hp j).2] : (0 : ℝ) ≤ 1 - p j)
    -- Trying `k` then `j` and trying `j` then `k` give the same value after two attempts.
    have key : p k * (w k + U (S.erase k)) + (1 - p k) * U S =
        p j * w j + p j * (p k * (w k + V ((S.erase j).erase k)) + (1 - p k) * V (S.erase j)) +
          (1 - p j) * (p k * (w k + V (S.erase k)) + (1 - p k) * V S) := by
      rw [e1, e2]
      ring
    rw [key]
    nlinarith [a1, a2]

-- At every level, the best value is attained by any greedy first choice.
private theorem optValue_eq_greedy {p w : ι → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (b : ℕ)
    {S : Finset ι} {j : ι} (hjS : j ∈ S) (hj : ∀ i ∈ S, p i * w i ≤ p j * w j) :
    optValue p w (b + 1) S = firstValue p w b S j := by
  refine le_antisymm ?_ (firstValue_le p w b hjS)
  rw [optValue_succ p w b ⟨j, hjS⟩]
  exact sup'_le _ _ fun i hi ↦ firstValue_le_greedy hp b S j hjS hj i hi

-- Every policy has at most the best value.
private theorem policyValue_le_opt {p w : ι → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    {π : ℕ → Finset ι → ι} (hπ : IsValid π) :
    ∀ b (S : Finset ι), policyValue p w π b S ≤ optValue p w b S := by
  intro b
  induction b with
  | zero => intro S; simp [policyValue, optValue]
  | succ b ih =>
    intro S
    by_cases hS : S.Nonempty
    · have hj := hπ b S hS
      refine le_trans ?_ (firstValue_le p w b hj)
      simp only [policyValue, hS, ↓reduceIte, firstValue]
      have a1 := mul_le_mul_of_nonneg_left (ih (S.erase (π (b + 1) S))) (hp (π (b + 1) S)).1
      have a2 := mul_le_mul_of_nonneg_left (ih S)
        (by linarith [(hp (π (b + 1) S)).2] : (0 : ℝ) ≤ 1 - p (π (b + 1) S))
      nlinarith [a1, a2]
    · simp [policyValue, optValue, hS]

-- Every greedy policy has the best value.
private theorem policyValue_greedy {p w : ι → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    {σ : ℕ → Finset ι → ι} (hσ : IsGreedy p w σ) :
    ∀ b (S : Finset ι), policyValue p w σ b S = optValue p w b S := by
  intro b
  induction b with
  | zero => intro S; simp [policyValue, optValue]
  | succ b ih =>
    intro S
    by_cases hS : S.Nonempty
    · rw [optValue_eq_greedy hp b (hσ.1 b S hS) (hσ.2 b S hS)]
      simp only [policyValue, hS, ↓reduceIte, firstValue, ih]
    · simp [policyValue, optValue, hS]

/-- **Trying an unsolved question with the largest probability times value is optimal, for every
number of attempts.** Let each question $j$ of a type $\iota$ have a probability $p_j$ of being
solved at each attempt, independently of the results of all the previous attempts, and a value
$w_j$, earned once, when it is first solved. A policy chooses, from the number $b \ge 1$ of
attempts left and the nonempty finite set $S$ of unsolved questions, a question of $S$ to try, so
it always tries a question while one is unsolved. The expected value of a policy $\pi$ is given by
$V_\pi(0, S) = 0$, $V_\pi(b, \emptyset) = 0$ and, for $S \ne \emptyset$,
$V_\pi(b + 1, S) = p_j \bigl(w_j + V_\pi(b, S \setminus \{j\})\bigr) + (1 - p_j) V_\pi(b, S)$,
where $j$ is the question that $\pi$ chooses with $b + 1$ attempts left and the set $S$. A policy
is greedy if it always chooses an unsolved question with the largest $p_j w_j$. Assume
$0 \le p_j \le 1$ for every $j$.

1. For every policy $\pi$, every greedy policy $\sigma$, every $b$ and every $S$:
   $V_\pi(b, S) \le V_\sigma(b, S)$.
2. Any two greedy policies have the same value at every $b$ and $S$.

So every greedy policy is optimal among the policies that choose from the number of attempts left
and the set of unsolved questions, and the choice among ties does not matter. The number of
attempts left does not enter the condition that defines a greedy policy.

Source: derived here. Index rules, which allocate effort among several projects by a number attached
to each project, are the subject of J. Gittins, K. Glazebrook and R. Weber, *Multi-armed Bandit
Allocation Indices*, Wiley, 2011 (not read; unverified). -/
theorem policyValue_le_greedy {p w : ι → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    (∀ π σ : ℕ → Finset ι → ι, IsValid π → IsGreedy p w σ →
      ∀ b S, policyValue p w π b S ≤ policyValue p w σ b S) ∧
    ∀ σ σ' : ℕ → Finset ι → ι, IsGreedy p w σ → IsGreedy p w σ' →
      ∀ b S, policyValue p w σ b S = policyValue p w σ' b S := by
  refine ⟨fun π σ hπ hσ b S ↦ ?_, fun σ σ' hσ hσ' b S ↦ ?_⟩
  · rw [policyValue_greedy hp hσ]
    exact policyValue_le_opt hp hπ b S
  · rw [policyValue_greedy hp hσ, policyValue_greedy hp hσ']

/-! ### Solving all the questions -/

-- The first choice does not matter: for every unsolved `j`, trying `j` first and then following
-- `π` gives the same probability as following `π`.
private theorem solveAllProb_first {p : ι → ℝ} {π : ℕ → Finset ι → ι} (hπ : IsValid π) :
    ∀ b (S : Finset ι) (j : ι), j ∈ S →
      solveAllProb p π (b + 1) S =
        p j * solveAllProb p π b (S.erase j) + (1 - p j) * solveAllProb p π b S := by
  intro b
  induction b with
  | zero =>
    intro S j hj
    have hS : S.Nonempty := ⟨j, hj⟩
    set m := π 1 S with hm
    have hmS : m ∈ S := hπ 0 S hS
    simp only [solveAllProb, hS, ↓reduceIte, ← hm, hS.ne_empty, mul_zero, add_zero]
    by_cases hjm : j = m
    · rw [hjm]
    -- Both erasures are nonempty: each contains the other question.
    have h1 : S.erase m ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨j, mem_erase.2 ⟨hjm, hj⟩⟩
    have h2 : S.erase j ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.1 ⟨m, mem_erase.2 ⟨Ne.symm hjm, hmS⟩⟩
    simp [h1, h2]
  | succ b ih =>
    intro S j hj
    have hS : S.Nonempty := ⟨j, hj⟩
    set m := π (b + 2) S with hm
    have hmS : m ∈ S := hπ (b + 1) S hS
    rw [show solveAllProb p π (b + 1 + 1) S =
      p m * solveAllProb p π (b + 1) (S.erase m) + (1 - p m) * solveAllProb p π (b + 1) S by
        simp only [solveAllProb, hS, ↓reduceIte, ← hm]]
    by_cases hjm : j = m
    · rw [hjm]
    have hjm' : j ∈ S.erase m := mem_erase.2 ⟨hjm, hj⟩
    have hmj' : m ∈ S.erase j := mem_erase.2 ⟨Ne.symm hjm, hmS⟩
    have hj' := ih S j hj
    have hm' := ih S m hmS
    rw [ih (S.erase m) j hjm', ih (S.erase j) m hmj', erase_right_comm (s := S) (a := m) (b := j)]
    linear_combination (1 - p m) * hj' - (1 - p j) * hm'

/-- **The probability of solving all the questions within the budget is the same for every order.**
For each question $j$ of a type $\iota$, let $p_j$ be a real number; when $0 \le p_j \le 1$ it is
the probability that an attempt at $j$ is right, independently of the results of all the previous
attempts. A policy chooses, from the number $b \ge 1$ of attempts left and the nonempty finite set
$S$ of unsolved questions, a question of $S$ to try, so it always tries a question while one is
unsolved. For a policy $\pi$ let $P_\pi(b, S)$ be given by $P_\pi(0, S) = 1$ if $S = \emptyset$ and
$0$ otherwise, $P_\pi(b, \emptyset) = 1$ and, for $S \ne \emptyset$,
$P_\pi(b + 1, S) = p_j P_\pi(b, S \setminus \{j\}) + (1 - p_j) P_\pi(b, S)$, where $j$ is the
question that $\pi$ chooses with $b + 1$ attempts left and the set $S$; when all the $p_j$ are in
$[0, 1]$, this is the probability that $\pi$ solves all the questions of $S$ within $b$ attempts.
Then for any two policies $\pi$ and $\pi'$, every $b$ and every $S$:
$P_\pi(b, S) = P_{\pi'}(b, S)$.

Source: derived here. -/
theorem solveAllProb_eq (p : ι → ℝ) {π π' : ℕ → Finset ι → ι} (hπ : IsValid π)
    (hπ' : IsValid π') (b : ℕ) (S : Finset ι) : solveAllProb p π b S = solveAllProb p π' b S := by
  induction b generalizing S with
  | zero => simp [solveAllProb]
  | succ b ih =>
    by_cases hS : S.Nonempty
    · rw [solveAllProb_first hπ b S (π' (b + 1) S) (hπ' b S hS), ih, ih]
      simp only [solveAllProb, hS, ↓reduceIte]
    · simp [solveAllProb, hS]

end Cslib.MachineLearning.VerifiableRewards.RetryOrder
