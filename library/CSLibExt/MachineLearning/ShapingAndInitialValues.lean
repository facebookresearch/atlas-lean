/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# Shaping the rewards is the same as starting elsewhere

To help a learner one can add to each reward the change $\gamma \Phi(s') - \Phi(s)$ of a potential
$\Phi$ of the states, a hint on how close the goal is. What does this change for a learner that
updates a table of action values? For a table updated by temporal differences, shaping by a
potential that vanishes at terminal states changes nothing that a different choice of the initial
table would not change.

Let $S$ and $A$ be sets of states and actions, $T$ a set of terminal states, $\gamma$ a real
discount and $\alpha_t(s, a)$ real steps. A transition $(s, a, r, s')$ updates the table $q$ at
$(s, a)$ only: $q(s, a) \leftarrow q(s, a) + \alpha (r + \gamma v_t(q(s', \cdot)) - q(s, a))$, where
$v_t(q(s', \cdot))$ is read as $0$ when $s'$ is terminal. The value maps satisfy
$v_t(x + c) = v_t(x) + c$ for every row $x$ and constant $c$: the maximum (Q-learning), the mean
under a policy (expected SARSA), the value at a given next action (SARSA), a soft maximum. The
shaped reward is $r + \gamma \Phi(s') - \Phi(s)$.

* `learn_shape`: if $\Phi = 0$ on $T$, then on every sequence of transitions the table of the
  learner with the original rewards started from $q_0 + \Phi$ (that is $q_0(s, a) + \Phi(s)$) is at
  every time the table of the learner with shaped rewards started from $q_0$, plus $\Phi$.
* `run_shape`: if, moreover, each action is chosen from the row of the current state by a rule that
  does not change when a constant is added to the row (greedy with a fixed tie rule, softmax,
  ε-greedy with given random numbers), then, with the same environment and the same random numbers,
  the two learners are in the same state and choose the same action at every time.
* `update_shape_terminal`: after a transition into a terminal state, the difference at the visited
  pair is off by exactly $\alpha \gamma \Phi(s')$, so the equivalence fails when
  $\alpha \gamma \Phi(s') \ne 0$.

The results are for tables, one number per state and action, and for potentials that do not
depend on time.

## Implementation notes

All statements are identities on finite sequences of updates, proved by induction on time. The
environment and the rule are functions of time; their dependence on time carries the random
numbers. After a step, the next current state is given by a function of time and of the state
reached, for instance a restart after a terminal state.

## References

* E. Wiewiora, *Potential-Based Shaping and Q-Value Initialization are Equivalent*, Journal of
  Artificial Intelligence Research 19, 2003 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.ShapingAndInitialValues

variable {S A : Type*}

/-- **Transition.** For sets of states $S$ and actions $A$, a transition $(s, a, r, s')$: a state
$s$, the action $a$ taken in it, the real reward $r$ received and the next state $s'$.

Source: introduced here. -/
structure Transition (S A : Type*) where
  /-- The state in which the action is taken. -/
  state : S
  /-- The action taken. -/
  action : A
  /-- The reward received. -/
  reward : ℝ
  /-- The next state. -/
  next : S

/-- **Shaped transition.** For a real $\gamma$, a potential $\Phi : S \to \mathbb{R}$ and a
transition $(s, a, r, s')$, the transition $(s, a, r + \gamma \Phi(s') - \Phi(s), s')$.

Source: introduced here. -/
def shape (γ : ℝ) (Φ : S → ℝ) (τ : Transition S A) : Transition S A :=
  { τ with reward := τ.reward + γ * Φ τ.next - Φ τ.state }

variable [DecidableEq S] [DecidableEq A]

/-- **One update of a table.** Let $S$ and $A$ be sets of states and actions, $T \subseteq S$ a set
of terminal states and $\gamma$ a real discount. A transition $(s, a, r, s')$ updates a table $q : S
\times A \to \mathbb{R}$ with a real step $\alpha$ and a map $v$ from rows $A \to \mathbb{R}$ to
real numbers at the pair $(s, a)$ only, to $q(s, a) + \alpha (r + \gamma v(q(s', \cdot)) - q(s,
a))$, where $v(q(s', \cdot))$ is read as $0$ when $s' \in T$. The other entries of the table do not
change.

Source: introduced here. -/
noncomputable def update (γ : ℝ) (term : S → Prop) [DecidablePred term] (v : (A → ℝ) → ℝ)
    (α : ℝ) (τ : Transition S A) (q : S → A → ℝ) : S → A → ℝ :=
  fun s a => if s = τ.state ∧ a = τ.action then
    q s a + α * (τ.reward + γ * (if term τ.next then 0 else v (q τ.next)) - q s a) else q s a

/-- **Tables along a sequence of transitions.** Let $S$ and $A$ be sets of states and actions, $T
\subseteq S$ a set of terminal states and $\gamma$ a real discount. A transition $(s, a, r, s')$
updates a table $q : S \times A \to \mathbb{R}$ with a real step $\alpha$ and a map $v$ from rows $A
\to \mathbb{R}$ to real numbers at the pair $(s, a)$ only, to $q(s, a) + \alpha (r + \gamma v(q(s',
\cdot)) - q(s, a))$, where $v(q(s', \cdot))$ is read as $0$ when $s' \in T$. For transitions
$\tau_0, \tau_1, \dots$, steps $\alpha_k(s, a)$ and maps $v_k$, the table at time $0$ is $q_0$, and
the table at time $k + 1$ is the update of the table at time $k$ on $\tau_k = (s_k, a_k, r_k, s'_k)$
with the step $\alpha_k(s_k, a_k)$ and the map $v_k$.

Source: introduced here. -/
noncomputable def learn (γ : ℝ) (term : S → Prop) [DecidablePred term] (v : ℕ → (A → ℝ) → ℝ)
    (α : ℕ → S → A → ℝ) (τ : ℕ → Transition S A) (q₀ : S → A → ℝ) : ℕ → S → A → ℝ
  | 0 => q₀
  | t + 1 => update γ term (v t) (α t (τ t).state (τ t).action) (τ t) (learn γ term v α τ q₀ t)

/-- **Run of a table learner.** Let $S$ and $A$ be sets of states and actions, $T \subseteq S$ a set
of terminal states and $\gamma$ a real discount. A transition $(s, a, r, s')$ updates a table $q : S
\times A \to \mathbb{R}$ with a real step $\alpha$ and a map $v$ from rows $A \to \mathbb{R}$ to
real numbers at the pair $(s, a)$ only, to $q(s, a) + \alpha (r + \gamma v(q(s', \cdot)) - q(s,
a))$, where $v(q(s', \cdot))$ is read as $0$ when $s' \in T$. Let $\alpha_t(s, a)$ be steps, $v_t$
maps from rows to real numbers, $c_t$ rules that choose an action from a row, $e_t(s, a)$ an
environment that gives a reward and a next state, and $\kappa_t$ a map from the state reached to the
next current state. The run from $s_0$ and $q_0$ is in the state $s_0$ with the table $q_0$ at time
$0$; at time $t$, in the state $s_t$ with the table $q_t$, it takes $a_t = c_t(q_t(s_t, \cdot))$,
receives $(r_t, s'_t) = e_t(s_t, a_t)$, updates $q_t$ on $(s_t, a_t, r_t, s'_t)$ with the step
$\alpha_t(s_t, a_t)$ and the map $v_t$, and moves to $s_{t+1} = \kappa_t(s'_t)$.

Source: introduced here. -/
noncomputable def run (γ : ℝ) (term : S → Prop) [DecidablePred term] (v : ℕ → (A → ℝ) → ℝ)
    (α : ℕ → S → A → ℝ) (choose : ℕ → (A → ℝ) → A) (env : ℕ → S → A → ℝ × S)
    (cont : ℕ → S → S) (s₀ : S) (q₀ : S → A → ℝ) : ℕ → S × (S → A → ℝ)
  | 0 => (s₀, q₀)
  | t + 1 =>
    let s := (run γ term v α choose env cont s₀ q₀ t).1
    let q := (run γ term v α choose env cont s₀ q₀ t).2
    let a := choose t (q s)
    let e := env t s a
    (cont t e.2, update γ term (v t) (α t s a) ⟨s, a, e.1, e.2⟩ q)

omit [DecidableEq S] [DecidableEq A] in
/-- **Environment with shaped rewards.** For a real $\gamma$, a potential $\Phi : S \to \mathbb{R}$
and an environment that gives at time $t$, in the state $s$ after the action $a$, a reward $r$ and a
next state $s'$, the environment that gives the reward $r + \gamma \Phi(s') - \Phi(s)$ and the same
next state.

Source: introduced here. -/
def shapeEnv (γ : ℝ) (Φ : S → ℝ) (env : ℕ → S → A → ℝ × S) : ℕ → S → A → ℝ × S :=
  fun t s a => ((env t s a).1 + γ * Φ (env t s a).2 - Φ s, (env t s a).2)

/-! ### One update -/

-- One update with shaped rewards from `q` and with the original rewards from `q + Φ` keep the
-- difference `Φ`, when the value map commutes with constants and `Φ` vanishes at terminal states.
private lemma update_shape (γ : ℝ) (term : S → Prop) [DecidablePred term] {v : (A → ℝ) → ℝ}
    (hv : ∀ q c, v (fun a => q a + c) = v q + c) (α : ℝ) (τ : Transition S A) (q : S → A → ℝ)
    {Φ : S → ℝ} (hΦ : ∀ s, term s → Φ s = 0) (s : S) (a : A) :
    update γ term v α (shape γ Φ τ) q s a + Φ s =
      update γ term v α τ (fun s a => q s a + Φ s) s a := by
  by_cases h : s = τ.state ∧ a = τ.action
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hterm : term τ.next
    · simp only [update, shape, and_self, ite_true, hterm, hΦ _ hterm]
      ring
    · simp only [update, shape, and_self, ite_true, hterm, ite_false, hv]
      ring
  · simp only [update, shape, h, ite_false]

/-- **When the potential vanishes at terminal states and the value maps commute with constants, on
every sequence of transitions the table of the learner with the original rewards from $q_0 + \Phi$
is at every time the table of the learner with shaped rewards from $q_0$, plus $\Phi$.** Let $S$
and $A$ be sets of states and actions with decidable equality, $T \subseteq S$ a decidable set of
terminal states, $\gamma$ a real number, and $\Phi : S \to \mathbb{R}$ a potential with
$\Phi(s) = 0$ for every $s \in T$. A transition $(s, a, r, s')$ updates a table
$q : S \times A \to \mathbb{R}$ at the pair $(s, a)$ only, with a real step $\alpha$, to
$q(s, a) + \alpha (r + \gamma v(q(s', \cdot)) - q(s, a))$, where $v(q(s', \cdot))$ is read as $0$
when $s' \in T$; its shaped version is $(s, a, r + \gamma \Phi(s') - \Phi(s), s')$. The value maps
$v_t$, one for each time $t$, send rows $A \to \mathbb{R}$ to real numbers and satisfy
$v_t(x + c) = v_t(x) + c$ for every row $x$ and every constant $c$. Let $(s_k, a_k, r_k, s'_k)$,
$k \ge 0$, be any sequence of transitions and $\alpha_k(s, a)$ real steps; the update at time $k$
uses the step $\alpha_k(s_k, a_k)$ and the value map $v_k$. Let $q^{\mathrm{sh}}_t$ be the table
after the first $t$ shaped transitions from $q_0$, and $q_t$ the table after the first $t$ original
transitions from $(s, a) \mapsto q_0(s, a) + \Phi(s)$. Then
$q^{\mathrm{sh}}_t(s, a) + \Phi(s) = q_t(s, a)$ for every $t$, $s$ and $a$.

Source: that a learner with shaped rewards and a learner whose initial table is raised by the
potential make the same updates throughout learning, for Q-learning on the same experience, is the
theorem of E. Wiewiora, *Potential-Based Shaping and Q-Value Initialization are Equivalent*, Journal
of Artificial Intelligence Research 19, 2003 (not read; unverified). Derived here: the case of the
other value maps that commute with constants, with its proof. -/
theorem learn_shape (γ : ℝ) (term : S → Prop) [DecidablePred term] {v : ℕ → (A → ℝ) → ℝ}
    (hv : ∀ t q c, v t (fun a => q a + c) = v t q + c) (α : ℕ → S → A → ℝ)
    (τ : ℕ → Transition S A) (q₀ : S → A → ℝ) {Φ : S → ℝ} (hΦ : ∀ s, term s → Φ s = 0)
    (t : ℕ) (s : S) (a : A) :
    learn γ term v α (fun k => shape γ Φ (τ k)) q₀ t s a + Φ s =
      learn γ term v α τ (fun s a => q₀ s a + Φ s) t s a := by
  induction t generalizing s a with
  | zero => rfl
  | succ t ih =>
    have hq : learn γ term v α τ (fun s a => q₀ s a + Φ s) t =
        fun s a => learn γ term v α (fun k => shape γ Φ (τ k)) q₀ t s a + Φ s := by
      funext s a
      exact (ih s a).symm
    simp only [learn]
    rw [hq]
    exact update_shape γ term (hv t) _ (τ t) _ hΦ s a

-- The two runs are in the same state at every time, and their tables differ by the potential.
private lemma run_shape_state_table (γ : ℝ) (term : S → Prop) [DecidablePred term]
    {v : ℕ → (A → ℝ) → ℝ} (hv : ∀ t q c, v t (fun a => q a + c) = v t q + c)
    (α : ℕ → S → A → ℝ)
    {choose : ℕ → (A → ℝ) → A} (hchoose : ∀ t q c, choose t (fun a => q a + c) = choose t q)
    (env : ℕ → S → A → ℝ × S) (cont : ℕ → S → S) (s₀ : S) (q₀ : S → A → ℝ) {Φ : S → ℝ}
    (hΦ : ∀ s, term s → Φ s = 0) (t : ℕ) :
    (run γ term v α choose (shapeEnv γ Φ env) cont s₀ q₀ t).1 =
        (run γ term v α choose env cont s₀ (fun s a => q₀ s a + Φ s) t).1 ∧
      ∀ s a, (run γ term v α choose (shapeEnv γ Φ env) cont s₀ q₀ t).2 s a + Φ s =
        (run γ term v α choose env cont s₀ (fun s a => q₀ s a + Φ s) t).2 s a := by
  induction t with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨hs, hq⟩ := ih
    set x := run γ term v α choose (shapeEnv γ Φ env) cont s₀ q₀ t with hx
    set y := run γ term v α choose env cont s₀ (fun s a => q₀ s a + Φ s) t with hy
    have hqy : y.2 = fun s a => x.2 s a + Φ s := by
      funext s a
      exact (hq s a).symm
    have hact : choose t (y.2 y.1) = choose t (x.2 x.1) := by
      rw [hqy, ← hs]
      exact hchoose t (x.2 x.1) (Φ x.1)
    have hA : run γ term v α choose (shapeEnv γ Φ env) cont s₀ q₀ (t + 1) =
        (cont t (env t x.1 (choose t (x.2 x.1))).2,
          update γ term (v t) (α t x.1 (choose t (x.2 x.1)))
            (shape γ Φ ⟨x.1, choose t (x.2 x.1), (env t x.1 (choose t (x.2 x.1))).1,
              (env t x.1 (choose t (x.2 x.1))).2⟩) x.2) := rfl
    have hB : run γ term v α choose env cont s₀ (fun s a => q₀ s a + Φ s) (t + 1) =
        (cont t (env t y.1 (choose t (y.2 y.1))).2,
          update γ term (v t) (α t y.1 (choose t (y.2 y.1)))
            ⟨y.1, choose t (y.2 y.1), (env t y.1 (choose t (y.2 y.1))).1,
              (env t y.1 (choose t (y.2 y.1))).2⟩ y.2) := rfl
    rw [hA, hB, hact, ← hs, hqy]
    exact ⟨rfl, fun s a => update_shape γ term (hv t) _ _ x.2 hΦ s a⟩

/-- **When the potential vanishes at terminal states, the value maps commute with constants and the
action rule ignores constants, the learner with shaped rewards from $q_0$ and the learner with the
original rewards from $q_0 + \Phi$ visit the same states and choose the same actions at every
time.** Let $S$ and $A$ be sets of states and actions with decidable equality, $T \subseteq S$ a
decidable set of terminal states, $\gamma$ a real number, and $\Phi : S \to \mathbb{R}$ a potential
with $\Phi(s) = 0$ for every $s \in T$. A transition $(s, a, r, s')$ updates a table
$q : S \times A \to \mathbb{R}$ at the pair $(s, a)$ only, with a real step $\alpha$, to
$q(s, a) + \alpha (r + \gamma v(q(s', \cdot)) - q(s, a))$, where $v(q(s', \cdot))$ is read as $0$
when $s' \in T$; its shaped version is $(s, a, r + \gamma \Phi(s') - \Phi(s), s')$. The value maps
$v_t$, one for each time $t$, send rows $A \to \mathbb{R}$ to real numbers and satisfy
$v_t(x + c) = v_t(x) + c$ for every row $x$ and every constant $c$. Let $\alpha_t(s, a)$ be real
steps, let $c_t$ choose an action from a row with $c_t(x + c) = c_t(x)$ for every row $x$ and
constant $c$, let an environment give at time $t$, in state $s$ after action $a$, a reward and a
next state $e_t(s, a)$, and let $\kappa_t$ map the state reached to the next current state. A run
from $s_0$ and $q_0$ is in state $s_t$ with table $q_t$ at time $t$: it takes
$a_t = c_t(q_t(s_t, \cdot))$, receives $(r_t, s'_t) = e_t(s_t, a_t)$, updates $q_t$ on
$(s_t, a_t, r_t, s'_t)$ with the step $\alpha_t(s_t, a_t)$ and the value map $v_t$, and moves to
$s_{t+1} = \kappa_t(s'_t)$. Compare the run from $s_0$ and $q_0$ in the environment with shaped
rewards $r + \gamma \Phi(s') - \Phi(s)$ with the run from $s_0$ and $q_0 + \Phi$ in the original
environment. Then at every time $t$:

1. the two runs are in the same state;
2. they choose the same action;
3. the table of the first plus $\Phi(s)$ is the table of the second at every $s$ and $a$.

Source: that for Q-learning, under a broad class of policies, which ignore a constant added to a
row, the two learners behave in the same way is the theorem of E. Wiewiora, *Potential-Based Shaping
and Q-Value Initialization are Equivalent*, Journal of Artificial Intelligence Research 19, 2003
(not read; unverified). Derived here: the case of the other value maps that commute with constants,
with its proof. -/
theorem run_shape (γ : ℝ) (term : S → Prop) [DecidablePred term] {v : ℕ → (A → ℝ) → ℝ}
    (hv : ∀ t q c, v t (fun a => q a + c) = v t q + c) (α : ℕ → S → A → ℝ)
    {choose : ℕ → (A → ℝ) → A} (hchoose : ∀ t q c, choose t (fun a => q a + c) = choose t q)
    (env : ℕ → S → A → ℝ × S) (cont : ℕ → S → S) (s₀ : S) (q₀ : S → A → ℝ) {Φ : S → ℝ}
    (hΦ : ∀ s, term s → Φ s = 0) (t : ℕ) :
    (run γ term v α choose (shapeEnv γ Φ env) cont s₀ q₀ t).1 =
        (run γ term v α choose env cont s₀ (fun s a => q₀ s a + Φ s) t).1 ∧
      choose t ((run γ term v α choose (shapeEnv γ Φ env) cont s₀ q₀ t).2
          (run γ term v α choose (shapeEnv γ Φ env) cont s₀ q₀ t).1) =
        choose t ((run γ term v α choose env cont s₀ (fun s a => q₀ s a + Φ s) t).2
          (run γ term v α choose env cont s₀ (fun s a => q₀ s a + Φ s) t).1) ∧
      ∀ s a, (run γ term v α choose (shapeEnv γ Φ env) cont s₀ q₀ t).2 s a + Φ s =
        (run γ term v α choose env cont s₀ (fun s a => q₀ s a + Φ s) t).2 s a := by
  obtain ⟨hs, hq⟩ := run_shape_state_table γ term hv α hchoose env cont s₀ q₀ hΦ t
  refine ⟨hs, ?_, hq⟩
  rw [← hs]
  have hqy : (run γ term v α choose env cont s₀ (fun s a => q₀ s a + Φ s) t).2 =
      fun s a => (run γ term v α choose (shapeEnv γ Φ env) cont s₀ q₀ t).2 s a + Φ s := by
    funext s a
    exact (hq s a).symm
  rw [hqy]
  exact (hchoose t _ _).symm

/-! ### A terminal state with nonzero potential -/

/-- **After a transition into a terminal state $s'$, the learner with shaped rewards from $q$ plus
$\Phi(s)$ equals the learner with the original rewards from $q + \Phi$ plus
$\alpha \gamma \Phi(s')$ at the visited pair.** Let $S$ and $A$ be sets of states and actions with
decidable equality, $T \subseteq S$ a decidable set of terminal states, $\gamma$ and $\alpha$ real
numbers, $v$ a map from rows $A \to \mathbb{R}$ to real numbers, $\Phi : S \to \mathbb{R}$ and
$q : S \times A \to \mathbb{R}$. A transition $(s, a, r, s')$ updates a table $p$ at $(s, a)$ to
$p(s, a) + \alpha (r + \gamma v(p(s', \cdot)) - p(s, a))$, with $v(p(s', \cdot))$ read as $0$ when
$s' \in T$, and its shaped version is $(s, a, r + \gamma \Phi(s') - \Phi(s), s')$. If $s' \in T$,
then the shaped update of $q$ at $(s, a)$ plus $\Phi(s)$ equals the original update of
$(s, a) \mapsto q(s, a) + \Phi(s)$ at $(s, a)$ plus $\alpha \gamma \Phi(s')$.

Source: derived here. -/
theorem update_shape_terminal (γ : ℝ) (term : S → Prop) [DecidablePred term] (v : (A → ℝ) → ℝ)
    (α : ℝ) (τ : Transition S A) (hτ : term τ.next) (q : S → A → ℝ) (Φ : S → ℝ) :
    update γ term v α (shape γ Φ τ) q τ.state τ.action + Φ τ.state =
      update γ term v α τ (fun s a => q s a + Φ s) τ.state τ.action + α * γ * Φ τ.next := by
  simp only [update, shape, and_self, ite_true, hτ]
  ring

end Cslib.MachineLearning.ShapingAndInitialValues
