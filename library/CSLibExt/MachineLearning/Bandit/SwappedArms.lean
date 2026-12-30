/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two arms whose laws are known up to their order

Two arms have known reward laws on a finite set of outcomes, but you do not know which is which.
Does it ever help to look further ahead than the next round? No: the greedy policy, which plays the
arm whose hypothesis has the larger updated weight (arm $0$ on ties), is optimal among all
deterministic policies for every finite horizon, every prior and every pair of laws in the swap
structure.

There are two hypotheses, $k = 0$ and $k = 1$, with weights $w_0, w_1 \ge 0$: prior probabilities,
or any nonnegative weights. Outcomes lie in a finite set with rewards $\rho(r)$. A table $p_k(a, r)$
gives a real weight for outcome $r$ of arm $a$ under hypothesis $k$, interpreted as its probability
when the table is a probability law. In the swap structure, two laws $F$ and $G$ with means $\mu_F
\ge \mu_G$ are given, and under the hypothesis $k$ the arm $k$ has the law $F$ and the other arm the
law $G$. A deterministic policy maps the history of the earlier rounds to an arm. Its value over $n$
rounds is the sum over the hypotheses of $w_k$ times its expected total reward under the hypothesis
$k$.

* `Policy`: a deterministic policy, from the history of the earlier rounds to an arm.
* `Policy.after`: the policy after a first round.
* `value`: the value of a policy over $n$ rounds, by a recursion over the rounds.
* `goodPlays`: the weighted play-count functional for the arm indexed by the hypothesis.
* `posterior`: the weights of the hypotheses after a history.
* `greedy`: the policy that plays the arm whose hypothesis has the larger updated weight, given the
  outcomes so far (arm $0$ on ties).
* `swapLaw`: the swap structure of two laws $F$ and $G$.
* `isGreatest_value_greedy`: in the swap structure, for laws $F$ and $G$ with $\mu_F \ge \mu_G$,
  nonnegative weights and every $n \ge 0$, the greedy policy has the largest value over $n$ rounds
  among all deterministic policies.
* `value_eq_goodPlays`: in the swap structure, for tables of total mass $1$, real weights and every
  $n \ge 0$, the value of every policy is $(w_0+w_1)n\mu_G$ plus $\mu_F-\mu_G$ times its
  weighted play-count functional for the arm indexed by the hypothesis.
* `exampleLaw`, `exampleReward`, `examplePrior`, `tryOnce`: an example without the swap structure.
* `greedy_not_optimal_example`: in this example the greedy policy has the value $n/2$, trying the
  uncertain arm once has the value $(13n - 7)/20$ for $n \ge 1$, and trying once is better for every
  $n \ge 3$.

**Reading.** When the two laws are known and only their order is unknown, the policy that chooses
the hypothesis of larger updated weight is optimal among deterministic policies for every finite
horizon. By the play-count identity, for probability laws, nonnegative weights and $\mu_F>\mu_G$,
maximizing value is the same as maximizing the weighted expected number of plays of the better arm.
Without the swap structure greedy optimality can fail: in the example an arm with a known reward
$1/2$ is compared with an arm that pays $1$ for every play with probability $3/10$ and $0$ for every
play otherwise, and trying the second arm once beats the greedy policy from $n = 3$ rounds on.

## References

* D. Feldman, *Contributions to the "two-armed bandit" problem*, Annals of Mathematical Statistics
  33 (1962).
* D. A. Berry and B. Fristedt, *Bandit Problems: Sequential Allocation of Experiments*, Chapman and
  Hall, 1985.
* T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.SwappedArms

variable {R : Type*} [Fintype R]

/-- **Deterministic policy for two arms.** For a set $R$ of outcomes, a map that sends each
$t \ge 0$ and each history of the first $t$ rounds, the arm played and the outcome seen in each
round, oldest first, to the arm played in round $t$.

Source: the policies of the two-armed bandit of D. Feldman, *Contributions to the "two-armed bandit"
problem*, Annals of Mathematical Statistics 33 (1962); written here as maps from histories to arms.
-/
abbrev Policy (R : Type*) := (t : ℕ) → (Fin t → Fin 2 × R) → Fin 2

/-- **Policy after a first round.** For a policy $\sigma$, an arm $a$ and an outcome $r$, the policy
that plays, after a history $h$ of $t$ rounds, the arm that $\sigma$ plays in round $t + 1$ after
the first round $(a, r)$ followed by $h$.

Source: introduced here as notation. -/
def Policy.after (σ : Policy R) (a : Fin 2) (r : R) : Policy R :=
  fun t h => σ (t + 1) (Fin.cons (α := fun _ => Fin 2 × R) (a, r) h)

/-- **Value of a deterministic policy over $n$ rounds.** For a finite set $R$ of outcomes with
rewards $\rho(r)$, real numbers $p_k(a,r)$, interpreted for probability tables as the probability of
outcome $r$ of arm $a$ under hypothesis $k\in\{0,1\}$, real weights $w_0, w_1$ on the hypotheses, a
policy $\sigma$ and $n \ge 0$, the number $V_n(\sigma, w)$ given by $V_0 = 0$ and $$V_{n+1}(\sigma,
w) = \sum_k w_k \sum_r p_k(a, r) \rho(r) + \sum_r V_n(\sigma_{a, r}, w^{a, r}),$$ where $a$ is the
arm that $\sigma$ plays in the first round, $\sigma_{a, r}$ is the policy after the first round $(a,
r)$ and $w^{a, r}_k = w_k p_k(a, r)$. For laws $p_k(a, \cdot)$ and nonnegative weights it stands for
the sum over the hypotheses of $w_k$ times the expected total reward of $\sigma$ over $n$ rounds
under the hypothesis $k$.

Source: in substance the expected reward of a policy in D. Feldman, *Contributions to the "two-armed
bandit" problem*, Annals of Mathematical Statistics 33 (1962); written here as a recursion over the
rounds. -/
noncomputable def value (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ) :
    Policy R → (Fin 2 → ℝ) → ℕ → ℝ
  | _, _, 0 => 0
  | σ, w, n + 1 => (∑ k, w k * ∑ r, law k (σ 0 Fin.elim0) r * rew r) +
      ∑ r, value law rew (σ.after (σ 0 Fin.elim0) r)
        (fun k => w k * law k (σ 0 Fin.elim0) r) n

/-- **Weighted count of plays of the arm indexed by the hypothesis.** For real numbers $p_k(a,r)$,
real weights $w_0,w_1$, a policy $\sigma$ and $n\ge0$, the number $N_n(\sigma,w)$ given by $N_0=0$
and $N_{n+1}(\sigma,w)=w_a+\sum_rN_n(\sigma_{a,r},w^{a,r})$, where $a$ is the arm played first and
$w^{a,r}_k=w_kp_k(a,r)$. For probability tables and nonnegative weights it stands for the sum over
$k$ of $w_k$ times the expected number of plays of arm $k$ under hypothesis $k$. In the swap
structure arm $k$ has law $F$ under hypothesis $k$, even when $F=G$.

Source: introduced here as notation. -/
noncomputable def goodPlays (law : Fin 2 → Fin 2 → R → ℝ) :
    Policy R → (Fin 2 → ℝ) → ℕ → ℝ
  | _, _, 0 => 0
  | σ, w, n + 1 => w (σ 0 Fin.elim0) +
      ∑ r, goodPlays law (σ.after (σ 0 Fin.elim0) r) (fun k => w k * law k (σ 0 Fin.elim0) r) n

/-- **Weights of the hypotheses after a history.** For real numbers $p_k(a, r)$, as in the value,
real weights $w_0,w_1$ and a history of $t$ rounds with arms $a_s$ and outcomes $r_s$, the numbers
$w_k\prod_{s<t}p_k(a_s,r_s)$ for $k\in\{0,1\}$. For probability tables and prior probabilities,
dividing by their sum gives the posterior probabilities at histories of positive probability. If
both updated weights vanish, the greedy policy chooses arm $0$.

Source: introduced here as notation. -/
def posterior (law : Fin 2 → Fin 2 → R → ℝ) (w : Fin 2 → ℝ) {t : ℕ} (h : Fin t → Fin 2 × R)
    (k : Fin 2) : ℝ :=
  w k * ∏ s, law k (h s).1 (h s).2

/-- **Greedy policy.** For real numbers $p_k(a, r)$, as in the value, and real weights $w_0, w_1$,
the policy that plays, after a history, the arm $0$ when the weight of the hypothesis $0$ after this
history is at least that of the hypothesis $1$, and the arm $1$ otherwise. For probability tables
and prior probabilities, in the swap structure it stands for the policy that plays the arm more
likely to have the law $F$ given the outcomes so far, arm $0$ on ties and when both updated weights
vanish.

Source: in substance the myopic rule of D. Feldman, *Contributions to the "two-armed bandit"
problem*, Annals of Mathematical Statistics 33 (1962); written here with the weights of the
hypotheses. -/
noncomputable def greedy (law : Fin 2 → Fin 2 → R → ℝ) (w : Fin 2 → ℝ) : Policy R :=
  fun _ h => if posterior law w h 1 ≤ posterior law w h 0 then 0 else 1

/-- **Two laws in an unknown order.** For two real functions $f$ and $g$ on a set of outcomes, the
table that gives the arm $a$ under the hypothesis $k \in \{0, 1\}$ the function $f$ if $k = a$ and
$g$ otherwise: under the hypothesis $k$, the arm $k$ has the law $f$ and the other arm the law $g$.

Source: the two-armed bandit of D. Feldman, *Contributions to the "two-armed bandit" problem*,
Annals of Mathematical Statistics 33 (1962). -/
def swapLaw (f g : R → ℝ) : Fin 2 → Fin 2 → R → ℝ := fun k a => if k = a then f else g

/-! ### General facts -/

-- The value under one hypothesis.
private noncomputable def hv (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ) :
    Policy R → Fin 2 → ℕ → ℝ
  | _, _, 0 => 0
  | σ, k, n + 1 =>
    ∑ r, law k (σ 0 Fin.elim0) r * (rew r + hv law rew (σ.after (σ 0 Fin.elim0) r) k n)

-- The value is linear in the weights.
private theorem value_eq_sum_hv (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ) (n : ℕ) :
    ∀ (σ : Policy R) (w : Fin 2 → ℝ), value law rew σ w n = ∑ k, w k * hv law rew σ k n := by
  induction n with
  | zero => intro σ w; simp [value, hv]
  | succ n ih =>
    intro σ w
    simp only [value, hv, ih]
    simp only [Fin.sum_univ_two, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    ring_nf


omit [Fintype R] in
-- The greedy rule in the first round.
private theorem greedy_zero (law : Fin 2 → Fin 2 → R → ℝ) (w : Fin 2 → ℝ) (h : Fin 0 → Fin 2 × R) :
    greedy law w 0 h = if w 1 ≤ w 0 then 0 else 1 := by
  simp [greedy, posterior]

omit [Fintype R] in
-- After one round the greedy rule is the greedy rule of the updated weights.
private theorem greedy_after (law : Fin 2 → Fin 2 → R → ℝ) (w : Fin 2 → ℝ) (a : Fin 2) (r : R) :
    (greedy law w).after a r = greedy law (fun k => w k * law k a r) := by
  funext t h
  have hp : ∀ k, posterior law w (Fin.cons (α := fun _ => Fin 2 × R) (a, r) h) k =
      posterior law (fun k => w k * law k a r) h k := by
    intro k
    simp only [posterior, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  simp only [Policy.after, greedy, hp]

-- Play `a` in the first round, then the greedy rule of the weights `w`.
private noncomputable def firstThen (law : Fin 2 → Fin 2 → R → ℝ) (a : Fin 2) (w : Fin 2 → ℝ) :
    Policy R
  | 0 => fun _ => a
  | t + 1 => fun h => greedy law w (t + 1) h

omit [Fintype R] in
-- The continuation of `firstThen`.
private theorem firstThen_after (law : Fin 2 → Fin 2 → R → ℝ) (a b : Fin 2) (w : Fin 2 → ℝ)
    (r : R) : (firstThen law a w).after b r = greedy law (fun k => w k * law k b r) := by
  rw [← greedy_after]
  rfl

-- One round of the value, for a policy whose first arm is `a`.
private theorem value_succ_eq (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ) (σ : Policy R)
    {a : Fin 2} (h0 : σ 0 Fin.elim0 = a) (w : Fin 2 → ℝ) (n : ℕ) :
    value law rew σ w (n + 1) = (∑ k, w k * ∑ r, law k a r * rew r) +
      ∑ r, value law rew (σ.after a r) (fun k => w k * law k a r) n := by
  subst h0
  rfl

-- One round of the value under one hypothesis, for a policy whose first arm is `a`.
private theorem hv_succ_eq (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ) (σ : Policy R)
    {a : Fin 2} (h0 : σ 0 Fin.elim0 = a) (k : Fin 2) (n : ℕ) :
    hv law rew σ k (n + 1) = ∑ r, law k a r * (rew r + hv law rew (σ.after a r) k n) := by
  subst h0
  rfl

-- Bounded values.
private theorem abs_hv_le (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ)
    (hlaw : ∀ k a r, 0 ≤ law k a r) (hsum : ∀ k a, ∑ r, law k a r = 1) (k : Fin 2) (n : ℕ) :
    ∀ σ : Policy R, |hv law rew σ k n| ≤ n * ∑ r, |rew r| := by
  induction n with
  | zero => intro σ; simp [hv]
  | succ n ih =>
    intro σ
    set a := σ 0 Fin.elim0
    have hM : 0 ≤ ∑ r, |rew r| := Finset.sum_nonneg fun r _ => abs_nonneg _
    have hle1 : ∀ r, law k a r ≤ 1 := fun r => by
      rw [← hsum k a]
      exact Finset.single_le_sum (fun r _ => hlaw k a r) (Finset.mem_univ r)
    calc |hv law rew σ k (n + 1)|
        = |∑ r, law k a r * (rew r + hv law rew (σ.after a r) k n)| := rfl
      _ ≤ ∑ r, law k a r * (|rew r| + n * ∑ r, |rew r|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
          rw [abs_mul, abs_of_nonneg (hlaw k a r)]
          refine mul_le_mul_of_nonneg_left ?_ (hlaw k a r)
          exact (abs_add_le _ _).trans (add_le_add le_rfl (ih _))
      _ = ∑ r, law k a r * |rew r| + n * ∑ r, |rew r| := by
          rw [Finset.sum_congr rfl fun r _ => mul_add (law k a r) _ _, Finset.sum_add_distrib,
            ← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ r, |rew r| + n * ∑ r, |rew r| := by
          gcongr with r
          exact mul_le_of_le_one_left (abs_nonneg _) (hle1 r)
      _ = (n + 1 : ℕ) * ∑ r, |rew r| := by push_cast; ring


/-! ### The mirror -/

-- The mirror of a policy: the two arms exchanged.
private def mirror (σ : Policy R) : Policy R :=
  fun t h => Fin.rev (σ t fun s => (Fin.rev (h s).1, (h s).2))

omit [Fintype R] in
private theorem swapLaw_rev (f g : R → ℝ) (k a : Fin 2) :
    swapLaw f g k (Fin.rev a) = swapLaw f g (Fin.rev k) a := by
  fin_cases k <;> fin_cases a <;> rfl

private theorem sum_rev (F : Fin 2 → ℝ) : ∑ k, F (Fin.rev k) = ∑ k, F k :=
  Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin 2)) F

omit [Fintype R] in
private theorem mirror_zero (σ : Policy R) : mirror σ 0 Fin.elim0 = Fin.rev (σ 0 Fin.elim0) := by
  simp only [mirror]
  congr 2
  funext s
  exact s.elim0

omit [Fintype R] in
private theorem mirror_after (σ : Policy R) (a : Fin 2) (r : R) :
    (mirror σ).after (Fin.rev a) r = mirror (σ.after a r) := by
  funext t h
  simp only [Policy.after, mirror]
  congr 2
  funext s
  refine Fin.cases ?_ (fun i => ?_) s
  · simp
  · simp

-- The value of the mirror policy for the exchanged weights.
private theorem value_mirror (f g : R → ℝ) (rew : R → ℝ) (n : ℕ) :
    ∀ (σ : Policy R) (w : Fin 2 → ℝ),
      value (swapLaw f g) rew (mirror σ) (fun k => w (Fin.rev k)) n =
        value (swapLaw f g) rew σ w n := by
  induction n with
  | zero => intro σ w; rfl
  | succ n ih =>
    intro σ w
    rw [value_succ_eq _ _ _ (mirror_zero σ), value_succ_eq _ _ σ rfl]
    congr 1
    · rw [← sum_rev (fun k => w k * ∑ r, swapLaw f g k (σ 0 Fin.elim0) r * rew r)]
      simp only [swapLaw_rev]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [mirror_after, ← ih (σ.after (σ 0 Fin.elim0) r)]
      congr 1
      funext k
      rw [swapLaw_rev]


/-! ### Playing the first arm first -/

-- The value under one hypothesis of `firstThen`.
private theorem hv_firstThen (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ) (a : Fin 2)
    (w : Fin 2 → ℝ) (k : Fin 2) (n : ℕ) :
    hv law rew (firstThen law a w) k (n + 1) =
      ∑ r, law k a r * (rew r + hv law rew (greedy law (fun j => w j * law j a r)) k n) := by
  rw [hv_succ_eq _ _ _ (a := a) rfl]
  simp only [firstThen_after]

-- The greedy rule is `firstThen` of its first arm.
private theorem hv_greedy (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ) (w : Fin 2 → ℝ)
    (k : Fin 2) (n : ℕ) :
    hv law rew (greedy law w) k (n + 1) =
      hv law rew (firstThen law (if w 1 ≤ w 0 then 0 else 1) w) k (n + 1) := by
  rw [hv_succ_eq _ _ _ (greedy_zero law w Fin.elim0), hv_firstThen]
  simp only [greedy_after]

omit [Fintype R] in
private theorem swapLaw_zero_zero (f g : R → ℝ) : swapLaw f g 0 0 = f := by simp [swapLaw]

omit [Fintype R] in
private theorem swapLaw_zero_one (f g : R → ℝ) : swapLaw f g 0 1 = g := by simp [swapLaw]

-- Under the first hypothesis, playing the first arm first and then the greedy rule earns at least
-- as much as playing the second arm first and then the greedy rule.
private theorem hv_firstThen_one_le {f g : R → ℝ} (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (hf1 : ∑ r, f r = 1) (hg1 : ∑ r, g r = 1) (rew : R → ℝ)
    (hμ : ∑ r, g r * rew r ≤ ∑ r, f r * rew r) (n : ℕ) :
    ∀ w : Fin 2 → ℝ, hv (swapLaw f g) rew (firstThen (swapLaw f g) 1 w) 0 (n + 1) ≤
      hv (swapLaw f g) rew (firstThen (swapLaw f g) 0 w) 0 (n + 1) := by
  induction n with
  | zero =>
    intro w
    rw [hv_firstThen, hv_firstThen, swapLaw_zero_zero, swapLaw_zero_one]
    simp only [hv, add_zero]
    exact hμ
  | succ n ih =>
    intro w
    -- the greedy value lies between the two values
    have hbetween : ∀ v : Fin 2 → ℝ,
        hv (swapLaw f g) rew (firstThen (swapLaw f g) 1 v) 0 (n + 1) ≤
          hv (swapLaw f g) rew (greedy (swapLaw f g) v) 0 (n + 1) ∧
        hv (swapLaw f g) rew (greedy (swapLaw f g) v) 0 (n + 1) ≤
          hv (swapLaw f g) rew (firstThen (swapLaw f g) 0 v) 0 (n + 1) := by
      intro v
      rw [hv_greedy]
      split_ifs
      · exact ⟨ih v, le_rfl⟩
      · exact ⟨le_rfl, ih v⟩
    rw [hv_firstThen, hv_firstThen, swapLaw_zero_zero, swapLaw_zero_one]
    calc ∑ s, g s * (rew s + hv (swapLaw f g) rew
            (greedy (swapLaw f g) (fun j => w j * swapLaw f g j 1 s)) 0 (n + 1))
        ≤ ∑ s, g s * (rew s + hv (swapLaw f g) rew
            (firstThen (swapLaw f g) 0 (fun j => w j * swapLaw f g j 1 s)) 0 (n + 1)) := by
          gcongr with s
          · exact hg s
          · exact (hbetween _).2
      _ = ∑ r, f r * (rew r + hv (swapLaw f g) rew
            (firstThen (swapLaw f g) 1 (fun j => w j * swapLaw f g j 0 r)) 0 (n + 1)) := by
          simp only [hv_firstThen, swapLaw_zero_zero, swapLaw_zero_one, mul_add,
            Finset.mul_sum, Finset.sum_add_distrib]
          have h1 : ∑ s, ∑ r, g s * (f r * rew r) = ∑ r, f r * rew r := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hg1, one_mul]
          have h2 : ∑ r, ∑ s, f r * (g s * rew s) = ∑ s, g s * rew s := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hf1, one_mul]
          have h3 : ∑ s, ∑ r, g s * (f r * hv (swapLaw f g) rew (greedy (swapLaw f g)
                fun j => w j * swapLaw f g j 1 s * swapLaw f g j 0 r) 0 n) =
              ∑ r, ∑ s, f r * (g s * hv (swapLaw f g) rew (greedy (swapLaw f g)
                fun j => w j * swapLaw f g j 0 r * swapLaw f g j 1 s) 0 n) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            have hw : (fun j => w j * swapLaw f g j 1 s * swapLaw f g j 0 r) =
                fun j => w j * swapLaw f g j 0 r * swapLaw f g j 1 s := by
              funext j
              ring
            rw [hw]
            ring
          rw [h1, h2, h3]
          ring
      _ ≤ ∑ r, f r * (rew r + hv (swapLaw f g) rew
            (greedy (swapLaw f g) (fun j => w j * swapLaw f g j 0 r)) 0 (n + 1)) := by
          gcongr with r
          · exact hf r
          · exact (hbetween _).1


/-! ### The greedy rule is optimal -/

-- The value of playing `a` first and then the greedy rule of the updated weights.
private noncomputable def qv (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ) (n : ℕ)
    (w : Fin 2 → ℝ) (a : Fin 2) : ℝ :=
  (∑ k, w k * ∑ r, law k a r * rew r) +
    ∑ r, value law rew (greedy law (fun j => w j * law j a r)) (fun j => w j * law j a r) n

private theorem value_greedy_succ (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ)
    (w : Fin 2 → ℝ) (n : ℕ) :
    value law rew (greedy law w) w (n + 1) = qv law rew n w (if w 1 ≤ w 0 then 0 else 1) := by
  rw [value_succ_eq _ _ _ (greedy_zero law w Fin.elim0)]
  simp only [greedy_after, qv]

private theorem value_firstThen_succ (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ) (a : Fin 2)
    (w v : Fin 2 → ℝ) (n : ℕ) :
    value law rew (firstThen law a w) v (n + 1) = (∑ k, v k * ∑ r, law k a r * rew r) +
      ∑ r, value law rew (greedy law (fun j => w j * law j a r)) (fun j => v j * law j a r) n := by
  rw [value_succ_eq _ _ _ (a := a) rfl]
  simp only [firstThen_after]

-- The greedy rule is optimal over the horizon `n`, for all nonnegative weights.
private def IsOpt (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ) (n : ℕ) : Prop :=
  ∀ w : Fin 2 → ℝ, (∀ k, 0 ≤ w k) → ∀ σ : Policy R,
    value law rew σ w n ≤ value law rew (greedy law w) w n

-- `qv` lies above every linear function given by `firstThen`, with contact at its weights.
private theorem qv_ge {law : Fin 2 → Fin 2 → R → ℝ} {rew : R → ℝ} {n : ℕ}
    (hopt : IsOpt law rew n) (hlaw : ∀ k a r, 0 ≤ law k a r) (a : Fin 2) (w : Fin 2 → ℝ)
    {v : Fin 2 → ℝ} (hv0 : ∀ k, 0 ≤ v k) :
    ∑ k, v k * hv law rew (firstThen law a w) k (n + 1) ≤ qv law rew n v a := by
  rw [← value_eq_sum_hv, value_firstThen_succ, qv]
  gcongr with r
  exact hopt _ (fun k => mul_nonneg (hv0 k) (hlaw k a r)) _

private theorem qv_eq (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ) (n : ℕ) (w : Fin 2 → ℝ)
    (a : Fin 2) : qv law rew n w a = ∑ k, w k * hv law rew (firstThen law a w) k (n + 1) := by
  rw [← value_eq_sum_hv, value_firstThen_succ, qv]

-- The optimal value does not change when the hypotheses are exchanged.
private theorem value_greedy_rev {f g : R → ℝ} {rew : R → ℝ} {n : ℕ}
    (hopt : IsOpt (swapLaw f g) rew n) {w : Fin 2 → ℝ} (hw : ∀ k, 0 ≤ w k) :
    value (swapLaw f g) rew (greedy (swapLaw f g) fun k => w (Fin.rev k)) (fun k => w (Fin.rev k)) n
      = value (swapLaw f g) rew (greedy (swapLaw f g) w) w n := by
  apply le_antisymm
  · have h := value_mirror f g rew n (greedy (swapLaw f g) fun k => w (Fin.rev k))
      (fun k => w (Fin.rev k))
    simp only [Fin.rev_rev] at h
    rw [← h]
    exact hopt w hw _
  · rw [← value_mirror f g rew n (greedy (swapLaw f g) w) w]
    exact hopt _ (fun k => hw _) _

private theorem qv_rev {f g : R → ℝ} (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r) {rew : R → ℝ}
    {n : ℕ} (hopt : IsOpt (swapLaw f g) rew n) {w : Fin 2 → ℝ} (hw : ∀ k, 0 ≤ w k) (a : Fin 2) :
    qv (swapLaw f g) rew n (fun k => w (Fin.rev k)) (Fin.rev a) = qv (swapLaw f g) rew n w a := by
  have hlaw : ∀ k a r, 0 ≤ swapLaw f g k a r := by
    intro k a r
    unfold swapLaw
    split_ifs
    · exact hf r
    · exact hg r
  simp only [qv]
  congr 1
  · rw [← sum_rev (fun k => w k * ∑ r, swapLaw f g k a r * rew r)]
    simp only [swapLaw_rev]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hfun : (fun j => w (Fin.rev j) * swapLaw f g j (Fin.rev a) r) =
        fun j => (fun j => w j * swapLaw f g j a r) (Fin.rev j) := by
      funext j
      rw [swapLaw_rev]
    rw [hfun]
    exact value_greedy_rev hopt (fun k => mul_nonneg (hw k) (hlaw k a r))


-- The main step: with more weight on the first hypothesis, the first arm is the better first move.
private theorem qv_one_le {f g : R → ℝ} (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (hf1 : ∑ r, f r = 1) (hg1 : ∑ r, g r = 1) {rew : R → ℝ}
    (hμ : ∑ r, g r * rew r ≤ ∑ r, f r * rew r) {n : ℕ} (hopt : IsOpt (swapLaw f g) rew n)
    {w : Fin 2 → ℝ} (hy : 0 ≤ w 1) (hyx : w 1 ≤ w 0) :
    qv (swapLaw f g) rew n w 1 ≤ qv (swapLaw f g) rew n w 0 := by
  have hlaw : ∀ k a r, 0 ≤ swapLaw f g k a r := by
    intro k a r
    unfold swapLaw
    split_ifs
    · exact hf r
    · exact hg r
  have hsum : ∀ k a, ∑ r, swapLaw f g k a r = 1 := by
    intro k a
    unfold swapLaw
    split_ifs
    · exact hf1
    · exact hg1
  set x := w 0
  set y := w 1
  set M := ∑ r, |rew r|
  let W : ℝ → Fin 2 → ℝ := fun t => ![t, y]
  have hW0 : ∀ t, W t 0 = t := fun t => rfl
  have hW1 : ∀ t, W t 1 = y := fun t => rfl
  have hWnn : ∀ t, 0 ≤ t → ∀ k, 0 ≤ W t k := by
    intro t ht k
    fin_cases k
    · exact ht
    · exact hy
  have hWx : W x = w := by
    funext k
    fin_cases k <;> rfl
  -- the values under the first hypothesis of the two first moves
  let A : ℝ → ℝ := fun t => hv (swapLaw f g) rew (firstThen (swapLaw f g) 0 (W t)) 0 (n + 1)
  let B : ℝ → ℝ := fun t => hv (swapLaw f g) rew (firstThen (swapLaw f g) 1 (W t)) 0 (n + 1)
  have hAB : ∀ t, B t ≤ A t := fun t => hv_firstThen_one_le hf hg hf1 hg1 rew hμ n (W t)
  have hB : ∀ t, |B t| ≤ (n + 1 : ℕ) * M := fun t => abs_hv_le _ _ hlaw hsum 0 (n + 1) _
  let D : ℝ → ℝ := fun t => qv (swapLaw f g) rew n (W t) 0 - qv (swapLaw f g) rew n (W t) 1
  -- one step along the weight of the first hypothesis
  have hstep : ∀ s t, 0 ≤ s → s ≤ t → (t - s) * (B s - B t) ≤ D t - D s := by
    intro s t hs hst
    have ht : 0 ≤ t := hs.trans hst
    have e1 := qv_ge hopt hlaw 0 (W s) (hWnn t ht)
    have e2 := qv_eq (swapLaw f g) rew n (W s) 0
    have e3 := qv_ge hopt hlaw 1 (W t) (hWnn s hs)
    have e4 := qv_eq (swapLaw f g) rew n (W t) 1
    simp only [Fin.sum_univ_two, hW0, hW1] at e1 e2 e3 e4
    have hAB' := hAB s
    simp only [D]
    nlinarith
  -- the symmetric point
  have hDy : D y = 0 := by
    have hWy : (fun k => W y (Fin.rev k)) = W y := by
      funext k
      fin_cases k <;> rfl
    have h := qv_rev hf hg hopt (hWnn y hy) 1
    rw [hWy] at h
    simp only [D]
    rw [show Fin.rev (1 : Fin 2) = 0 from rfl] at h
    rw [h, sub_self]
  -- the telescoping sum over `N` equal steps
  have hN : ∀ N : ℕ, 0 < N → -((x - y) * (2 * ((n + 1 : ℕ) * M)) / N) ≤ D x := by
    intro N hNpos
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    set h := (x - y) / N with hh
    have hh0 : 0 ≤ h := div_nonneg (by linarith) hNr.le
    let τ : ℕ → ℝ := fun i => y + i * h
    have hτ : ∀ i, 0 ≤ τ i := fun i => by positivity
    have hsumD : ∑ i ∈ range N, (D (τ (i + 1)) - D (τ i)) = D (τ N) - D (τ 0) :=
      Finset.sum_range_sub (fun i => D (τ i)) N
    have hsumB : ∑ i ∈ range N, h * (B (τ i) - B (τ (i + 1))) = h * (B (τ 0) - B (τ N)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => B (τ i)) N]
    have hle : ∑ i ∈ range N, h * (B (τ i) - B (τ (i + 1))) ≤
        ∑ i ∈ range N, (D (τ (i + 1)) - D (τ i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := hstep (τ i) (τ (i + 1)) (hτ i) (by simp only [τ]; push_cast; linarith)
      have e : τ (i + 1) - τ i = h := by simp only [τ]; push_cast; ring
      rwa [e] at this
    rw [hsumD, hsumB] at hle
    have hτ0 : τ 0 = y := by simp [τ]
    have hτN : τ N = x := by
      simp only [τ, hh]
      field_simp
      ring
    rw [hτ0, hτN, hDy, sub_zero] at hle
    have hb1 := hB y
    have hb2 := hB x
    rw [abs_le] at hb1 hb2
    have : -(h * (2 * ((n + 1 : ℕ) * M))) ≤ h * (B y - B x) := by nlinarith
    calc -((x - y) * (2 * ((n + 1 : ℕ) * M)) / N) = -(h * (2 * ((n + 1 : ℕ) * M))) := by
          rw [hh]; ring
      _ ≤ D x := this.trans hle
  have hDx : 0 ≤ D x := by
    by_contra hneg
    push Not at hneg
    set C := (x - y) * (2 * ((n + 1 : ℕ) * M))
    obtain ⟨N, hN'⟩ := exists_nat_gt (C / -D x)
    have hNpos : 0 < N := by
      have hC : 0 ≤ C := by positivity
      have : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hC (by linarith)) hN'
      exact_mod_cast this
    have h1 := hN N hNpos
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    rw [div_lt_iff₀ (by linarith)] at hN'
    rw [neg_le, le_div_iff₀ hNr] at h1
    nlinarith
  simp only [D, hWx] at hDx
  linarith

-- The greedy rule is optimal for every horizon.
private theorem isOpt_swapLaw {f g : R → ℝ} (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (hf1 : ∑ r, f r = 1) (hg1 : ∑ r, g r = 1) (rew : R → ℝ)
    (hμ : ∑ r, g r * rew r ≤ ∑ r, f r * rew r) (n : ℕ) : IsOpt (swapLaw f g) rew n := by
  have hlaw : ∀ k a r, 0 ≤ swapLaw f g k a r := by
    intro k a r
    unfold swapLaw
    split_ifs
    · exact hf r
    · exact hg r
  induction n with
  | zero => intro w _ σ; rfl
  | succ n ih =>
    intro w hw σ
    rw [value_succ_eq _ _ σ rfl, value_greedy_succ]
    calc _ ≤ qv (swapLaw f g) rew n w (σ 0 Fin.elim0) := by
          simp only [qv]
          gcongr with r
          exact ih _ (fun k => mul_nonneg (hw k) (hlaw k _ r)) _
      _ ≤ _ := by
          split_ifs with h
          · rcases Fin.exists_fin_two.mp ⟨σ 0 Fin.elim0, rfl⟩ with h0 | h0 <;> rw [h0]
            exact qv_one_le hf hg hf1 hg1 hμ ih (hw 1) h
          · push Not at h
            rcases Fin.exists_fin_two.mp ⟨σ 0 Fin.elim0, rfl⟩ with h0 | h0 <;> rw [h0]
            · have e := qv_one_le hf hg hf1 hg1 hμ ih (w := fun k => w (Fin.rev k)) (hw 0) h.le
              rw [show (1 : Fin 2) = Fin.rev 0 from rfl, qv_rev hf hg ih hw,
                show (0 : Fin 2) = Fin.rev 1 from rfl, qv_rev hf hg ih hw] at e
              exact e


/-- **Two arms with laws $F$ and $G$, $\mu_F \ge \mu_G$, in an unknown order: for nonnegative
weights and every $n \ge 0$, the greedy policy has the largest value over $n$ rounds among all
deterministic policies.** Let $R$ be a finite set of outcomes with rewards $\rho(r)$, and let $F$
and $G$ be laws on $R$, given by $f(r), g(r) \ge 0$ with $\sum_r f(r) = \sum_r g(r) = 1$ and
$\mu_G = \sum_r g(r) \rho(r) \le \mu_F = \sum_r f(r) \rho(r)$. Under the hypothesis $k \in \{0, 1\}$
the arm $k$ has the law $F$ and the other arm the law $G$, and the hypotheses have weights $w_0, w_1
\ge 0$: prior probabilities, or any nonnegative weights. The value over $n$ rounds of a
deterministic policy, a map from the history of the earlier rounds to an arm, is the sum over the
hypotheses of $w_k$ times its expected total reward under the hypothesis $k$. Then for every $n\ge0$
the greedy policy, which plays the arm whose hypothesis has the larger updated weight (arm $0$ on
ties), has the largest value over $n$ rounds among all deterministic policies.

Source: in substance D. Feldman, *Contributions to the "two-armed bandit" problem*, Annals of
Mathematical Statistics 33 (1962), for two known distributions; laws on finitely many outcomes are a
case. Treated in D. A. Berry and B. Fristedt, *Bandit Problems: Sequential Allocation of
Experiments*, Chapman and Hall, 1985. A finite recursive proof is given here. -/
theorem isGreatest_value_greedy {f g : R → ℝ} (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (hf1 : ∑ r, f r = 1) (hg1 : ∑ r, g r = 1) (rew : R → ℝ)
    (hμ : ∑ r, g r * rew r ≤ ∑ r, f r * rew r) {w : Fin 2 → ℝ} (hw : ∀ k, 0 ≤ w k) (n : ℕ) :
    IsGreatest (Set.range fun σ : Policy R => value (swapLaw f g) rew σ w n)
      (value (swapLaw f g) rew (greedy (swapLaw f g) w) w n) :=
  ⟨⟨_, rfl⟩, by
    rintro _ ⟨σ, rfl⟩
    exact isOpt_swapLaw hf hg hf1 hg1 rew hμ n w hw σ⟩

/-! ### The value through the arm indexed by the hypothesis -/

/-- **In the swap structure, for tables of total mass $1$, the value of a deterministic policy over
$n$ rounds is $(w_0+w_1)n\mu_G$ plus $\mu_F-\mu_G$ times its weighted play-count functional.** Let
$R$ be a finite set of outcomes with rewards $\rho(r)$, let $f,g$ be real functions on $R$ with
$\sum_r f(r)=\sum_r g(r)=1$, and let arm $k$ have $f$ and the other arm $g$ under hypothesis
$k\in\{0,1\}$. For real weights $w_0,w_1$, every deterministic policy and every $n\ge0$, its
value is $(w_0+w_1)n\mu_G+(\mu_F-\mu_G)N_n$, where $N_n$ is defined by the play-count recursion.
For probability laws and nonnegative weights it stands for the sum over $k$ of
$w_k$ times the expected number of plays of arm $k$ under hypothesis $k$.

Source: for probability laws and policies that observe only rewards, this also follows from the
regret decomposition of T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge University
Press, 2020, Lemma 4.5, applied under each hypothesis. Derived here: the form for policies that
observe outcomes, for real tables of total mass $1$ and real weights, with its proof. -/
theorem value_eq_goodPlays {f g : R → ℝ} (hf1 : ∑ r, f r = 1) (hg1 : ∑ r, g r = 1)
    (rew : R → ℝ) (σ : Policy R) (w : Fin 2 → ℝ) (n : ℕ) :
    value (swapLaw f g) rew σ w n = (w 0 + w 1) * n * ∑ r, g r * rew r +
      (∑ r, f r * rew r - ∑ r, g r * rew r) * goodPlays (swapLaw f g) σ w n := by
  induction n generalizing σ w with
  | zero => simp [value, goodPlays]
  | succ n ih =>
    rw [value_succ_eq _ _ σ rfl]
    simp only [goodPlays, ih]
    generalize σ 0 Fin.elim0 = a
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Fin.sum_univ_two,
      add_mul]
    fin_cases a <;> simp [swapLaw, hf1, hg1] <;> ring

/-! ### Without the swap structure -/

/-- **Outcome tables of the example.** On the outcomes $0, 1, 2$: under the hypothesis $0$, the arm
$0$ gives the outcome $2$ and the arm $1$ the outcome $1$, surely; under the hypothesis $1$, the arm
$0$ gives the outcome $0$ and the arm $1$ the outcome $1$, surely.

Source: introduced here as notation. -/
def exampleLaw : Fin 2 → Fin 2 → Fin 3 → ℝ :=
  fun k a r => if r = ![![2, 1], ![0, 1]] k a then 1 else 0

/-- **Rewards of the example.** The outcomes $0, 1, 2$ have the rewards $0$, $1/2$ and $1$.

Source: introduced here as notation. -/
noncomputable def exampleReward : Fin 3 → ℝ := ![0, 1 / 2, 1]

/-- **Prior of the example.** The hypotheses $0$ and $1$ have the probabilities $3/10$ and $7/10$.

Source: introduced here as notation. -/
noncomputable def examplePrior : Fin 2 → ℝ := ![3 / 10, 7 / 10]

/-- **Trying the uncertain arm once.** On the outcomes $0, 1, 2$, the policy that plays the arm $0$
in the first round, and then the arm $0$ in every round if the first outcome was $2$, and the arm
$1$ in every round otherwise.

Source: introduced here as notation. -/
def tryOnce : Policy (Fin 3)
  | 0 => fun _ => 0
  | _ + 1 => fun h => if (h 0).2 = 2 then 0 else 1

-- The value with zero weights is zero.
private theorem value_zero_weights (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ) (σ : Policy R)
    (n : ℕ) : value law rew σ (fun _ => 0) n = 0 := by
  rw [value_eq_sum_hv]
  simp

-- The value of a policy that plays one arm in every round.
private theorem value_const (law : Fin 2 → Fin 2 → R → ℝ) (rew : R → ℝ) (b : Fin 2)
    (hsum : ∀ k, ∑ r, law k b r = 1) (n : ℕ) :
    ∀ w : Fin 2 → ℝ, value law rew (fun _ _ => b) w n = n * ∑ k, w k * ∑ r, law k b r * rew r := by
  induction n with
  | zero => intro w; simp [value]
  | succ n ih =>
    intro w
    rw [value_succ_eq _ _ _ (a := b) rfl]
    have hafter : ∀ r, Policy.after (fun _ _ => b : Policy R) b r = (fun _ _ => b : Policy R) :=
      fun r => rfl
    simp only [hafter, ih]
    have hs : ∑ r, (n : ℝ) * ∑ k, w k * law k b r * ∑ r', law k b r' * rew r' =
        n * ∑ k, w k * ∑ r, law k b r * rew r := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
    rw [hs]
    push_cast
    ring

private theorem exampleLaw_one (k : Fin 2) (r : Fin 3) :
    exampleLaw k 1 r = if r = 1 then 1 else 0 := by
  fin_cases k <;> rfl

private theorem exampleLaw_zero_zero (r : Fin 3) : exampleLaw 0 0 r = if r = 2 then 1 else 0 :=
  rfl

private theorem exampleLaw_one_zero (r : Fin 3) : exampleLaw 1 0 r = if r = 0 then 1 else 0 :=
  rfl

private theorem exampleLaw_sum (b k : Fin 2) : ∑ r, exampleLaw k b r = 1 := by
  fin_cases b <;> fin_cases k <;> simp [exampleLaw]

private theorem value_greedy_example (n : ℕ) :
    value exampleLaw exampleReward (greedy exampleLaw examplePrior) examplePrior n = n / 2 := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have h0 : greedy exampleLaw examplePrior 0 Fin.elim0 = 1 := by
      rw [greedy_zero]
      norm_num [examplePrior]
    rw [value_succ_eq _ _ _ h0]
    simp only [greedy_after]
    have hcont : ∀ r, value exampleLaw exampleReward
        (greedy exampleLaw fun k => examplePrior k * exampleLaw k 1 r)
        (fun k => examplePrior k * exampleLaw k 1 r) n = if r = 1 then (n : ℝ) / 2 else 0 := by
      intro r
      by_cases hr : r = 1
      · have hw : (fun k => examplePrior k * exampleLaw k 1 r) = examplePrior := by
          funext k
          simp [exampleLaw_one, hr]
        rw [hw, ih]
        simp [hr]
      · have hw : (fun k => examplePrior k * exampleLaw k 1 r) = fun _ => 0 := by
          funext k
          simp [exampleLaw_one, hr]
        rw [hw, value_zero_weights]
        simp [hr]
    simp only [hcont]
    simp [Fin.sum_univ_two, exampleLaw_one, examplePrior, exampleReward]
    ring

private theorem value_tryOnce_example (n : ℕ) :
    value exampleLaw exampleReward tryOnce examplePrior (n + 1) = (13 * (n + 1 : ℕ) - 7) / 20 := by
  rw [value_succ_eq _ _ tryOnce (a := 0) rfl]
  have hcont : ∀ r, value exampleLaw exampleReward (tryOnce.after 0 r)
      (fun k => examplePrior k * exampleLaw k 0 r) n =
      n * ∑ k, (examplePrior k * exampleLaw k 0 r) *
        ∑ r', exampleLaw k (if r = 2 then 0 else 1) r' * exampleReward r' := by
    intro r
    have hafter : tryOnce.after 0 r = (fun _ _ => if r = 2 then 0 else 1 : Policy (Fin 3)) := by
      funext t h
      simp [Policy.after, tryOnce]
    rw [hafter, value_const _ _ _ (fun k => exampleLaw_sum _ k)]
  simp only [hcont]
  simp [Fin.sum_univ_three, Fin.sum_univ_two, exampleLaw, examplePrior, exampleReward]
  ring

/-- **Without the swap structure the greedy policy can lose: in an example, its value over $n$
rounds is $n/2$, while trying the uncertain arm once has the value $(13n - 7)/20$ for $n \ge 1$,
which is larger for every $n \ge 3$.** The outcomes $0, 1, 2$ have the rewards $0$, $1/2$, $1$, and
the hypotheses $0$ and $1$ have the prior probabilities $3/10$ and $7/10$. Under the hypothesis $0$,
the arm $0$ gives the reward $1$ and the arm $1$ the reward $1/2$, surely; under the hypothesis $1$,
the arm $0$ gives the reward $0$ and the arm $1$ the reward $1/2$, surely. So the arm $k$ is the
better arm under the hypothesis $k$. The greedy policy, which plays the arm that is more likely to
be the better one given the outcomes so far, has the value $n/2$ over $n$ rounds for every
$n \ge 0$. The policy that plays the arm $0$ once and keeps it if it gave the reward $1$, and plays
the arm $1$ in every later round otherwise, has the value $(13n - 7)/20$ for every $n \ge 1$. For
every $n \ge 3$ the second value is larger.

Source: derived here. -/
theorem greedy_not_optimal_example :
    (∀ n : ℕ, value exampleLaw exampleReward (greedy exampleLaw examplePrior) examplePrior n =
      n / 2) ∧
    (∀ n : ℕ, 1 ≤ n → value exampleLaw exampleReward tryOnce examplePrior n = (13 * n - 7) / 20) ∧
    ∀ n : ℕ, 3 ≤ n → value exampleLaw exampleReward (greedy exampleLaw examplePrior) examplePrior n
      < value exampleLaw exampleReward tryOnce examplePrior n := by
  refine ⟨value_greedy_example, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact value_tryOnce_example m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [value_greedy_example, value_tryOnce_example]
    have : (3 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast hn
    push_cast at this ⊢
    linarith

end Cslib.MachineLearning.Bandit.SwappedArms
