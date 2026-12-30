/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# A share of best responders in two-action population games

In Hawk–Dove, if in each period only a share $\alpha$ of the population switches to the best reply,
does the population settle at the mixed equilibrium, and how does the answer depend on $\alpha$?

* `anticoordinationStep`, `coordinationStep`: one period of best replies by a share $\alpha$ in an
  anticoordination and in a coordination game with threshold $x^*$; at $x = x^*$ the state stays.
* `anticoordinationStep_mem_band`: for $0 \le \alpha \le 1$ and $0 \le x^* \le 1$, the band
  $[(1 - \alpha) x^*, x^* + \alpha (1 - x^*)]$ is never left.
* `eventually_mem_band`: for $0 < \alpha \le 1$ and $0 < x^* < 1$, the share enters the band from
  every start and stays in it.
* `not_tendsto_of_ne`: for $\alpha > 0$ and $0 < x^* < 1$, a path that never reaches $x^*$ moves by
  at least $\alpha \min(x^*, 1 - x^*)$ in every period and has no limit.
* `anticoordinationStep_one_iterate`: for $\alpha = 1$ and $0 < x^* < 1$, every start other than
  $x^*$ alternates between $0$ and $1$ from the first period on.
* `coordinationStep_iterate`: in a coordination game, for $0 < \alpha \le 1$ and starts in
  $[0, 1]$, the share tends to $0$ below $x^*$ and to $1$ above it.

**Reading.** With anticoordination, $0 < x^* < 1$ and $0 < \alpha \le 1$, the population never
settles unless its path hits the mixed state $x^*$ exactly, and the size of the swings is of the
order of the share that revises: the share ends up in the band
$[(1 - \alpha) x^*, x^* + \alpha (1 - x^*)]$, of width $\alpha$ around $x^*$, and keeps moving
inside it by at least $\alpha \min(x^*, 1 - x^*)$ in every period. A small share of revisers keeps
the population close to $x^*$; when everybody revises ($\alpha = 1$) it jumps between all-$A$ and
all-$B$ from every start other than $x^*$. In a coordination game the share of revisers does not
matter: for every $0 < \alpha \le 1$ and every start in $[0, 1]$ other than $x^*$, the
population goes to the convention on the side where it starts.

Nothing is claimed for shares of revisers that vary from period to period, for games with more than
two actions, or for the long-run frequency of each action.

## References

* M. Kandori, G. J. Mailath and R. Rob, *Learning, mutation, and long run equilibria in games*,
  Econometrica 61 (1993).
* I. Gilboa and A. Matsui, *Social stability and equilibrium*, Econometrica 59 (1991).
* D. Fudenberg and D. K. Levine, *The Theory of Learning in Games*, MIT Press (1998).
-/

@[expose] public section

namespace MathlibExt.GameTheory.BestResponseShare

open Filter Topology Set

/-- **One period of best replies by a share $\alpha$ of a population in an anticoordination game
with threshold $x^*$: the share of the first action becomes $(1 - \alpha) x + \alpha$ below $x^*$
and $(1 - \alpha) x$ above $x^*$, and stays at $x^*$.** For real numbers $\alpha$, $x^*$ and $x$ the
value is $(1 - \alpha) x + \alpha$ if $x < x^*$, $(1 - \alpha) x$ if $x > x^*$ and $x^*$ if
$x = x^*$. For $0 \le \alpha \le 1$ and $x$ in $[0, 1]$ it stands for the share of the first action
$A$ after one period: in a symmetric two-action game in which $A$ is the strict best reply below the
share $x^*$ and the second action above it, as in Hawk–Dove with $A$ the aggressive action, a share
$\alpha$ of the population switches to the best reply and the others keep their actions. At
$x = x^*$ both actions are best replies, and the state stays where it is.

Source: in substance, best replies by a share of the population in each period, the others keeping
their actions, are the dynamics with inertia of M. Kandori, G. J. Mailath and R. Rob, *Learning,
mutation, and long run equilibria in games*, Econometrica 61 (1993); related: the continuous
best-reply dynamics of I. Gilboa and A. Matsui, *Social stability and equilibrium*, Econometrica 59
(1991); in substance, the partial best-response dynamics, in which a fixed fraction of the
population revises in each period, is in D. Fudenberg and D. K. Levine, *The Theory of Learning in
Games*, MIT Press (1998). Written here as notation. -/
noncomputable def anticoordinationStep (α xs x : ℝ) : ℝ :=
  if x < xs then (1 - α) * x + α else if xs < x then (1 - α) * x else xs

/-- **One period of best replies by a share $\alpha$ of a population in a coordination game with
threshold $x^*$: the share of the first action becomes $(1 - \alpha) x$ below $x^*$ and
$(1 - \alpha) x + \alpha$ above $x^*$, and stays at $x^*$.** For real numbers $\alpha$, $x^*$ and
$x$ the value is $(1 - \alpha) x$ if $x < x^*$, $(1 - \alpha) x + \alpha$ if $x > x^*$ and $x^*$ if
$x = x^*$. For $0 \le \alpha \le 1$ and $x$ in $[0, 1]$ it stands for the share of the first action
$A$ after one period: in a symmetric two-action game in which $A$ is the strict best reply above the
share $x^*$ and the second action below it, a share $\alpha$ of the population switches to the best
reply and the others keep their actions. At $x = x^*$ both actions are best replies, and the state
stays where it is.

Source: in substance, best replies by a share of the population in each period, the others keeping
their actions, are the dynamics with inertia of M. Kandori, G. J. Mailath and R. Rob, *Learning,
mutation, and long run equilibria in games*, Econometrica 61 (1993); related: the continuous
best-reply dynamics of I. Gilboa and A. Matsui, *Social stability and equilibrium*, Econometrica 59
(1991). Written here as notation. -/
noncomputable def coordinationStep (α xs x : ℝ) : ℝ :=
  if x < xs then (1 - α) * x else if xs < x then (1 - α) * x + α else xs

variable {α xs : ℝ}

/-! ### One step -/

-- The step below the threshold.
private lemma anticoordinationStep_of_lt {x : ℝ} (h : x < xs) :
    anticoordinationStep α xs x = (1 - α) * x + α := by
  simp [anticoordinationStep, h]

-- The step above the threshold.
private lemma anticoordinationStep_of_gt {x : ℝ} (h : xs < x) :
    anticoordinationStep α xs x = (1 - α) * x := by
  simp [anticoordinationStep, h, not_lt.2 h.le]

-- The step at the threshold.
private lemma anticoordinationStep_self : anticoordinationStep α xs xs = xs := by
  simp [anticoordinationStep]

-- Away from the threshold, one step moves the state by at least `α · min(x*, 1 - x*)`.
private lemma abs_anticoordinationStep_sub_ge (hα0 : 0 ≤ α) (hs0 : 0 ≤ xs) (hs1 : xs ≤ 1) {x : ℝ}
    (hne : x ≠ xs) : α * min xs (1 - xs) ≤ |anticoordinationStep α xs x - x| := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [anticoordinationStep_of_lt h, show (1 - α) * x + α - x = α * (1 - x) by ring,
      abs_of_nonneg (mul_nonneg hα0 (by linarith))]
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (by linarith)) hα0
  · rw [anticoordinationStep_of_gt h, show (1 - α) * x - x = -(α * x) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hα0 (by linarith))]
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans h.le) hα0

/-! ### Documented results -/

/-- **In an anticoordination game with threshold $0 \le x^* \le 1$, when a share
$0 \le \alpha \le 1$ of the population switches to the best reply in each period, the band
$[(1 - \alpha) x^*, x^* + \alpha (1 - x^*)]$ around $x^*$ is never left.** A large population plays
a symmetric two-action game in which the first action $A$ is the strict best reply when the share
$x$ of players of $A$ is below $x^*$, and the second action $B$ when it is above, as in Hawk–Dove
with $A$ the aggressive action. In each period a share $\alpha$ of the population switches to the
best reply against the current share and the others keep their actions: the share becomes
$(1 - \alpha) x + \alpha$ below $x^*$ and $(1 - \alpha) x$ above $x^*$, and at $x = x^*$ it stays
where it is. Let $0 \le \alpha \le 1$ and $0 \le x^* \le 1$. If the share lies in the band
$[(1 - \alpha) x^*, x^* + \alpha (1 - x^*)]$, so does the share after one period.

Source: in substance, best replies by a share of the population in each period, the others keeping
their actions, are the dynamics with inertia of M. Kandori, G. J. Mailath and R. Rob, *Learning,
mutation, and long run equilibria in games*, Econometrica 61 (1993); related: the continuous
best-reply dynamics of I. Gilboa and A. Matsui, *Social stability and equilibrium*, Econometrica 59
(1991). Derived here: the band, with its proof. -/
theorem anticoordinationStep_mem_band (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hs0 : 0 ≤ xs) (hs1 : xs ≤ 1)
    {x : ℝ} (hx : x ∈ Icc ((1 - α) * xs) (xs + α * (1 - xs))) :
    anticoordinationStep α xs x ∈ Icc ((1 - α) * xs) (xs + α * (1 - xs)) := by
  obtain ⟨h0, h1⟩ := hx
  rcases lt_trichotomy x xs with h | rfl | h
  · rw [anticoordinationStep_of_lt h]; constructor <;> nlinarith
  · rw [anticoordinationStep_self]; constructor <;> nlinarith
  · rw [anticoordinationStep_of_gt h]; constructor <;> nlinarith

-- Below the band, the state reaches the band after finitely many steps.
private lemma exists_mem_band_of_lt (hα0 : 0 < α) (hα1 : α ≤ 1) (hs0 : 0 ≤ xs)
    (hs1 : xs < 1) :
    ∀ (n : ℕ) (x : ℝ), x < xs → (1 - α) * xs - x ≤ n * (α * (1 - xs)) →
      ∃ t, (anticoordinationStep α xs)^[t] x ∈ Icc ((1 - α) * xs) (xs + α * (1 - xs)) := by
  intro n
  induction n with
  | zero =>
    intro x hx hd
    simp only [Nat.cast_zero, zero_mul] at hd
    exact ⟨0, by simp only [Function.iterate_zero, id]; constructor <;> nlinarith⟩
  | succ n ih =>
    intro x hx hd
    by_cases hb : (1 - α) * xs ≤ x
    · exact ⟨0, by simp only [Function.iterate_zero, id]; constructor <;> nlinarith⟩
    push Not at hb
    by_cases hx' : xs ≤ anticoordinationStep α xs x
    · refine ⟨1, ?_⟩
      simp only [Function.iterate_one]
      rw [anticoordinationStep_of_lt hx] at hx' ⊢
      constructor <;> nlinarith
    · push Not at hx'
      obtain ⟨t, ht⟩ := ih (anticoordinationStep α xs x) hx' (by
        rw [anticoordinationStep_of_lt hx]
        push_cast at hd
        nlinarith)
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

-- Above the band, the state reaches the band after finitely many steps.
private lemma exists_mem_band_of_gt (hα0 : 0 < α) (hα1 : α ≤ 1) (hs0 : 0 < xs)
    (hs1 : xs ≤ 1) :
    ∀ (n : ℕ) (x : ℝ), xs < x → x - (xs + α * (1 - xs)) ≤ n * (α * xs) →
      ∃ t, (anticoordinationStep α xs)^[t] x ∈ Icc ((1 - α) * xs) (xs + α * (1 - xs)) := by
  intro n
  induction n with
  | zero =>
    intro x hx hd
    simp only [Nat.cast_zero, zero_mul] at hd
    exact ⟨0, by simp only [Function.iterate_zero, id]; constructor <;> nlinarith⟩
  | succ n ih =>
    intro x hx hd
    by_cases hb : x ≤ xs + α * (1 - xs)
    · exact ⟨0, by simp only [Function.iterate_zero, id]; constructor <;> nlinarith⟩
    push Not at hb
    by_cases hx' : anticoordinationStep α xs x ≤ xs
    · refine ⟨1, ?_⟩
      simp only [Function.iterate_one]
      rw [anticoordinationStep_of_gt hx] at hx' ⊢
      constructor <;> nlinarith
    · push Not at hx'
      obtain ⟨t, ht⟩ := ih (anticoordinationStep α xs x) hx' (by
        rw [anticoordinationStep_of_gt hx]
        push_cast at hd
        nlinarith)
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

/-- **In an anticoordination game with threshold $0 < x^* < 1$, when a share $0 < \alpha \le 1$ of
the population switches to the best reply in each period, the share enters the band
$[(1 - \alpha) x^*, x^* + \alpha (1 - x^*)]$ from every start and stays in it.** A large population
plays a symmetric two-action game in which the first action $A$ is the strict best reply when the
share $x$ of players of $A$ is below $x^*$, and the second action $B$ when it is above, as in
Hawk–Dove with $A$ the aggressive action. In each period a share $\alpha$ of the population switches
to the best reply against the current share and the others keep their actions: the share becomes
$(1 - \alpha) x + \alpha$ below $x^*$ and $(1 - \alpha) x$ above $x^*$, and at $x = x^*$ it stays
where it is. Let $0 < \alpha \le 1$ and $0 < x^* < 1$, let $x_0$ be a real number and $x_t$ the
share after $t$ periods. Then there is $T$ such that $x_t$ lies in the band for every $t \ge T$.

Source: in substance, best replies by a share of the population in each period, the others keeping
their actions, are the dynamics with inertia of M. Kandori, G. J. Mailath and R. Rob, *Learning,
mutation, and long run equilibria in games*, Econometrica 61 (1993); related: the continuous
best-reply dynamics of I. Gilboa and A. Matsui, *Social stability and equilibrium*, Econometrica 59
(1991). Derived here: the entry into the band from every start, with its proof. -/
theorem eventually_mem_band (hα0 : 0 < α) (hα1 : α ≤ 1) (hs0 : 0 < xs) (hs1 : xs < 1) (x₀ : ℝ) :
    ∃ T, ∀ t, T ≤ t →
      (anticoordinationStep α xs)^[t] x₀ ∈ Icc ((1 - α) * xs) (xs + α * (1 - xs)) := by
  have hband : ∃ T,
      (anticoordinationStep α xs)^[T] x₀ ∈ Icc ((1 - α) * xs) (xs + α * (1 - xs)) := by
    rcases lt_trichotomy x₀ xs with h | rfl | h
    · obtain ⟨n, hn⟩ := exists_nat_ge (((1 - α) * xs - x₀) / (α * (1 - xs)))
      refine exists_mem_band_of_lt hα0 hα1 hs0.le hs1 n x₀ h ?_
      rw [div_le_iff₀ (mul_pos hα0 (by linarith))] at hn
      exact hn
    · exact ⟨0, by simp only [Function.iterate_zero, id]; constructor <;> nlinarith⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge ((x₀ - (xs + α * (1 - xs))) / (α * xs))
      refine exists_mem_band_of_gt hα0 hα1 hs0 hs1.le n x₀ h ?_
      rw [div_le_iff₀ (mul_pos hα0 hs0)] at hn
      exact hn
  obtain ⟨T, hT⟩ := hband
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show T + s = s + T from add_comm _ _, Function.iterate_add_apply]
  induction s with
  | zero => rw [Function.iterate_zero, id]; exact hT
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact anticoordinationStep_mem_band hα0.le hα1 hs0.le hs1.le (ih (by omega))

/-- **In an anticoordination game with threshold $0 < x^* < 1$, when a share $\alpha > 0$ of the
population switches to the best reply in each period, a path that never reaches $x^*$ moves by at
least $\alpha \min(x^*, 1 - x^*)$ in every period and has no limit.** A large population plays a
symmetric two-action game in which the first action $A$ is the strict best reply when the share $x$
of players of $A$ is below $x^*$, and the second action $B$ when it is above, as in Hawk–Dove with
$A$ the aggressive action. In each period a share $\alpha$ of the population switches to the best
reply against the current share and the others keep their actions: the share becomes
$(1 - \alpha) x + \alpha$ below $x^*$ and $(1 - \alpha) x$ above $x^*$, and at $x = x^*$ it stays
where it is. Let $\alpha > 0$ and $0 < x^* < 1$, let $x_0$ be a real number and $x_t$ the share
after $t$ periods, and suppose that $x_t \ne x^*$ for every $t$; this excludes the starts whose path
reaches $x^*$. Then $|x_{t+1} - x_t| \ge \alpha \min(x^*, 1 - x^*)$ for every $t$, and $x_t$ has no
limit as $t \to \infty$.

Source: in substance, best replies by a share of the population in each period, the others keeping
their actions, are the dynamics with inertia of M. Kandori, G. J. Mailath and R. Rob, *Learning,
mutation, and long run equilibria in games*, Econometrica 61 (1993); related: the continuous
best-reply dynamics of I. Gilboa and A. Matsui, *Social stability and equilibrium*, Econometrica 59
(1991). Derived here: the bound and the absence of a limit, with their proofs. -/
theorem not_tendsto_of_ne (hα0 : 0 < α) (hs0 : 0 < xs) (hs1 : xs < 1) {x₀ : ℝ}
    (hne : ∀ t, (anticoordinationStep α xs)^[t] x₀ ≠ xs) :
    (∀ t, α * min xs (1 - xs) ≤
      |(anticoordinationStep α xs)^[t + 1] x₀ - (anticoordinationStep α xs)^[t] x₀|) ∧
    ∀ L, ¬ Tendsto (fun t => (anticoordinationStep α xs)^[t] x₀) atTop (𝓝 L) := by
  have hstep : ∀ t, α * min xs (1 - xs) ≤
      |(anticoordinationStep α xs)^[t + 1] x₀ - (anticoordinationStep α xs)^[t] x₀| := by
    intro t
    rw [Function.iterate_succ_apply']
    exact abs_anticoordinationStep_sub_ge hα0.le hs0.le hs1.le (hne t)
  refine ⟨hstep, fun L hL => ?_⟩
  have hδ : 0 < α * min xs (1 - xs) := mul_pos hα0 (lt_min hs0 (by linarith))
  have hd : Tendsto (fun t =>
      (anticoordinationStep α xs)^[t + 1] x₀ - (anticoordinationStep α xs)^[t] x₀) atTop
      (𝓝 (L - L)) := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  rw [sub_self] at hd
  obtain ⟨t, ht⟩ := (hd.eventually (Metric.ball_mem_nhds 0 hδ)).exists
  have := hstep t
  simp only [dist_zero_right, Real.norm_eq_abs] at ht
  linarith

/-- **In an anticoordination game with threshold $0 < x^* < 1$, when the whole population switches
to the best reply in each period ($\alpha = 1$), the share alternates between $0$ and $1$ from the
first period on, from every start other than $x^*$.** A large population plays a symmetric
two-action game in which the first action $A$ is the strict best reply when the share $x$ of players
of $A$ is below $x^*$, and the second action $B$ when it is above, as in Hawk–Dove with $A$ the
aggressive action. In each period a share $\alpha$ of the population switches to the best reply
against the current share and the others keep their actions: the share becomes
$(1 - \alpha) x + \alpha$ below $x^*$ and $(1 - \alpha) x$ above $x^*$, and at $x = x^*$ it stays
where it is. Let $\alpha = 1$, $0 < x^* < 1$ and $x_0 \ne x^*$, and let $x_t$ be the share after $t$
periods. Then for every $t \ge 1$, $x_t$ is $0$ or $1$ and $x_{t+1} = 1 - x_t$.

Source: in substance, best replies by a share of the population in each period, the others keeping
their actions, are the dynamics with inertia of M. Kandori, G. J. Mailath and R. Rob, *Learning,
mutation, and long run equilibria in games*, Econometrica 61 (1993); related: the continuous
best-reply dynamics of I. Gilboa and A. Matsui, *Social stability and equilibrium*, Econometrica 59
(1991). Derived here: the case $\alpha = 1$, with its proof. -/
theorem anticoordinationStep_one_iterate (hs0 : 0 < xs) (hs1 : xs < 1) {x₀ : ℝ} (hne : x₀ ≠ xs) :
    ∀ t, 1 ≤ t → ((anticoordinationStep 1 xs)^[t] x₀ = 0 ∨ (anticoordinationStep 1 xs)^[t] x₀ = 1) ∧
      (anticoordinationStep 1 xs)^[t + 1] x₀ = 1 - (anticoordinationStep 1 xs)^[t] x₀ := by
  have h0 : anticoordinationStep 1 xs 0 = 1 := by rw [anticoordinationStep_of_lt hs0]; ring
  have h1 : anticoordinationStep 1 xs 1 = 0 := by rw [anticoordinationStep_of_gt hs1]; ring
  have hbin : ∀ t, 1 ≤ t →
      (anticoordinationStep 1 xs)^[t] x₀ = 0 ∨ (anticoordinationStep 1 xs)^[t] x₀ = 1 := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · simp only [Function.iterate_zero, id]
        rcases lt_or_gt_of_ne hne with h | h
        · right; rw [anticoordinationStep_of_lt h]; ring
        · left; rw [anticoordinationStep_of_gt h]; ring
      · rcases ih htp with h | h
        · right; rw [h, h0]
        · left; rw [h, h1]
  intro t ht
  refine ⟨hbin t ht, ?_⟩
  rw [Function.iterate_succ_apply']
  rcases hbin t ht with h | h
  · rw [h, h0]; ring
  · rw [h, h1]; ring

/-- **In a coordination game, when a share $0 < \alpha \le 1$ of the population switches to the best
reply in each period, the share tends to $0$ from every start in $[0, 1]$ below the threshold and to
$1$ from every start in $[0, 1]$ above it.** A large population plays a symmetric two-action game in
which the first action $A$ is the strict best reply when the share $x$ of players of $A$ is above
$x^*$, and the second action $B$ when it is below. In each period a share $\alpha$ of the population
switches to the best reply against the current share and the others keep their actions: the share
becomes $(1 - \alpha) x$ below $x^*$ and $(1 - \alpha) x + \alpha$ above $x^*$, and at $x = x^*$ it
stays where it is. Let $0 < \alpha \le 1$, let $x_0$ lie in $[0, 1]$ and let $x_t$ be the share
after $t$ periods. If $x_0 < x^*$, then $x_t = (1 - \alpha)^t x_0$ for every $t$ and $x_t$ tends to
$0$; if $x_0 > x^*$, then $x_t = 1 - (1 - \alpha)^t (1 - x_0)$ for every $t$ and $x_t$ tends to $1$.

Source: in substance, best replies by a share of the population in each period, the others keeping
their actions, are the dynamics with inertia of M. Kandori, G. J. Mailath and R. Rob, *Learning,
mutation, and long run equilibria in games*, Econometrica 61 (1993); related: the continuous
best-reply dynamics of I. Gilboa and A. Matsui, *Social stability and equilibrium*, Econometrica 59
(1991). Derived here: the closed forms and the limits, with their proofs. -/
theorem coordinationStep_iterate (hα0 : 0 < α) (hα1 : α ≤ 1) {x₀ : ℝ} (hx : x₀ ∈ Icc (0 : ℝ) 1) :
    (x₀ < xs → (∀ t, (coordinationStep α xs)^[t] x₀ = (1 - α) ^ t * x₀) ∧
      Tendsto (fun t => (coordinationStep α xs)^[t] x₀) atTop (𝓝 0)) ∧
    (xs < x₀ → (∀ t, (coordinationStep α xs)^[t] x₀ = 1 - (1 - α) ^ t * (1 - x₀)) ∧
      Tendsto (fun t => (coordinationStep α xs)^[t] x₀) atTop (𝓝 1)) := by
  obtain ⟨hx0, hx1⟩ := hx
  have hq : Tendsto (fun t : ℕ => (1 - α) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hpow : ∀ t : ℕ, (1 - α) ^ t ≤ 1 := fun t => pow_le_one₀ (by linarith) (by linarith)
  have hpow0 : ∀ t : ℕ, 0 ≤ (1 - α) ^ t := fun t => pow_nonneg (by linarith) t
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hf : ∀ t, (coordinationStep α xs)^[t] x₀ = (1 - α) ^ t * x₀ := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih]
        have hlt : (1 - α) ^ t * x₀ < xs := by nlinarith [hpow t]
        simp only [coordinationStep, hlt, ↓reduceIte]
        ring
    refine ⟨hf, ?_⟩
    simp only [hf]
    simpa using hq.mul_const x₀
  · have hf : ∀ t, (coordinationStep α xs)^[t] x₀ = 1 - (1 - α) ^ t * (1 - x₀) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih]
        have hgt : xs < 1 - (1 - α) ^ t * (1 - x₀) := by nlinarith [hpow t]
        simp only [coordinationStep, not_lt.2 hgt.le, hgt, ↓reduceIte]
        ring
    refine ⟨hf, ?_⟩
    simp only [hf]
    simpa using (hq.mul_const (1 - x₀)).const_sub 1

end MathlibExt.GameTheory.BestResponseShare

end
