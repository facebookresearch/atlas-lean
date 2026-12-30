/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# What comparisons of short pieces of behaviour say about a reward

A reward is learned from comparisons of short pieces of behaviour, called fragments. Suppose that
the comparisons are perfect and that every pair is compared: each comparison tells the difference
of the two returns, for example through the probability with which a Bradley–Terry rater prefers
one fragment to the other. Which rewards are still possible?

Steps go from any state to any state, $r(a, b)$ is the reward of the step from $a$ to $b$, and a
fragment $s_0, \dots, s_L$ has the return $\sum_{t < L} \gamma^t r(s_t, s_{t+1})$, for a real
discount $\gamma$.

* `fragmentReturn_shaped`: adding $\gamma\varphi(b) - \varphi(a) + c$ to the reward of every step,
  for a function $\varphi$ of the states and a number $c$, changes the return of a fragment only
  through its first and last states and its length.
* `agree_common_ends_iff`: two rewards give the same differences of returns, or the same
  Bradley–Terry probabilities, on all pairs of fragments with common ends and length exactly when
  they differ in this way; fragments of two steps are enough.
* `agree_common_start`: on pairs of fragments with a common start, one and two steps already fix
  the reward up to a constant when $\gamma \ne 0$, and up to a function of the first state when
  $\gamma = 0$.

**Reading.** Pieces of behaviour that start and end in the same places determine the reward up to a
potential $\varphi$ and a constant; for $\gamma \ne 0$, comparisons with different ends can reveal
the potential. This needs steps between all pairs of states: if steps are possible only along a
chain $0 \to 1 \to 2 \to \cdots$, two fragments with the same start and length are equal, and
comparing them says nothing. Nothing is claimed on noisy or partial comparisons, or on the best
infinite paths.

## Implementation notes

A fragment of length $L$ is a map from $\{0, \dots, L\}$ to the states. The discount is any real
number, and the set of states may be empty or infinite.

## References

* A. Y. Ng, D. Harada and S. Russell, *Policy invariance under reward transformations: theory and
  application to reward shaping*, ICML 1999 (not read; unverified).
* J. Skalse et al., *Invariance in Policy Optimisation and Partial Identifiability in Reward
  Learning*, ICML 2023 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.ComparisonsOfFragments

open Finset

variable {S : Type*}

/-- **Return of a fragment.** For a reward $r : S \times S \to \mathbb{R}$ of steps between states,
a real discount $\gamma$ and a fragment of length $L$, a sequence of states $s_0, \dots, s_L$, the
return is

$$R(s) = \sum_{t=0}^{L-1} \gamma^t\, r(s_t, s_{t+1}).$$

Source: introduced here. -/
noncomputable def fragmentReturn (r : S → S → ℝ) (γ : ℝ) {L : ℕ} (s : Fin (L + 1) → S) : ℝ :=
  ∑ t : Fin L, γ ^ (t : ℕ) * r (s t.castSucc) (s t.succ)

-- The telescoping sum over the steps of a fragment.
private lemma sum_succ_sub_castSucc {L : ℕ} (g : Fin (L + 1) → ℝ) :
    ∑ t : Fin L, (g t.succ - g t.castSucc) = g (Fin.last L) - g 0 := by
  cases L with
  | zero => simp
  | succ n =>
    have h : (univ : Finset (Fin (n + 1))) = Iic (Fin.last n) := by
      ext t
      simp [Fin.le_last]
    rw [h, Fin.sum_Iic_sub, Fin.succ_last]

-- The return of a fragment of two steps.
private lemma fragmentReturn_two (r : S → S → ℝ) (γ : ℝ) (a m e : S) :
    fragmentReturn r γ ![a, m, e] = r a m + γ * r m e := by
  simp [fragmentReturn, Fin.sum_univ_two]

-- The return of a fragment of one step.
private lemma fragmentReturn_one (r : S → S → ℝ) (γ : ℝ) (a b : S) :
    fragmentReturn r γ ![a, b] = r a b := by
  simp [fragmentReturn]

/-- **Adding $\gamma\varphi(b) - \varphi(a) + c$ to the reward of every step from $a$ to $b$ adds
$\gamma^L\varphi(s_L) - \varphi(s_0) + c\sum_{t<L}\gamma^t$ to the return of every fragment
$s_0, \dots, s_L$.** Let $S$ be a set of states, $r : S \times S \to \mathbb{R}$ a reward, $\gamma$
a real discount, $\varphi : S \to \mathbb{R}$ and $c$ a real number, and let
$r'(a, b) = r(a, b) + \gamma\varphi(b) - \varphi(a) + c$. For every fragment $s_0, \dots, s_L$, with
returns $R$ under $r$ and $R'$ under $r'$,

$$R'(s) = R(s) + \gamma^L \varphi(s_L) - \varphi(s_0) + c \sum_{t=0}^{L-1} \gamma^t.$$

Source: derived here. Background: A. Y. Ng, D. Harada and S. Russell, *Policy invariance under
reward transformations: theory and application to reward shaping*, ICML 1999 (not read; unverified);
J. Skalse et al., *Invariance in Policy Optimisation and Partial Identifiability in Reward
Learning*, ICML 2023 (not read; unverified). -/
theorem fragmentReturn_shaped (r : S → S → ℝ) (γ : ℝ) (φ : S → ℝ) (c : ℝ) {L : ℕ}
    (s : Fin (L + 1) → S) :
    fragmentReturn (fun a b => r a b + γ * φ b - φ a + c) γ s =
      fragmentReturn r γ s + γ ^ L * φ (s (Fin.last L)) - φ (s 0) +
        c * ∑ t : Fin L, γ ^ (t : ℕ) := by
  have htel := sum_succ_sub_castSucc fun t : Fin (L + 1) => γ ^ (t : ℕ) * φ (s t)
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, pow_zero,
    one_mul] at htel
  have e : ∀ t : Fin L, γ ^ (t : ℕ) * (r (s t.castSucc) (s t.succ) + γ * φ (s t.succ) -
      φ (s t.castSucc) + c) = γ ^ (t : ℕ) * r (s t.castSucc) (s t.succ) +
        (γ ^ ((t : ℕ) + 1) * φ (s t.succ) - γ ^ (t : ℕ) * φ (s t.castSucc)) +
          c * γ ^ (t : ℕ) := fun t => by ring
  simp only [fragmentReturn, e, sum_add_distrib, htel, ← mul_sum]
  ring

/-! ### Fragments with common ends -/

/-- **Two rewards of steps agree on all pairs of fragments with common first state, common last
state and common length exactly when they differ by $\gamma\varphi(b) - \varphi(a) + c$ for a
function $\varphi$ of the states and a number $c$; agreement on fragments of two steps, or equality
of all Bradley–Terry preference probabilities of such pairs, is equivalent.** Let $S$ be a set of
states, in which a step can go from any state to any state, let $r, r' : S \times S \to \mathbb{R}$
be rewards of steps and $\gamma$ a real discount. A fragment of length $L$ is a sequence of states
$s_0, \dots, s_L$, and its return under $r$ is $R(s) = \sum_{t < L} \gamma^t r(s_t, s_{t+1})$; write
$R'$ for the return under $r'$. The rewards agree on a pair of fragments $s, s'$ of the same length
when $R'(s) - R'(s') = R(s) - R(s')$. Let $P$ be the statement that there are
$\varphi : S \to \mathbb{R}$ and $c \in \mathbb{R}$ with
$r'(a, b) = r(a, b) + \gamma\varphi(b) - \varphi(a) + c$ for all states $a, b$. For two fragments
$s, s'$ of the same length, the Bradley–Terry probability that $s$ is preferred to $s'$ under $r$ is
$e^{R(s)} / (e^{R(s)} + e^{R(s')})$. Then:

1. $P$ holds exactly when $r$ and $r'$ agree on every pair of fragments of length $2$ with a common
   first state and a common last state;
2. $P$ holds exactly when $r$ and $r'$ agree on every pair of fragments with a common length, a
   common first state and a common last state;
3. $P$ holds exactly when, for every such pair, the Bradley–Terry probabilities of preference under
   $r$ and under $r'$ are equal.

Source: derived here. Background: A. Y. Ng, D. Harada and S. Russell, *Policy invariance under
reward transformations: theory and application to reward shaping*, ICML 1999 (not read; unverified);
J. Skalse et al., *Invariance in Policy Optimisation and Partial Identifiability in Reward
Learning*, ICML 2023 (not read; unverified). -/
theorem agree_common_ends_iff (r r' : S → S → ℝ) (γ : ℝ) :
    ((∃ φ : S → ℝ, ∃ c : ℝ, ∀ a b, r' a b = r a b + γ * φ b - φ a + c) ↔
      ∀ s s' : Fin 3 → S, s 0 = s' 0 → s 2 = s' 2 →
        fragmentReturn r' γ s - fragmentReturn r' γ s' =
          fragmentReturn r γ s - fragmentReturn r γ s') ∧
    ((∃ φ : S → ℝ, ∃ c : ℝ, ∀ a b, r' a b = r a b + γ * φ b - φ a + c) ↔
      ∀ (L : ℕ) (s s' : Fin (L + 1) → S), s 0 = s' 0 → s (Fin.last L) = s' (Fin.last L) →
        fragmentReturn r' γ s - fragmentReturn r' γ s' =
          fragmentReturn r γ s - fragmentReturn r γ s') ∧
    ((∃ φ : S → ℝ, ∃ c : ℝ, ∀ a b, r' a b = r a b + γ * φ b - φ a + c) ↔
      ∀ (L : ℕ) (s s' : Fin (L + 1) → S), s 0 = s' 0 → s (Fin.last L) = s' (Fin.last L) →
        bradleyTerry (fun q : Unit × (Fin (L + 1) → S) => fragmentReturn r' γ q.2) () s s' =
          bradleyTerry (fun q : Unit × (Fin (L + 1) → S) => fragmentReturn r γ q.2) () s s') := by
  -- a shaped reward agrees on all pairs with common ends
  have hall : (∃ φ : S → ℝ, ∃ c : ℝ, ∀ a b, r' a b = r a b + γ * φ b - φ a + c) →
      ∀ (L : ℕ) (s s' : Fin (L + 1) → S), s 0 = s' 0 → s (Fin.last L) = s' (Fin.last L) →
        fragmentReturn r' γ s - fragmentReturn r' γ s' =
          fragmentReturn r γ s - fragmentReturn r γ s' := by
    rintro ⟨φ, c, h⟩ L s s' h0 hL
    have hr : r' = fun a b => r a b + γ * φ b - φ a + c := funext fun a => funext fun b => h a b
    rw [hr, fragmentReturn_shaped, fragmentReturn_shaped, h0, hL]
    ring
  -- agreement on fragments of two steps with common ends gives a potential and a constant
  have htwo : (∀ s s' : Fin 3 → S, s 0 = s' 0 → s 2 = s' 2 →
      fragmentReturn r' γ s - fragmentReturn r' γ s' =
        fragmentReturn r γ s - fragmentReturn r γ s') →
      ∃ φ : S → ℝ, ∃ c : ℝ, ∀ a b, r' a b = r a b + γ * φ b - φ a + c := by
    intro h
    rcases isEmpty_or_nonempty S with hS | hS
    · exact ⟨fun _ => 0, 0, fun a => (IsEmpty.false a).elim⟩
    obtain ⟨o⟩ := hS
    refine ⟨fun x => -(r' x o - r x o), γ * (r' o o - r o o), fun a b => ?_⟩
    have hab := h ![a, b, o] ![a, o, o] rfl rfl
    simp only [fragmentReturn_two] at hab
    linarith
  -- Bradley–Terry probabilities are the logistic function of the difference of the returns
  have hbt : ∀ (L : ℕ) (s s' : Fin (L + 1) → S),
      bradleyTerry (fun q : Unit × (Fin (L + 1) → S) => fragmentReturn r' γ q.2) () s s' =
        bradleyTerry (fun q : Unit × (Fin (L + 1) → S) => fragmentReturn r γ q.2) () s s' ↔
      fragmentReturn r' γ s - fragmentReturn r' γ s' =
        fragmentReturn r γ s - fragmentReturn r γ s' := fun L s s' => by
    rw [bradleyTerry_eq_sigmoid, bradleyTerry_eq_sigmoid, Real.sigmoid_inj]
  refine ⟨⟨fun hP s s' h0 h2 => hall hP 2 s s' h0 h2, htwo⟩,
    ⟨hall, fun h => htwo fun s s' h0 h2 => h 2 s s' h0 h2⟩, ⟨fun hP L s s' h0 hL => ?_, ?_⟩⟩
  · exact (hbt L s s').2 (hall hP L s s' h0 hL)
  · intro h
    exact htwo fun s s' h0 h2 => (hbt 2 s s').1 (h 2 s s' h0 h2)

/-! ### Fragments with a common start -/

/-- **Two rewards of steps that differ by a constant agree on all pairs of fragments of the same
length; agreement on all pairs of one-step fragments with a common start holds exactly when they
differ by a function of the first state; with $\gamma \ne 0$, agreement on all pairs of fragments of
one step and of two steps with a common start makes them differ by a constant, and with $\gamma = 0$
a difference by a function of the first state is never seen by fragments with a common start.** Let
$S$ be a set of states, in which a step can go from any state to any state, let
$r, r' : S \times S \to \mathbb{R}$ be rewards of steps and $\gamma$ a real discount. A fragment of
length $L$ is a sequence of states $s_0, \dots, s_L$, and its return under $r$ is
$R(s) = \sum_{t < L} \gamma^t r(s_t, s_{t+1})$; write $R'$ for the return under $r'$. The rewards
agree on a pair of fragments $s, s'$ of the same length when $R'(s) - R'(s') = R(s) - R(s')$. Then:

1. if $r'(a, b) = r(a, b) + c$ for a number $c$ and all states $a, b$, then $r$ and $r'$ agree on
   every pair of fragments of the same length;
2. $r$ and $r'$ agree on every pair of fragments of length $1$ with a common first state exactly
   when there is $f : S \to \mathbb{R}$ with $r'(a, b) = r(a, b) + f(a)$ for all states $a, b$;
3. if $\gamma \ne 0$ and $r$ and $r'$ agree on every pair of fragments of length $1$ with a common
   first state and on every pair of fragments of length $2$ with a common first state, then there is
   a number $c$ with $r'(a, b) = r(a, b) + c$ for all states $a, b$;
4. if $\gamma = 0$ and $r'(a, b) = r(a, b) + f(a)$ for a function $f : S \to \mathbb{R}$ and all
   states $a, b$, then $r$ and $r'$ agree on every pair of fragments of the same length with a
   common first state.

Source: derived here. Background: A. Y. Ng, D. Harada and S. Russell, *Policy invariance under
reward transformations: theory and application to reward shaping*, ICML 1999 (not read; unverified);
J. Skalse et al., *Invariance in Policy Optimisation and Partial Identifiability in Reward
Learning*, ICML 2023 (not read; unverified). -/
theorem agree_common_start (r r' : S → S → ℝ) (γ : ℝ) :
    ((∃ c : ℝ, ∀ a b, r' a b = r a b + c) → ∀ (L : ℕ) (s s' : Fin (L + 1) → S),
      fragmentReturn r' γ s - fragmentReturn r' γ s' =
        fragmentReturn r γ s - fragmentReturn r γ s') ∧
    ((∀ s s' : Fin 2 → S, s 0 = s' 0 → fragmentReturn r' γ s - fragmentReturn r' γ s' =
        fragmentReturn r γ s - fragmentReturn r γ s') ↔
      ∃ f : S → ℝ, ∀ a b, r' a b = r a b + f a) ∧
    (γ ≠ 0 → (∀ s s' : Fin 2 → S, s 0 = s' 0 → fragmentReturn r' γ s - fragmentReturn r' γ s' =
        fragmentReturn r γ s - fragmentReturn r γ s') →
      (∀ s s' : Fin 3 → S, s 0 = s' 0 → fragmentReturn r' γ s - fragmentReturn r' γ s' =
        fragmentReturn r γ s - fragmentReturn r γ s') →
      ∃ c : ℝ, ∀ a b, r' a b = r a b + c) ∧
    (γ = 0 → (∃ f : S → ℝ, ∀ a b, r' a b = r a b + f a) →
      ∀ (L : ℕ) (s s' : Fin (L + 1) → S), s 0 = s' 0 →
        fragmentReturn r' γ s - fragmentReturn r' γ s' =
          fragmentReturn r γ s - fragmentReturn r γ s') := by
  -- agreement on fragments of one step with a common start
  have hone : (∀ s s' : Fin 2 → S, s 0 = s' 0 → fragmentReturn r' γ s - fragmentReturn r' γ s' =
      fragmentReturn r γ s - fragmentReturn r γ s') ↔
      ∃ f : S → ℝ, ∀ a b, r' a b = r a b + f a := by
    constructor
    · intro h
      refine ⟨fun a => r' a a - r a a, fun a b => ?_⟩
      have hab := h ![a, b] ![a, a] rfl
      simp only [fragmentReturn_one] at hab
      linarith
    · rintro ⟨f, hf⟩ s s' h0
      have e : ∀ s : Fin 2 → S, s = ![s 0, s 1] := fun s => by
        funext k
        fin_cases k <;> rfl
      rw [e s, e s', fragmentReturn_one, fragmentReturn_one, fragmentReturn_one,
        fragmentReturn_one, hf, hf, h0]
      ring
  refine ⟨?_, hone, fun hγ h1 h2 => ?_, fun hγ hf L s s' h0 => ?_⟩
  · -- a constant changes every return of length `L` by the same amount
    rintro ⟨c, hc⟩ L s s'
    have hr : r' = fun a b => r a b + γ * (fun _ => (0 : ℝ)) b - (fun _ => (0 : ℝ)) a + c :=
      funext fun a => funext fun b => by rw [hc]; ring
    rw [hr, fragmentReturn_shaped, fragmentReturn_shaped]
    ring
  · obtain ⟨f, hf⟩ := hone.1 h1
    rcases isEmpty_or_nonempty S with hS | hS
    · exact ⟨0, fun a => (IsEmpty.false a).elim⟩
    obtain ⟨o⟩ := hS
    -- the first-step offset `f` is constant
    have hconst : ∀ m, f m = f o := fun m => by
      have h := h2 ![m, m, m] ![m, o, m] rfl
      simp only [fragmentReturn_two, hf] at h
      have : γ * (f m - f o) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hγ)
    exact ⟨f o, fun a b => by rw [hf, hconst]⟩
  · -- with `γ = 0` only the first step counts
    obtain ⟨f, hf⟩ := hf
    have hr : ∀ s : Fin (L + 1) → S, fragmentReturn r' γ s =
        fragmentReturn r γ s + ∑ t : Fin L, γ ^ (t : ℕ) * f (s t.castSucc) := fun s => by
      simp only [fragmentReturn, hf, mul_add, sum_add_distrib]
    have hfirst : ∑ t : Fin L, γ ^ (t : ℕ) * f (s t.castSucc) =
        ∑ t : Fin L, γ ^ (t : ℕ) * f (s' t.castSucc) := by
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : (t : ℕ) = 0
      · have : t.castSucc = 0 := Fin.ext (by simp [ht])
        rw [this, h0]
      · rw [hγ, zero_pow ht, zero_mul, zero_mul]
    rw [hr, hr, hfirst]
    ring

end Cslib.MachineLearning.ComparisonsOfFragments
