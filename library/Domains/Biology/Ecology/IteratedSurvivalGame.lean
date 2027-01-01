/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The iterated survival game

Two individuals play a game of `n` steps. In each step both choose to cooperate (`C`) or to
defect (`D`), and each survives the step independently of the other, with a probability given by
its own action and its partner's: `a` for `C` against `C`, `b` for `C` against `D`, `c` for `D`
against `C` and `d` for `D` against `D`. An individual whose partner has died survives each later
step with the loner probability `a₀`, and a dead individual stays dead. The joint state
(individual alive, partner alive) is a Markov chain whose transitions change with the actions:
`stepKernel` is its transition kernel for one step and `stateLaw` its law after a number of
steps. For `i ≤ n`, the switching strategy `switchStrategy n i` (`S_i`) cooperates in the first
`n - i` steps of the game and defects in the last `i`, and `survivalProb a b c d a₀ n j i` is the
payoff `A(S_j; S_i)`: the probability that an individual playing `S_j` against a partner playing
`S_i` is alive after the `n` steps.

## Main definitions

* `switchStrategy n i`: the strategy `S_i`, as the action it takes at each step.
* `stepKernel a b c d a₀ x y`: one step of the game, a Markov kernel on the joint state.
* `stateLaw a b c d a₀ f p k`: the law of the joint state after `k` steps, a probability measure.
* `survivalProb a b c d a₀ n j i`: the survival probability `A(S_j; S_i)`.

## Main results

* `survivalProb_closed_form`: for survival probabilities in `[0, 1]` and `i, j ≤ n`, the closed
  form of `A(S_j; S_i)` for `j ≥ i` and for `j ≤ i`, with each quotient written as its finite
  geometric sum; the form of `A(S_j; S_0)` in which `n` and `j` separate, when `a > 0`,
  `a₀ ≠ a²` and `a₀ ≠ bc`; and the independence of `A(S_j; S_0)` from `d`.

## Implementation notes

* The survival probabilities are elements of `unitInterval`. The source takes them in `(0, 1)`
  with `a > d`; the results need neither, except `a > 0` for the separated form of `A(S_j; S_0)`.
* The one-step recursion of the masses of the two states in which the individual is alive
  (`stateLaw_succ_both`, `stateLaw_succ_alone`), its solution over a stretch of steps with
  constant actions (`stateLaw_phase`) and the parts of the main result (`survivalProb_of_le`,
  `survivalProb_of_ge`, `survivalProb_zero_eq`, `survivalProb_zero_indep`) are public for the
  pages that build on this one.

## References

* O. Salagnac and J. Wakeley, "The consequences of switching strategies in a two-player iterated
  survival game", Journal of Mathematical Biology 82 (2021), Article 17, Sect. 1 (Table 1 and the
  strategies `S_i`), Sect. 2 (the Markov model, Eqs. (2)–(5), (12) and (13)) and Sect. 3 (Eq. (14));
  <https://doi.org/10.1007/s00285-021-01569-3>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset unitInterval

namespace Domains.Biology.Ecology.IteratedSurvivalGame

/-- **Actions in the iterated survival game.** The two actions, $C$ and $D$, that a player can play
in one step.

Source: as defined on the repository page `step-kernel.md` in the folder `iterated-survival-games/`
of `graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`
`evolutionary-games-and-cooperation/`, which credits O. Salagnac and J. Wakeley, Journal of
Mathematical Biology 82 (2021), Article 17 (Sect. 1 (Table 1; survival is independent across the
two players and across the steps) and Sect. 2 (the transition matrices (2)–(5) are this kernel
with the two states in which the individual is dead merged)), and gives no full reference for it
(not read; unverified). -/
inductive Action
  | C
  | D
  deriving DecidableEq

/-- **Survival probabilities of one step.** For $a, b, c, d \in [0, 1]$, the probability that an
individual playing $x$ against a partner playing $y$ survives one step is $a$ for $C$ against $C$,
$b$ for $C$ against $D$, $c$ for $D$ against $C$ and $d$ for $D$ against $D$.

Source: as defined on the repository page `step-kernel.md` in the folder `iterated-survival-games/`
of `graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`
`evolutionary-games-and-cooperation/`, which credits O. Salagnac and J. Wakeley, Journal of
Mathematical Biology 82 (2021), Article 17 (Sect. 1 (Table 1; survival is independent across the
two players and across the steps) and Sect. 2 (the transition matrices (2)–(5) are this kernel
with the two states in which the individual is dead merged)), and gives no full reference for it
(not read; unverified). -/
def survival (a b c d : I) : Action → Action → I
  | .C, .C => a
  | .C, .D => b
  | .D, .C => c
  | .D, .D => d

@[simp] lemma survival_C_C (a b c d : I) : survival a b c d .C .C = a := rfl
@[simp] lemma survival_C_D (a b c d : I) : survival a b c d .C .D = b := rfl
@[simp] lemma survival_D_C (a b c d : I) : survival a b c d .D .C = c := rfl
@[simp] lemma survival_D_D (a b c d : I) : survival a b c d .D .D = d := rfl

/-- **Switching strategy in the iterated survival game.** In a game of `n` steps, numbered
`0, 1, …, n - 1`, the strategy $S_i$ plays $C$ at step `k` when `k < n - i` and $D$ otherwise
(`n - i` is truncated subtraction). So for `i ≤ n` it cooperates in the first `n - i` steps and
defects in the last `i`: $S_0$ always cooperates and $S_n$ always defects.

Source: O. Salagnac and J. Wakeley, "The consequences of switching strategies in a two-player
iterated survival game", Journal of Mathematical Biology 82 (2021), Article 17, Sect. 1 (the
strategies $S_i$ and the display (1)). -/
def switchStrategy (n i k : ℕ) : Action := if k < n - i then .C else .D

/-- **One step of the iterated survival game.** The state is the pair of booleans (individual
alive, partner alive), `true` meaning alive. In a step in which the individual plays `x` and the
partner plays `y`, from the state in which both are alive the next state is the pair of two
independent survival indicators: its law is the product of the Bernoulli law of parameter
`survival a b c d x y`, the probability that the individual survives, and that of parameter
`survival a b c d y x`, the probability that the partner survives, where `survival a b c d`
gives `a` for $C$ against $C$, `b` for $C$ against $D$, `c` for $D$ against $C$ and `d` for $D$
against $D$. A lone survivor, individual or partner, survives with the loner probability `a₀`
whatever it plays, and a dead player stays dead.

Source: O. Salagnac and J. Wakeley, Journal of Mathematical Biology 82 (2021), Article 17,
Sect. 1 (Table 1; survival is independent across the two players and across the steps) and
Sect. 2 (the transition matrices (2)–(5) are this kernel with the two states in which the
individual is dead merged). -/
noncomputable def stepKernel (a b c d a₀ : I) (x y : Action) :
    Kernel (Bool × Bool) (Bool × Bool) :=
  Kernel.ofFunOfCountable fun
    | (true, true) =>
        Ber(true, false, survival a b c d x y).prod Ber(true, false, survival a b c d y x)
    | (true, false) => Ber(true, false, a₀).map fun s => (s, false)
    | (false, true) => Ber(true, false, a₀).map fun s => (false, s)
    | (false, false) => Measure.dirac (false, false)

instance (a b c d a₀ : I) (x y : Action) : IsMarkovKernel (stepKernel a b c d a₀ x y) := by
  refine ⟨fun s => ?_⟩
  rcases s with ⟨_ | _, _ | _⟩
  · exact (inferInstance : IsProbabilityMeasure (Measure.dirac (false, false)))
  · exact (inferInstance : IsProbabilityMeasure (Ber(true, false, a₀).map fun s => (false, s)))
  · exact (inferInstance : IsProbabilityMeasure (Ber(true, false, a₀).map fun s => (s, false)))
  · exact (inferInstance : IsProbabilityMeasure (Ber(true, false, survival a b c d x y).prod
      Ber(true, false, survival a b c d y x)))

/-- **Joint state law in the iterated survival game.** `stateLaw a b c d a₀ f p k` is the law of
the joint state (individual alive, partner alive) after `k` steps of the game when the individual
plays `f t` and the partner plays `p t` in step `t`: the game starts from the point mass at
(alive, alive), and step `t` composes the law with `stepKernel a b c d a₀ (f t) (p t)`.

Source: O. Salagnac and J. Wakeley, Journal of Mathematical Biology 82 (2021), Article 17,
Sect. 2 (the Markov chain of individual survival, whose transition matrices change with the
actions of the two players). -/
noncomputable def stateLaw (a b c d a₀ : I) (f p : ℕ → Action) : ℕ → Measure (Bool × Bool)
  | 0 => Measure.dirac (true, true)
  | k + 1 => stepKernel a b c d a₀ (f k) (p k) ∘ₘ stateLaw a b c d a₀ f p k

instance (a b c d a₀ : I) (f p : ℕ → Action) (k : ℕ) :
    IsProbabilityMeasure (stateLaw a b c d a₀ f p k) := by
  induction k with
  | zero => exact (inferInstance : IsProbabilityMeasure (Measure.dirac (true, true)))
  | succ k ih => exact (inferInstance : IsProbabilityMeasure
      (stepKernel a b c d a₀ (f k) (p k) ∘ₘ stateLaw a b c d a₀ f p k))

/-- **Survival probability in the iterated survival game.** `survivalProb a b c d a₀ n j i` is
the payoff $A(S_j; S_i)$: the probability that an individual playing $S_j$
(`switchStrategy n j`) against a partner playing $S_i$ (`switchStrategy n i`) in a game of `n`
steps is alive after the `n` steps, that is, the mass that `stateLaw` after `n` steps gives to
the states in which the individual is alive.

Source: O. Salagnac and J. Wakeley, Journal of Mathematical Biology 82 (2021), Article 17,
Sect. 2 (the payoff $A(S_j; S_i)$ is the probability that the individual with strategy $S_j$ is
still alive after the $n$ steps of the game). -/
noncomputable def survivalProb (a b c d a₀ : I) (n j i : ℕ) : ℝ :=
  (stateLaw a b c d a₀ (switchStrategy n j) (switchStrategy n i) n).real {s | s.1 = true}

section OneStep

variable {a b c d a₀ : I} {f p : ℕ → Action}

private lemma stateLaw_succ_real (k : ℕ) (t : Bool × Bool) :
    (stateLaw a b c d a₀ f p (k + 1)).real {t} =
      ∑ s, (stepKernel a b c d a₀ (f k) (p k) s).real {t} *
        (stateLaw a b c d a₀ f p k).real {s} := by
  rw [measureReal_def, stateLaw, Measure.bind_apply (measurableSet_singleton t)
    (Kernel.aemeasurable _), lintegral_fintype,
    ENNReal.toReal_sum fun s _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [ENNReal.toReal_mul, measureReal_def]

private lemma stepKernel_real_both (x y : Action) (u v : Bool) :
    (stepKernel a b c d a₀ x y (true, true)).real {(u, v)} =
      Ber(true, false, survival a b c d x y).real {u} *
        Ber(true, false, survival a b c d y x).real {v} := by
  change (Ber(true, false, survival a b c d x y).prod
    Ber(true, false, survival a b c d y x)).real {(u, v)} = _
  rw [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

private lemma stepKernel_real_alone (x y : Action) (u : Bool) :
    (stepKernel a b c d a₀ x y (true, false)).real {(u, false)} =
      Ber(true, false, a₀).real {u} := by
  change (Ber(true, false, a₀).map fun s => (s, false)).real {(u, false)} = _
  rw [map_measureReal_apply (by fun_prop) (measurableSet_singleton _)]
  congr 1
  ext s
  simp

private lemma stepKernel_real_alone_both (x y : Action) :
    (stepKernel a b c d a₀ x y (true, false)).real {(true, true)} = 0 := by
  change (Ber(true, false, a₀).map fun s => (s, false)).real {(true, true)} = _
  rw [map_measureReal_apply (by fun_prop) (measurableSet_singleton _)]
  simp

private lemma stepKernel_real_dead (x y : Action) (v w : Bool) :
    (stepKernel a b c d a₀ x y (false, v)).real {(true, w)} = 0 := by
  cases v
  · change (Measure.dirac (false, false)).real {(true, w)} = 0
    simp
  · change (Ber(true, false, a₀).map fun s => (false, s)).real {(true, w)} = _
    rw [map_measureReal_apply (by fun_prop) (measurableSet_singleton _)]
    simp

private lemma ber_real_true (q : I) : Ber(true, false, q).real {true} = q :=
  bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton _) rfl (by simp)

private lemma ber_real_false (q : I) : Ber(true, false, q).real {false} = 1 - q :=
  bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton _) (by simp) rfl

lemma stateLaw_zero_alone : (stateLaw a b c d a₀ f p 0).real {(true, false)} = 0 := by
  simp [stateLaw, Measure.dirac_real_apply]

-- One step of the recursion of the probability that both players are alive.
lemma stateLaw_succ_both (k : ℕ) :
    (stateLaw a b c d a₀ f p (k + 1)).real {(true, true)} =
      (stateLaw a b c d a₀ f p k).real {(true, true)} *
        ((survival a b c d (f k) (p k) : ℝ) * survival a b c d (p k) (f k)) := by
  rw [stateLaw_succ_real, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, stepKernel_real_both, stepKernel_real_alone_both,
    stepKernel_real_dead, ber_real_true]
  ring

-- One step of the recursion of the probability that the individual is alive and alone.
lemma stateLaw_succ_alone (k : ℕ) :
    (stateLaw a b c d a₀ f p (k + 1)).real {(true, false)} =
      (stateLaw a b c d a₀ f p k).real {(true, true)} *
          ((survival a b c d (f k) (p k) : ℝ) * (1 - survival a b c d (p k) (f k))) +
        (stateLaw a b c d a₀ f p k).real {(true, false)} * a₀ := by
  rw [stateLaw_succ_real, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, stepKernel_real_both, stepKernel_real_alone,
    stepKernel_real_dead, ber_real_true, ber_real_false]
  ring

-- The survival probability is the sum of the masses of the two states with the individual alive.
lemma survivalProb_eq_add (n j i : ℕ) :
    survivalProb a b c d a₀ n j i =
      (stateLaw a b c d a₀ (switchStrategy n j) (switchStrategy n i) n).real {(true, true)} +
        (stateLaw a b c d a₀ (switchStrategy n j) (switchStrategy n i) n).real
          {(true, false)} := by
  have h : {s : Bool × Bool | s.1 = true} = {(true, true)} ∪ {(true, false)} := by
    ext ⟨u, v⟩
    cases u <;> cases v <;> simp
  rw [survivalProb, h, measureReal_union (by simp) (measurableSet_singleton _)]

end OneStep

section Phase

variable {a b c d a₀ : I} {f p : ℕ → Action}

private lemma geom_sum_succ (u l : ℝ) (m : ℕ) :
    ∑ k ∈ range (m + 1), u ^ k * l ^ (m + 1 - 1 - k) =
      l ^ m + u * ∑ k ∈ range m, u ^ k * l ^ (m - 1 - k) := by
  rw [geom_sum₂_comm u l (m + 1), Nat.add_sub_cancel, geom_sum₂_succ_eq, geom_sum₂_comm l u m]

-- `m` steps from step `t` in which the individual plays `x` and the partner plays `y`: with
-- `λ = s(x, y) s(y, x)` and `μ = s(x, y) (1 - s(y, x))`, the probability that both are alive is
-- multiplied by `λ ^ m`, and the individual is alive and alone with probability
-- `v a₀ ^ m + u μ ∑_{k < m} a₀ ^ k λ ^ (m - 1 - k)`, where `u` and `v` are these two
-- probabilities at step `t`.
lemma stateLaw_phase {t : ℕ} {x y : Action} (m : ℕ) (hf : ∀ k, t ≤ k → k < t + m → f k = x)
    (hp : ∀ k, t ≤ k → k < t + m → p k = y) :
    (stateLaw a b c d a₀ f p (t + m)).real {(true, true)} =
        (stateLaw a b c d a₀ f p t).real {(true, true)} *
          ((survival a b c d x y : ℝ) * survival a b c d y x) ^ m ∧
      (stateLaw a b c d a₀ f p (t + m)).real {(true, false)} =
        (stateLaw a b c d a₀ f p t).real {(true, false)} * (a₀ : ℝ) ^ m +
          (stateLaw a b c d a₀ f p t).real {(true, true)} *
            ((survival a b c d x y : ℝ) * (1 - survival a b c d y x)) *
            ∑ k ∈ range m, (a₀ : ℝ) ^ k *
              ((survival a b c d x y : ℝ) * survival a b c d y x) ^ (m - 1 - k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ih₁, ih₂⟩ :=
      ih (fun k h₁ h₂ => hf k h₁ (by omega)) (fun k h₁ h₂ => hp k h₁ (by omega))
    have hx : f (t + m) = x := hf _ (Nat.le_add_right t m) (by omega)
    have hy : p (t + m) = y := hp _ (Nat.le_add_right t m) (by omega)
    rw [← Nat.add_assoc, stateLaw_succ_both, stateLaw_succ_alone, hx, hy, ih₁, ih₂,
      geom_sum_succ]
    constructor <;> ring

end Phase

section ClosedForm

variable {a b c d a₀ : I}

-- A game of three stretches: `m₁` steps of `C` against `C`, then `m₂` steps of `x` against `y`,
-- then `m₃` steps of `D` against `D`.
private lemma stateLaw_three_phases {f p : ℕ → Action} {x y : Action} {m₁ m₂ m₃ : ℕ}
    (h₁ : ∀ k, k < m₁ → f k = .C ∧ p k = .C)
    (h₂ : ∀ k, m₁ ≤ k → k < m₁ + m₂ → f k = x ∧ p k = y)
    (h₃ : ∀ k, m₁ + m₂ ≤ k → k < m₁ + m₂ + m₃ → f k = .D ∧ p k = .D) :
    (stateLaw a b c d a₀ f p (m₁ + m₂ + m₃)).real {(true, true)} +
        (stateLaw a b c d a₀ f p (m₁ + m₂ + m₃)).real {(true, false)} =
      (a : ℝ) ^ (2 * m₁) * ((survival a b c d x y : ℝ) * survival a b c d y x) ^ m₂ *
          (d : ℝ) ^ (2 * m₃) +
        a * (1 - a) * (a₀ : ℝ) ^ (m₂ + m₃) *
          ∑ k ∈ range m₁, (a₀ : ℝ) ^ k * ((a : ℝ) ^ 2) ^ (m₁ - 1 - k) +
        (survival a b c d x y : ℝ) * (1 - survival a b c d y x) * (a : ℝ) ^ (2 * m₁) *
          (a₀ : ℝ) ^ m₃ * ∑ k ∈ range m₂, (a₀ : ℝ) ^ k *
            ((survival a b c d x y : ℝ) * survival a b c d y x) ^ (m₂ - 1 - k) +
        d * (1 - d) * (a : ℝ) ^ (2 * m₁) *
          ((survival a b c d x y : ℝ) * survival a b c d y x) ^ m₂ *
          ∑ k ∈ range m₃, (a₀ : ℝ) ^ k * ((d : ℝ) ^ 2) ^ (m₃ - 1 - k) := by
  obtain ⟨hA₁, hB₁⟩ := stateLaw_phase (a := a) (b := b) (c := c) (d := d) (a₀ := a₀)
    (t := 0) (x := .C) (y := .C) m₁ (fun k _ hk => (h₁ k (by omega)).1)
    (fun k _ hk => (h₁ k (by omega)).2)
  obtain ⟨hA₂, hB₂⟩ := stateLaw_phase (a := a) (b := b) (c := c) (d := d) (a₀ := a₀)
    (t := m₁) (x := x) (y := y) m₂ (fun k hk hk' => (h₂ k hk hk').1)
    (fun k hk hk' => (h₂ k hk hk').2)
  obtain ⟨hA₃, hB₃⟩ := stateLaw_phase (a := a) (b := b) (c := c) (d := d) (a₀ := a₀)
    (t := m₁ + m₂) (x := .D) (y := .D) m₃ (fun k hk hk' => (h₃ k hk hk').1)
    (fun k hk hk' => (h₃ k hk hk').2)
  rw [Nat.zero_add] at hA₁ hB₁
  have hzb : (stateLaw a b c d a₀ f p 0).real {(true, true)} = 1 :=
    Measure.dirac_real_apply_of_mem rfl
  rw [hA₃, hB₃, hA₂, hB₂, hA₁, hB₁, hzb, stateLaw_zero_alone]
  simp only [survival_C_C, survival_D_D, ← sq]
  ring

private lemma switchStrategy_of_lt {n i k : ℕ} (h : k < n - i) : switchStrategy n i k = .C := by
  simp [switchStrategy, h]

private lemma switchStrategy_of_le {n i k : ℕ} (h : n - i ≤ k) : switchStrategy n i k = .D := by
  simp [switchStrategy, Nat.not_lt.mpr h]

-- The closed form for `i ≤ j ≤ n` (the source's Eq. (12), each quotient written as its
-- geometric sum).
lemma survivalProb_of_le (a b c d a₀ : I) {n i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    survivalProb a b c d a₀ n j i =
      (a : ℝ) ^ (2 * (n - j)) * ((b : ℝ) * c) ^ (j - i) * (d : ℝ) ^ (2 * i) +
        a * (1 - a) * (a₀ : ℝ) ^ j *
          ∑ k ∈ range (n - j), (a₀ : ℝ) ^ k * ((a : ℝ) ^ 2) ^ (n - j - 1 - k) +
        c * (1 - b) * (a : ℝ) ^ (2 * (n - j)) * (a₀ : ℝ) ^ i *
          ∑ k ∈ range (j - i), (a₀ : ℝ) ^ k * ((b : ℝ) * c) ^ (j - i - 1 - k) +
        d * (1 - d) * (a : ℝ) ^ (2 * (n - j)) * ((b : ℝ) * c) ^ (j - i) *
          ∑ k ∈ range i, (a₀ : ℝ) ^ k * ((d : ℝ) ^ 2) ^ (i - 1 - k) := by
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le hjn
  have e₁ : i + m₂ + m₁ - (i + m₂) = m₁ := by omega
  have e₂ : i + m₂ - i = m₂ := by omega
  rw [e₁, e₂, survivalProb_eq_add, show i + m₂ + m₁ = m₁ + m₂ + i by omega]
  rw [stateLaw_three_phases (x := .D) (y := .C)
    (fun k hk => ⟨switchStrategy_of_lt (by omega), switchStrategy_of_lt (by omega)⟩)
    (fun k hk hk' => ⟨switchStrategy_of_le (by omega), switchStrategy_of_lt (by omega)⟩)
    (fun k hk hk' => ⟨switchStrategy_of_le (by omega), switchStrategy_of_le (by omega)⟩)]
  simp only [survival_D_C, survival_C_D, mul_comm (c : ℝ) (b : ℝ)]
  ring

-- The closed form for `j ≤ i ≤ n` (the source's Eq. (13)): that of `survivalProb_of_le` with
-- `b` and `c` exchanged and `i` and `j` exchanged.
lemma survivalProb_of_ge (a b c d a₀ : I) {n i j : ℕ} (hji : j ≤ i) (hin : i ≤ n) :
    survivalProb a b c d a₀ n j i =
      (a : ℝ) ^ (2 * (n - i)) * ((c : ℝ) * b) ^ (i - j) * (d : ℝ) ^ (2 * j) +
        a * (1 - a) * (a₀ : ℝ) ^ i *
          ∑ k ∈ range (n - i), (a₀ : ℝ) ^ k * ((a : ℝ) ^ 2) ^ (n - i - 1 - k) +
        b * (1 - c) * (a : ℝ) ^ (2 * (n - i)) * (a₀ : ℝ) ^ j *
          ∑ k ∈ range (i - j), (a₀ : ℝ) ^ k * ((c : ℝ) * b) ^ (i - j - 1 - k) +
        d * (1 - d) * (a : ℝ) ^ (2 * (n - i)) * ((c : ℝ) * b) ^ (i - j) *
          ∑ k ∈ range j, (a₀ : ℝ) ^ k * ((d : ℝ) ^ 2) ^ (j - 1 - k) := by
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le hji
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le hin
  have e₁ : j + m₂ + m₁ - (j + m₂) = m₁ := by omega
  have e₂ : j + m₂ - j = m₂ := by omega
  rw [e₁, e₂, survivalProb_eq_add, show j + m₂ + m₁ = m₁ + m₂ + j by omega]
  rw [stateLaw_three_phases (x := .C) (y := .D)
    (fun k hk => ⟨switchStrategy_of_lt (by omega), switchStrategy_of_lt (by omega)⟩)
    (fun k hk hk' => ⟨switchStrategy_of_lt (by omega), switchStrategy_of_le (by omega)⟩)
    (fun k hk hk' => ⟨switchStrategy_of_le (by omega), switchStrategy_of_le (by omega)⟩)]
  simp only [survival_D_C, survival_C_D, mul_comm (b : ℝ) (c : ℝ)]
  ring

-- Against `S_0`, for `j ≤ n`, `a > 0`, `a₀ ≠ a²` and `a₀ ≠ bc`: the form in which `n` and `j`
-- separate (the source's Eq. (14), Sect. 3).
lemma survivalProb_zero_eq (a b c d a₀ : I) {n j : ℕ} (hjn : j ≤ n) (ha : 0 < (a : ℝ))
    (h₁ : (a₀ : ℝ) ≠ a ^ 2) (h₂ : (a₀ : ℝ) ≠ b * c) :
    survivalProb a b c d a₀ n j 0 =
      ((a : ℝ) - a ^ 2) / (a₀ - a ^ 2) * a₀ ^ n +
        a ^ (2 * n) * ((a₀ - c) / (a₀ - b * c) * (b * c / a ^ 2) ^ j +
          ((c - b * c) / (a₀ - b * c) - (a - a ^ 2) / (a₀ - a ^ 2)) * (a₀ / a ^ 2) ^ j) := by
  rw [survivalProb_of_le a b c d a₀ (Nat.zero_le j) hjn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjn
  simp only [Nat.sub_zero, mul_zero, pow_zero, Finset.range_zero, Finset.sum_empty, mul_one,
    add_zero, show j + m - j = m by omega]
  rw [geom₂_sum h₁, geom₂_sum h₂]
  have ha2 : (a : ℝ) ^ 2 ≠ 0 := by positivity
  have hs1 : (a₀ : ℝ) - a ^ 2 ≠ 0 := sub_ne_zero.mpr h₁
  have hs2 : (a₀ : ℝ) - b * c ≠ 0 := sub_ne_zero.mpr h₂
  rw [div_pow, div_pow]
  field_simp
  ring

private lemma switchStrategy_min (n j : ℕ) : switchStrategy n (min j n) = switchStrategy n j := by
  funext k
  simp only [switchStrategy]
  congr 1
  apply propext
  omega

-- An index above `n` acts as `n`: in a game of `n` steps, `S_j` with `j ≥ n` defects at every step.
lemma survivalProb_min (a b c d a₀ : I) (n j i : ℕ) :
    survivalProb a b c d a₀ n (min j n) (min i n) = survivalProb a b c d a₀ n j i := by
  simp only [survivalProb, switchStrategy_min]

-- Against `S_0`, the survival probability does not depend on `d`.
lemma survivalProb_zero_indep (a b c d d' a₀ : I) (n j : ℕ) :
    survivalProb a b c d' a₀ n j 0 = survivalProb a b c d a₀ n j 0 := by
  rw [← survivalProb_min, ← survivalProb_min a b c d, Nat.zero_min,
    survivalProb_of_le _ _ _ _ _ (Nat.zero_le _) (min_le_right j n),
    survivalProb_of_le _ _ _ _ _ (Nat.zero_le _) (min_le_right j n)]
  simp

/-- **Closed form of switching-strategy survival in the iterated survival game.** Let the
survival probabilities `a b c d a₀` lie between $0$ and $1$ (elements of `unitInterval`), let
`n` be the number of steps and let `i ≤ n` and `j ≤ n`. Write
$G_m(x, y) = \sum_{k=0}^{m-1} x^k y^{m-1-k}$ for the finite geometric sum, which is defined for
all $x, y$ and equals $(x^m - y^m)/(x - y)$ when $x \ne y$. Then the probability
$A(S_j; S_i)$ (`survivalProb a b c d a₀ n j i`) that an individual playing $S_j$ against a
partner playing $S_i$ is alive after the $n$ steps satisfies the following. For $j \ge i$,

$$A(S_j;S_i) = a^{2(n-j)}(bc)^{j-i}d^{2i} + a(1-a)\,a_0^{j}\,G_{n-j}(a_0, a^2) +
c(1-b)\,a^{2(n-j)}a_0^{i}\,G_{j-i}(a_0, bc) +
d(1-d)\,a^{2(n-j)}(bc)^{j-i}\,G_{i}(a_0, d^2).$$

For $j \le i$ the same formula holds with $b$ and $c$ exchanged and $i$ and $j$ exchanged.
Against the fully cooperative partner $S_0$, when $a > 0$, $a_0 \ne a^2$ and $a_0 \ne bc$,

$$A(S_j;S_0) = \frac{a-a^2}{a_0-a^2}\,a_0^{n} +
a^{2n}\left[\frac{a_0-c}{a_0-bc}\Big(\frac{bc}{a^2}\Big)^{j} +
\Big(\frac{c-bc}{a_0-bc}-\frac{a-a^2}{a_0-a^2}\Big)\Big(\frac{a_0}{a^2}\Big)^{j}\right].$$

Without these three conditions, $A(S_j; S_0)$ is the same for every value of $d$. The source takes
all five survival probabilities in the open interval from $0$ to $1$ and $a > d$; the theorem does
not need these assumptions beyond $a > 0$ in the formula against $S_0$, whose quotients are not
geometric sums and need $a_0 \ne a^2$ and $a_0 \ne bc$.

Source: O. Salagnac and J. Wakeley, "The consequences of switching strategies in a two-player
iterated survival game", Journal of Mathematical Biology 82 (2021), Article 17, Sect. 2,
Eqs. (12) and (13), and Sect. 3, Eq. (14) and the remark after it that it does not depend on
$d$. -/
theorem survivalProb_closed_form (a b c d a₀ : I) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (i ≤ j → survivalProb a b c d a₀ n j i =
      (a : ℝ) ^ (2 * (n - j)) * ((b : ℝ) * c) ^ (j - i) * (d : ℝ) ^ (2 * i) +
        a * (1 - a) * (a₀ : ℝ) ^ j *
          ∑ k ∈ range (n - j), (a₀ : ℝ) ^ k * ((a : ℝ) ^ 2) ^ (n - j - 1 - k) +
        c * (1 - b) * (a : ℝ) ^ (2 * (n - j)) * (a₀ : ℝ) ^ i *
          ∑ k ∈ range (j - i), (a₀ : ℝ) ^ k * ((b : ℝ) * c) ^ (j - i - 1 - k) +
        d * (1 - d) * (a : ℝ) ^ (2 * (n - j)) * ((b : ℝ) * c) ^ (j - i) *
          ∑ k ∈ range i, (a₀ : ℝ) ^ k * ((d : ℝ) ^ 2) ^ (i - 1 - k)) ∧
    (j ≤ i → survivalProb a b c d a₀ n j i =
      (a : ℝ) ^ (2 * (n - i)) * ((c : ℝ) * b) ^ (i - j) * (d : ℝ) ^ (2 * j) +
        a * (1 - a) * (a₀ : ℝ) ^ i *
          ∑ k ∈ range (n - i), (a₀ : ℝ) ^ k * ((a : ℝ) ^ 2) ^ (n - i - 1 - k) +
        b * (1 - c) * (a : ℝ) ^ (2 * (n - i)) * (a₀ : ℝ) ^ j *
          ∑ k ∈ range (i - j), (a₀ : ℝ) ^ k * ((c : ℝ) * b) ^ (i - j - 1 - k) +
        d * (1 - d) * (a : ℝ) ^ (2 * (n - i)) * ((c : ℝ) * b) ^ (i - j) *
          ∑ k ∈ range j, (a₀ : ℝ) ^ k * ((d : ℝ) ^ 2) ^ (j - 1 - k)) ∧
    (0 < (a : ℝ) → (a₀ : ℝ) ≠ a ^ 2 → (a₀ : ℝ) ≠ b * c →
      survivalProb a b c d a₀ n j 0 =
        ((a : ℝ) - a ^ 2) / (a₀ - a ^ 2) * a₀ ^ n +
          a ^ (2 * n) * ((a₀ - c) / (a₀ - b * c) * (b * c / a ^ 2) ^ j +
            ((c - b * c) / (a₀ - b * c) - (a - a ^ 2) / (a₀ - a ^ 2)) * (a₀ / a ^ 2) ^ j)) ∧
    ∀ d' : I, survivalProb a b c d' a₀ n j 0 = survivalProb a b c d a₀ n j 0 :=
  ⟨fun h => survivalProb_of_le a b c d a₀ h hj, fun h => survivalProb_of_ge a b c d a₀ h hi,
    fun ha h₁ h₂ => survivalProb_zero_eq a b c d a₀ hj ha h₁ h₂,
    fun d' => survivalProb_zero_indep a b c d d' a₀ n j⟩

end ClosedForm

end Domains.Biology.Ecology.IteratedSurvivalGame
