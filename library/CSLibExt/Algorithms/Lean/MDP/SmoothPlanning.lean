/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Control.Monad.Free
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Planning with smooth Bellman operators from polynomially many calls to a generative model

A planner estimates the value of one state of a Markov decision process from calls to a
generative model, without knowing the transitions or the rewards. Here the process has states in
any type `S` and `K ≥ 1` actions (`Fin K`); a call at a state `s` and an action `a` returns a
reward and a next state, drawn from a law `o s a` (a `PMF (ℝ × S)`). The value `V` solves
`V(s) = F_s(Q(s, ·))` with `Q(s, a) = E[ρ + γ V(z)]` for `(ρ, z)` drawn from `o s a`, where each
`F_s : (Fin K → ℝ) → ℝ` is a smooth function of the action values: it is within
`(L/2) ‖q' - q‖²` of its linearization `⟨w_s(q), q' - q⟩`, with nonnegative weights `w_s(q)` of
sum at most `1`, and bounded by `M` at `0`. Such a function is `1`-Lipschitz for the sup norm.
Examples are the soft value `λ log ∑_a e^{q_a / λ}` of an entropy-regularized process, with the
soft-max weights and `L = 1/λ`, and its mirror image `-λ log ∑_a e^{-q_a / λ}` at the states of a
minimizing player.

A planner is a procedure that asks questions and draws actions: a tree of the free monad
`Cslib.FreeM` on two queries (`Query`), a call to the generative model and a draw from a law on
the actions. The tree is fixed before the generative model is known, so the planner does not see
it; `run o` gives the law of the output when the calls are answered by `o`, and `callsLe t n`
says that every branch of `t` has at most `n` calls. `expect μ f` is the expectation of `f` under
a probability mass function `μ`.

* `exists_planner_meanSq_le`: for `0 ≤ γ < 1`, `L > 0` and `M ≥ 0`, there are a constant `C` and a
  natural number `k`, depending only on `K`, `γ`, `L` and `M`, such that for every `0 < ε ≤ 1` some
  planner makes at most `C ε^{-4} (1 + log (1/ε))^k` calls on every branch, has outputs bounded by
  `M + (1 + M) / (1 - γ)` for every generative model, and has mean squared error at most `ε²` at
  every state, for every generative model with rewards in `[0, 1]` and every bounded solution `V`.
* `exists_planner_softmax`: for `0 ≤ γ < 1` and `λ > 0`, the same for entropy-regularized processes
  and turn-based zero-sum games, with `F_s` the soft value with temperature `λ` of the player who
  moves at `s`.

The constant does not depend on the number of states. In the proof, smoothness serves in the smooth
step below: a value estimate with bias `ε` needs only action-value estimates with precision `√ε`. No
declaration says that operators that are not smooth need more calls.

The analysis follows biases and second moments only. With `β = (1 + γ) / 2`, a value estimate is
`e`-good when its bias is at most `e` and its outputs are bounded, and an action-value estimate is
`d`-good when its mean squared sup-distance to `Q` is at most `d²`. Averaging `N` samples of
`ρ + γ X` per action turns `(ε / β)`-good values into `ε`-good action values when `N` is of order
`K / ε²`; evaluating `F_s` turns `ε`-good action values into `ε`-good values; and the smooth step,
which draws `a` with probabilities proportional to `w_s(Q̂)`, calls the generative model at
`(s, a)` and outputs `F_s(Q̂) - ⟨w_s(Q̂), Q̂⟩ + m (ρ + γ X)` with `m = ∑_a w_s(Q̂)_a`, turns
`√(κ ε)`-good action values and `(ε / β)`-good values into `ε`-good values, with
`κ = (1 - γ) / L`. The planner uses the smooth step below the precision `κ`. With
`ℓ(ε) = log (κ / (β² ε))`, the precision `√(κ ε) / β` of its inner call halves `ℓ`, and an
induction on the recursion bounds the calls by `C ε^{-2} ℓ(ε)^k`. The constants are not optimized.

## References

* [J.-B. Grill, O. Darwiche Domingues, P. Ménard, R. Munos and M. Valko, *Planning in
  Entropy-Regularized Markov Decision Processes and Games*, NeurIPS 2019][grill2019planning],
  Sections 2 to 4, and Section 5 for general smooth operators (not read; unverified)
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.SmoothPlanning

/-! ### Expectations under probability mass functions -/

/-- **Expectation under a probability mass function.** Let $X$ be a set, $\mu$ a probability mass
function on $X$ and $f$ a real function on $X$. The expectation of $f$ under $\mu$ is $\sum_x \mu(x)
f(x)$, read as $0$ when this family is not summable; it is summable when $f$ is bounded on the
support of $\mu$.

Source: introduced here as notation. -/
noncomputable def expect {X : Type*} (μ : PMF X) (f : X → ℝ) : ℝ := ∑' x, (μ x).toReal * f x

section Expect

variable {X Y : Type*}

-- Functions that agree on the support have the same expectation.
private theorem expect_congr {μ : PMF X} {f g : X → ℝ} (h : ∀ x ∈ μ.support, f x = g x) :
    expect μ f = expect μ g := by
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ μ.support
  · rw [h x hx]
  · rw [(PMF.apply_eq_zero_iff μ x).2 hx, ENNReal.toReal_zero, zero_mul, zero_mul]

-- A function bounded on the support has a summable weighted family.
private theorem summable_of_bound {μ : PMF X} {f : X → ℝ} {C : ℝ}
    (hf : ∀ x ∈ μ.support, |f x| ≤ C) : Summable fun x ↦ (μ x).toReal * f x := by
  have hs : Summable fun x ↦ (μ x).toReal := ENNReal.summable_toReal (by rw [μ.tsum_coe]; simp)
  refine Summable.of_norm_bounded (hs.mul_right C) fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  by_cases hx : x ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (hf x hx) ENNReal.toReal_nonneg
  · rw [(PMF.apply_eq_zero_iff μ x).2 hx]
    simp

-- The masses of a probability mass function sum to `1`.
private theorem sum_toReal (μ : PMF X) : ∑' x, (μ x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq fun x ↦ PMF.apply_ne_top μ x, μ.tsum_coe, ENNReal.toReal_one]

-- The expectation of a constant.
private theorem expect_const (μ : PMF X) (c : ℝ) : expect μ (fun _ ↦ c) = c := by
  rw [expect, tsum_mul_right, sum_toReal, one_mul]

-- Expectations of sums, for functions bounded on the support.
private theorem expect_add {μ : PMF X} {f g : X → ℝ} {C D : ℝ} (hf : ∀ x ∈ μ.support, |f x| ≤ C)
    (hg : ∀ x ∈ μ.support, |g x| ≤ D) :
    expect μ (fun x ↦ f x + g x) = expect μ f + expect μ g := by
  simp only [expect, mul_add]
  exact (summable_of_bound hf).tsum_add (summable_of_bound hg)

-- Constants factor out of expectations.
private theorem expect_const_mul (μ : PMF X) (c : ℝ) (f : X → ℝ) :
    expect μ (fun x ↦ c * f x) = c * expect μ f := by
  simp only [expect, ← tsum_mul_left]
  exact tsum_congr fun x ↦ by ring

-- Expectations of differences, for functions bounded on the support.
private theorem expect_sub {μ : PMF X} {f g : X → ℝ} {C D : ℝ} (hf : ∀ x ∈ μ.support, |f x| ≤ C)
    (hg : ∀ x ∈ μ.support, |g x| ≤ D) :
    expect μ (fun x ↦ f x - g x) = expect μ f - expect μ g := by
  have h := expect_add hf (g := fun x ↦ -g x) (D := D) fun x hx ↦ by rw [abs_neg]; exact hg x hx
  have hn : expect μ (fun x ↦ -g x) = -expect μ g := by
    simpa using expect_const_mul μ (-1) g
  simp only [← sub_eq_add_neg] at h
  rw [h, hn, sub_eq_add_neg]

-- Expectations are monotone, for functions bounded on the support.
private theorem expect_mono {μ : PMF X} {f g : X → ℝ} {C D : ℝ} (hf : ∀ x ∈ μ.support, |f x| ≤ C)
    (hg : ∀ x ∈ μ.support, |g x| ≤ D) (hfg : ∀ x ∈ μ.support, f x ≤ g x) :
    expect μ f ≤ expect μ g := by
  refine (summable_of_bound hf).tsum_le_tsum (fun x ↦ ?_) (summable_of_bound hg)
  by_cases hx : x ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (hfg x hx) ENNReal.toReal_nonneg
  · rw [(PMF.apply_eq_zero_iff μ x).2 hx]
    simp

-- A nonnegative bounded function has a nonnegative expectation.
private theorem expect_nonneg {μ : PMF X} {f : X → ℝ} {C : ℝ} (hf : ∀ x ∈ μ.support, |f x| ≤ C)
    (h0 : ∀ x ∈ μ.support, 0 ≤ f x) : 0 ≤ expect μ f := by
  have := expect_mono (μ := μ) (f := fun _ ↦ 0) (C := 0) (fun x _ ↦ by simp) hf h0
  rwa [expect_const] at this

-- A function bounded by `C` on the support has an expectation bounded by `C`.
private theorem abs_expect_le {μ : PMF X} {f : X → ℝ} {C : ℝ} (hf : ∀ x ∈ μ.support, |f x| ≤ C) :
    |expect μ f| ≤ C := by
  rw [abs_le]
  constructor
  · have := expect_mono (μ := μ) (f := fun _ ↦ -C) (C := |C|) (fun x _ ↦ by simp) hf
      fun x hx ↦ neg_le_of_abs_le (hf x hx)
    rwa [expect_const] at this
  · have := expect_mono (μ := μ) (g := fun _ ↦ C) (D := |C|) hf (fun x _ ↦ by simp)
      fun x hx ↦ le_of_abs_le (hf x hx)
    rwa [expect_const] at this

-- The expectation under a point mass.
private theorem expect_pure (x : X) (f : X → ℝ) : expect (PMF.pure x) f = f x := by
  classical
  rw [expect, tsum_eq_single x fun y hy ↦ by rw [PMF.pure_apply_of_ne _ _ hy]; simp,
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul]

-- For nonnegative bounded functions the expectation is the real part of an extended sum.
private theorem expect_eq_toReal {μ : PMF X} {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) :
    expect μ f = (∑' x, μ x * ENNReal.ofReal (f x)).toReal := by
  rw [expect, ENNReal.tsum_toReal_eq fun x ↦ ENNReal.mul_ne_top (PMF.apply_ne_top μ x)
    ENNReal.ofReal_ne_top]
  refine tsum_congr fun x ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf0 x)]

-- An extended sum of a function bounded by `C` is at most `C`.
private theorem tsum_mul_ofReal_le {μ : PMF X} {f : X → ℝ} {C : ℝ} (hf : ∀ x, f x ≤ C) :
    ∑' x, μ x * ENNReal.ofReal (f x) ≤ ENNReal.ofReal C := by
  calc ∑' x, μ x * ENNReal.ofReal (f x) ≤ ∑' x, μ x * ENNReal.ofReal C :=
        tsum_le_tsum fun x ↦ by gcongr; exact hf x
    _ = ENNReal.ofReal C := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

-- Expectation under a bind, for a nonnegative bounded function.
private theorem expect_bind_of_nonneg (μ : PMF X) (ν : X → PMF Y) {f : Y → ℝ} {C : ℝ}
    (hf0 : ∀ y, 0 ≤ f y) (hfC : ∀ y, f y ≤ C) :
    expect (μ.bind ν) f = expect μ (fun x ↦ expect (ν x) f) := by
  rw [expect_eq_toReal hf0, expect_eq_toReal fun x ↦ by
    rw [expect_eq_toReal hf0]; exact ENNReal.toReal_nonneg]
  congr 1
  have hin : ∀ x, ENNReal.ofReal (expect (ν x) f) = ∑' y, ν x y * ENNReal.ofReal (f y) := by
    intro x
    rw [expect_eq_toReal hf0, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (tsum_mul_ofReal_le hfC))]
  simp_rw [hin, PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun x ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun y ↦ by ring

-- Expectation under a bind (Fubini), for a function bounded on the support.
private theorem expect_bind (μ : PMF X) (ν : X → PMF Y) {f : Y → ℝ} {C : ℝ}
    (hf : ∀ y ∈ (μ.bind ν).support, |f y| ≤ C) :
    expect (μ.bind ν) f = expect μ (fun x ↦ expect (ν x) f) := by
  -- Clip `f` to `[-C, C]`, which does not change it on the support.
  set g : Y → ℝ := fun y ↦ max (-C) (min C (f y)) with hg
  have hfg : ∀ y ∈ (μ.bind ν).support, f y = g y := fun y hy ↦ by
    have := abs_le.1 (hf y hy)
    simp only [hg]
    rw [min_eq_right this.2, max_eq_right this.1]
  have hC : 0 ≤ C ∨ ∀ y, y ∉ (μ.bind ν).support := by
    by_cases h : ∃ y, y ∈ (μ.bind ν).support
    · obtain ⟨y, hy⟩ := h
      exact Or.inl ((abs_nonneg _).trans (hf y hy))
    · exact Or.inr fun y hy ↦ h ⟨y, hy⟩
  rcases hC with hC | hC
  swap
  · obtain ⟨y, hy⟩ := (μ.bind ν).support_nonempty
    exact (hC y hy).elim
  have hgb : ∀ y, |g y| ≤ C := fun y ↦ by
    simp only [hg]
    rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  rw [expect_congr hfg]
  have hinner : ∀ x ∈ μ.support, expect (ν x) f = expect (ν x) g := fun x hx ↦
    expect_congr fun y hy ↦ hfg y ((PMF.mem_support_bind_iff μ ν y).2 ⟨x, hx, hy⟩)
  rw [expect_congr (μ := μ) (f := fun x ↦ expect (ν x) f) hinner]
  -- Shift by `C` to a nonnegative function.
  have h0 : ∀ y, 0 ≤ g y + C := fun y ↦ by linarith [neg_le_of_abs_le (hgb y)]
  have h1 : ∀ y, g y + C ≤ 2 * C := fun y ↦ by linarith [le_of_abs_le (hgb y)]
  have key := expect_bind_of_nonneg μ ν h0 h1
  have hb : ∀ {ρ : PMF Y}, ∀ y ∈ ρ.support, |g y| ≤ C := fun y _ ↦ hgb y
  have hc : ∀ {ρ : PMF Y}, ∀ y ∈ ρ.support, |(fun _ ↦ C) y| ≤ |C| := fun _ _ ↦ le_rfl
  rw [expect_add hb hc, expect_const] at key
  have hinner2 : ∀ x ∈ μ.support, expect (ν x) (fun y ↦ g y + C) = expect (ν x) g + C :=
    fun x _ ↦ by rw [expect_add hb hc, expect_const]
  rw [expect_congr hinner2, expect_add (C := C) (D := |C|)
    (fun x _ ↦ abs_expect_le hb) (fun x _ ↦ le_rfl), expect_const] at key
  linarith

-- Expectation under an image law, for a function bounded on the support.
private theorem expect_map (μ : PMF X) (φ : X → Y) {f : Y → ℝ} {C : ℝ}
    (hf : ∀ y ∈ (μ.map φ).support, |f y| ≤ C) :
    expect (μ.map φ) f = expect μ (fun x ↦ f (φ x)) := by
  have h := expect_bind μ (PMF.pure ∘ φ) (f := f) (C := C) hf
  change expect (μ.bind (PMF.pure ∘ φ)) f = _
  rw [h]
  exact expect_congr fun x _ ↦ expect_pure _ _

-- Jensen's inequality for the square.
private theorem sq_expect_le {μ : PMF X} {f : X → ℝ} {C : ℝ} (hf : ∀ x ∈ μ.support, |f x| ≤ C) :
    expect μ f ^ 2 ≤ expect μ (fun x ↦ f x ^ 2) := by
  set m := expect μ f
  have hsq : ∀ x ∈ μ.support, |f x ^ 2| ≤ C ^ 2 := fun x hx ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf x hx) 2
  have h0 := expect_nonneg (μ := μ) (f := fun x ↦ (f x - m) ^ 2) (C := (C + |m|) ^ 2)
    (fun x hx ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        (add_le_add (hf x hx) le_rfl)) 2) fun x _ ↦ sq_nonneg _
  have hexp : expect μ (fun x ↦ (f x - m) ^ 2) =
      expect μ (fun x ↦ f x ^ 2) - 2 * m * expect μ f + m ^ 2 := by
    have e1 : (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x ^ 2 - 2 * m * f x) + m ^ 2 := by
      funext x
      ring
    rw [e1, expect_add (C := C ^ 2 + 2 * |m| * C) (D := |m ^ 2|) (fun x hx ↦ by
        refine (abs_sub _ _).trans (add_le_add (hsq x hx) ?_)
        rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left (hf x hx) (by positivity)) (fun x _ ↦ le_rfl),
      expect_sub hsq (D := 2 * |m| * C) (fun x hx ↦ by
        rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left (hf x hx) (by positivity)),
      expect_const_mul, expect_const]
  rw [hexp] at h0
  nlinarith


-- `|E f| ≤ E |f|`.
private theorem abs_expect_le_expect_abs {μ : PMF X} {f : X → ℝ} {C : ℝ}
    (hf : ∀ x ∈ μ.support, |f x| ≤ C) : |expect μ f| ≤ expect μ (fun x ↦ |f x|) := by
  have hb : ∀ x ∈ μ.support, |(fun x ↦ |f x|) x| ≤ C := fun x hx ↦ by
    simpa only [abs_abs] using hf x hx
  rw [abs_le]
  constructor
  · have := expect_mono (μ := μ) (f := fun x ↦ -|f x|) (C := C) (fun x hx ↦ by
      simpa only [abs_neg, abs_abs] using hf x hx) hf fun x _ ↦ neg_abs_le _
    rwa [show (fun x ↦ -|f x|) = fun x ↦ -1 * |f x| by funext x; ring, expect_const_mul,
      neg_one_mul] at this
  · exact expect_mono hf hb fun x _ ↦ le_abs_self _

-- Expectations of finite sums.
private theorem expect_sum {ι : Type*} (t : Finset ι) {μ : PMF X} {f : ι → X → ℝ} {C : ι → ℝ}
    (hf : ∀ i ∈ t, ∀ x ∈ μ.support, |f i x| ≤ C i) :
    expect μ (fun x ↦ ∑ i ∈ t, f i x) = ∑ i ∈ t, expect μ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [expect_const]
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    rw [expect_add (hf j (Finset.mem_insert_self j t)) (D := ∑ i ∈ t, C i) fun x hx ↦
      (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi) x hx),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

-- On a finite type the expectation is a finite sum, and the weights sum to `1`.
private theorem expect_fintype [Fintype X] (μ : PMF X) (f : X → ℝ) :
    expect μ f = ∑ x, (μ x).toReal * f x := tsum_fintype _

-- On a finite type the masses sum to `1`.
private theorem sum_toReal_fintype [Fintype X] (μ : PMF X) : ∑ x, (μ x).toReal = 1 := by
  rw [← sum_toReal μ, tsum_fintype]

end Expect

/-! ### Procedures that call a generative model -/

/-- **The queries of a planner.** For a process with states in a set $S$ and actions
$0, \dots, K - 1$, a planner is a tree. At each node it either calls the generative model at a state
and an action of its choice, and gets a reward and a next state, or draws an action from a law of
its choice; it continues with a subtree that depends on the answer, and gives its output at a leaf.

Source: introduced here, as a model of the planners that use a generative model in [J.-B. Grill, O.
Darwiche Domingues, P. Ménard, R. Munos and M. Valko, *Planning in Entropy-Regularized Markov
Decision Processes and Games*, NeurIPS 2019][grill2019planning]. -/
inductive Query (S : Type) (K : ℕ) : Type → Type
  /-- Call the generative model at the state `s` and the action `a`; the answer is a reward and
  a next state. -/
  | call (s : S) (a : Fin K) : Query S K (ℝ × S)
  /-- Draw an action from the law `μ`. -/
  | draw (μ : PMF (Fin K)) : Query S K (Fin K)

variable {S : Type} {K : ℕ}

/-- **Law of the answer to a query of a planner.** Let $o$ be a generative model, which gives for
each state $s$ and action $a$ a law $o(s, a)$ of a pair of a reward and a next state. The answer to
a call at $(s, a)$ has the law $o(s, a)$, and the answer to a draw from a law $\mu$ on the actions
has the law $\mu$.

Source: introduced here. -/
noncomputable def Query.answer (o : S → Fin K → PMF (ℝ × S)) : {ι : Type} → Query S K ι → PMF ι
  | _, .call s a => o s a
  | _, .draw μ => μ

/-- **Law of the output of a planner.** Let $o$ be a generative model, which gives for each state
$s$ and action $a$ a law $o(s, a)$ of a pair of a reward and a next state, and let $t$ be a planner:
a tree whose nodes are calls at a state and an action or draws from a law on the actions, with a
subtree for each answer and an output at each leaf. The law of the output of $t$ is obtained by
answering each call at $(s, a)$ with a draw from $o(s, a)$ and each draw from $\mu$ with a draw from
$\mu$, independently at each node, and returning the output of the leaf reached.

Source: introduced here. -/
noncomputable def run {X : Type} (o : S → Fin K → PMF (ℝ × S)) (t : FreeM (Query S K) X) :
    PMF X :=
  t.liftM (Query.answer o)

/-- **Bound on the number of calls of a planner.** A planner, a tree whose nodes are calls to the
generative model or draws of actions, makes at most $n$ calls when every branch of the tree,
whatever the answers, has at most $n$ call nodes; draws are not counted. A leaf makes at most $n$
calls for every $n$.

Source: introduced here. -/
def callsLe {X : Type} : FreeM (Query S K) X → ℕ → Prop
  | .pure _, _ => True
  | .liftBind (.call _ _) k, n => 1 ≤ n ∧ ∀ r, callsLe (k r) (n - 1)
  | .liftBind (.draw _) k, n => ∀ a, callsLe (k a) n

section Procedures

variable {X Y : Type} (o : S → Fin K → PMF (ℝ × S))

/-- **Law of a planner without a query.** For every generative model, the planner that returns a
value $x$ at once outputs $x$ with probability $1$.

Source: derived here. -/
theorem run_pure (x : X) : run o (pure x : FreeM (Query S K) X) = PMF.pure x := rfl

/-- **Law of two planners run one after the other.** Let $o$ be a generative model, $t$ a planner
and, for each output $x$ of $t$, a planner $f(x)$. Write $P_u$ for the law of the output of a
planner $u$ when its calls are answered by $o$. The planner that runs $t$ and then $f(x)$ on the
output $x$ of $t$ has the output law $\sum_x P_t(x)\, P_{f(x)}$.

Source: derived here. -/
theorem run_bind (t : FreeM (Query S K) X) (f : X → FreeM (Query S K) Y) :
    run o (t >>= f) = (run o t).bind fun x ↦ run o (f x) := by
  simp only [run, FreeM.liftM_bind]
  rfl

-- The law of a transformed output.
private theorem run_map (t : FreeM (Query S K) X) (φ : X → Y) :
    run o (φ <$> t) = (run o t).map φ := by
  simp only [run, FreeM.liftM_map]
  rfl

/-- **Law of a single call.** For a generative model $o$, a state $s$ and an action $a$, the planner
that calls the generative model at $(s, a)$ and returns the answer has the output law $o(s, a)$.

Source: derived here. -/
theorem run_call (s : S) (a : Fin K) : run o (FreeM.lift (Query.call s a)) = o s a := by
  simp only [run, FreeM.liftM_lift]
  rfl

-- The law of a single draw.
private theorem run_draw (μ : PMF (Fin K)) : run o (FreeM.lift (Query.draw (S := S) μ)) = μ := by
  simp only [run, FreeM.liftM_lift]
  rfl

/-- **Allowing more calls.** If every branch of a planner makes at most $n$ calls to the generative
model and $n \le m$, then every branch makes at most $m$ calls.

Source: derived here. -/
theorem callsLe_mono {t : FreeM (Query S K) X} {n m : ℕ} (h : callsLe t n) (hnm : n ≤ m) :
    callsLe t m := by
  induction t generalizing n m with
  | pure x => trivial
  | lift_bind op k ih =>
    cases op with
    | call s a =>
      obtain ⟨h1, h2⟩ := h
      exact ⟨h1.trans hnm, fun r ↦ ih r (h2 r) (by omega)⟩
    | draw μ => exact fun a ↦ ih a (h a) hnm

/-- **Calls of two planners run one after the other.** If every branch of a planner $t$ makes at
most $n$ calls to the generative model and, for every output $x$ of $t$, every branch of a planner
$f(x)$ makes at most $m$ calls, then every branch of the planner that runs $t$ and then $f(x)$ on
the output $x$ makes at most $n + m$ calls.

Source: derived here. -/
theorem callsLe_bind {t : FreeM (Query S K) X} {f : X → FreeM (Query S K) Y} {n m : ℕ}
    (ht : callsLe t n) (hf : ∀ x, callsLe (f x) m) : callsLe (t >>= f) (n + m) := by
  induction t generalizing n with
  | pure x => exact callsLe_mono (hf x) (by omega)
  | lift_bind op k ih =>
    cases op with
    | call s a =>
      obtain ⟨h1, h2⟩ := ht
      refine ⟨by omega, fun r ↦ ?_⟩
      have := ih r (h2 r)
      rwa [show n - 1 + m = n + m - 1 by omega] at this
    | draw μ => exact fun a ↦ ih a (ht a)

-- Transforming the output keeps a bound on the calls.
private theorem callsLe_map {t : FreeM (Query S K) X} {n : ℕ} (φ : X → Y) (ht : callsLe t n) :
    callsLe (φ <$> t) n := by
  have h := callsLe_bind (f := fun x ↦ (pure (φ x) : FreeM (Query S K) Y)) (m := 0) ht
    fun _ ↦ trivial
  rw [← bind_pure_comp]
  simpa using h

/-- **A call followed by planners.** If, for every answer $r$ of the generative model, every branch
of a planner $k(r)$ makes at most $n$ calls, then the planner that calls the generative model at a
state and an action and continues with $k(r)$ on the answer $r$ makes at most $n + 1$ calls on every
branch.

Source: derived here. -/
theorem callsLe_call_bind {s : S} {a : Fin K} {k : ℝ × S → FreeM (Query S K) X} {n : ℕ}
    (hk : ∀ r, callsLe (k r) n) : callsLe (FreeM.lift (Query.call s a) >>= k) (n + 1) :=
  ⟨by omega, fun r ↦ by simpa using hk r⟩

/-- **A draw costs no call.** If, for every action $a$, every branch of a planner $k(a)$ makes at
most $n$ calls to the generative model, then the planner that draws an action $a$ from a law on the
actions and continues with $k(a)$ makes at most $n$ calls on every branch.

Source: derived here. -/
theorem callsLe_draw_bind {μ : PMF (Fin K)} {k : Fin K → FreeM (Query S K) X} {n : ℕ}
    (hk : ∀ a, callsLe (k a) n) : callsLe (FreeM.lift (Query.draw (S := S) μ) >>= k) n :=
  fun a ↦ hk a

end Procedures

/-! ### The building blocks of the planner -/

section Blocks

variable (F : S → (Fin K → ℝ) → ℝ) (w : S → (Fin K → ℝ) → Fin K → ℝ) (γ : ℝ)

-- One call at `(s, a)`, followed by the procedure `X` at the next state `z`; the output is
-- `ρ + γ x`, where `ρ` is the reward and `x` the output of `X z`.
private noncomputable def sample (X : S → FreeM (Query S K) ℝ) (s : S) (a : Fin K) :
    FreeM (Query S K) ℝ :=
  FreeM.lift (Query.call s a) >>= fun r ↦ (fun x ↦ r.1 + γ * x) <$> X r.2

-- The sum of the outputs of `n` independent runs of `t`.
private def sumRuns (t : FreeM (Query S K) ℝ) : ℕ → FreeM (Query S K) ℝ
  | 0 => pure 0
  | n + 1 => t >>= fun x ↦ (fun y ↦ x + y) <$> sumRuns t n

-- The vector `(x, v 0, …, v (n - 1))`.
private def consVec {n : ℕ} (x : ℝ) (v : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons x v

-- The vector of the outputs of independent runs of `t i`, one for each `i`.
private def vecRuns : {n : ℕ} → (Fin n → FreeM (Query S K) ℝ) → FreeM (Query S K) (Fin n → ℝ)
  | 0, _ => pure fun i ↦ i.elim0
  | _ + 1, t => t 0 >>= fun x ↦ consVec x <$> vecRuns fun i ↦ t i.succ

-- Clipping to `[-B, B]`.
private noncomputable def clip (B x : ℝ) : ℝ := max (-B) (min B x)

-- Estimates of the action values at `s`: for each action, the average of `N` independent
-- samples, clipped to `[-B, B]`.
private noncomputable def qTree (X : S → FreeM (Query S K) ℝ) (B : ℝ) (N : ℕ) (s : S) :
    FreeM (Query S K) (Fin K → ℝ) :=
  (fun v a ↦ clip B (v a / N)) <$> vecRuns fun a ↦ sumRuns (sample γ X s a) N

-- The value estimate `F s Q̂` of estimated action values `Q̂`.
private noncomputable def valueOfQ (Qh : S → FreeM (Query S K) (Fin K → ℝ)) (s : S) :
    FreeM (Query S K) ℝ :=
  F s <$> Qh s

-- The law of an action drawn with probabilities proportional to the weights `v`, when they are
-- nonnegative with a positive sum; the point mass at `0` otherwise.
private noncomputable def normLaw [NeZero K] (v : Fin K → ℝ) : PMF (Fin K) :=
  if h : (∀ a, 0 ≤ v a) ∧ 0 < ∑ a, v a then
    PMF.ofFintype (fun a ↦ ENNReal.ofReal (v a / ∑ b, v b)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (h.1 a) h.2.le, ← sum_div,
        div_self h.2.ne', ENNReal.ofReal_one])
  else PMF.pure 0

-- The smooth step: with estimated action values `q` and weights `v = w s q` of sum `m`, draw `a`
-- from `normLaw v`, call the generative model at `(s, a)`, and output
-- `F s q - ⟨v, q⟩ + m (ρ + γ x)` with `x` the output of `X z`.
private noncomputable def smoothStep [NeZero K] (Qh : S → FreeM (Query S K) (Fin K → ℝ))
    (X : S → FreeM (Query S K) ℝ) (s : S) : FreeM (Query S K) ℝ :=
  Qh s >>= fun q ↦ FreeM.lift (Query.draw (S := S) (normLaw (w s q))) >>= fun a ↦
    FreeM.lift (Query.call s a) >>= fun r ↦
      (fun x ↦ F s q - ∑ b, w s q b * q b + (∑ b, w s q b) * (r.1 + γ * x)) <$> X r.2

-- `sample` makes one call more than `X`.
private theorem callsLe_sample {X : S → FreeM (Query S K) ℝ} {n : ℕ} (hX : ∀ z, callsLe (X z) n)
    (s : S) (a : Fin K) : callsLe (sample γ X s a) (n + 1) :=
  callsLe_call_bind fun r ↦ callsLe_map _ (hX r.2)

-- `sumRuns t N` makes at most `N` times the calls of `t`.
private theorem callsLe_sumRuns {t : FreeM (Query S K) ℝ} {c : ℕ} (ht : callsLe t c) :
    ∀ N, callsLe (sumRuns t N) (N * c)
  | 0 => by rw [sumRuns]; trivial
  | N + 1 => by
    have := callsLe_bind ht fun x ↦ callsLe_map (fun y ↦ x + y) (callsLe_sumRuns ht N)
    rw [sumRuns]
    rwa [show c + N * c = (N + 1) * c by ring] at this

-- `vecRuns t` makes at most `n` times the largest number of calls of the `t i`.
private theorem callsLe_vecRuns {c : ℕ} :
    ∀ {n : ℕ} {t : Fin n → FreeM (Query S K) ℝ}, (∀ i, callsLe (t i) c) →
      callsLe (vecRuns t) (n * c)
  | 0, _, _ => by rw [vecRuns]; trivial
  | n + 1, t, ht => by
    have := callsLe_bind (ht 0) fun x ↦ callsLe_map (consVec x)
      (callsLe_vecRuns (n := n) (t := fun i ↦ t i.succ) fun i ↦ ht i.succ)
    rw [vecRuns]
    rwa [show c + n * c = (n + 1) * c by ring] at this

-- `qTree` makes at most `K N (n + 1)` calls when `X` makes at most `n`.
private theorem callsLe_qTree {X : S → FreeM (Query S K) ℝ} {n : ℕ} (hX : ∀ z, callsLe (X z) n)
    (B : ℝ) (N : ℕ) (s : S) : callsLe (qTree γ X B N s) (K * (N * (n + 1))) :=
  callsLe_map _ (callsLe_vecRuns fun a ↦ callsLe_sumRuns (callsLe_sample γ hX s a) N)

-- The smooth step makes the calls of `Qh`, one call, and the calls of `X`.
private theorem callsLe_smoothStep [NeZero K] {Qh : S → FreeM (Query S K) (Fin K → ℝ)}
    {X : S → FreeM (Query S K) ℝ} {c n : ℕ} (hQ : ∀ s, callsLe (Qh s) c)
    (hX : ∀ z, callsLe (X z) n) (s : S) : callsLe (smoothStep F w γ Qh X s) (c + (n + 1)) :=
  callsLe_bind (hQ s) fun _ ↦ callsLe_draw_bind fun _ ↦
    callsLe_call_bind fun r ↦ callsLe_map _ (hX r.2)

end Blocks

-- `(∑ b, v b) · normLaw v a = v a` for nonnegative weights `v`, also when their sum is `0`.
private theorem sum_mul_normLaw [NeZero K] {v : Fin K → ℝ} (hv : ∀ a, 0 ≤ v a) (a : Fin K) :
    (∑ b, v b) * (normLaw v a).toReal = v a := by
  by_cases h : 0 < ∑ b, v b
  · simp only [normLaw, hv, h, implies_true, and_self, ↓reduceDIte, PMF.ofFintype_apply]
    rw [ENNReal.toReal_ofReal (div_nonneg (hv a) h.le)]
    field_simp
  · have h0 : ∑ b, v b = 0 := le_antisymm (not_lt.1 h) (sum_nonneg fun b _ ↦ hv b)
    have ha : v a = 0 := (sum_eq_zero_iff_of_nonneg fun b _ ↦ hv b).1 h0 a (mem_univ a)
    rw [h0, ha, zero_mul]

-- `|∑ a, v a * x a| ≤ c` for nonnegative weights of sum at most `1` and `|x a| ≤ c`.
private theorem abs_sum_weight_mul_le {v x : Fin K → ℝ} {c : ℝ} (hv0 : ∀ a, 0 ≤ v a)
    (hv1 : ∑ a, v a ≤ 1) (hc : 0 ≤ c) (hx : ∀ a, |x a| ≤ c) : |∑ a, v a * x a| ≤ c := by
  calc |∑ a, v a * x a| ≤ ∑ a, v a * c := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hv0 a)]
        exact mul_le_mul_of_nonneg_left (hx a) (hv0 a)
    _ = (∑ a, v a) * c := by rw [sum_mul]
    _ ≤ 1 * c := mul_le_mul_of_nonneg_right hv1 hc
    _ = c := one_mul c

-- A function within `(L/2) ‖q' - q‖²` of its linearization with nonnegative weights of sum at
-- most `1` is `1`-Lipschitz for the sup norm: cut the segment from `q'` to `q` into `n` pieces;
-- each piece contributes at most `‖h‖ / n + (|L| / 2) ‖h‖² / n²`, with `h = q - q'`.
private theorem abs_sub_le_norm_of_quadratic {f : (Fin K → ℝ) → ℝ} {g : (Fin K → ℝ) → Fin K → ℝ}
    {L : ℝ} (hg0 : ∀ q a, 0 ≤ g q a) (hg1 : ∀ q, ∑ a, g q a ≤ 1)
    (hf : ∀ q q', |f q' - f q - ∑ a, g q a * (q' a - q a)| ≤ L / 2 * ‖q' - q‖ ^ 2)
    (q q' : Fin K → ℝ) : |f q - f q'| ≤ ‖q - q'‖ := by
  -- One piece.
  have hstep : ∀ x y : Fin K → ℝ, |f y - f x| ≤ ‖y - x‖ + |L| / 2 * ‖y - x‖ ^ 2 := by
    intro x y
    have h1 := hf x y
    have h2 : |∑ a, g x a * (y a - x a)| ≤ ‖y - x‖ :=
      abs_sum_weight_mul_le (hg0 x) (hg1 x) (norm_nonneg _) fun a ↦ by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (y - x) a
    have h3 : L / 2 * ‖y - x‖ ^ 2 ≤ |L| / 2 * ‖y - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self L]) (sq_nonneg _)
    calc |f y - f x| = |(f y - f x - ∑ a, g x a * (y a - x a)) + ∑ a, g x a * (y a - x a)| := by
          ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ ‖y - x‖ + |L| / 2 * ‖y - x‖ ^ 2 := by linarith
  set h := q - q'
  -- `n` pieces.
  have hn : ∀ n : ℕ, 0 < n → |f q - f q'| ≤ ‖h‖ + |L| * ‖h‖ ^ 2 / (2 * n) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set x : ℕ → Fin K → ℝ := fun i ↦ q' + ((i : ℝ) / n) • h
    have hx0 : x 0 = q' := by simp [x]
    have hxn : x n = q := by
      simp only [x, div_self hn'.ne', one_smul, h]
      abel
    have hdiff : ∀ i, x (i + 1) - x i = (1 / (n : ℝ)) • h := by
      intro i
      simp only [x]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      ring
    have hnorm : ‖(1 / (n : ℝ)) • h‖ = ‖h‖ / n := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      ring
    have htel : f q - f q' = ∑ i ∈ range n, (f (x (i + 1)) - f (x i)) := by
      rw [sum_range_sub (fun i ↦ f (x i)), hxn, hx0]
    rw [htel]
    calc |∑ i ∈ range n, (f (x (i + 1)) - f (x i))| ≤
          ∑ i ∈ range n, |f (x (i + 1)) - f (x i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range n, (‖h‖ / n + |L| / 2 * (‖h‖ / n) ^ 2) := sum_le_sum fun i _ ↦ by
          have := hstep (x i) (x (i + 1))
          rwa [hdiff, hnorm] at this
      _ = ‖h‖ + |L| * ‖h‖ ^ 2 / (2 * n) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          field_simp
  -- Let `n` grow.
  by_contra hcon
  rw [not_le] at hcon
  set d := |f q - f q'| - ‖h‖ with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  obtain ⟨n, hn1⟩ := exists_nat_gt (|L| * ‖h‖ ^ 2 / (2 * d))
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn1
    exact_mod_cast this
  have h1 := hn n hnpos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  have h2 : |L| * ‖h‖ ^ 2 / (2 * n) < d := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hn1
    nlinarith
  linarith

/-! ### Means and second moments of the building blocks -/

-- A variance is at most the bound on the square: `E (x - E x)² ≤ D²` when `|x| ≤ D`.
private theorem expect_sq_sub_mean_le {X : Type} {μ : PMF X} {f : X → ℝ} {D : ℝ}
    (hf : ∀ x ∈ μ.support, |f x| ≤ D) :
    expect μ (fun x ↦ (f x - expect μ f) ^ 2) ≤ D ^ 2 := by
  set m := expect μ f
  have hsq : ∀ x ∈ μ.support, |f x ^ 2| ≤ D ^ 2 := fun x hx ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf x hx) 2
  have h2m : ∀ x ∈ μ.support, |2 * m * f x| ≤ 2 * |m| * D := fun x hx ↦ by
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (hf x hx) (by positivity)
  have e1 : (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x ^ 2 - 2 * m * f x) + m ^ 2 := by
    funext x
    ring
  rw [e1, expect_add (C := D ^ 2 + 2 * |m| * D) (D := |m ^ 2|)
    (fun x hx ↦ (abs_sub _ _).trans (add_le_add (hsq x hx) (h2m x hx))) (fun x _ ↦ le_rfl),
    expect_sub hsq h2m, expect_const_mul, expect_const]
  have : expect μ (fun x ↦ f x ^ 2) ≤ D ^ 2 :=
    le_of_abs_le (abs_expect_le hsq)
  nlinarith [sq_nonneg m]

-- `E (c + w)² = c² + E w²` when `E w = 0`.
private theorem expect_sq_const_add {X : Type} {μ : PMF X} {w : X → ℝ} {D : ℝ}
    (hw : ∀ x ∈ μ.support, |w x| ≤ D) (h0 : expect μ w = 0) (c : ℝ) :
    expect μ (fun x ↦ (c + w x) ^ 2) = c ^ 2 + expect μ (fun x ↦ w x ^ 2) := by
  have hsq : ∀ x ∈ μ.support, |w x ^ 2| ≤ D ^ 2 := fun x hx ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw x hx) 2
  have hcw : ∀ x ∈ μ.support, |2 * c * w x| ≤ 2 * |c| * D := fun x hx ↦ by
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (hw x hx) (by positivity)
  have e1 : (fun x ↦ (c + w x) ^ 2) = fun x ↦ c ^ 2 + (2 * c * w x + w x ^ 2) := by
    funext x
    ring
  rw [e1, expect_add (C := |c ^ 2|) (D := 2 * |c| * D + D ^ 2) (fun x _ ↦ le_rfl)
    (fun x hx ↦ (abs_add_le _ _).trans (add_le_add (hcw x hx) (hsq x hx))), expect_const,
    expect_add hcw hsq, expect_const_mul, h0]
  ring

-- `(x + y)² ≤ x² / (1 - β) + y² / β` for `0 < β < 1`.
private theorem sq_add_le_div {x y β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (x + y) ^ 2 ≤ x ^ 2 / (1 - β) + y ^ 2 / β := by
  have h1 : 0 < 1 - β := by linarith
  rw [div_add_div _ _ h1.ne' hβ0.ne', le_div_iff₀ (mul_pos h1 hβ0)]
  nlinarith [sq_nonneg (β * x - (1 - β) * y)]

-- Clipping to `[-B, B]` moves no point farther from a point of `[-B, B]`.
private theorem abs_clip_sub_le {B x y : ℝ} (hy : |y| ≤ B) : |clip B x - y| ≤ |x - y| := by
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  simp only [clip]
  rcases le_total x B with h | h
  · rw [min_eq_right h]
    rcases le_total (-B) x with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_of_nonpos (by linarith : -B - y ≤ 0),
        abs_of_nonpos (by linarith : x - y ≤ 0)]
      linarith
  · rw [min_eq_left h, max_eq_right (by linarith)]
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ B - y), abs_of_nonneg (by linarith)]
    linarith

-- Clipped values lie in `[-B, B]`.
private theorem abs_clip_le {B x : ℝ} (hB : 0 ≤ B) : |clip B x| ≤ B := by
  simp only [clip]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

section Analysis

variable (o : S → Fin K → PMF (ℝ × S)) (γ : ℝ) (V : S → ℝ)

-- The action values of `V`: `Q(s, a) = E[ρ + γ V(z)]` for `(ρ, z)` drawn from `o s a`.
private noncomputable def qVal (s : S) (a : Fin K) : ℝ := expect (o s a) fun r ↦ r.1 + γ * V r.2

variable {o γ V}

-- Rewards in `[0, 1]` and `|V| ≤ B` give `|ρ + γ V(z)| ≤ 1 + γ B` on the support.
private theorem abs_reward_add_le (hρ : ∀ s a, ∀ r ∈ (o s a).support, 0 ≤ r.1 ∧ r.1 ≤ 1)
    (hγ : 0 ≤ γ) {B : ℝ} {f : S → ℝ} (hf : ∀ z, |f z| ≤ B) (s : S) (a : Fin K) :
    ∀ r ∈ (o s a).support, |r.1 + γ * f r.2| ≤ 1 + γ * B := fun r hr ↦ by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_le]
    constructor <;> linarith [hρ s a r hr]
  · rw [abs_mul, abs_of_nonneg hγ]
    exact mul_le_mul_of_nonneg_left (hf r.2) hγ

-- The law of `sample γ X s a`.
private theorem run_sample (X : S → FreeM (Query S K) ℝ) (s : S) (a : Fin K) :
    run o (sample γ X s a) = (o s a).bind fun r ↦ (run o (X r.2)).map fun x ↦ r.1 + γ * x := by
  simp only [sample, run_bind, run_call, run_map]

-- Outputs of `sample` are bounded by `1 + γ W`.
private theorem sample_support (hρ : ∀ s a, ∀ r ∈ (o s a).support, 0 ≤ r.1 ∧ r.1 ≤ 1)
    (hγ : 0 ≤ γ) {X : S → FreeM (Query S K) ℝ} {W : ℝ}
    (hW : ∀ z, ∀ x ∈ (run o (X z)).support, |x| ≤ W) (s : S) (a : Fin K) :
    ∀ y ∈ (run o (sample γ X s a)).support, |y| ≤ 1 + γ * W := by
  intro y hy
  rw [run_sample, PMF.mem_support_bind_iff] at hy
  obtain ⟨r, hr, hy⟩ := hy
  rw [PMF.mem_support_map_iff] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_le]
    constructor <;> linarith [hρ s a r hr]
  · rw [abs_mul, abs_of_nonneg hγ]
    exact mul_le_mul_of_nonneg_left (hW r.2 x hx) hγ

-- The mean of `sample` is within `γ e` of the action value when `X` has bias at most `e`.
private theorem sample_mean (hρ : ∀ s a, ∀ r ∈ (o s a).support, 0 ≤ r.1 ∧ r.1 ≤ 1)
    (hγ : 0 ≤ γ) {X : S → FreeM (Query S K) ℝ} {W BV e : ℝ}
    (hW : ∀ z, ∀ x ∈ (run o (X z)).support, |x| ≤ W) (hV : ∀ z, |V z| ≤ BV)
    (he : ∀ z, |expect (run o (X z)) (fun x ↦ x) - V z| ≤ e) (s : S) (a : Fin K) :
    |expect (run o (sample γ X s a)) (fun y ↦ y) - qVal o γ V s a| ≤ γ * e := by
  set m : S → ℝ := fun z ↦ expect (run o (X z)) fun x ↦ x
  have hm : ∀ z, |m z| ≤ W := fun z ↦ abs_expect_le (hW z)
  have hinner : ∀ r : ℝ × S,
      expect ((run o (X r.2)).map fun x ↦ r.1 + γ * x) (fun y ↦ y) = r.1 + γ * m r.2 := by
    intro r
    rw [expect_map (C := |r.1| + |γ| * W) _ _ fun y hy ↦ by
      rw [PMF.mem_support_map_iff] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hW r.2 x hx) (abs_nonneg _)]
    rw [expect_add (C := |r.1|) (D := |γ| * W) (fun _ _ ↦ le_rfl) (fun x hx ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hW r.2 x hx) (abs_nonneg _)), expect_const,
      expect_const_mul]
  rw [run_sample, expect_bind (C := 1 + γ * W) _ _ fun y hy ↦
      sample_support hρ hγ hW s a y (by rwa [run_sample])]
  simp only [hinner]
  rw [qVal, ← expect_sub (abs_reward_add_le hρ hγ hm s a) (abs_reward_add_le hρ hγ hV s a)]
  have e1 : ∀ r : ℝ × S, r.1 + γ * m r.2 - (r.1 + γ * V r.2) = γ * (m r.2 - V r.2) :=
    fun r ↦ by ring
  simp only [e1]
  rw [expect_const_mul, abs_mul, abs_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left (abs_expect_le fun r _ ↦ he r.2) hγ

-- The law of `sumRuns t (n + 1)`.
private theorem run_sumRuns_succ (t : FreeM (Query S K) ℝ) (n : ℕ) :
    run o (sumRuns t (n + 1)) =
      (run o t).bind fun x ↦ (run o (sumRuns t n)).map fun y ↦ x + y := by
  simp only [sumRuns, run_bind, run_map]

-- The sum of `n` runs: bounded by `n D`, with mean `n m` and second moment about the mean at
-- most `n D²`.
private theorem sumRuns_moments {t : FreeM (Query S K) ℝ} {D : ℝ}
    (hD : ∀ x ∈ (run o t).support, |x| ≤ D) :
    ∀ n : ℕ, (∀ y ∈ (run o (sumRuns t n)).support, |y| ≤ n * D) ∧
      expect (run o (sumRuns t n)) (fun y ↦ y) = n * expect (run o t) (fun x ↦ x) ∧
      expect (run o (sumRuns t n)) (fun y ↦ (y - n * expect (run o t) (fun x ↦ x)) ^ 2) ≤
        n * D ^ 2
  | 0 => by
    simp only [sumRuns, run_pure, PMF.support_pure, Set.mem_singleton_iff, forall_eq,
      abs_zero, CharP.cast_eq_zero, zero_mul, le_refl, true_and, expect_pure]
    simp
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := sumRuns_moments hD n
    set m := expect (run o t) fun x ↦ x
    have hsupp : ∀ y ∈ (run o (sumRuns t (n + 1))).support, |y| ≤ (n + 1 : ℕ) * D := by
      intro y hy
      rw [run_sumRuns_succ, PMF.mem_support_bind_iff] at hy
      obtain ⟨x, hx, hy⟩ := hy
      rw [PMF.mem_support_map_iff] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      push_cast
      linarith [abs_add_le x y', hD x hx, h1 y' hy']
    have hmapb : ∀ x, ∀ y ∈ ((run o (sumRuns t n)).map fun y ↦ x + y).support,
        |y| ≤ |x| + n * D := fun x y hy ↦ by
      rw [PMF.mem_support_map_iff] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      exact (abs_add_le _ _).trans (add_le_add le_rfl (h1 y' hy'))
    refine ⟨hsupp, ?_, ?_⟩
    · rw [run_sumRuns_succ, expect_bind (C := (n + 1 : ℕ) * D) _ _ fun y hy ↦
        hsupp y (by rwa [run_sumRuns_succ])]
      have hin : ∀ x, expect ((run o (sumRuns t n)).map fun y ↦ x + y) (fun y ↦ y) =
          x + n * m := fun x ↦ by
        rw [expect_map (C := |x| + n * D) _ _ (hmapb x), expect_add (C := |x|) (D := n * D)
          (fun _ _ ↦ le_rfl) h1, expect_const, h2]
      simp only [hin]
      rw [expect_add (C := D) (D := |(n : ℝ) * m|) hD (fun _ _ ↦ le_rfl), expect_const]
      push_cast
      ring
    · have hb2 : ∀ y ∈ (run o (sumRuns t (n + 1))).support,
          |(y - (n + 1 : ℕ) * m) ^ 2| ≤ ((n + 1 : ℕ) * D + |((n + 1 : ℕ) : ℝ) * m|) ^ 2 :=
        fun y hy ↦ by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
            (add_le_add (hsupp y hy) le_rfl)) 2
      rw [run_sumRuns_succ, expect_bind _ _ fun y hy ↦ hb2 y (by rwa [run_sumRuns_succ])]
      have hw : ∀ y ∈ (run o (sumRuns t n)).support, |y - n * m| ≤ n * D + |(n : ℝ) * m| :=
        fun y hy ↦ (abs_sub _ _).trans (add_le_add (h1 y hy) le_rfl)
      have hw0 : expect (run o (sumRuns t n)) (fun y ↦ y - n * m) = 0 := by
        rw [expect_sub h1 (D := |(n : ℝ) * m|) (fun _ _ ↦ le_rfl), h2, expect_const, sub_self]
      have hin : ∀ x, expect ((run o (sumRuns t n)).map fun y ↦ x + y)
          (fun y ↦ (y - (n + 1 : ℕ) * m) ^ 2) =
          (x - m) ^ 2 + expect (run o (sumRuns t n)) (fun y ↦ (y - n * m) ^ 2) := fun x ↦ by
        rw [expect_map (C := ((|x| + n * D) + |((n + 1 : ℕ) : ℝ) * m|) ^ 2) _ _ fun y hy ↦ by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
            (add_le_add (hmapb x y hy) le_rfl)) 2]
        have e1 : ∀ y, (x + y - (n + 1 : ℕ) * m) ^ 2 = ((x - m) + (y - n * m)) ^ 2 :=
          fun y ↦ by push_cast; ring
        simp only [e1]
        exact expect_sq_const_add hw hw0 (x - m)
      simp only [hin]
      have hxm : ∀ x ∈ (run o t).support, |(x - m) ^ 2| ≤ (D + |m|) ^ 2 := fun x hx ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hD x hx) le_rfl)) 2
      rw [expect_add hxm (D := |expect (run o (sumRuns t n)) (fun y ↦ (y - n * m) ^ 2)|)
        (fun _ _ ↦ le_rfl), expect_const]
      have := expect_sq_sub_mean_le hD
      push_cast
      nlinarith

-- The law of `vecRuns t` for `n + 1` coordinates.
private theorem run_vecRuns_succ {n : ℕ} (t : Fin (n + 1) → FreeM (Query S K) ℝ) :
    run o (vecRuns t) =
      (run o (t 0)).bind fun x ↦ (run o (vecRuns fun i ↦ t i.succ)).map (consVec x) := by
  rw [vecRuns]
  simp only [run_bind, run_map]

-- Each coordinate of a vector of independent runs is in the support of its run.
private theorem vecRuns_support :
    ∀ {n : ℕ} (t : Fin n → FreeM (Query S K) ℝ), ∀ v ∈ (run o (vecRuns t)).support,
      ∀ i, v i ∈ (run o (t i)).support
  | 0, _, _, _, i => i.elim0
  | n + 1, t, v, hv, i => by
    rw [run_vecRuns_succ, PMF.mem_support_bind_iff] at hv
    obtain ⟨x, hx, hv⟩ := hv
    rw [PMF.mem_support_map_iff] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    induction i using Fin.cases with
    | zero => simpa [consVec] using hx
    | succ j => simpa [consVec] using vecRuns_support (fun i ↦ t i.succ) v' hv' j

-- The law of each coordinate of a vector of independent runs is that of its run.
private theorem vecRuns_marginal :
    ∀ {n : ℕ} (t : Fin n → FreeM (Query S K) ℝ) (i : Fin n) (g : ℝ → ℝ) {C : ℝ},
      (∀ x ∈ (run o (t i)).support, |g x| ≤ C) →
      expect (run o (vecRuns t)) (fun v ↦ g (v i)) = expect (run o (t i)) g
  | 0, _, i, _, _, _ => i.elim0
  | n + 1, t, i, g, C, hg => by
    have hb : ∀ v ∈ (run o (vecRuns t)).support, |g (v i)| ≤ C := fun v hv ↦
      hg _ (vecRuns_support t v hv i)
    rw [run_vecRuns_succ] at hb ⊢
    rw [expect_bind _ _ hb]
    -- On the support of the first coordinate, the inner expectation is computed by cases.
    have hin : ∀ x ∈ (run o (t 0)).support,
        expect ((run o (vecRuns fun i ↦ t i.succ)).map (consVec x)) (fun v ↦ g (v i)) =
          expect (run o (vecRuns fun i ↦ t i.succ)) (fun v' ↦ g (consVec x v' i)) := by
      intro x hx
      refine expect_map _ _ (C := C) fun v hv ↦ hb v ?_
      exact (PMF.mem_support_bind_iff _ _ _).2 ⟨x, hx, hv⟩
    rw [expect_congr hin]
    induction i using Fin.cases with
    | zero =>
      simp only [consVec, Fin.cons_zero, expect_const]
    | succ j =>
      simp only [consVec, Fin.cons_succ]
      rw [vecRuns_marginal (fun i ↦ t i.succ) j g hg, expect_const]

variable (o γ V) in
-- A family `X` of value estimates is good with size `W` and precision `e` when every output is
-- at most `W` in absolute value and the mean is within `e` of `V`, at every state.
private def ValueGood (W e : ℝ) (X : S → FreeM (Query S K) ℝ) : Prop :=
  ∀ s, (∀ x ∈ (run o (X s)).support, |x| ≤ W) ∧ |expect (run o (X s)) (fun x ↦ x) - V s| ≤ e

variable (o γ V) in
-- A family `Qh` of action-value estimates is good with size `B` and precision `d` when every
-- coordinate is at most `B` and the mean squared sup-distance to the action values is at most
-- `d²`, at every state.
private def QGood (B d : ℝ) (Qh : S → FreeM (Query S K) (Fin K → ℝ)) : Prop :=
  ∀ s, (∀ q ∈ (run o (Qh s)).support, ∀ a, |q a| ≤ B) ∧
    expect (run o (Qh s)) (fun q ↦ ‖q - qVal o γ V s‖ ^ 2) ≤ d ^ 2

-- The sup norm of a vector with coordinates at most `B`.
private theorem norm_le_of_abs_le {q : Fin K → ℝ} {B : ℝ} (hB : 0 ≤ B) (hq : ∀ a, |q a| ≤ B) :
    ‖q‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun a ↦ by rw [Real.norm_eq_abs]; exact hq a

-- Each coordinate is at most the sup norm.
private theorem abs_le_norm (q : Fin K → ℝ) (a : Fin K) : |q a| ≤ ‖q‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm q a

-- Step 2: averaging `N` samples per action gives good action-value estimates.
private theorem qTree_good [NeZero K] (hρ : ∀ s a, ∀ r ∈ (o s a).support, 0 ≤ r.1 ∧ r.1 ≤ 1)
    (hγ : 0 ≤ γ) {β ε W B e : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) (hB : 0 ≤ B)
    (hVB : ∀ z, |V z| ≤ B) (hBq : 1 + γ * B ≤ B) {X : S → FreeM (Query S K) ℝ}
    (hX : ValueGood o V W e X) (hγe : γ * e ≤ β * ε) {N : ℕ}
    (hN : K * (1 + γ * W) ^ 2 / ((1 - β) ^ 2 * ε ^ 2) ≤ N) :
    QGood o γ V B ε (qTree γ X B N) := by
  intro s
  have hW : ∀ z, ∀ x ∈ (run o (X z)).support, |x| ≤ W := fun z ↦ (hX z).1
  have hW0 : 0 ≤ W := by
    obtain ⟨x, hx⟩ := (run o (X s)).support_nonempty
    exact (abs_nonneg _).trans (hW s x hx)
  set D := 1 + γ * W with hD
  have hD1 : 1 ≤ D := by have := mul_nonneg hγ hW0; linarith
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hβ' : 0 < 1 - β := by linarith
  have hden : 0 < (1 - β) ^ 2 * ε ^ 2 := by positivity
  have hN0 : (0 : ℝ) < N := by
    refine lt_of_lt_of_le ?_ hN
    have : 0 < D := by linarith
    positivity
  have hNinv : K * D ^ 2 / N ≤ (1 - β) ^ 2 * ε ^ 2 := by
    have h1 := hden
    rw [div_le_iff₀ h1] at hN
    rw [div_le_iff₀ hN0]
    linarith
  -- Means of the samples and their distance to the action values.
  set Qs := qVal o γ V s
  set Qt : Fin K → ℝ := fun a ↦ expect (run o (sample γ X s a)) fun y ↦ y
  have hQs : ∀ a, |Qs a| ≤ B := fun a ↦ (abs_expect_le (abs_reward_add_le hρ hγ hVB s a)).trans hBq
  have hQt : ∀ a, |Qt a - Qs a| ≤ β * ε := fun a ↦
    (sample_mean hρ hγ hW hVB (fun z ↦ (hX z).2) s a).trans hγe
  have hQtD : ∀ a, |Qt a| ≤ D := fun a ↦ abs_expect_le (sample_support hρ hγ hW s a)
  -- The vector of sums of `N` samples.
  set T : Fin K → FreeM (Query S K) ℝ := fun a ↦ sumRuns (sample γ X s a) N
  have hmom := fun a ↦ sumRuns_moments (o := o) (sample_support hρ hγ hW s a) N
  have hvb : ∀ v ∈ (run o (vecRuns T)).support, ∀ a, |v a / N - Qt a| ≤ 2 * D := by
    intro v hv a
    have h1 := (hmom a).1 (v a) (vecRuns_support T v hv a)
    have h2 : |v a / N| ≤ D := by
      rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
      linarith
    linarith [abs_sub (v a / N) (Qt a), hQtD a]
  have hrun : run o (qTree γ X B N s) = (run o (vecRuns T)).map fun v a ↦ clip B (v a / N) := by
    simp only [qTree, run_map]
    rfl
  refine ⟨fun q hq a ↦ ?_, ?_⟩
  · rw [hrun, PMF.mem_support_map_iff] at hq
    obtain ⟨v, -, rfl⟩ := hq
    exact abs_clip_le hB
  -- The pointwise bound.
  set R : (Fin K → ℝ) → ℝ := fun v ↦ (∑ a, (v a / N - Qt a) ^ 2) / (1 - β) + β * ε ^ 2
  have hpt : ∀ v ∈ (run o (vecRuns T)).support,
      ‖(fun a ↦ clip B (v a / N)) - Qs‖ ^ 2 ≤ R v := by
    intro v _
    set Sv := ∑ a, (v a / N - Qt a) ^ 2
    have hSv : 0 ≤ Sv := sum_nonneg fun a _ ↦ sq_nonneg _
    have hco : ∀ a, |v a / N - Qt a| ≤ Real.sqrt Sv := fun a ↦
      Real.abs_le_sqrt (single_le_sum (f := fun a ↦ (v a / N - Qt a) ^ 2)
        (fun a _ ↦ sq_nonneg _) (mem_univ a))
    have hn : ‖(fun a ↦ clip B (v a / N)) - Qs‖ ≤ Real.sqrt Sv + β * ε := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      refine (abs_clip_sub_le (hQs a)).trans ?_
      calc |v a / N - Qs a| ≤ |v a / N - Qt a| + |Qt a - Qs a| := abs_sub_le _ _ _
        _ ≤ Real.sqrt Sv + β * ε := add_le_add (hco a) (hQt a)
    calc ‖(fun a ↦ clip B (v a / N)) - Qs‖ ^ 2 ≤ (Real.sqrt Sv + β * ε) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ Real.sqrt Sv ^ 2 / (1 - β) + (β * ε) ^ 2 / β := sq_add_le_div hβ0 hβ1
      _ = R v := by
          rw [Real.sq_sqrt hSv]
          change _ = Sv / (1 - β) + β * ε ^ 2
          field_simp
  have hRb : ∀ v ∈ (run o (vecRuns T)).support, |R v| ≤ K * (2 * D) ^ 2 / (1 - β) + β * ε ^ 2 := by
    intro v hv
    have h1 : 0 < 1 - β := by linarith
    have hs : ∑ a, (v a / N - Qt a) ^ 2 ≤ K * (2 * D) ^ 2 := by
      calc ∑ a, (v a / N - Qt a) ^ 2 ≤ ∑ _a : Fin K, (2 * D) ^ 2 :=
            sum_le_sum fun a _ ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hvb v hv a) 2
        _ = K * (2 * D) ^ 2 := by simp
    have hR0 : 0 ≤ R v := by
      simp only [R]
      have : 0 ≤ ∑ a, (v a / N - Qt a) ^ 2 := sum_nonneg fun a _ ↦ sq_nonneg _
      positivity
    rw [abs_of_nonneg hR0]
    simp only [R]
    gcongr
  have hLb : ∀ v ∈ (run o (vecRuns T)).support,
      |‖(fun a ↦ clip B (v a / N)) - Qs‖ ^ 2| ≤ (2 * B) ^ 2 := by
    intro v _
    rw [abs_pow, abs_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    have h1 := norm_le_of_abs_le hB fun a ↦ abs_clip_le (x := v a / N) hB
    have h2 := norm_le_of_abs_le hB hQs
    linarith
  rw [hrun, expect_map (C := (2 * B) ^ 2) _ _ fun q hq ↦ by
    rw [PMF.mem_support_map_iff] at hq
    obtain ⟨v, hv, rfl⟩ := hq
    exact hLb v hv]
  refine (expect_mono hLb hRb hpt).trans ?_
  -- The expectation of the bound.
  have hterm : ∀ a, expect (run o (vecRuns T)) (fun v ↦ (v a / N - Qt a) ^ 2) ≤ D ^ 2 / N := by
    intro a
    have hg : ∀ y ∈ (run o (T a)).support, |(y / N - Qt a) ^ 2| ≤ (2 * D) ^ 2 := by
      intro y hy
      have h1 := (hmom a).1 y hy
      have h2 : |y / N| ≤ D := by
        rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
        linarith
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_sub (y / N) (Qt a), hQtD a]) 2
    rw [vecRuns_marginal T a (fun y ↦ (y / N - Qt a) ^ 2) hg]
    have e1 : ∀ y : ℝ, (y / N - Qt a) ^ 2 = (1 / (N : ℝ) ^ 2) * (y - N * Qt a) ^ 2 := by
      intro y
      field_simp
    simp only [e1]
    rw [expect_const_mul]
    have h3 := (hmom a).2.2
    calc 1 / (N : ℝ) ^ 2 * expect (run o (T a)) (fun y ↦ (y - N * Qt a) ^ 2) ≤
          1 / (N : ℝ) ^ 2 * (N * D ^ 2) := by gcongr
      _ = D ^ 2 / N := by field_simp
  have hsumb : ∀ a ∈ (univ : Finset (Fin K)), ∀ v ∈ (run o (vecRuns T)).support,
      |(v a / N - Qt a) ^ 2| ≤ (2 * D) ^ 2 := fun a _ v hv ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hvb v hv a) 2
  have h1 : 0 < 1 - β := by linarith
  have hER : expect (run o (vecRuns T)) R =
      (∑ a, expect (run o (vecRuns T)) (fun v ↦ (v a / N - Qt a) ^ 2)) / (1 - β) +
        β * ε ^ 2 := by
    have e1 : R = fun v ↦ (1 - β)⁻¹ * (∑ a, (v a / N - Qt a) ^ 2) + β * ε ^ 2 := by
      funext v
      simp only [R]
      ring
    rw [e1, expect_add (C := (1 - β)⁻¹ * (K * (2 * D) ^ 2)) (D := |β * ε ^ 2|) (fun v hv ↦ by
        rw [abs_mul, abs_of_pos (inv_pos.2 h1)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 h1).le
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ a, |(v a / N - Qt a) ^ 2| ≤ ∑ _a : Fin K, (2 * D) ^ 2 :=
              sum_le_sum fun a _ ↦ hsumb a (mem_univ a) v hv
          _ = K * (2 * D) ^ 2 := by simp) (fun _ _ ↦ le_rfl), expect_const,
      expect_const_mul, expect_sum univ hsumb]
    ring
  rw [hER]
  have hs : ∑ a, expect (run o (vecRuns T)) (fun v ↦ (v a / N - Qt a) ^ 2) ≤ K * D ^ 2 / N := by
    calc _ ≤ ∑ _a : Fin K, D ^ 2 / N := sum_le_sum fun a _ ↦ hterm a
      _ = K * D ^ 2 / N := by simp [mul_div_assoc]
  have h2 : (∑ a, expect (run o (vecRuns T)) (fun v ↦ (v a / N - Qt a) ^ 2)) / (1 - β) ≤
      (1 - β) * ε ^ 2 := by
    rw [div_le_iff₀ h1]
    nlinarith
  nlinarith

variable {F : S → (Fin K → ℝ) → ℝ}

-- The function `F s` is bounded by `M + ‖q‖`.
private theorem abs_F_le (hF1 : ∀ s q q', |F s q - F s q'| ≤ ‖q - q'‖) {M : ℝ}
    (hFM : ∀ s, |F s 0| ≤ M) (s : S) (q : Fin K → ℝ) : |F s q| ≤ M + ‖q‖ := by
  have h := hF1 s q 0
  rw [sub_zero] at h
  linarith [abs_sub_abs_le_abs_sub (F s q) (F s 0), hFM s]

-- The mean sup-distance is at most `d` when the mean squared sup-distance is at most `d²`.
private theorem expect_norm_le {Qh : FreeM (Query S K) (Fin K → ℝ)} {Q : Fin K → ℝ} {B d : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hsupp : ∀ q ∈ (run o Qh).support, ∀ a, |q a| ≤ B)
    (hQ : ∀ a, |Q a| ≤ B) (h2 : expect (run o Qh) (fun q ↦ ‖q - Q‖ ^ 2) ≤ d ^ 2) :
    expect (run o Qh) (fun q ↦ ‖q - Q‖) ≤ d := by
  have hb : ∀ q ∈ (run o Qh).support, |‖q - Q‖| ≤ 2 * B := fun q hq ↦ by
    rw [abs_norm]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_le_of_abs_le hB (hsupp q hq), norm_le_of_abs_le hB hQ]
  have hj := sq_expect_le hb
  have h0 : 0 ≤ expect (run o Qh) (fun q ↦ ‖q - Q‖) :=
    expect_nonneg hb fun q _ ↦ norm_nonneg _
  nlinarith

-- Step 3: the value of good action-value estimates is a good value estimate.
private theorem valueOfQ_good (hF1 : ∀ s q q', |F s q - F s q'| ≤ ‖q - q'‖) {M B d : ℝ}
    (hFM : ∀ s, |F s 0| ≤ M) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hV : ∀ s, V s = F s (qVal o γ V s)) (hQB : ∀ s a, |qVal o γ V s a| ≤ B)
    {Qh : S → FreeM (Query S K) (Fin K → ℝ)} (hQ : QGood o γ V B d Qh) :
    ValueGood o V (M + B) d (valueOfQ F Qh) := by
  intro s
  obtain ⟨hsupp, h2⟩ := hQ s
  have hrun : run o (valueOfQ F Qh s) = (run o (Qh s)).map (F s) := by
    simp only [valueOfQ, run_map]
  have hFb : ∀ q ∈ (run o (Qh s)).support, |F s q| ≤ M + B := fun q hq ↦
    (abs_F_le hF1 hFM s q).trans (add_le_add le_rfl (norm_le_of_abs_le hB (hsupp q hq)))
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [hrun, PMF.mem_support_map_iff] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact hFb q hq
  rw [hrun, expect_map (C := M + B) _ _ fun x hx ↦ by
    rw [PMF.mem_support_map_iff] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact hFb q hq]
  have hFQ : |F s (qVal o γ V s)| ≤ M + B :=
    (abs_F_le hF1 hFM s _).trans (add_le_add le_rfl (norm_le_of_abs_le hB (hQB s)))
  rw [hV s, ← expect_const (run o (Qh s)) (F s (qVal o γ V s)), ← expect_sub hFb
    (fun _ _ ↦ hFQ)]
  have hdb : ∀ q ∈ (run o (Qh s)).support, |F s q - F s (qVal o γ V s)| ≤ 2 * (M + B) :=
    fun q hq ↦ by linarith [abs_sub (F s q) (F s (qVal o γ V s)), hFb q hq]
  refine (abs_expect_le_expect_abs hdb).trans ?_
  refine le_trans ?_ (expect_norm_le hB hd hsupp (hQB s) h2)
  refine expect_mono (C := 2 * (M + B)) (D := 2 * B) (fun q hq ↦ by
      rw [abs_abs]; exact hdb q hq) (fun q hq ↦ by
      rw [abs_norm]
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_le_of_abs_le hB (hsupp q hq), norm_le_of_abs_le hB (hQB s)])
    fun q _ ↦ hF1 s q _

-- Step 6: the value of good action-value estimates has mean squared error at most `d²`.
private theorem valueOfQ_meanSq_le (hF1 : ∀ s q q', |F s q - F s q'| ≤ ‖q - q'‖) {M B d : ℝ}
    (hFM : ∀ s, |F s 0| ≤ M) (hB : 0 ≤ B)
    (hV : ∀ s, V s = F s (qVal o γ V s)) (hQB : ∀ s a, |qVal o γ V s a| ≤ B)
    {Qh : S → FreeM (Query S K) (Fin K → ℝ)} (hQ : QGood o γ V B d Qh) (s : S) :
    expect (run o (valueOfQ F Qh s)) (fun x ↦ (x - V s) ^ 2) ≤ d ^ 2 := by
  obtain ⟨hsupp, h2⟩ := hQ s
  have hrun : run o (valueOfQ F Qh s) = (run o (Qh s)).map (F s) := by
    simp only [valueOfQ, run_map]
  have hFb : ∀ q ∈ (run o (Qh s)).support, |F s q| ≤ M + B := fun q hq ↦
    (abs_F_le hF1 hFM s q).trans (add_le_add le_rfl (norm_le_of_abs_le hB (hsupp q hq)))
  have hFQ : |F s (qVal o γ V s)| ≤ M + B :=
    (abs_F_le hF1 hFM s _).trans (add_le_add le_rfl (norm_le_of_abs_le hB (hQB s)))
  have hb : ∀ q ∈ (run o (Qh s)).support, |(F s q - V s) ^ 2| ≤ (2 * (M + B)) ^ 2 :=
    fun q hq ↦ by
      rw [abs_pow, hV s]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        linarith [abs_sub (F s q) (F s (qVal o γ V s)), hFb q hq]) 2
  rw [hrun, expect_map (C := (2 * (M + B)) ^ 2) _ _ fun x hx ↦ by
    rw [PMF.mem_support_map_iff] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact hb q hq]
  refine le_trans (expect_mono (C := (2 * (M + B)) ^ 2) (D := (2 * B) ^ 2) hb
    (fun q hq ↦ by
      rw [abs_pow, abs_norm]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      linarith [norm_le_of_abs_le hB (hsupp q hq), norm_le_of_abs_le hB (hQB s)])
    fun q _ ↦ ?_) h2
  rw [hV s, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hF1 s q _) 2

-- Replacing `V` by a function within `e` of it moves the action values by at most `γ e`.
private theorem abs_expect_reward_sub_qVal_le
    (hρ : ∀ s a, ∀ r ∈ (o s a).support, 0 ≤ r.1 ∧ r.1 ≤ 1) (hγ : 0 ≤ γ) {m : S → ℝ} {W BV e : ℝ}
    (hm : ∀ z, |m z| ≤ W) (hV : ∀ z, |V z| ≤ BV) (he : ∀ z, |m z - V z| ≤ e) (s : S)
    (a : Fin K) : |expect (o s a) (fun r ↦ r.1 + γ * m r.2) - qVal o γ V s a| ≤ γ * e := by
  rw [qVal, ← expect_sub (abs_reward_add_le hρ hγ hm s a) (abs_reward_add_le hρ hγ hV s a)]
  have e1 : ∀ r : ℝ × S, r.1 + γ * m r.2 - (r.1 + γ * V r.2) = γ * (m r.2 - V r.2) :=
    fun r ↦ by ring
  simp only [e1]
  rw [expect_const_mul, abs_mul, abs_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left (abs_expect_le fun r _ ↦ he r.2) hγ

-- Step 4: the smooth step is a good value estimate.
private theorem smoothStep_good [NeZero K] {w : S → (Fin K → ℝ) → Fin K → ℝ}
    (hρ : ∀ s a, ∀ r ∈ (o s a).support, 0 ≤ r.1 ∧ r.1 ≤ 1)
    (hγ : 0 ≤ γ) (hF1 : ∀ s q q', |F s q - F s q'| ≤ ‖q - q'‖) {L M B W ε β κ : ℝ}
    (hw0 : ∀ s q a, 0 ≤ w s q a) (hw1 : ∀ s q, ∑ a, w s q a ≤ 1)
    (hFQ : ∀ s q q', |F s q' - F s q - ∑ a, w s q a * (q' a - q a)| ≤ L / 2 * ‖q' - q‖ ^ 2)
    (hFM : ∀ s, |F s 0| ≤ M) (hB : 0 ≤ B) (hVB : ∀ z, |V z| ≤ B)
    (hV : ∀ s, V s = F s (qVal o γ V s)) (hQB : ∀ s a, |qVal o γ V s a| ≤ B)
    (hβ0 : 0 < β) (hγβ : γ ≤ β ^ 2) (hL : 0 ≤ L) (hκ0 : 0 ≤ κ) (hκ : L / 2 * κ ≤ 1 - β)
    (hε : 0 ≤ ε) (hWW : M + 2 * B + 1 + γ * W ≤ W)
    {Qh : S → FreeM (Query S K) (Fin K → ℝ)} {X : S → FreeM (Query S K) ℝ}
    (hQ : QGood o γ V B (Real.sqrt (κ * ε)) Qh) (hX : ValueGood o V W (ε / β) X) :
    ValueGood o V W ε (smoothStep F w γ Qh X) := by
  intro s
  obtain ⟨hsupp, h2⟩ := hQ s
  have hW : ∀ z, ∀ x ∈ (run o (X z)).support, |x| ≤ W := fun z ↦ (hX z).1
  have hW0 : 0 ≤ W := by
    obtain ⟨x, hx⟩ := (run o (X s)).support_nonempty
    exact (abs_nonneg _).trans (hW s x hx)
  set m : S → ℝ := fun z ↦ expect (run o (X z)) fun x ↦ x
  have hm : ∀ z, |m z| ≤ W := fun z ↦ abs_expect_le (hW z)
  -- The constant part `c q = F s q - ⟨w s q, q⟩` and the mass `μ q = ∑ b, w s q b`.
  set c : (Fin K → ℝ) → ℝ := fun q ↦ F s q - ∑ b, w s q b * q b
  set μ : (Fin K → ℝ) → ℝ := fun q ↦ ∑ b, w s q b
  have hμ0 : ∀ q, 0 ≤ μ q := fun q ↦ sum_nonneg fun b _ ↦ hw0 s q b
  have hμ1 : ∀ q, μ q ≤ 1 := fun q ↦ hw1 s q
  set f : (Fin K → ℝ) → ℝ × S → ℝ → ℝ := fun q r x ↦ c q + μ q * (r.1 + γ * x)
  have hcb : ∀ q, (∀ a, |q a| ≤ B) → |c q| ≤ M + 2 * B := fun q hq ↦ by
    have h1 := (abs_F_le hF1 hFM s q).trans (add_le_add le_rfl (norm_le_of_abs_le hB hq))
    have h2 := abs_sum_weight_mul_le (hw0 s q) (hw1 s q) hB hq
    linarith [abs_sub (F s q) (∑ b, w s q b * q b)]
  have hrb : ∀ a, ∀ r ∈ (o s a).support, ∀ x ∈ (run o (X r.2)).support,
      |r.1 + γ * x| ≤ 1 + γ * W := fun a r hr x hx ↦ by
    have h3 : |r.1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hρ s a r hr]
    have h4 : |γ * x| ≤ γ * W := by
      rw [abs_mul, abs_of_nonneg hγ]
      exact mul_le_mul_of_nonneg_left (hW r.2 x hx) hγ
    linarith [abs_add_le r.1 (γ * x)]
  have hμb : ∀ q, ∀ {y : ℝ} {D : ℝ}, |y| ≤ D → |μ q * y| ≤ D := fun q y D hy ↦ by
    rw [abs_mul, abs_of_nonneg (hμ0 q)]
    calc μ q * |y| ≤ 1 * |y| := mul_le_mul_of_nonneg_right (hμ1 q) (abs_nonneg _)
      _ ≤ D := by rw [one_mul]; exact hy
  have hfb : ∀ q, (∀ a, |q a| ≤ B) → ∀ a, ∀ r ∈ (o s a).support, ∀ x ∈ (run o (X r.2)).support,
      |f q r x| ≤ W := by
    intro q hq a r hr x hx
    have h1 := hcb q hq
    have h2 := hμb q (hrb a r hr x hx)
    simp only [f]
    linarith [abs_add_le (c q) (μ q * (r.1 + γ * x))]
  have hrun : run o (smoothStep F w γ Qh X s) = (run o (Qh s)).bind fun q ↦
      (normLaw (w s q)).bind fun a ↦ (o s a).bind fun r ↦ (run o (X r.2)).map (f q r) := by
    simp only [smoothStep, run_bind, run_draw, run_call, run_map]
    rfl
  have hsupp' : ∀ y ∈ (run o (smoothStep F w γ Qh X s)).support, |y| ≤ W := by
    intro y hy
    rw [hrun, PMF.mem_support_bind_iff] at hy
    obtain ⟨q, hq, hy⟩ := hy
    rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨a, -, hy⟩ := hy
    rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨r, hr, hy⟩ := hy
    rw [PMF.mem_support_map_iff] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hfb q (hsupp q hq) a r hr x hx
  refine ⟨hsupp', ?_⟩
  -- The conditional mean given the estimates `q`.
  set Qs := qVal o γ V s
  set Qt : Fin K → ℝ := fun a ↦ expect (o s a) fun r ↦ r.1 + γ * m r.2
  set g : (Fin K → ℝ) → ℝ := fun q ↦ c q + ∑ a, w s q a * Qt a
  have hQt : ∀ a, |Qt a - Qs a| ≤ γ * (ε / β) := fun a ↦
    abs_expect_reward_sub_qVal_le hρ hγ hm hVB (fun z ↦ (hX z).2) s a
  have hcond : ∀ q ∈ (run o (Qh s)).support, expect ((normLaw (w s q)).bind fun a ↦
      (o s a).bind fun r ↦ (run o (X r.2)).map (f q r)) (fun y ↦ y) = g q := by
    intro q hq
    have hq' := hsupp q hq
    have hlev1 : ∀ y ∈ ((normLaw (w s q)).bind fun a ↦
        (o s a).bind fun r ↦ (run o (X r.2)).map (f q r)).support, |y| ≤ W := by
      intro y hy
      rw [PMF.mem_support_bind_iff] at hy
      obtain ⟨a, -, hy⟩ := hy
      rw [PMF.mem_support_bind_iff] at hy
      obtain ⟨r, hr, hy⟩ := hy
      rw [PMF.mem_support_map_iff] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hfb q hq' a r hr x hx
    rw [expect_bind _ _ hlev1]
    have hlev2 : ∀ a, expect ((o s a).bind fun r ↦ (run o (X r.2)).map (f q r)) (fun y ↦ y) =
        c q + μ q * Qt a := by
      intro a
      rw [expect_bind (C := W) _ _ fun y hy ↦ by
        rw [PMF.mem_support_bind_iff] at hy
        obtain ⟨r, hr, hy⟩ := hy
        rw [PMF.mem_support_map_iff] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hfb q hq' a r hr x hx]
      have hin : ∀ r ∈ (o s a).support, expect ((run o (X r.2)).map (f q r)) (fun y ↦ y) =
          c q + μ q * (r.1 + γ * m r.2) := by
        intro r hr
        rw [expect_map (C := W) _ _ fun y hy ↦ by
          rw [PMF.mem_support_map_iff] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact hfb q hq' a r hr x hx]
        have e1 : (fun x ↦ f q r x) = fun x ↦ (c q + μ q * r.1) + μ q * γ * x := by
          funext x
          simp only [f]
          ring
        rw [e1, expect_add (C := |c q + μ q * r.1|) (D := |μ q * γ| * W)
          (fun _ _ ↦ le_rfl) (fun x hx ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hW r.2 x hx) (abs_nonneg _)), expect_const,
          expect_const_mul]
        ring
      rw [expect_congr hin, expect_add (C := |c q|) (D := 1 + γ * W) (fun _ _ ↦ le_rfl)
        (fun r hr ↦ hμb q (abs_reward_add_le hρ hγ hm s a r hr)), expect_const,
        expect_const_mul]
    simp only [hlev2]
    rw [expect_fintype]
    simp only [mul_add, sum_add_distrib, ← sum_mul, sum_toReal_fintype, one_mul]
    simp only [g]
    congr 1
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, mul_comm ((normLaw (w s q)) a).toReal, sum_mul_normLaw (hw0 s q) a]
  -- The conditional mean is close to `F s Qs`.
  have hgb : ∀ q ∈ (run o (Qh s)).support,
      |g q - F s Qs| ≤ L / 2 * ‖q - Qs‖ ^ 2 + γ * (ε / β) := by
    intro q _
    have e1 : g q - F s Qs = -(F s Qs - F s q - ∑ a, w s q a * (Qs a - q a)) +
        ∑ a, w s q a * (Qt a - Qs a) := by
      simp only [g, c, mul_sub, sum_sub_distrib]
      ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, ← norm_neg (q - Qs), neg_sub]
      exact hFQ s q Qs
    · exact abs_sum_weight_mul_le (hw0 s q) (hw1 s q)
        (mul_nonneg hγ (div_nonneg hε hβ0.le)) hQt
  -- Average over the estimates.
  have hgB : ∀ q ∈ (run o (Qh s)).support, |g q| ≤ W := fun q hq ↦ by
    rw [← hcond q hq]
    exact abs_expect_le fun y hy ↦ hsupp' y (by
      rw [hrun, PMF.mem_support_bind_iff]
      exact ⟨q, hq, hy⟩)
  have hFQs : |F s Qs| ≤ M + B :=
    (abs_F_le hF1 hFM s _).trans (add_le_add le_rfl (norm_le_of_abs_le hB (hQB s)))
  have hnb : ∀ q ∈ (run o (Qh s)).support, |‖q - Qs‖ ^ 2| ≤ (2 * B) ^ 2 := fun q hq ↦ by
    rw [abs_pow, abs_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    linarith [norm_le_of_abs_le hB (hsupp q hq), norm_le_of_abs_le hB (hQB s)]
  rw [hrun, expect_bind _ _ fun y hy ↦ hsupp' y (by rwa [hrun]), expect_congr hcond, hV s,
    ← expect_const (run o (Qh s)) (F s Qs), ← expect_sub hgB (fun _ _ ↦ hFQs)]
  have hdb : ∀ q ∈ (run o (Qh s)).support, |g q - F s Qs| ≤ W + (M + B) := fun q hq ↦ by
    linarith [abs_sub (g q) (F s Qs), hgB q hq]
  refine (abs_expect_le_expect_abs hdb).trans ?_
  refine (expect_mono (C := W + (M + B)) (D := L / 2 * (2 * B) ^ 2 + |γ * (ε / β)|)
    (fun q hq ↦ by rw [abs_abs]; exact hdb q hq) (fun q hq ↦ by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hnb q hq) (by positivity)) hgb).trans ?_
  rw [expect_add (C := L / 2 * (2 * B) ^ 2) (D := |γ * (ε / β)|) (fun q hq ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hnb q hq) (by positivity)) (fun _ _ ↦ le_rfl),
    expect_const_mul, expect_const]
  rw [Real.sq_sqrt (mul_nonneg hκ0 hε)] at h2
  have h3 : L / 2 * expect (run o (Qh s)) (fun q ↦ ‖q - Qs‖ ^ 2) ≤ (1 - β) * ε := by
    calc L / 2 * expect (run o (Qh s)) (fun q ↦ ‖q - Qs‖ ^ 2) ≤ L / 2 * (κ * ε) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (L / 2 * κ) * ε := by ring
      _ ≤ (1 - β) * ε := mul_le_mul_of_nonneg_right hκ hε
  have h4 : γ * (ε / β) ≤ β * ε := by
    rw [mul_div_assoc', div_le_iff₀ hβ0]
    calc γ * ε ≤ β ^ 2 * ε := mul_le_mul_of_nonneg_right hγβ hε
      _ = β * ε * β := by ring
  linarith

-- A bounded solution is bounded by `B = (1 + M) / (1 - γ)`.
private theorem abs_V_le (hρ : ∀ s a, ∀ r ∈ (o s a).support, 0 ≤ r.1 ∧ r.1 ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hF1 : ∀ s q q', |F s q - F s q'| ≤ ‖q - q'‖) {M : ℝ}
    (hFM : ∀ s, |F s 0| ≤ M) (hVb : ∃ C, ∀ s, |V s| ≤ C)
    (hV : ∀ s, V s = F s (qVal o γ V s)) (s : S) : |V s| ≤ (1 + M) / (1 - γ) := by
  have hne : Nonempty S := ⟨s⟩
  obtain ⟨C, hC⟩ := hVb
  have hbdd : BddAbove (Set.range fun z ↦ |V z|) := ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩
  set c := ⨆ z, |V z|
  have hle : ∀ z, |V z| ≤ c := fun z ↦ le_ciSup hbdd z
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hle s)
  have hstep : ∀ z, |V z| ≤ M + (1 + γ * c) := by
    intro z
    rw [hV z]
    refine (abs_F_le hF1 hFM z _).trans (add_le_add le_rfl ?_)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_expect_le (abs_reward_add_le hρ hγ0 hle z a)
  have hcle : c ≤ M + (1 + γ * c) := ciSup_le hstep
  rw [le_div_iff₀ (by linarith)]
  nlinarith [hle s]

-- Goodness is kept under larger sizes and precisions.
private theorem ValueGood.mono {W W' e e' : ℝ} {X : S → FreeM (Query S K) ℝ}
    (h : ValueGood o V W e X) (hW : W ≤ W') (he : e ≤ e') : ValueGood o V W' e' X :=
  fun s ↦ ⟨fun x hx ↦ ((h s).1 x hx).trans hW, ((h s).2).trans he⟩

-- Step 1: the procedure that outputs `0` is good for every precision `e ≥ B`.
private theorem zero_good {W B e : ℝ} (hW : 0 ≤ W) (hVB : ∀ z, |V z| ≤ B) (he : B ≤ e) :
    ValueGood o V W e (fun _ ↦ pure 0) := by
  intro s
  simp only [run_pure, PMF.support_pure, Set.mem_singleton_iff, forall_eq, abs_zero,
    expect_pure, zero_sub, abs_neg]
  exact ⟨hW, (hVB s).trans he⟩

end Analysis

/-! ### The planner -/

section Planner

variable [NeZero K] (F : S → (Fin K → ℝ) → ℝ) (w : S → (Fin K → ℝ) → Fin K → ℝ)
  (γ B β κ ε₀ : ℝ) (Nf : ℝ → ℕ)

-- The planner with fuel `n` and precision `ε`: no call when `ε ≥ B`; steps 2 and 3 when
-- `ε₀ ≤ ε < B`; steps 2 and 4 when `ε < ε₀`.
private noncomputable def plan : ℕ → ℝ → S → FreeM (Query S K) ℝ
  | 0, _ => fun _ ↦ pure 0
  | n + 1, ε =>
    if B ≤ ε then fun _ ↦ pure 0
    else if ε₀ ≤ ε then valueOfQ F (qTree γ (plan n (ε / β)) B (Nf ε))
    else smoothStep F w γ (qTree γ (plan n (Real.sqrt (κ * ε) / β)) B (Nf (Real.sqrt (κ * ε))))
      (plan n (ε / β))

-- The number of calls of `plan`.
private noncomputable def cost : ℕ → ℝ → ℕ
  | 0, _ => 0
  | n + 1, ε =>
    if B ≤ ε then 0
    else if ε₀ ≤ ε then K * (Nf ε * (cost n (ε / β) + 1))
    else K * (Nf (Real.sqrt (κ * ε)) * (cost n (Real.sqrt (κ * ε) / β) + 1)) +
      (cost n (ε / β) + 1)

-- `cost` bounds the calls of `plan` on every branch.
private theorem callsLe_plan :
    ∀ (n : ℕ) (ε : ℝ) (s : S),
      callsLe (plan F w γ B β κ ε₀ Nf n ε s) (cost (K := K) B β κ ε₀ Nf n ε)
  | 0, _, _ => trivial
  | n + 1, ε, s => by
    simp only [plan, cost]
    split_ifs
    · trivial
    · exact callsLe_map _ (callsLe_qTree γ (callsLe_plan n _) B _ s)
    · exact callsLe_smoothStep F w γ (fun s ↦ callsLe_qTree γ (callsLe_plan n _) B _ s)
        (callsLe_plan n _) s

end Planner

section PlannerGood

variable {o : S → Fin K → PMF (ℝ × S)} {γ : ℝ} {V : S → ℝ}
  {F : S → (Fin K → ℝ) → ℝ} {w : S → (Fin K → ℝ) → Fin K → ℝ}

-- The planner with fuel `n` is good for every precision `ε ≥ B βⁿ`.
private theorem plan_good [NeZero K] (hρ : ∀ s a, ∀ r ∈ (o s a).support, 0 ≤ r.1 ∧ r.1 ≤ 1)
    (hγ0 : 0 ≤ γ) (hF1 : ∀ s q q', |F s q - F s q'| ≤ ‖q - q'‖) {L M B W β κ ε₀ : ℝ}
    (hw0 : ∀ s q a, 0 ≤ w s q a) (hw1 : ∀ s q, ∑ a, w s q a ≤ 1)
    (hFQ : ∀ s q q', |F s q' - F s q - ∑ a, w s q a * (q' a - q a)| ≤ L / 2 * ‖q' - q‖ ^ 2)
    (hFM : ∀ s, |F s 0| ≤ M) (hV : ∀ s, V s = F s (qVal o γ V s)) {Nf : ℝ → ℕ}
    (hB0 : 0 < B) (hVB : ∀ z, |V z| ≤ B) (hBq : 1 + γ * B ≤ B) (hW0 : 0 ≤ W)
    (hMBW : M + B ≤ W) (hWW : M + 2 * B + 1 + γ * W ≤ W) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγβ : γ ≤ β ^ 2) (hL : 0 ≤ L) (hκ0 : 0 < κ) (hκ : L / 2 * κ ≤ 1 - β) (hε₀κ : ε₀ ≤ κ)
    (hNf : ∀ δ, 0 < δ → K * (1 + γ * W) ^ 2 / ((1 - β) ^ 2 * δ ^ 2) ≤ Nf δ) :
    ∀ (n : ℕ) (ε : ℝ), B * β ^ n ≤ ε → ValueGood o V W ε (plan F w γ B β κ ε₀ Nf n ε) := by
  have hQB : ∀ s a, |qVal o γ V s a| ≤ B := fun s a ↦
    (abs_expect_le (abs_reward_add_le hρ hγ0 hVB s a)).trans hBq
  have hγe : ∀ e, 0 ≤ e → γ * (e / β) ≤ β * e := fun e he ↦ by
    rw [mul_div_assoc', div_le_iff₀ hβ0]
    nlinarith
  intro n
  induction n with
  | zero =>
    intro ε hε
    simp only [pow_zero, mul_one] at hε
    exact zero_good hW0 hVB hε
  | succ n ih =>
    intro ε hε
    have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hε
    have hεβ : B * β ^ n ≤ ε / β := by
      rw [le_div_iff₀ hβ0]
      calc B * β ^ n * β = B * β ^ (n + 1) := by ring
        _ ≤ ε := hε
    simp only [plan]
    split_ifs with h1 h2
    · exact zero_good hW0 hVB h1
    · have hX := ih (ε / β) hεβ
      have hQ := qTree_good hρ hγ0 hβ0 hβ1 hεpos hB0.le hVB hBq hX (hγe ε hεpos.le)
        (hNf ε hεpos)
      exact (valueOfQ_good hF1 hFM hB0.le hεpos.le hV hQB hQ).mono hMBW le_rfl
    · set δ := Real.sqrt (κ * ε)
      have hδε : ε ≤ δ := by
        rw [show ε = Real.sqrt (ε ^ 2) by rw [Real.sqrt_sq hεpos.le]]
        exact Real.sqrt_le_sqrt (by nlinarith [not_le.1 h2])
      have hδpos : 0 < δ := lt_of_lt_of_le hεpos hδε
      have hX1 := ih (δ / β) (hεβ.trans (div_le_div_of_nonneg_right hδε hβ0.le))
      have hQ := qTree_good hρ hγ0 hβ0 hβ1 hδpos hB0.le hVB hBq hX1 (hγe δ hδpos.le)
        (hNf δ hδpos)
      exact smoothStep_good hρ hγ0 hF1 hw0 hw1 hFQ hFM hB0.le hVB hV hQB hβ0 hγβ hL hκ0.le hκ
        hεpos.le hWW hQ (ih (ε / β) hεβ)

end PlannerGood

/-! ### Counting the calls -/

-- For precisions `ε ≥ ε₀`, only steps 2 and 3 are used, and the calls are at most
-- `2 a (B / ε)^q`, where `a = K N(ε₀)` and `a β^q ≤ 1/2`.
private theorem cost_le_large {B β κ ε₀ a : ℝ} {Nf : ℝ → ℕ} {q : ℕ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε₀ : 0 < ε₀) (hB : 0 ≤ B) (ha0 : 0 ≤ a) (hNa : ∀ ε, ε₀ ≤ ε → (K : ℝ) * Nf ε ≤ a)
    (hq : a * β ^ q ≤ 1 / 2) :
    ∀ (n : ℕ) (ε : ℝ), ε₀ ≤ ε →
      (cost (K := K) B β κ ε₀ Nf n ε : ℝ) ≤ 2 * a * B ^ q * (1 / ε) ^ q := by
  intro n
  induction n with
  | zero =>
    intro ε hε
    have : 0 < ε := lt_of_lt_of_le hε₀ hε
    simp only [cost, CharP.cast_eq_zero]
    positivity
  | succ n ih =>
    intro ε hε
    have hεpos : 0 < ε := lt_of_lt_of_le hε₀ hε
    simp only [cost]
    split_ifs with h1
    · simp only [CharP.cast_eq_zero]
      positivity
    · have hεβ : ε₀ ≤ ε / β := hε.trans (le_div_self hεpos.le hβ0 hβ1.le)
      have hc := ih (ε / β) hεβ
      have hNe := hNa ε hε
      have hBε : 1 ≤ (B / ε) ^ q := one_le_pow₀ ((one_le_div hεpos).2 (not_le.1 h1).le)
      have e1 : (1 / (ε / β)) ^ q = β ^ q * (1 / ε) ^ q := by
        rw [one_div_div, div_eq_mul_one_div, mul_pow]
      rw [e1] at hc
      have e2 : B ^ q * (1 / ε) ^ q = (B / ε) ^ q := by rw [← mul_pow, mul_one_div]
      push_cast
      have hc0 : (0 : ℝ) ≤ cost (K := K) B β κ ε₀ Nf n (ε / β) := Nat.cast_nonneg _
      calc (K : ℝ) * (Nf ε * (cost (K := K) B β κ ε₀ Nf n (ε / β) + 1)) =
            (K * Nf ε) * (cost (K := K) B β κ ε₀ Nf n (ε / β) + 1) := by ring
        _ ≤ a * (cost (K := K) B β κ ε₀ Nf n (ε / β) + 1) :=
            mul_le_mul_of_nonneg_right hNe (by positivity)
        _ ≤ a * (2 * a * B ^ q * (β ^ q * (1 / ε) ^ q) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) ha0
        _ = 2 * (a * β ^ q) * (a * (B ^ q * (1 / ε) ^ q)) + a := by ring
        _ ≤ 2 * (1 / 2) * (a * (B ^ q * (1 / ε) ^ q)) + a * (B ^ q * (1 / ε) ^ q) := by
            rw [e2]
            have : 0 ≤ a * (B / ε) ^ q := mul_nonneg ha0 (by positivity)
            nlinarith
        _ = 2 * a * B ^ q * (1 / ε) ^ q := by ring

-- For `0 < ε ≤ κ / β`, `1 + cost ≤ C ε⁻² ℓ(ε)^k` with `ℓ(ε) = log (κ / (β² ε))`; the threshold
-- between steps 3 and 4 is `κ`. The recursion halves `ℓ` at precision `√(κ ε) / β`.
private theorem cost_le_log {B β κ a A₁ C : ℝ} {Nf : ℝ → ℕ} {q k : ℕ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hκ0 : 0 < κ) (hB : 0 ≤ B) (ha0 : 0 ≤ a) (hA0 : 0 ≤ A₁)
    (hNa : ∀ ε, κ ≤ ε → (K : ℝ) * Nf ε ≤ a) (hq : a * β ^ q ≤ 1 / 2)
    (hA : ∀ ε, 0 < ε → ε ≤ κ → (K : ℝ) * Nf (Real.sqrt (κ * ε)) ≤ A₁ / ε)
    (hk : A₁ * β ^ 2 / (κ * 2 ^ k) ≤ (1 - β ^ 2) / 2)
    (hC1 : (1 + 2 * a * B ^ q * (1 / κ) ^ q) * κ ^ 2 ≤ C * β ^ 2 * Real.log (1 / β) ^ k)
    (hC2 : 2 * κ ^ 2 ≤ C * (1 - β ^ 2) * (2 * Real.log (1 / β)) ^ k) :
    ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ κ / β →
      (cost (K := K) B β κ κ Nf n ε : ℝ) + 1 ≤ C / ε ^ 2 * Real.log (κ / (β ^ 2 * ε)) ^ k := by
  set G₀ := 2 * a * B ^ q * (1 / κ) ^ q with hG₀
  have hG₀0 : 0 ≤ G₀ := by positivity
  have hlb : 0 < Real.log (1 / β) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hβ0 |>.2 hβ1)
  have h1β2 : 0 < 1 - β ^ 2 := by nlinarith
  have hC0 : 0 < C := by
    by_contra hC
    rw [not_lt] at hC
    have : C * (1 - β ^ 2) * (2 * Real.log (1 / β)) ^ k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC h1β2.le) (by positivity)
    nlinarith
  -- The bound is at least `1 + G₀` on `(0, κ / β]`.
  have hlow : ∀ ε, 0 < ε → ε ≤ κ / β → 1 + G₀ ≤ C / ε ^ 2 * Real.log (κ / (β ^ 2 * ε)) ^ k := by
    intro ε hε hεκ
    have hl : Real.log (1 / β) ≤ Real.log (κ / (β ^ 2 * ε)) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ hβ0 (by positivity)]
      rw [le_div_iff₀ hβ0] at hεκ
      nlinarith
    have he : β ^ 2 / κ ^ 2 ≤ 1 / ε ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      rw [le_div_iff₀ hβ0] at hεκ
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ ε * β) hεκ 2
      nlinarith [h]
    have h1 : 1 + G₀ ≤ C * β ^ 2 * Real.log (1 / β) ^ k / κ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact hC1
    calc 1 + G₀ ≤ C * β ^ 2 * Real.log (1 / β) ^ k / κ ^ 2 := h1
      _ = C * (β ^ 2 / κ ^ 2) * Real.log (1 / β) ^ k := by ring
      _ ≤ C * (1 / ε ^ 2) * Real.log (κ / (β ^ 2 * ε)) ^ k := by
          gcongr
      _ = C / ε ^ 2 * Real.log (κ / (β ^ 2 * ε)) ^ k := by ring
  intro n
  induction n with
  | zero =>
    intro ε hε hεκ
    simp only [cost, CharP.cast_eq_zero, zero_add]
    linarith [hlow ε hε hεκ]
  | succ n ih =>
    intro ε hε hεκ
    by_cases h2 : κ ≤ ε
    · have hl := cost_le_large (K := K) (κ := κ) (Nf := Nf) hβ0 hβ1 hκ0 hB ha0 hNa hq
        (n + 1) ε h2
      have h3 : 2 * a * B ^ q * (1 / ε) ^ q ≤ G₀ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (one_div_le_one_div_of_le hκ0 h2) q) (by positivity)
      linarith [hlow ε hε hεκ]
    by_cases h1 : B ≤ ε
    · simp only [cost, h1, ↓reduceIte, CharP.cast_eq_zero, zero_add]
      linarith [hlow ε hε hεκ]
    have hεκ' : ε < κ := not_le.1 h2
    simp only [cost, h1, h2, ↓reduceIte]
    set δ := Real.sqrt (κ * ε)
    have hδ : 0 < δ := Real.sqrt_pos.2 (mul_pos hκ0 hε)
    have hδsq : δ ^ 2 = κ * ε := Real.sq_sqrt (by positivity)
    have hδκ : δ ≤ κ := by
      rw [show κ = Real.sqrt (κ ^ 2) by rw [Real.sqrt_sq hκ0.le]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    set ℓ := Real.log (κ / (β ^ 2 * ε)) with hℓ
    have hℓ2 : 2 * Real.log (1 / β) ≤ ℓ := by
      rw [← Real.log_rpow (by positivity), hℓ]
      refine Real.log_le_log (by positivity) ?_
      rw [show ((1 / β) ^ (2 : ℝ)) = 1 / β ^ 2 by
        rw [Real.rpow_two, div_pow, one_pow]]
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      nlinarith
    have hℓ0 : 0 ≤ ℓ := by linarith
    -- The two recursive calls.
    have hc1 := ih (δ / β) (div_pos hδ hβ0) (div_le_div_of_nonneg_right hδκ hβ0.le)
    have hc2 := ih (ε / β) (div_pos hε hβ0) (div_le_div_of_nonneg_right hεκ'.le hβ0.le)
    have hℓδ : Real.log (κ / (β ^ 2 * (δ / β))) = ℓ / 2 := by
      have hx : 0 < κ / (β ^ 2 * (δ / β)) := by positivity
      have hsq : (κ / (β ^ 2 * (δ / β))) ^ 2 = κ / (β ^ 2 * ε) := by
        field_simp
        rw [hδsq]
      have h2 : Real.log ((κ / (β ^ 2 * (δ / β))) ^ (2 : ℕ)) =
          (2 : ℕ) * Real.log (κ / (β ^ 2 * (δ / β))) := Real.log_pow _ _
      rw [hsq] at h2
      push_cast at h2
      rw [hℓ]
      linarith
    have hℓε : Real.log (κ / (β ^ 2 * (ε / β))) ≤ ℓ := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : β ^ 2 * ε ≤ β ^ 2 * (ε / β) := by
        rw [mul_div_assoc', le_div_iff₀ hβ0]
        exact mul_le_of_le_one_right (by positivity) hβ1.le
      exact mul_le_mul_of_nonneg_left this hκ0.le
    have hℓε0 : 0 ≤ Real.log (κ / (β ^ 2 * (ε / β))) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ (by positivity), one_mul]
      have : β ^ 2 * (ε / β) = β * ε := by field_simp
      rw [this]
      nlinarith
    rw [hℓδ] at hc1
    set E := C / ε ^ 2 * ℓ ^ k with hE
    have hE0 : 0 ≤ E := by positivity
    -- The terms of the recursion.
    have hc1' : (cost (K := K) B β κ κ Nf n (δ / β) : ℝ) + 1 ≤
        C * β ^ 2 / (κ * ε) * (ℓ ^ k / 2 ^ k) := by
      refine hc1.trans (le_of_eq ?_)
      rw [div_pow, hδsq, div_pow]
      field_simp
    have hc2' : (cost (K := K) B β κ κ Nf n (ε / β) : ℝ) + 1 ≤ E * β ^ 2 := by
      refine hc2.trans ?_
      calc C / (ε / β) ^ 2 * Real.log (κ / (β ^ 2 * (ε / β))) ^ k ≤ C / (ε / β) ^ 2 * ℓ ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓε0 hℓε k) (by positivity)
        _ = E * β ^ 2 := by rw [hE, div_pow]; field_simp
    have hN := hA ε hε hεκ'.le
    have hc0 : (0 : ℝ) ≤ (cost (K := K) B β κ κ Nf n (δ / β) : ℝ) + 1 := by positivity
    have t1 : (K : ℝ) * Nf δ * ((cost (K := K) B β κ κ Nf n (δ / β) : ℝ) + 1) ≤
        E * (A₁ * β ^ 2 / (κ * 2 ^ k)) := by
      calc (K : ℝ) * Nf δ * ((cost (K := K) B β κ κ Nf n (δ / β) : ℝ) + 1) ≤
            A₁ / ε * ((cost (K := K) B β κ κ Nf n (δ / β) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hN hc0
        _ ≤ A₁ / ε * (C * β ^ 2 / (κ * ε) * (ℓ ^ k / 2 ^ k)) :=
            mul_le_mul_of_nonneg_left hc1' (by positivity)
        _ = E * (A₁ * β ^ 2 / (κ * 2 ^ k)) := by rw [hE]; field_simp
    have t3 : 1 ≤ E * ((1 - β ^ 2) / 2) := by
      have he : 1 / κ ^ 2 ≤ 1 / ε ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hε.le hεκ'.le 2)
      have hlk : (2 * Real.log (1 / β)) ^ k ≤ ℓ ^ k := pow_le_pow_left₀ (by positivity) hℓ2 k
      have h1 : 1 ≤ C * (1 - β ^ 2) * (2 * Real.log (1 / β)) ^ k / (2 * κ ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc 1 ≤ C * (1 - β ^ 2) * (2 * Real.log (1 / β)) ^ k / (2 * κ ^ 2) := h1
        _ = C * (1 / κ ^ 2) * (2 * Real.log (1 / β)) ^ k * ((1 - β ^ 2) / 2) := by ring
        _ ≤ C * (1 / ε ^ 2) * ℓ ^ k * ((1 - β ^ 2) / 2) := by gcongr
        _ = E * ((1 - β ^ 2) / 2) := by rw [hE]; ring
    have t1' : E * (A₁ * β ^ 2 / (κ * 2 ^ k)) ≤ E * ((1 - β ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hk hE0
    have hid : E * ((1 - β ^ 2) / 2) + E * β ^ 2 + E * ((1 - β ^ 2) / 2) = E := by ring
    push_cast
    linarith

-- Every coordinate of an output of `qTree` lies in `[-B, B]`, for every generative model.
private theorem qTree_support (o : S → Fin K → PMF (ℝ × S)) (γ : ℝ)
    (X : S → FreeM (Query S K) ℝ) {B : ℝ} (hB : 0 ≤ B) (N : ℕ) (s : S) :
    ∀ q ∈ (run o (qTree γ X B N s)).support, ∀ a, |q a| ≤ B := by
  intro q hq a
  simp only [qTree, run_map, PMF.mem_support_map_iff] at hq
  obtain ⟨v, -, rfl⟩ := hq
  exact abs_clip_le hB

-- The outputs of `valueOfQ` are bounded by `M + B` when the estimates are bounded by `B`.
private theorem valueOfQ_support {F : S → (Fin K → ℝ) → ℝ}
    (hF1 : ∀ s q q', |F s q - F s q'| ≤ ‖q - q'‖) {M B : ℝ} (hFM : ∀ s, |F s 0| ≤ M)
    (hB : 0 ≤ B) (o : S → Fin K → PMF (ℝ × S)) {Qh : S → FreeM (Query S K) (Fin K → ℝ)}
    (hQ : ∀ s, ∀ q ∈ (run o (Qh s)).support, ∀ a, |q a| ≤ B) (s : S) :
    ∀ x ∈ (run o (valueOfQ F Qh s)).support, |x| ≤ M + B := by
  intro x hx
  simp only [valueOfQ, run_map, PMF.mem_support_map_iff] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  exact (abs_F_le hF1 hFM s q).trans (add_le_add le_rfl (norm_le_of_abs_le hB (hQ s q hq)))

-- The calls of the final planner: `K N(ε) (1 + c(ε / β)) ≤ K (c₀ + 1) D' (1 + log (1 / ε))^k / ε⁴`
-- for `0 < ε ≤ 1`, by `cost_le_log` when `ε ≤ κ` and `cost_le_large` otherwise.
private theorem final_count_le {B β κ a A₁ C c₀ : ℝ} {Nf : ℝ → ℕ} {q k : ℕ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hκ0 : 0 < κ) (hB : 0 ≤ B) (ha0 : 0 ≤ a) (hA0 : 0 ≤ A₁) (hc₀ : 0 ≤ c₀)
    (hNa : ∀ ε, κ ≤ ε → (K : ℝ) * Nf ε ≤ a) (hq : a * β ^ q ≤ 1 / 2)
    (hA : ∀ ε, 0 < ε → ε ≤ κ → (K : ℝ) * Nf (Real.sqrt (κ * ε)) ≤ A₁ / ε)
    (hk : A₁ * β ^ 2 / (κ * 2 ^ k) ≤ (1 - β ^ 2) / 2)
    (hC1 : (1 + 2 * a * B ^ q * (1 / κ) ^ q) * κ ^ 2 ≤ C * β ^ 2 * Real.log (1 / β) ^ k)
    (hC2 : 2 * κ ^ 2 ≤ C * (1 - β ^ 2) * (2 * Real.log (1 / β)) ^ k)
    (hNf_le : ∀ δ, 0 < δ → (Nf δ : ℝ) ≤ c₀ / δ ^ 2 + 1) (n₀ : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ((K * (Nf ε * (cost (K := K) B β κ κ Nf n₀ (ε / β) + 1)) : ℕ) : ℝ) ≤
      K * (c₀ + 1) * max (C * β ^ 2 * (1 + |Real.log (κ / β)|) ^ k)
        (1 + 2 * a * B ^ q * (1 / κ) ^ q) * (1 + Real.log (1 / ε)) ^ k / ε ^ 4 := by
  have hcost := cost_le_log (K := K) (B := B) hβ0 hβ1 hκ0 hB ha0 hA0 hNa hq hA hk hC1 hC2
  set G₀ := 2 * a * B ^ q * (1 / κ) ^ q
  set c₁ : ℝ := 1 + |Real.log (κ / β)| with hc₁
  set D' := max (C * β ^ 2 * c₁ ^ k) (1 + G₀)
  set c := cost (K := K) B β κ κ Nf n₀ (ε / β)
  set Lε := 1 + Real.log (1 / ε) with hLε
  have hlog0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hLε1 : 1 ≤ Lε := by linarith
  have hLk : 1 ≤ Lε ^ k := one_le_pow₀ hLε1
  have hC0 : 0 ≤ C := by
    by_contra hC
    rw [not_le] at hC
    have h1β2 : 0 < 1 - β ^ 2 := by nlinarith
    have : C * (1 - β ^ 2) * (2 * Real.log (1 / β)) ^ k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC.le h1β2.le)
        (pow_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by
          rw [le_div_iff₀ hβ0]; linarith))) k)
    nlinarith
  have hc1 : (c : ℝ) + 1 ≤ D' * Lε ^ k / ε ^ 2 := by
    by_cases hεκ : ε ≤ κ
    · have h := hcost n₀ (ε / β) (div_pos hε hβ0) (div_le_div_of_nonneg_right hεκ hβ0.le)
      have hlog : Real.log (κ / (β ^ 2 * (ε / β))) ≤ c₁ * Lε := by
        have e : κ / (β ^ 2 * (ε / β)) = (κ / β) * (1 / ε) := by field_simp
        rw [e, Real.log_mul (by positivity) (by positivity)]
        have h1 := le_abs_self (Real.log (κ / β))
        have h2 : 0 ≤ |Real.log (κ / β)| := abs_nonneg _
        rw [hc₁, hLε]
        nlinarith
      have hlog0' : 0 ≤ Real.log (κ / (β ^ 2 * (ε / β))) := by
        refine Real.log_nonneg ?_
        rw [le_div_iff₀ (by positivity), one_mul]
        have : β ^ 2 * (ε / β) = β * ε := by field_simp
        rw [this]
        nlinarith
      calc (c : ℝ) + 1 ≤ C / (ε / β) ^ 2 * Real.log (κ / (β ^ 2 * (ε / β))) ^ k := h
        _ ≤ C / (ε / β) ^ 2 * (c₁ * Lε) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0' hlog k) (by positivity)
        _ = C * β ^ 2 * c₁ ^ k * Lε ^ k / ε ^ 2 := by rw [div_pow, mul_pow]; field_simp
        _ ≤ D' * Lε ^ k / ε ^ 2 := by
            gcongr
            exact le_max_left _ _
    · have hκε : κ ≤ ε / β := (not_le.1 hεκ).le.trans (le_div_self hε.le hβ0 hβ1.le)
      have hl := cost_le_large (K := K) (κ := κ) (Nf := Nf) hβ0 hβ1 hκ0 hB ha0 hNa hq
        n₀ (ε / β) hκε
      have h3 : 2 * a * B ^ q * (1 / (ε / β)) ^ q ≤ G₀ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (one_div_le_one_div_of_le hκ0 hκε) q) (by positivity)
      have h4 : 1 + G₀ ≤ D' := le_max_right _ _
      have hε2 : 1 ≤ 1 / ε ^ 2 := by
        rw [le_div_iff₀ (by positivity), one_mul]
        nlinarith
      have h5 : D' ≤ D' * Lε ^ k / ε ^ 2 := by
        have hD'0 : 0 ≤ D' := (by positivity : (0 : ℝ) ≤ 1 + G₀).trans h4
        calc D' = D' * 1 * 1 := by ring
          _ ≤ D' * Lε ^ k * (1 / ε ^ 2) := by gcongr
          _ = D' * Lε ^ k / ε ^ 2 := by ring
      linarith
  have hN' : (Nf ε : ℝ) ≤ (c₀ + 1) / ε ^ 2 := by
    have h1 := hNf_le ε hε
    have hε2 : 1 ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      nlinarith
    have h2 : c₀ / ε ^ 2 + 1 ≤ (c₀ + 1) / ε ^ 2 := by
      rw [add_div]
      linarith
    linarith
  have hc0 : (0 : ℝ) ≤ (c : ℝ) + 1 := by positivity
  push_cast
  calc (K : ℝ) * (Nf ε * (c + 1)) ≤ K * ((c₀ + 1) / ε ^ 2 * (D' * Lε ^ k / ε ^ 2)) := by
        gcongr
    _ = K * (c₀ + 1) * D' * Lε ^ k / ε ^ 4 := by field_simp

/-! ### The theorem -/

/-- **For $K \ge 1$ actions, $0 \le \gamma < 1$, $L > 0$, $M \ge 0$ and Bellman operators bounded by
$M$ at $0$ and within $\frac{L}{2} \|q' - q\|^2$ of linearizations with nonnegative weights of sum
at most $1$, some planner estimates every bounded solution of the Bellman equations at every state
with mean squared error at most $\varepsilon^2$ from at most $C \varepsilon^{-4} (1 +
\log(1/\varepsilon))^k$ calls to a generative model with rewards in $[0, 1]$, whatever the number of
states.** Let $K \ge 1$ be the number of actions, $0 \le \gamma < 1$, $L > 0$ and $M \ge 0$, and
write $\|q\| = \max_a |q_a|$ for $q \in \mathbb{R}^K$. Let $S$ be a set of states. At each state $s$
let $F_s$ map action values $q \in \mathbb{R}^K$ to a real number and let $w_s(q)$ be weights on the
actions, with $w_s(q)_a \ge 0$ and $\sum_a w_s(q)_a \le 1$, such that for all $q$ and $q'$:

1. $|F_s(q') - F_s(q) - \sum_a w_s(q)_a (q'_a - q_a)| \le \frac{L}{2} \|q' - q\|^2$;
2. $|F_s(0)| \le M$.

A generative model $o$ gives, for each state $s$ and action $a$, a law $o(s, a)$ of a pair
$(\rho, z)$ of a reward $\rho$ and a next state $z$. A planner is a tree: at each node it either
calls the generative model at a state and an action of its choice, or draws an action from a law of
its choice, and it continues with a subtree that depends on the answer; its output is a real
number, given at a leaf.

There are a constant $C$ and a natural number $k$, which depend only on $K$, $\gamma$, $L$ and $M$,
such that for all $S$, $F$ and $w$ as above and every $0 < \varepsilon \le 1$ there are planners
$P_s$, one for each state $s$, with at most $C \varepsilon^{-4} (1 + \log(1/\varepsilon))^k$ calls
on every branch and the following two properties.

* For every generative model, every output of $P_s$ lies between $-B$ and $B$, where
  $B = M + (1 + M)/(1 - \gamma)$, so the expectation below is a true expectation.
* For every generative model $o$ whose rewards lie in $[0, 1]$ and every bounded function $V$ on
  $S$ with $V(s) = F_s(Q(s, \cdot))$ for every $s$, where $Q(s, a)$ is the mean of
  $\rho + \gamma V(z)$ under $o(s, a)$, the output $x$ of $P_s$ satisfies
  $\mathbb{E}[(x - V(s))^2] \le \varepsilon^2$ for every $s$.

The planners depend on $K$, $\gamma$, $L$, $M$, $F$, $w$ and $\varepsilon$ only, not on the
generative model or on $V$. Property 1 implies that each $F_s$ is $1$-Lipschitz for $\|\cdot\|$.
The existence of a bounded solution $V$ is not part of the statement.

Source: [J.-B. Grill, O. Darwiche Domingues, P. Ménard, R. Munos and M. Valko, *Planning in
Entropy-Regularized Markov Decision Processes and Games*, NeurIPS 2019][grill2019planning]. For
entropy-regularized processes and games, their Sections 2 to 4 give the algorithm and prove that it
returns a value within $\varepsilon$ of $V(s)$ with probability $1 - \delta$ after a number of calls
of order $\varepsilon^{-4}$ up to a power of $\log(1/\varepsilon)$ that grows when $\delta$ goes to
$0$, whence $O(\varepsilon^{-(4 + c)})$ calls for every $c > 0$; their Section 5 (not read;
unverified) treats differentiable functions $F_s$ with $0 < \|\nabla F_s\|_1 \le 1$ and a bound $L
\|Q - Q'\|_2^2$, in the Euclidean norm, on the error of the linearization. The proof follows the
plan of theirs: value estimates with bias at most $\varepsilon$ and bounded outputs, action values
at precision of order $\sqrt{\varepsilon}$ in the smooth step, and a count in two regimes. Derived
here, with its proof along their plan: the bound on the mean squared error, with second moments in
place of events of high probability and hence a fixed power of $\log(1/\varepsilon)$, for weights of
sum at most $1$ in place of a gradient and the bound $\frac{L}{2} \|q' - q\|^2$ in the maximum norm,
without a Lipschitz or differentiability hypothesis, for planners that are trees fixed before the
generative model. -/
theorem exists_planner_meanSq_le (K : ℕ) [NeZero K] {γ L M : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hL : 0 < L) (hM : 0 ≤ M) :
    ∃ (C : ℝ) (k : ℕ), ∀ (S : Type) (F : S → (Fin K → ℝ) → ℝ) (w : S → (Fin K → ℝ) → Fin K → ℝ),
      (∀ s q a, 0 ≤ w s q a) → (∀ s q, ∑ a, w s q a ≤ 1) →
      (∀ s q q', |F s q' - F s q - ∑ a, w s q a * (q' a - q a)| ≤ L / 2 * ‖q' - q‖ ^ 2) →
      (∀ s, |F s 0| ≤ M) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (n : ℕ) (P : S → FreeM (Query S K) ℝ),
          (n : ℝ) ≤ C * (1 + Real.log (1 / ε)) ^ k / ε ^ 4 ∧
          (∀ s, callsLe (P s) n) ∧
          (∀ o s, ∀ x ∈ (run o (P s)).support, |x| ≤ M + (1 + M) / (1 - γ)) ∧
          ∀ o : S → Fin K → PMF (ℝ × S), (∀ s a, ∀ r ∈ (o s a).support, 0 ≤ r.1 ∧ r.1 ≤ 1) →
          ∀ V : S → ℝ, (∃ C', ∀ s, |V s| ≤ C') →
            (∀ s, V s = F s fun a ↦ expect (o s a) fun r ↦ r.1 + γ * V r.2) →
            ∀ s, expect (run o (P s)) (fun x ↦ (x - V s) ^ 2) ≤ ε ^ 2 := by
  -- The constants.
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (1 + γ) / 2 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hβ1 : β < 1 := by rw [hβ]; linarith
  have hγβ : γ ≤ β ^ 2 := by rw [hβ]; nlinarith [sq_nonneg (1 - γ)]
  have h1γ : 0 < 1 - γ := by linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (1 + M) / (1 - γ) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hBdef]; exact div_pos (by linarith) h1γ
  have hBe : (1 - γ) * B = 1 + M := by rw [hBdef]; field_simp
  have hBq : 1 + γ * B ≤ B := by nlinarith
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = (M + 2 * B + 1) / (1 - γ) := ⟨_, rfl⟩
  have hWe : (1 - γ) * W = M + 2 * B + 1 := by rw [hWdef]; field_simp
  have hW0 : 0 ≤ W := by rw [hWdef]; exact div_nonneg (by linarith) h1γ.le
  have hWWeq : M + 2 * B + 1 + γ * W ≤ W := by nlinarith
  have hMBW : M + B ≤ W := by nlinarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (1 - γ) / L := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκdef]; exact div_pos h1γ hL
  have hκ : L / 2 * κ ≤ 1 - β := by
    rw [hκdef, hβ]
    field_simp
    linarith
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have h1β : 0 < 1 - β := by linarith
  have h1β2 : 0 < 1 - β ^ 2 := by nlinarith
  have hD1 : 1 ≤ 1 + γ * W := by have := mul_nonneg hγ0 hW0; linarith
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = K * (1 + γ * W) ^ 2 / (1 - β) ^ 2 := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by rw [hc₀def]; positivity
  obtain ⟨Nf, hNf⟩ : ∃ Nf : ℝ → ℕ, Nf = fun δ ↦ ⌈c₀ / δ ^ 2⌉₊ := ⟨_, rfl⟩
  have hNf_ge : ∀ δ, 0 < δ → K * (1 + γ * W) ^ 2 / ((1 - β) ^ 2 * δ ^ 2) ≤ Nf δ := fun δ _ ↦ by
    have : K * (1 + γ * W) ^ 2 / ((1 - β) ^ 2 * δ ^ 2) = c₀ / δ ^ 2 := by rw [hc₀def, div_div]
    rw [this, hNf]
    exact Nat.le_ceil _
  have hNf_le : ∀ δ, 0 < δ → (Nf δ : ℝ) ≤ c₀ / δ ^ 2 + 1 := fun δ _ ↦ by
    rw [hNf]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = K * (c₀ / κ + κ) := ⟨_, rfl⟩
  have hA₁0 : 0 < A₁ := by rw [hA₁]; positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = K * Nf κ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨q, hq'⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * (a + 1)) by positivity) hβ1
  have hq : a * β ^ q ≤ 1 / 2 := by
    have h1 : a * β ^ q ≤ a * (1 / (2 * (a + 1))) :=
      mul_le_mul_of_nonneg_left hq'.le ha0
    have h2 : a * (1 / (2 * (a + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (2 * A₁ * β ^ 2 / (κ * (1 - β ^ 2)))
    (by norm_num : (1 : ℝ) < 2)
  have hk : A₁ * β ^ 2 / (κ * 2 ^ k) ≤ (1 - β ^ 2) / 2 := by
    rw [div_lt_iff₀ (by positivity)] at hk'
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : ℝ, G₀ = 2 * a * B ^ q * (1 / κ) ^ q := ⟨_, rfl⟩
  have hG₀0 : 0 ≤ G₀ := by rw [hG₀]; positivity
  have hlb : 0 < Real.log (1 / β) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hβ0).2 hβ1)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max ((1 + G₀) * κ ^ 2 / (β ^ 2 * Real.log (1 / β) ^ k))
      (2 * κ ^ 2 / ((1 - β ^ 2) * (2 * Real.log (1 / β)) ^ k)) := ⟨_, rfl⟩
  have hC1 : (1 + 2 * a * B ^ q * (1 / κ) ^ q) * κ ^ 2 ≤ C * β ^ 2 * Real.log (1 / β) ^ k := by
    have h := le_max_left ((1 + G₀) * κ ^ 2 / (β ^ 2 * Real.log (1 / β) ^ k))
      (2 * κ ^ 2 / ((1 - β ^ 2) * (2 * Real.log (1 / β)) ^ k))
    rw [← hCdef, div_le_iff₀ (by positivity)] at h
    rw [← hG₀]
    linarith
  have hC2 : 2 * κ ^ 2 ≤ C * (1 - β ^ 2) * (2 * Real.log (1 / β)) ^ k := by
    have h := le_max_right ((1 + G₀) * κ ^ 2 / (β ^ 2 * Real.log (1 / β) ^ k))
      (2 * κ ^ 2 / ((1 - β ^ 2) * (2 * Real.log (1 / β)) ^ k))
    rw [← hCdef, div_le_iff₀ (by positivity)] at h
    linarith
  have hNa : ∀ ε, κ ≤ ε → (K : ℝ) * Nf ε ≤ a := fun ε hε ↦ by
    have : Nf ε ≤ Nf κ := by
      rw [hNf]
      exact Nat.ceil_mono (div_le_div_of_nonneg_left hc₀.le (by positivity)
        (pow_le_pow_left₀ hκ0.le hε 2))
    rw [ha]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) hK.le
  have hA : ∀ ε, 0 < ε → ε ≤ κ → (K : ℝ) * Nf (Real.sqrt (κ * ε)) ≤ A₁ / ε := by
    intro ε hε hεκ
    have hs : Real.sqrt (κ * ε) ^ 2 = κ * ε := Real.sq_sqrt (by positivity)
    have h1 := hNf_le (Real.sqrt (κ * ε)) (Real.sqrt_pos.2 (by positivity))
    rw [hs] at h1
    have h2 : c₀ / (κ * ε) + 1 ≤ (c₀ / κ + κ) / ε := by
      have e : (c₀ / κ + κ) / ε = c₀ / (κ * ε) + κ / ε := by field_simp
      rw [e]
      have : 1 ≤ κ / ε := (one_le_div hε).2 hεκ
      linarith
    rw [hA₁, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hK.le
  refine ⟨K * (c₀ + 1) * max (C * β ^ 2 * (1 + |Real.log (κ / β)|) ^ k)
    (1 + 2 * a * B ^ q * (1 / κ) ^ q), k, fun S F w hw0 hw1 hFQ hFM ε hε hε1 ↦ ?_⟩
  have hF1 : ∀ s q q', |F s q - F s q'| ≤ ‖q - q'‖ := fun s q q' ↦
    abs_sub_le_norm_of_quadratic (hw0 s) (hw1 s) (hFQ s) q q'
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (β * B) by positivity) hβ1
  have hBn : B * β ^ n₀ ≤ ε / β := by
    rw [le_div_iff₀ hβ0]
    rw [lt_div_iff₀ (by positivity)] at hn₀
    calc B * β ^ n₀ * β = β ^ n₀ * (β * B) := by ring
      _ ≤ ε := hn₀.le
  have hBM : B = (1 + M) / (1 - γ) := hBdef
  refine ⟨K * (Nf ε * (cost (K := K) B β κ κ Nf n₀ (ε / β) + 1)),
    valueOfQ F (qTree γ (plan F w γ B β κ κ Nf n₀ (ε / β)) B (Nf ε)),
    final_count_le hβ0 hβ1 hκ0 hB0.le ha0 hA₁0.le hc₀.le hNa hq hA hk hC1 hC2 hNf_le n₀ hε hε1,
    fun s ↦
      callsLe_map _ (callsLe_qTree γ (callsLe_plan F w γ B β κ κ Nf n₀ (ε / β)) B (Nf ε) s),
    fun o s ↦ ?_, ?_⟩
  · rw [← hBM]
    exact valueOfQ_support hF1 hFM hB0.le o (qTree_support o γ _ hB0.le (Nf ε)) s
  -- The mean squared error.
  intro o hρ V hVb hV' s
  have hV : ∀ s, V s = F s (qVal o γ V s) := hV'
  have hVB : ∀ z, |V z| ≤ B := fun z ↦ by rw [hBdef]; exact abs_V_le hρ hγ0 hγ1 hF1 hFM hVb hV z
  have hX := plan_good (L := L) hρ hγ0 hF1 hw0 hw1 hFQ hFM hV hB0 hVB hBq hW0 hMBW hWWeq hβ0
    hβ1 hγβ hL.le hκ0 hκ le_rfl hNf_ge n₀ (ε / β) hBn
  have hγe : γ * (ε / β) ≤ β * ε := by
    rw [mul_div_assoc', div_le_iff₀ hβ0]
    calc γ * ε ≤ β ^ 2 * ε := mul_le_mul_of_nonneg_right hγβ hε.le
      _ = β * ε * β := by ring
  have hQ : QGood o γ V B ε (qTree γ (plan F w γ B β κ κ Nf n₀ (ε / β)) B (Nf ε)) :=
    qTree_good hρ hγ0 hβ0 hβ1 hε hB0.le hVB hBq hX hγe (hNf_ge ε hε)
  have hQB : ∀ s a, |qVal o γ V s a| ≤ B := fun s a ↦
    (abs_expect_le (abs_reward_add_le hρ hγ0 hVB s a)).trans hBq
  exact valueOfQ_meanSq_le hF1 hFM hB0.le hV hQB hQ s

/-! ### Entropy-regularized processes and games -/

-- Quadratic bounds for log-sum-exp: if `|h i| ≤ c` for every `i`, then
-- `lse (z + h) - lse z` lies between `∑ i, softmax z i * h i` and that sum plus `c ^ 2 / 2`
-- (Jensen's inequality, and Hoeffding's lemma for the softmax law).
private theorem logSumExp_add_bounds {ι : Type*} [Fintype ι] [Nonempty ι] (z h : ι → ℝ) {c : ℝ}
    (hc : ∀ i, |h i| ≤ c) :
    ∑ i, Real.softmax z i * h i ≤ Real.logSumExp (z + h) - Real.logSumExp z ∧
      Real.logSumExp (z + h) - Real.logSumExp z ≤ ∑ i, Real.softmax z i * h i + c ^ 2 / 2 := by
  classical
  set w := Real.softmax z with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (Real.softmax_pos z i).le
  have hw1 : ∑ i, w i = 1 := Real.sum_softmax z
  have hZ := Real.sum_exp_pos z
  have hpos : 0 < ∑ i, w i * Real.exp (h i) :=
    sum_pos (fun i _ ↦ mul_pos (Real.softmax_pos z i) (Real.exp_pos _)) univ_nonempty
  have hsum : ∑ i, Real.exp ((z + h) i) =
      (∑ i, Real.exp (z i)) * ∑ i, w i * Real.exp (h i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [hw, Real.softmax, Pi.add_apply, Real.exp_add]
    field_simp
  have hdiff : Real.logSumExp (z + h) - Real.logSumExp z =
      Real.log (∑ i, w i * Real.exp (h i)) := by
    rw [Real.logSumExp, Real.logSumExp, hsum, Real.log_mul hZ.ne' hpos.ne']
    ring
  rw [hdiff]
  constructor
  · have hJ := convexOn_exp.map_sum_le (t := univ) (w := w) (p := h) (fun i _ ↦ hw0 i) hw1
      (fun i _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    exact (Real.le_log_iff_exp_le hpos).2 hJ
  · let _ : MeasurableSpace ι := ⊤
    have hms : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
    let μ : PMF ι := PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw0 i, hw1, ENNReal.ofReal_one])
    have hint : ∀ f : ι → ℝ, ∫ i, f i ∂μ.toMeasure = ∑ i, w i * f i := by
      intro f
      rw [PMF.integral_eq_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 i)]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc i₀)
    have hH := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ.toMeasure) (X := h)
      (a := -c) (b := c) (measurable_of_finite h).aemeasurable
      (MeasureTheory.ae_of_all _ fun i ↦ ⟨neg_le_of_abs_le (hc i), le_of_abs_le (hc i)⟩)
    have hm := hH.mgf_le 1
    rw [ProbabilityTheory.mgf, hint, hint h] at hm
    have hcoe : (((‖c - -c‖₊ / 2) ^ 2 : NNReal) : ℝ) = c ^ 2 := by
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, sub_neg_eq_add,
        NNReal.coe_ofNat]
      rw [abs_of_nonneg (by linarith)]
      ring
    rw [hcoe] at hm
    set m := ∑ i, w i * h i
    have h1 : ∑ i, w i * Real.exp (h i) = Real.exp m * ∑ i, w i * Real.exp (1 * (h i - m)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [one_mul, Real.exp_sub]
      field_simp
    have hp : 0 < ∑ i, w i * Real.exp (1 * (h i - m)) :=
      sum_pos (fun i _ ↦ mul_pos (Real.softmax_pos z i) (Real.exp_pos _)) univ_nonempty
    rw [h1, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]
    have h2 : Real.log (∑ i, w i * Real.exp (1 * (h i - m))) ≤ c ^ 2 / 2 := by
      rw [Real.log_le_iff_le_exp hp]
      simpa using hm
    linarith

-- The soft value `λ log ∑ a, exp (q a / λ)`.
private noncomputable def softValue {K : ℕ} (lam : ℝ) (q : Fin K → ℝ) : ℝ :=
  lam * Real.logSumExp fun a ↦ q a / lam

-- The quadratic bound for the soft value, with `L = 1 / λ`.
private theorem abs_softValue_sub_sub_le {K : ℕ} [NeZero K] {lam : ℝ} (hlam : 0 < lam)
    (q q' : Fin K → ℝ) :
    |softValue lam q' - softValue lam q -
        ∑ a, Real.softmax (fun b ↦ q b / lam) a * (q' a - q a)| ≤ 1 / lam / 2 * ‖q' - q‖ ^ 2 := by
  have hb := logSumExp_add_bounds (fun b ↦ q b / lam) (fun b ↦ (q' b - q b) / lam)
    (c := ‖q' - q‖ / lam) fun b ↦ by
      rw [abs_div, abs_of_pos hlam]
      exact div_le_div_of_nonneg_right (by simpa using abs_le_norm (q' - q) b) hlam.le
  have hz : (fun b ↦ q b / lam) + (fun b ↦ (q' b - q b) / lam) = fun b ↦ q' b / lam := by
    funext b
    simp only [Pi.add_apply]
    ring
  rw [hz] at hb
  have hs : ∑ a, Real.softmax (fun b ↦ q b / lam) a * (q' a - q a) =
      lam * ∑ a, Real.softmax (fun b ↦ q b / lam) a * ((q' a - q a) / lam) := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    field_simp
  rw [hs, abs_le]
  simp only [softValue]
  have h1 := mul_le_mul_of_nonneg_left hb.1 hlam.le
  have h2 := mul_le_mul_of_nonneg_left hb.2 hlam.le
  have h3 : lam * ((‖q' - q‖ / lam) ^ 2 / 2) = 1 / lam / 2 * ‖q' - q‖ ^ 2 := by
    field_simp
  have h4 : 0 ≤ 1 / lam / 2 * ‖q' - q‖ ^ 2 := by positivity
  constructor <;> nlinarith

/-- **For $K \ge 1$ actions, $0 \le \gamma < 1$ and $\lambda > 0$, the regularized values of
entropy-regularized processes and turn-based zero-sum games can be estimated with mean squared error
at most $\varepsilon^2$ from at most $C \varepsilon^{-4} (1 + \log(1/\varepsilon))^k$ calls to a
generative model with rewards in $[0, 1]$, whatever the number of states.** Let $K \ge 1$ be the
number of actions, $0 \le \gamma < 1$ and $\lambda > 0$. In a turn-based zero-sum game with states
in a set $S$, each state belongs to the maximizing or to the minimizing player. A generative model
$o$ gives, for each state $s$ and action $a$, a law $o(s, a)$ of a pair $(\rho, z)$ of a reward
$\rho$ and a next state $z$. A planner is a tree: at each node it either calls the generative model
at a state and an action of its choice, or draws an action from a law of its choice, and it
continues with a subtree that depends on the answer; its output is a real number, given at a leaf.
For a real function $V$ on $S$ let $Q(s, a)$ be the mean of $\rho + \gamma V(z)$ under $o(s, a)$.
The regularized value $V$ of the game satisfies $$V(s) = \lambda \log \sum_a e^{Q(s, a) / \lambda}
\text{ at the maximizing states}, \qquad V(s) = -\lambda \log \sum_a e^{-Q(s, a) / \lambda} \text{
at the minimizing states}.$$

An entropy-regularized Markov decision process is the case in which every state is maximizing.

There are a constant $C$ and a natural number $k$, which depend only on $K$, $\gamma$ and $\lambda$,
such that for every $S$, every assignment of the states to the players and every
$0 < \varepsilon \le 1$ there are planners $P_s$, one for each state $s$, with at most
$C \varepsilon^{-4} (1 + \log(1/\varepsilon))^k$ calls on every branch and the following two
properties. For every generative model, every output of $P_s$ lies between $-B$ and $B$, where
$B = \lambda \log K + (1 + \lambda \log K)/(1 - \gamma)$, so the expectation below is a true
expectation. For every generative model whose rewards lie in $[0, 1]$ and every bounded solution
$V$ of these equations, the output $x$ of $P_s$ satisfies $\mathbb{E}[(x - V(s))^2] \le
\varepsilon^2$ for every $s$. The planners do not depend on the generative model or on $V$.

The soft value $q \mapsto \lambda \log \sum_a e^{q_a / \lambda}$ is within $\|q' - q\|^2 / (2
\lambda)$ of its linearization with the soft-max weights, whose sum is $1$. The existence of a
bounded solution $V$ is not part of the statement.

Source: [J.-B. Grill, O. Darwiche Domingues, P. Ménard, R. Munos and M. Valko, *Planning in
Entropy-Regularized Markov Decision Processes and Games*, NeurIPS 2019][grill2019planning], whose
Sections 2 to 4 give the algorithm for these processes and games and a guarantee with probability
$1 - \delta$. The proof follows the plan of theirs, with the constants $1/\lambda$ for the quadratic
bound and $\lambda \log K$ for the value at $0$. Derived here: the bound on the mean squared error,
with a fixed power of $\log(1/\varepsilon)$, and the bounded outputs, for planners that are trees
fixed before the generative model, with their proofs. -/
theorem exists_planner_softmax (K : ℕ) [NeZero K] {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlam : 0 < lam) :
    ∃ (C : ℝ) (k : ℕ), ∀ (S : Type) (isMax : S → Bool), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (n : ℕ) (P : S → FreeM (Query S K) ℝ),
        (n : ℝ) ≤ C * (1 + Real.log (1 / ε)) ^ k / ε ^ 4 ∧
        (∀ s, callsLe (P s) n) ∧
        (∀ o s, ∀ x ∈ (run o (P s)).support,
          |x| ≤ lam * Real.log K + (1 + lam * Real.log K) / (1 - γ)) ∧
        ∀ o : S → Fin K → PMF (ℝ × S), (∀ s a, ∀ r ∈ (o s a).support, 0 ≤ r.1 ∧ r.1 ≤ 1) →
        ∀ V : S → ℝ, (∃ C', ∀ s, |V s| ≤ C') →
          (∀ s, V s = if isMax s then
              lam * Real.logSumExp (fun a ↦ expect (o s a) (fun r ↦ r.1 + γ * V r.2) / lam)
            else
              -(lam * Real.logSumExp (fun a ↦ -expect (o s a) (fun r ↦ r.1 + γ * V r.2) / lam))) →
          ∀ s, expect (run o (P s)) (fun x ↦ (x - V s) ^ 2) ≤ ε ^ 2 := by
  have hlog : 0 ≤ lam * Real.log K := mul_nonneg hlam.le (Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne K)))
  obtain ⟨C, k, hC⟩ := exists_planner_meanSq_le K (L := 1 / lam) (M := lam * Real.log K) hγ0
    hγ1 (by positivity) hlog
  refine ⟨C, k, fun S isMax ε hε hε1 ↦ ?_⟩
  -- The value and the weights at maximizing and minimizing states.
  set F : S → (Fin K → ℝ) → ℝ := fun s q ↦
    if isMax s then softValue lam q else -softValue lam (-q) with hFdef
  set w : S → (Fin K → ℝ) → Fin K → ℝ := fun s q ↦
    if isMax s then Real.softmax (fun b ↦ q b / lam)
    else Real.softmax (fun b ↦ -q b / lam) with hwdef
  have hw0 : ∀ s q a, 0 ≤ w s q a := fun s q a ↦ by
    simp only [hwdef]
    split_ifs
    · exact (Real.softmax_pos _ a).le
    · exact (Real.softmax_pos _ a).le
  have hw1 : ∀ s q, ∑ a, w s q a ≤ 1 := fun s q ↦ by
    simp only [hwdef]
    split_ifs
    · exact (Real.sum_softmax _).le
    · exact (Real.sum_softmax _).le
  have hFQ : ∀ s q q', |F s q' - F s q - ∑ a, w s q a * (q' a - q a)| ≤
      1 / lam / 2 * ‖q' - q‖ ^ 2 := by
    intro s q q'
    simp only [hFdef, hwdef]
    split_ifs
    · exact abs_softValue_sub_sub_le hlam q q'
    · have := abs_softValue_sub_sub_le hlam (-q) (-q')
      rw [show -q' - -q = -(q' - q) by abel, norm_neg] at this
      refine le_of_eq_of_le ?_ this
      rw [← abs_neg]
      congr 1
      simp only [Pi.neg_apply, neg_sub_neg]
      rw [show ∑ a, Real.softmax (fun b ↦ -q b / lam) a * (q a - q' a) =
        -∑ a, Real.softmax (fun b ↦ -q b / lam) a * (q' a - q a) by
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun a _ ↦ by ring]
      ring
  have hFM : ∀ s, |F s 0| ≤ lam * Real.log K := by
    intro s
    have h0 : softValue lam (0 : Fin K → ℝ) = lam * Real.log K := by
      simp [softValue, Real.logSumExp]
    simp only [hFdef]
    split_ifs
    · rw [h0, abs_of_nonneg hlog]
    · rw [neg_zero, h0, abs_neg, abs_of_nonneg hlog]
  obtain ⟨n, P, hn, hcalls, hbd, hP⟩ := hC S F w hw0 hw1 hFQ hFM ε hε hε1
  refine ⟨n, P, hn, hcalls, hbd, fun o hρ V hVb hV s ↦ hP o hρ V hVb (fun s ↦ ?_) s⟩
  rw [hV s]
  simp only [hFdef, softValue, Pi.neg_apply]

end Cslib.Algorithms.Lean.MarkovDecision.SmoothPlanning
