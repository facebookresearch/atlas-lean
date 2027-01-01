/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Privacy.DiscreteLaplace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Where does a discounted random walker spend its time?

A walker starts at $0$ on the integers and at every step moves up by $1$ with probability $p$ and
down by $1$ with probability $1 - p$. With a discount $0 \le \gamma < 1$, its discounted visits
$d(x) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr(S_t = x)$ are the occupancy that an agent with
discount $\gamma$ sees. Let $D = \sqrt{1 - 4 \gamma^2 p (1 - p)}$.

* `walkLaw`, `discountedVisits`: the law of the walk after $t$ steps and the discounted visits.
* `discountedVisits_eq`: the visits are geometric on each side of the start:
  $d(x) = \frac{1 - \gamma}{D} (\frac{2 \gamma p}{1 + D})^x$ for $x \ge 0$ and
  $d(x) = \frac{1 - \gamma}{D} (\frac{2 \gamma (1 - p)}{1 + D})^{-x}$ for $x < 0$.
* `discountedVisits_lt_start`: however strong the drift, the start is visited more than any other
  state.
* `pow_mul_discountedVisits`: $(1 - p)^n d(n) = p^n d(-n)$, so for $p < 1$ the visits $n$ steps
  above the start are $(p/(1 - p))^n$ times those $n$ steps below it.
* `discountedVisits_half`: for the fair walk, $p = 1/2$, the visits are the two-sided geometric law
  with ratio $\gamma/(1 + \sqrt{1 - \gamma^2})$.

**Reading.** With $p = 9/10$ the walker drifts upwards: whatever the discount, state $1$ receives
nine times the visits of state $-1$, yet fewer than the start. With $p = 1/2$ and $\gamma = 4/5$
the start receives $1/3$ of the visits and each of the states $1$ and $-1$ receives $1/6$.

The law of the walk after $t$ steps is defined by its forward recursion; the paths of the walk are
not constructed.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley
  (1968), Chapter XI.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.WalkVisits

open Filter Topology

variable {p γ : ℝ}

/-- **Law of a random walk on the integers after $t$ steps.** For a real number $p$, let
$P_0(x) = 1$ for $x = 0$ and $0$ otherwise, and $P_{t+1}(x) = p P_t(x - 1) + (1 - p) P_t(x + 1)$.
For $0 \le p \le 1$, $P_t$ stands for the law after $t$ steps of the walk that starts at $0$ and at
every step moves up by $1$ with probability $p$ and down by $1$ with probability $1 - p$.

Source: introduced here as notation. -/
noncomputable def walkLaw (p : ℝ) : ℕ → ℤ → ℝ
  | 0, x => if x = 0 then 1 else 0
  | t + 1, x => p * walkLaw p t (x - 1) + (1 - p) * walkLaw p t (x + 1)

/-- **Discounted visits of a random walk on the integers.** For real numbers $p$ and $\gamma$ and an
integer $x$, $d(x) = (1 - \gamma) \sum_{t \ge 0} \gamma^t P_t(x)$, where $P_0(x)$ is $1$ for $x = 0$
and $0$ otherwise, $P_{t+1}(x) = p P_t(x - 1) + (1 - p) P_t(x + 1)$, and the sum is $0$ when it does
not converge. For $0 \le p \le 1$, $P_t$ stands for the law after $t$ steps of the walk that starts
at $0$ and moves up by $1$ with probability $p$ and down by $1$ with probability $1 - p$.

Source: introduced here as notation. -/
noncomputable def discountedVisits (p γ : ℝ) (x : ℤ) : ℝ :=
  (1 - γ) * ∑' t : ℕ, γ ^ t * walkLaw p t x

-- the law of the walk takes values in `[0, 1]`
private lemma walkLaw_mem (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) (x : ℤ) :
    0 ≤ walkLaw p t x ∧ walkLaw p t x ≤ 1 := by
  induction t generalizing x with
  | zero =>
    simp only [walkLaw]
    split_ifs <;> norm_num
  | succ t ih =>
    simp only [walkLaw]
    obtain ⟨a0, a1⟩ := ih (x - 1)
    obtain ⟨b0, b1⟩ := ih (x + 1)
    constructor <;> nlinarith

-- the discounted series converges
private lemma summable_walk (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x : ℤ) :
    Summable fun t : ℕ => γ ^ t * walkLaw p t x :=
  Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hγ0 t) (walkLaw_mem hp0 hp1 t x).1)
    (fun t => mul_le_of_le_one_right (pow_nonneg hγ0 t) (walkLaw_mem hp0 hp1 t x).2)
    (summable_geometric_of_lt_one hγ0 hγ1)

-- the discounted sum is between `0` and `1 / (1 - γ)`
private lemma tsum_walk_mem (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x : ℤ) :
    0 ≤ ∑' t : ℕ, γ ^ t * walkLaw p t x ∧ ∑' t : ℕ, γ ^ t * walkLaw p t x ≤ (1 - γ)⁻¹ := by
  refine ⟨tsum_nonneg fun t => mul_nonneg (pow_nonneg hγ0 t) (walkLaw_mem hp0 hp1 t x).1, ?_⟩
  rw [← tsum_geometric_of_lt_one hγ0 hγ1]
  exact (summable_walk hp0 hp1 hγ0 hγ1 x).tsum_le_tsum
    (fun t => mul_le_of_le_one_right (pow_nonneg hγ0 t) (walkLaw_mem hp0 hp1 t x).2)
    (summable_geometric_of_lt_one hγ0 hγ1)

-- the discounted sum solves the first-step equation
private lemma tsum_walk_eq (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x : ℤ) :
    ∑' t : ℕ, γ ^ t * walkLaw p t x = (if x = 0 then 1 else 0) +
      γ * (p * ∑' t : ℕ, γ ^ t * walkLaw p t (x - 1) +
        (1 - p) * ∑' t : ℕ, γ ^ t * walkLaw p t (x + 1)) := by
  rw [(summable_walk hp0 hp1 hγ0 hγ1 x).tsum_eq_zero_add]
  have hs1 := summable_walk hp0 hp1 hγ0 hγ1 (x - 1)
  have hs2 := summable_walk hp0 hp1 hγ0 hγ1 (x + 1)
  have : ∀ t : ℕ, γ ^ (t + 1) * walkLaw p (t + 1) x =
      γ * (p * (γ ^ t * walkLaw p t (x - 1)) + (1 - p) * (γ ^ t * walkLaw p t (x + 1))) := by
    intro t
    simp only [walkLaw]
    ring
  rw [tsum_congr this, pow_zero, one_mul, show walkLaw p 0 x = if x = 0 then 1 else 0 from rfl,
    tsum_mul_left, (hs1.mul_left p).tsum_add (hs2.mul_left (1 - p)), tsum_mul_left,
    tsum_mul_left]

-- a bounded solution of the homogeneous first-step equation vanishes
private lemma eq_zero_of_bounded (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {h : ℤ → ℝ} {B : ℝ} (hB : ∀ x, |h x| ≤ B)
    (hh : ∀ x, h x = γ * (p * h (x - 1) + (1 - p) * h (x + 1))) (x : ℤ) : h x = 0 := by
  have key : ∀ n : ℕ, ∀ x, |h x| ≤ γ ^ n * B := by
    intro n
    induction n with
    | zero => simpa using hB
    | succ n ih =>
      intro x
      rw [hh x]
      have h1 := ih (x - 1)
      have h2 := ih (x + 1)
      calc |γ * (p * h (x - 1) + (1 - p) * h (x + 1))|
          ≤ γ * (p * |h (x - 1)| + (1 - p) * |h (x + 1)|) := by
            rw [abs_mul, abs_of_nonneg hγ0]
            refine mul_le_mul_of_nonneg_left ?_ hγ0
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
        _ ≤ γ * (p * (γ ^ n * B) + (1 - p) * (γ ^ n * B)) := by
            refine mul_le_mul_of_nonneg_left ?_ hγ0
            have := mul_le_mul_of_nonneg_left h1 hp0
            have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - p)
            linarith
        _ = γ ^ (n + 1) * B := by ring
  have hlim : Tendsto (fun n : ℕ => γ ^ n * B) atTop (𝓝 (0 * B)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const B
  rw [zero_mul] at hlim
  have := ge_of_tendsto' hlim fun n => key n x
  exact abs_nonpos_iff.1 this

-- the root `D` is positive and at most `1`
private lemma root_facts (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {D : ℝ}
    (hD : D = √(1 - 4 * γ ^ 2 * p * (1 - p))) :
    0 < D ∧ D ^ 2 = 1 - 4 * γ ^ 2 * p * (1 - p) ∧ D ≤ 1 := by
  have h4 : 4 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  have hγ2 : γ ^ 2 < 1 := by nlinarith
  have hpos : 0 < 1 - 4 * γ ^ 2 * p * (1 - p) := by
    have : 4 * γ ^ 2 * p * (1 - p) ≤ γ ^ 2 := by nlinarith [sq_nonneg γ]
    linarith
  have hnn : 0 ≤ 4 * γ ^ 2 * p * (1 - p) := by
    have := mul_nonneg hp0 (by linarith : 0 ≤ 1 - p)
    have := sq_nonneg γ
    positivity
  subst hD
  exact ⟨Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le, Real.sqrt_le_one.2 (by linarith)⟩

-- the ratio `2 γ p / (1 + D)` is below `1`, and so is `2 γ (1 - p) / (1 + D)`
private lemma ratio_lt_one (hγ1 : γ < 1) {D : ℝ}
    (hD0 : 0 < D) (hD2 : D ^ 2 = 1 - 4 * γ ^ 2 * p * (1 - p)) :
    2 * γ * p / (1 + D) < 1 := by
  rw [div_lt_one (by linarith)]
  by_contra h
  push Not at h
  have h1 : 0 ≤ 2 * γ * p - 1 - D := by linarith
  have h2 : D ^ 2 ≤ (2 * γ * p - 1) ^ 2 := by nlinarith
  have h3 : 0 < γ * p := by nlinarith
  nlinarith

-- the candidate for the discounted sum
private noncomputable def cand (p γ D : ℝ) (x : ℤ) : ℝ :=
  (if 0 ≤ x then (2 * γ * p / (1 + D)) ^ x.natAbs else (2 * γ * (1 - p) / (1 + D)) ^ x.natAbs) / D

private lemma cand_nat (p γ D : ℝ) (n : ℕ) : cand p γ D n = (2 * γ * p / (1 + D)) ^ n / D := by
  simp [cand]

private lemma cand_neg (p γ D : ℝ) (n : ℕ) :
    cand p γ D (-(n : ℤ)) = (2 * γ * (1 - p) / (1 + D)) ^ n / D := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cand]
  · simp [cand, hn.ne']

-- the candidate solves the first-step equation
private lemma cand_eq (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {D : ℝ}
    (hD : D = √(1 - 4 * γ ^ 2 * p * (1 - p))) (x : ℤ) :
    cand p γ D x = (if x = 0 then 1 else 0) +
      γ * (p * cand p γ D (x - 1) + (1 - p) * cand p γ D (x + 1)) := by
  obtain ⟨hD0, hD2, -⟩ := root_facts hp0 hp1 hγ0 hγ1 hD
  have h1D : 0 < 1 + D := by linarith
  have hDne : D ≠ 0 := hD0.ne'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 * γ * p / (1 + D) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 2 * γ * (1 - p) / (1 + D) := ⟨_, rfl⟩
  have hr2 : r = γ * (p + (1 - p) * r ^ 2) := by
    rw [hr]
    field_simp
    linear_combination (-(γ * p)) * hD2
  have hl2 : l = γ * (p * l ^ 2 + (1 - p)) := by
    rw [hl]
    field_simp
    linear_combination (-(γ * (1 - p))) * hD2
  have h0 : γ * (p * l + (1 - p) * r) = 1 - D := by
    rw [hl, hr]
    field_simp
    linear_combination hD2
  rcases Int.eq_nat_or_neg x with ⟨n, rfl | rfl⟩
  · rcases n with _ | n
    · -- the start
      have e1 : ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
      have e2 : ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := by norm_num
      rw [e1, e2, cand_neg, cand_nat, cand_nat, ← hr, ← hl]
      simp only [Nat.cast_zero, ↓reduceIte, pow_zero, pow_one]
      field_simp
      linear_combination (-1 : ℝ) * h0
    · -- to the right of the start
      have e1 : ((n + 1 : ℕ) : ℤ) - 1 = ((n : ℕ) : ℤ) := by push_cast; ring
      have e2 : ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [e1, e2, cand_nat, cand_nat, cand_nat, ← hr, ite_eq_right_iff.2 (fun h => absurd h hne),
        zero_add]
      field_simp
      linear_combination r ^ n * hr2
  · rcases n with _ | n
    · -- the start, written as `-0`
      have e1 : -((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
      have e2 : -((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := by norm_num
      rw [e1, e2, cand_neg, cand_neg, cand_nat, ← hr, ← hl]
      simp only [Nat.cast_zero, neg_zero, ↓reduceIte, pow_zero, pow_one]
      field_simp
      linear_combination (-1 : ℝ) * h0
    · -- to the left of the start
      have e1 : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by push_cast; ring
      have e2 : -((n + 1 : ℕ) : ℤ) + 1 = -((n : ℕ) : ℤ) := by push_cast; ring
      have hne : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [e1, e2, cand_neg, cand_neg, cand_neg, ← hl, ite_eq_right_iff.2 (fun h => absurd h hne),
        zero_add]
      field_simp
      linear_combination l ^ n * hl2

-- the candidate lies in `[0, 1 / D]`, below `1 / D` away from the start
private lemma cand_bounds (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {D : ℝ}
    (hD : D = √(1 - 4 * γ ^ 2 * p * (1 - p))) (x : ℤ) :
    0 ≤ cand p γ D x ∧ cand p γ D x ≤ D⁻¹ ∧ (x ≠ 0 → cand p γ D x < D⁻¹) := by
  obtain ⟨hD0, hD2, -⟩ := root_facts hp0 hp1 hγ0 hγ1 hD
  have h1D : 0 < 1 + D := by linarith
  have hr0 : 0 ≤ 2 * γ * p / (1 + D) := by positivity
  have hl0 : 0 ≤ 2 * γ * (1 - p) / (1 + D) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) h1D.le
  have hr1 := ratio_lt_one hγ1 hD0 hD2
  have hl1 := ratio_lt_one (p := 1 - p) hγ1 hD0 (by rw [hD2]; ring)
  -- every power of a ratio in `[0, 1)` lies in `[0, 1]`, below `1` when the exponent is positive
  have key : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∀ k : ℕ, 0 ≤ ρ ^ k / D ∧ ρ ^ k / D ≤ D⁻¹ ∧
      (k ≠ 0 → ρ ^ k / D < D⁻¹) := by
    intro ρ h0 h1 k
    refine ⟨div_nonneg (pow_nonneg h0 k) hD0.le, ?_, fun hk => ?_⟩
    · rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.2 hD0.le) (pow_le_one₀ h0 h1.le)
    · rw [div_eq_mul_inv]
      exact mul_lt_of_lt_one_left (inv_pos.2 hD0) (pow_lt_one₀ h0 h1 hk)
  rcases Int.eq_nat_or_neg x with ⟨n, rfl | rfl⟩
  · rw [cand_nat]
    obtain ⟨a, b, c⟩ := key _ hr0 hr1 n
    exact ⟨a, b, fun hx => c (by omega)⟩
  · rw [cand_neg]
    obtain ⟨a, b, c⟩ := key _ hl0 hl1 n
    exact ⟨a, b, fun hx => c (by omega)⟩

-- the discounted visits are `1 - γ` times the candidate
private lemma discountedVisits_eq_cand (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {D : ℝ} (hD : D = √(1 - 4 * γ ^ 2 * p * (1 - p))) (x : ℤ) :
    discountedVisits p γ x = (1 - γ) * cand p γ D x := by
  have hz := eq_zero_of_bounded hp0 hp1 hγ0 hγ1
    (h := fun y => ∑' t : ℕ, γ ^ t * walkLaw p t y - cand p γ D y) (B := (1 - γ)⁻¹ + D⁻¹)
    (fun y => by
      obtain ⟨a0, a1⟩ := tsum_walk_mem hp0 hp1 hγ0 hγ1 y
      obtain ⟨b0, b1, -⟩ := cand_bounds hp0 hp1 hγ0 hγ1 hD y
      rw [abs_le]
      constructor <;> linarith)
    (fun y => by
      rw [tsum_walk_eq hp0 hp1 hγ0 hγ1 y, cand_eq hp0 hp1 hγ0 hγ1 hD y]
      ring) x
  rw [discountedVisits, sub_eq_zero.1 hz]

/-- **For $0 \le p \le 1$ and $0 \le \gamma < 1$, the discounted visits of the random walk on the
integers that moves up with probability $p$ and down with probability $1 - p$ are geometric on each
side of the start.** Let a walk start at $0$ and move up by $1$ with probability $p$ and down by $1$
with probability $1 - p$ at every step, $0 \le p \le 1$, and let $0 \le \gamma < 1$ and
$D = \sqrt{1 - 4 \gamma^2 p (1 - p)}$. Its discounted visits
$d(x) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr(S_t = x)$ are
$$d(x) = \frac{1 - \gamma}{D} \Big(\frac{2 \gamma p}{1 + D}\Big)^{x} \text{ for } x \ge 0,
\qquad d(x) = \frac{1 - \gamma}{D} \Big(\frac{2 \gamma (1 - p)}{1 + D}\Big)^{-x}
\text{ for } x < 0.$$

Source: in substance, the product of the generating functions, at $\gamma$, of the first visits to
$x$ and of the returns to the start, both in W. Feller, *An Introduction to Probability Theory and
Its Applications*, Vol. I, 3rd ed., Wiley (1968), Chapter XI. Derived here: this form with the
factor $1 - \gamma$, and its proof from the first-step equation. -/
theorem discountedVisits_eq (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {D : ℝ}
    (hD : D = √(1 - 4 * γ ^ 2 * p * (1 - p))) (x : ℤ) :
    discountedVisits p γ x = (1 - γ) / D *
      if 0 ≤ x then (2 * γ * p / (1 + D)) ^ x.natAbs
      else (2 * γ * (1 - p) / (1 + D)) ^ x.natAbs := by
  rw [discountedVisits_eq_cand hp0 hp1 hγ0 hγ1 hD, cand]
  ring

/-- **For $0 \le p \le 1$ and $0 \le \gamma < 1$, the start is the most visited state, in discounted
time, of the random walk on the integers that moves up with probability $p$ and down with
probability $1 - p$.** For a walk on the integers that moves up by $1$ with probability $p$ and down
by $1$ with probability $1 - p$, $0 \le p \le 1$, and for $0 \le \gamma < 1$, the discounted visits
of every state $x \ne 0$ are smaller than those of the start: $d(x) < d(0)$.

Source: derived here. -/
theorem discountedVisits_lt_start (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {x : ℤ} (hx : x ≠ 0) : discountedVisits p γ x < discountedVisits p γ 0 := by
  have hD : √(1 - 4 * γ ^ 2 * p * (1 - p)) = √(1 - 4 * γ ^ 2 * p * (1 - p)) := rfl
  rw [discountedVisits_eq_cand hp0 hp1 hγ0 hγ1 hD.symm, discountedVisits_eq_cand hp0 hp1 hγ0 hγ1
    hD.symm]
  obtain ⟨-, -, hlt⟩ := cand_bounds hp0 hp1 hγ0 hγ1 hD.symm x
  have h0 : cand p γ (√(1 - 4 * γ ^ 2 * p * (1 - p))) 0 = (√(1 - 4 * γ ^ 2 * p * (1 - p)))⁻¹ := by
    simp [cand]
  rw [h0]
  exact mul_lt_mul_of_pos_left (hlt hx) (by linarith)

/-- **For $0 \le p \le 1$ and $0 \le \gamma < 1$, the discounted visits $d$ of the random walk on
the integers that moves up with probability $p$ satisfy $(1 - p)^n d(n) = p^n d(-n)$.** For a walk
on the integers that moves up by $1$ with probability $p$ and down by $1$ with probability $1 - p$,
$0 \le p \le 1$, for $0 \le \gamma < 1$ and every natural number $n$, $(1 - p)^n d(n) = p^n d(-n)$.

Source: derived here. -/
theorem pow_mul_discountedVisits (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (n : ℕ) : (1 - p) ^ n * discountedVisits p γ n = p ^ n * discountedVisits p γ (-n) := by
  have hD : √(1 - 4 * γ ^ 2 * p * (1 - p)) = √(1 - 4 * γ ^ 2 * p * (1 - p)) := rfl
  rw [discountedVisits_eq_cand hp0 hp1 hγ0 hγ1 hD.symm, discountedVisits_eq_cand hp0 hp1 hγ0 hγ1
    hD.symm, cand_nat, cand_neg]
  have : (1 - p) ^ n * (2 * γ * p / (1 + √(1 - 4 * γ ^ 2 * p * (1 - p)))) ^ n =
      p ^ n * (2 * γ * (1 - p) / (1 + √(1 - 4 * γ ^ 2 * p * (1 - p)))) ^ n := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  linear_combination (1 - γ) / √(1 - 4 * γ ^ 2 * p * (1 - p)) * this

/-- **For $0 \le \gamma < 1$, the discounted visits of the fair random walk on the integers are the
two-sided geometric law with ratio $\gamma/(1 + \sqrt{1 - \gamma^2})$.** For the walk that moves up
or down by $1$ with probability $1/2$ each and for $0 \le \gamma < 1$, the ratio
$\alpha = \gamma/(1 + \sqrt{1 - \gamma^2})$ is below $1$ and the discounted visits are
$d(x) = \frac{1 - \alpha}{1 + \alpha} \alpha^{|x|}$, the two-sided geometric law with ratio
$\alpha$, for every integer $x$.

Source: derived here, as the case $p = 1/2$ of the closed form of the discounted visits, read as the
two-sided geometric law. -/
theorem discountedVisits_half (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ENNReal.ofReal (γ / (1 + √(1 - γ ^ 2))) < 1 ∧
    ∀ (h : ENNReal.ofReal (γ / (1 + √(1 - γ ^ 2))) < 1) (x : ℤ),
      discountedVisits (1 / 2) γ x = (Cslib.Crypto.Privacy.twoSidedGeometric _ h x).toReal := by
  have hD : √(1 - γ ^ 2) = √(1 - 4 * γ ^ 2 * (1 / 2) * (1 - 1 / 2)) := by
    congr 1
    ring
  obtain ⟨hD0, hD2, -⟩ := root_facts (p := 1 / 2) (by norm_num) (by norm_num) hγ0 hγ1 hD
  have h1D : 0 < 1 + √(1 - γ ^ 2) := by linarith
  have ha0 : 0 ≤ γ / (1 + √(1 - γ ^ 2)) := div_nonneg hγ0 h1D.le
  have ha1 : γ / (1 + √(1 - γ ^ 2)) < 1 := by
    have := ratio_lt_one (p := 1 / 2) hγ1 hD0 hD2
    rwa [show 2 * γ * (1 / 2) = γ by ring] at this
  refine ⟨ENNReal.ofReal_lt_one.2 ha1, fun h x => ?_⟩
  rw [Cslib.Crypto.Privacy.twoSidedGeometric_apply, discountedVisits_eq (by norm_num) (by norm_num)
    hγ0 hγ1 hD]
  have hle : ENNReal.ofReal (γ / (1 + √(1 - γ ^ 2))) ≤ 1 := h.le
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top,
    ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha0,
    ENNReal.toReal_one, show 2 * γ * (1 / 2 : ℝ) = γ by ring,
    show 2 * γ * (1 - 1 / 2 : ℝ) = γ by ring, ite_self]
  congr 1
  rw [div_eq_div_iff hD0.ne' (by positivity)]
  field_simp
  linear_combination (-1 : ℝ) * hD2

end Cslib.Algorithms.Lean.MarkovDecision.WalkVisits
