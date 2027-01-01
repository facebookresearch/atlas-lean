/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field

/-!
# Finding the first wrong step with checks that are sometimes wrong

A solution of $H$ steps is right up to its first wrong step, or entirely right. Let $n = H + 1$;
the unknown position $s \in \{0, \dots, n - 1\}$ is the index of the first wrong step, $s = H$
meaning that no step is wrong. A check at $k \in \{0, \dots, n\}$ asks whether $s < k$, that is,
whether one of the first $k$ steps is wrong when $k \le H$; at $k = H + 1$ the answer is always yes.
Its reply is right with probability $1 - \varepsilon$ and wrong with probability $\varepsilon$,
independently at each check.

The searcher keeps weights $w(i) \ge 0$ of sum one on the positions, uniform at the start. With
$A_k = \sum_{i < k} w(i)$, it chooses $k$ and $\mu \in [0, 1]$ with
$\mu A_k + (1 - \mu) A_{k+1} = 1/2$ and checks at $k$ with probability $\mu$, at $k + 1$
otherwise. After the reply, the weights of the positions that agree with it are multiplied by
$1 - a$ and the others by $a$, with $a = \sqrt{\varepsilon} / (\sqrt{\varepsilon} +
\sqrt{1 - \varepsilon})$, and the weights are normalized. A check at $0$ or at $n$ has a known
answer; its reply is still wrong with probability $\varepsilon$, which the searcher can produce
with a coin of its own.

Let $\rho = 1/2 + \sqrt{\varepsilon (1 - \varepsilon)}$ and let $U = (1 - w(s)) / w(s)$ be the
odds against the true position, read as $0$ when $w(s) = 0$.

* `checkMean_odds`: for $0 \le \varepsilon \le 1$ and nonnegative weights of sum one with
  $w(s) > 0$, the mean of $U$ after a check at $k$ is
  $(S + 2 \sqrt{\varepsilon (1 - \varepsilon)} (1 - S)) / w(s) - 1$, where $S$ is the weight of
  the positions on the same side of $k$ as $s$.
* `splitMean_odds_le`: for $0 \le \varepsilon \le 1$, nonnegative weights of sum one, every $k$
  and every real $\mu$ with $\mu A_k + (1 - \mu) A_{k+1} = 1/2$, the affine combination
  $\mu\, E_k U + (1 - \mu)\, E_{k+1} U$ of the means of $U$ after a check at $k$ and at $k + 1$ (a
  randomized mean when $0 \le \mu \le 1$) is at most $\rho U$.
* `exists_balanced_rule`: there is a rule that gives, for all nonnegative weights of sum one, a
  $k < n$ and a $\mu \in [0, 1]$ with $\mu A_k + (1 - \mu) A_{k+1} = 1/2$.
* `noisy_search`: for $0 \le \varepsilon \le 1$ and every rule that gives, for all nonnegative
  weights of sum one, a $k$ and a $\mu \in [0, 1]$ with $\mu A_k + (1 - \mu) A_{k+1} = 1/2$,
  starting from uniform weights, the mean of $U$ after $T$ checks and the probability that a
  largest weight after $T$ checks is at a position other than $s$ are at most
  $\rho^T (n - 1)$.
* `noisy_search_checks`: under the same conditions, if $\delta > 0$ and
  $\log((n - 1) / \delta) \le T \log(1 / \rho)$, that probability is at most $\delta$.
* `rate_bounds`: for $0 \le \varepsilon \le 1$, $1/2 \le \rho \le 1$, $\rho < 1$ when
  $\varepsilon \ne 1/2$, and $\rho \le 3/4$ when $\varepsilon \le 1/16$.

So, for $\varepsilon \ne 1/2$ and $H \ge 1$, any number of checks that is at least
$(\log H + \log(1/\delta)) / \log(1/\rho)$ finds the first wrong step with error probability at
most $\delta$.

## Implementation notes

Means and probabilities after $T$ checks are defined by recursion on $T$ over the finitely many
outcomes of a check: its position and its reply. The updates are computed with the factors
$\sqrt{1 - \varepsilon}$ and $\sqrt{\varepsilon}$, which differ from $1 - a$ and $a$ by a common
positive factor. The bound after $T$ checks comes from the bound for one check by induction, and the
error probability from the bound on the mean of $U$, since a largest weight away from $s$ forces
$w(s) \le 1/2$, that is, $U \ge 1$ when $w(s) > 0$, and the weights reached with positive
probability keep $w(s) > 0$.

## References

* M. V. Burnashev and K. Sh. Zigangirov, *An Interval Estimation Problem for Controlled
  Observations*, Problems of Information Transmission 10, 1974 (not read; unverified): a weighted
  bisection with noisy replies, whose error probability decreases geometrically in the number of
  queries with the factor $1/2 + \sqrt{\varepsilon (1 - \varepsilon)}$.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.NoisyStepSearch

open Finset Real

variable {n : ℕ}

/-- **Factor of the update of a weighted search with noisy replies.** For a real number
$\varepsilon$, $a = \sqrt{\varepsilon} / (\sqrt{\varepsilon} + \sqrt{1 - \varepsilon})$, where the
square root of a negative number is read as $0$ and $x / 0$ as $0$.

Source: introduced here. -/
noncomputable def shrink (ε : ℝ) : ℝ := √ε / (√ε + √(1 - ε))

/-- **Weights after a noisy reply.** Let $n \in \mathbb{N}$, $\varepsilon$ a real number and $a =
\sqrt{\varepsilon} / (\sqrt{\varepsilon} + \sqrt{1 - \varepsilon})$, and let $w$ be weights on the
positions $\{0, \dots, n - 1\}$. After the reply $r \in \{\text{yes}, \text{no}\}$ to the check at
$k \in \mathbb{N}$ (is the position less than $k$?), the new weight of a position $q$ is $w(q)$
times $1 - a$ if the answer for $q$, whether $q < k$, agrees with $r$, and times $a$ otherwise,
divided by the sum of these products over all the positions, where $x / 0$ is read as $0$.

Source: introduced here. -/
noncomputable def update (ε : ℝ) (w : Fin n → ℝ) (k : ℕ) (r : Bool) : Fin n → ℝ :=
  fun q => w q * (if decide (q.val < k) = r then 1 - shrink ε else shrink ε) /
    ∑ j, w j * (if decide (j.val < k) = r then 1 - shrink ε else shrink ε)

/-- **Mean of a function of the weights after one noisy check.** Let $n \in \mathbb{N}$,
$\varepsilon$ a real number and $a = \sqrt{\varepsilon} / (\sqrt{\varepsilon} + \sqrt{1 -
\varepsilon})$, and let $w$ be weights on the positions $\{0, \dots, n - 1\}$. After the reply to
the check at $k \in \mathbb{N}$ (is the position less than $k$?), the weights of the positions whose
answer agrees with the reply are multiplied by $1 - a$, the others by $a$, and all are divided by
their new sum. For a position $s$, a check at $k$ and a real function $g$ of the weights, the mean
after the check is $(1 - \varepsilon)\, g(w_{\text{right}}) + \varepsilon\, g(w_{\text{wrong}})$,
where $w_{\text{right}}$ and $w_{\text{wrong}}$ are the weights after the right and the wrong reply
about $s$.

Source: introduced here. -/
noncomputable def checkMean (ε : ℝ) (s : Fin n) (k : ℕ) (g : (Fin n → ℝ) → ℝ)
    (w : Fin n → ℝ) : ℝ :=
  (1 - ε) * g (update ε w k (decide (s.val < k))) + ε * g (update ε w k (!decide (s.val < k)))

/-- **Mean after a check randomized between two neighbours.** Let $n \in \mathbb{N}$, $\varepsilon$
a real number and $a = \sqrt{\varepsilon} / (\sqrt{\varepsilon} + \sqrt{1 - \varepsilon})$, and let
$w$ be weights on the positions $\{0, \dots, n - 1\}$. After the reply to the check at $k \in
\mathbb{N}$ (is the position less than $k$?), the weights of the positions whose answer agrees with
the reply are multiplied by $1 - a$, the others by $a$, and all are divided by their new sum. For a
position $s$, a check at $k$, a real number $\mu$ and a real function $g$ of the weights, the value
is $\mu$ times the mean of $g$ after the check at $k$ plus $1 - \mu$ times the mean of $g$ after the
check at $k + 1$, each mean being $(1 - \varepsilon)\, g(w_{\text{right}}) + \varepsilon\,
g(w_{\text{wrong}})$ with the weights after the right and the wrong reply about $s$.

Source: introduced here. -/
noncomputable def splitMean (ε : ℝ) (s : Fin n) (k : ℕ) (μ : ℝ) (g : (Fin n → ℝ) → ℝ)
    (w : Fin n → ℝ) : ℝ :=
  μ * checkMean ε s k g w + (1 - μ) * checkMean ε s (k + 1) g w

/-- **Mean of a function of the weights after several checks of a rule.** Let $n \in \mathbb{N}$,
$\varepsilon$ a real number and $a = \sqrt{\varepsilon} / (\sqrt{\varepsilon} + \sqrt{1 -
\varepsilon})$, and let $w$ be weights on the positions $\{0, \dots, n - 1\}$. After the reply to
the check at $k \in \mathbb{N}$ (is the position less than $k$?), the weights of the positions whose
answer agrees with the reply are multiplied by $1 - a$, the others by $a$, and all are divided by
their new sum. Let $s$ be a position and $K$ and $M$ maps from weights to $\mathbb{N}$ and to
$\mathbb{R}$. The mean of a real function $g$ after $0$ checks is $g(w)$, and after $T + 1$ checks
it is $M(w)\, E_{K(w)} h(w) + (1 - M(w))\, E_{K(w) + 1} h(w)$, where $h$ is the mean of $g$ after
$T$ checks and $E_k h(w) = (1 - \varepsilon)\, h(w_{\text{right}}) + \varepsilon\,
h(w_{\text{wrong}})$, with the weights after the right and the wrong reply about $s$ to the check at
$k$.

Source: introduced here. -/
noncomputable def meanAfter (ε : ℝ) (s : Fin n) (K : (Fin n → ℝ) → ℕ) (M : (Fin n → ℝ) → ℝ) :
    ℕ → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | 0, g, w => g w
  | T + 1, g, w => splitMean ε s (K w) (M w) (meanAfter ε s K M T g) w

/-- **Weight of the positions before a check.** For $n \in \mathbb{N}$, weights $w$ on the positions
$\{0, \dots, n - 1\}$ and $k \in \mathbb{N}$, $A_k(w) = \sum_{q < k} w(q)$.

Source: introduced here as notation. -/
def partialMass (w : Fin n → ℝ) (k : ℕ) : ℝ := ∑ q ∈ univ.filter (fun q : Fin n => q.val < k), w q

/-- **Odds against a position.** For $n \in \mathbb{N}$, weights $w$ on the positions $\{0, \dots,
n - 1\}$ and a position $s$, $U_s(w) = (1 - w(s)) / w(s)$, read as $0$ when $w(s) = 0$.

Source: introduced here as notation. -/
noncomputable def odds (s : Fin n) (w : Fin n → ℝ) : ℝ := (1 - w s) / w s

/-! ### The square roots -/

-- `√ε + √(1 - ε) > 0` for `0 ≤ ε`.
private lemma sqrt_add_pos {ε : ℝ} (hε0 : 0 ≤ ε) : 0 < √ε + √(1 - ε) := by
  rcases hε0.lt_or_eq with h | h
  · have := sqrt_pos.2 h
    positivity
  · rw [← h]
    simp

-- `2 √ε √(1 - ε) ≤ 1`.
private lemma two_mul_sqrt_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    2 * (√ε * √(1 - ε)) ≤ 1 := by
  nlinarith [sq_nonneg (√ε - √(1 - ε)), sq_sqrt hε0, sq_sqrt (show 0 ≤ 1 - ε by linarith)]

-- The update with the factors `√(1 - ε)` and `√ε`, which differ from `1 - a` and `a` by a common
-- positive factor.
private lemma update_eq {ε : ℝ} (hε0 : 0 ≤ ε) (w : Fin n → ℝ) (k : ℕ) (r : Bool) (q : Fin n) :
    update ε w k r q = w q * (if decide (q.val < k) = r then √(1 - ε) else √ε) /
      ∑ j, w j * (if decide (j.val < k) = r then √(1 - ε) else √ε) := by
  have hpos := sqrt_add_pos hε0
  have h1 : 1 - shrink ε = √(1 - ε) / (√ε + √(1 - ε)) := by
    unfold shrink
    field_simp
    ring
  have hfac : ∀ j : Fin n, (if decide (j.val < k) = r then 1 - shrink ε else shrink ε) =
      (if decide (j.val < k) = r then √(1 - ε) else √ε) / (√ε + √(1 - ε)) := fun j => by
    split_ifs
    · exact h1
    · rfl
  simp only [update, hfac, ← mul_div_assoc, ← sum_div]
  rw [div_div_div_cancel_right₀ hpos.ne']

/-! ### One check -/

-- The odds after a reply, times the square of the factor at `s`: with `f` the factors `√(1 - ε)`
-- and `√ε` and `Z = ∑ w f`, it is `f(s) Z / w(s) - f(s)²`.
private lemma sq_mul_odds_update {ε : ℝ} (hε0 : 0 ≤ ε) {w : Fin n → ℝ} (hw0 : ∀ q, 0 ≤ w q)
    {s : Fin n} (hs : 0 < w s) (k : ℕ) (r : Bool) {F : ℝ}
    (hF : (if decide (s.val < k) = r then √(1 - ε) else √ε) = F) :
    F ^ 2 * odds s (update ε w k r) =
      F * (∑ j, w j * (if decide (j.val < k) = r then √(1 - ε) else √ε)) / w s - F ^ 2 := by
  have hf0 : ∀ j : Fin n, 0 ≤ (if decide (j.val < k) = r then √(1 - ε) else √ε) := fun j => by
    split_ifs
    · exact sqrt_nonneg _
    · exact sqrt_nonneg _
  have hF0 : 0 ≤ F := hF ▸ hf0 s
  rcases hF0.lt_or_eq with hFp | hFz
  · set Z := ∑ j, w j * (if decide (j.val < k) = r then √(1 - ε) else √ε) with hZ
    have hle : w s * F ≤ Z := by
      rw [← hF]
      exact single_le_sum (f := fun j => w j * (if decide (j.val < k) = r then √(1 - ε) else √ε))
        (fun j _ => mul_nonneg (hw0 j) (hf0 j)) (mem_univ s)
    have hZpos : 0 < Z := lt_of_lt_of_le (mul_pos hs hFp) hle
    have hu : update ε w k r s = w s * F / Z := by
      rw [update_eq hε0, hF]
    rw [odds, hu]
    field_simp
  · rw [← hFz]
    simp

-- `∑ w q (if q < k then x else y) = x A + y (1 - A)`, with `A` the weight before `k`.
private lemma sum_mul_ite_lt {w : Fin n → ℝ} (hw1 : ∑ q, w q = 1) (k : ℕ) (x y : ℝ) :
    ∑ q, w q * (if q.val < k then x else y) = x * partialMass w k + y * (1 - partialMass w k) := by
  have h := sum_filter_add_sum_filter_not univ (fun q : Fin n => q.val < k)
    (fun q => w q * (if q.val < k then x else y))
  have h2 := sum_filter_add_sum_filter_not univ (fun q : Fin n => q.val < k) w
  rw [hw1] at h2
  have e1 : ∑ q ∈ univ.filter (fun q : Fin n => q.val < k), w q * (if q.val < k then x else y) =
      x * ∑ q ∈ univ.filter (fun q : Fin n => q.val < k), w q := by
    rw [mul_sum]
    exact sum_congr rfl fun q hi => by simp only [(mem_filter.1 hi).2, ↓reduceIte]; ring
  have e2 : ∑ q ∈ univ.filter (fun q : Fin n => ¬ q.val < k), w q * (if q.val < k then x else y) =
      y * ∑ q ∈ univ.filter (fun q : Fin n => ¬ q.val < k), w q := by
    rw [mul_sum]
    exact sum_congr rfl fun q hi => by simp only [(mem_filter.1 hi).2, ↓reduceIte]; ring
  rw [← h, e1, e2, partialMass]
  rw [show ∑ q ∈ univ.filter (fun q : Fin n => ¬ q.val < k), w q =
    1 - ∑ q ∈ univ.filter (fun q : Fin n => q.val < k), w q by linarith]

/-- **The mean odds after one check.** Let $n \in \mathbb{N}$, let $0 \le \varepsilon \le 1$ and
$a = \sqrt{\varepsilon} / (\sqrt{\varepsilon} + \sqrt{1 - \varepsilon})$. For weights
$w : \{0, \dots, n - 1\} \to \mathbb{R}$ let $A_k(w) = \sum_{i < k} w(i)$. After the reply
$r \in \{\text{yes}, \text{no}\}$ to the check at $k \in \mathbb{N}$ (is the position less than
$k$?), the weights of the positions $i$ whose answer ($i < k$ or not) agrees with $r$ are
multiplied by $1 - a$, the others by $a$, and all are divided by their new sum. For a position
$s$ the odds are $U_s(w) = (1 - w(s)) / w(s)$, read as $0$ when $w(s) = 0$, and the mean of a
function $g$ of the weights after the check at $k$ is
$E_k g(w) = (1 - \varepsilon)\, g(w_{\text{right}}) + \varepsilon\, g(w_{\text{wrong}})$, where
$w_{\text{right}}$ and $w_{\text{wrong}}$ are the weights after the right and the wrong reply
about $s$. Let $w$ be nonnegative with sum one,
$s$ a position with $w(s) > 0$ and $k \in \mathbb{N}$. Then
$$E_k U_s(w) = \frac{S + 2 \sqrt{\varepsilon (1 - \varepsilon)}\,(1 - S)}{w(s)} - 1,$$
where $S = A_k(w)$ if $s < k$ and $S = 1 - A_k(w)$ otherwise.

Source: derived here. A weighted bisection with noisy replies, whose error probability decreases
geometrically in the number of queries with the factor $1/2 + \sqrt{\varepsilon (1 - \varepsilon)}$
for replies wrong with probability $\varepsilon$, is the subject of M. V. Burnashev and K. Sh.
Zigangirov, *An Interval Estimation Problem for Controlled Observations*, Problems of Information
Transmission 10, 1974 (not read; unverified). -/
theorem checkMean_odds {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {w : Fin n → ℝ} (hw0 : ∀ q, 0 ≤ w q)
    (hw1 : ∑ q, w q = 1) {s : Fin n} (hs : 0 < w s) (k : ℕ) :
    checkMean ε s k (odds s) w =
      (if s.val < k then partialMass w k + 2 * √(ε * (1 - ε)) * (1 - partialMass w k)
        else 1 - partialMass w k + 2 * √(ε * (1 - ε)) * partialMass w k) / w s - 1 := by
  have hu2 : √ε ^ 2 = ε := sq_sqrt hε0
  have hv2 : √(1 - ε) ^ 2 = 1 - ε := sq_sqrt (by linarith)
  have huv : √(ε * (1 - ε)) = √ε * √(1 - ε) := sqrt_mul hε0 _
  have hb1 := sq_mul_odds_update hε0 hw0 hs k (decide (s.val < k)) (F := √(1 - ε))
    (by simp only [↓reduceIte])
  have hb2 := sq_mul_odds_update hε0 hw0 hs k (!decide (s.val < k)) (F := √ε)
    (by cases decide (s.val < k) <;> simp)
  rw [hv2] at hb1
  rw [hu2] at hb2
  rw [checkMean, hb1, hb2, huv]
  set A := partialMass w k
  by_cases hsk : s.val < k
  · simp only [hsk, decide_true, Bool.not_true, ↓reduceIte] at hb1 hb2 ⊢
    have e1 : ∑ j : Fin n, w j * (if decide (j.val < k) = true then √(1 - ε) else √ε) =
        √(1 - ε) * A + √ε * (1 - A) := by
      simp only [decide_eq_true_eq]
      exact sum_mul_ite_lt hw1 k _ _
    have e2 : ∑ j : Fin n, w j * (if decide (j.val < k) = false then √(1 - ε) else √ε) =
        √ε * A + √(1 - ε) * (1 - A) := by
      simp only [decide_eq_false_iff_not, ite_not]
      exact sum_mul_ite_lt hw1 k _ _
    rw [e1, e2]
    field_simp
    linear_combination A * hv2 + A * hu2
  · simp only [hsk, decide_false, Bool.not_false, ↓reduceIte] at hb1 hb2 ⊢
    have e1 : ∑ j : Fin n, w j * (if decide (j.val < k) = false then √(1 - ε) else √ε) =
        √ε * A + √(1 - ε) * (1 - A) := by
      simp only [decide_eq_false_iff_not, ite_not]
      exact sum_mul_ite_lt hw1 k _ _
    have e2 : ∑ j : Fin n, w j * (if decide (j.val < k) = true then √(1 - ε) else √ε) =
        √(1 - ε) * A + √ε * (1 - A) := by
      simp only [decide_eq_true_eq]
      exact sum_mul_ite_lt hw1 k _ _
    rw [e1, e2]
    field_simp
    linear_combination (1 - A) * hv2 + (1 - A) * hu2

-- The weight before `s + 1` is the weight before `s` plus the weight of `s`.
private lemma partialMass_succ (w : Fin n → ℝ) (s : Fin n) :
    partialMass w (s.val + 1) = partialMass w s.val + w s := by
  unfold partialMass
  have h : univ.filter (fun q : Fin n => q.val < s.val + 1) =
      insert s (univ.filter fun q : Fin n => q.val < s.val) := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [h, sum_insert (by simp), add_comm]

-- The odds against a position of weight zero stay zero after a check.
private lemma odds_update_of_eq_zero {ε : ℝ} {w : Fin n → ℝ} {s : Fin n} (hs : w s = 0) (k : ℕ)
    (r : Bool) : odds s (update ε w k r) = 0 := by
  simp [odds, update, hs]

/-- **One balanced randomized check, with replies wrong with probability $\varepsilon$, multiplies
the mean odds against the true position by at most $1/2 + \sqrt{\varepsilon (1 - \varepsilon)}$.**
Let $n \in \mathbb{N}$, let $0 \le \varepsilon \le 1$ and $a = \sqrt{\varepsilon} /
(\sqrt{\varepsilon} + \sqrt{1 - \varepsilon})$. For weights $w : \{0, \dots, n - 1\} \to \mathbb{R}$
let $A_k(w) = \sum_{i < k} w(i)$. After the reply $r \in \{\text{yes}, \text{no}\}$ to the check at
$k \in \mathbb{N}$ (is the position less than $k$?), the weights of the positions $i$ whose answer
($i < k$ or not) agrees with $r$ are multiplied by $1 - a$, the others by $a$, and all are divided
by their new sum. For a position $s$ the odds are $U_s(w) = (1 - w(s)) / w(s)$, read as $0$ when
$w(s) = 0$, and the mean of a function $g$ of the weights after the check at $k$ is $E_k g(w) = (1 -
\varepsilon)\, g(w_{\text{right}}) + \varepsilon\, g(w_{\text{wrong}})$, where $w_{\text{right}}$
and $w_{\text{wrong}}$ are the weights after the right and the wrong reply about $s$. Let $w$ be
nonnegative with sum one, $s$ a position, $k \in \mathbb{N}$ and $\mu \in \mathbb{R}$ with $\mu
A_k(w) + (1 - \mu) A_{k+1}(w) = 1/2$. Then $$\mu\, E_k U_s(w) + (1 - \mu)\, E_{k+1} U_s(w) \le
\left(\tfrac12 + \sqrt{\varepsilon (1 - \varepsilon)}\right) U_s(w).$$

Source: derived here. A weighted bisection with noisy replies, whose error probability decreases
geometrically in the number of queries with the factor $1/2 + \sqrt{\varepsilon (1 - \varepsilon)}$
for replies wrong with probability $\varepsilon$, is the subject of M. V. Burnashev and K. Sh.
Zigangirov, *An Interval Estimation Problem for Controlled Observations*, Problems of Information
Transmission 10, 1974 (not read; unverified). -/
theorem splitMean_odds_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {w : Fin n → ℝ}
    (hw0 : ∀ q, 0 ≤ w q) (hw1 : ∑ q, w q = 1) (s : Fin n) {k : ℕ} {μ : ℝ}
    (hbal : μ * partialMass w k + (1 - μ) * partialMass w (k + 1) = 1 / 2) :
    splitMean ε s k μ (odds s) w ≤ (1 / 2 + √(ε * (1 - ε))) * odds s w := by
  rcases (hw0 s).lt_or_eq with hs | hs
  · have hc1 : 2 * √(ε * (1 - ε)) ≤ 1 := by
      rw [sqrt_mul hε0]
      exact two_mul_sqrt_le hε0 hε1
    have hc0 : 0 ≤ √(ε * (1 - ε)) := sqrt_nonneg _
    have hodds : odds s w = (1 - w s) / w s := rfl
    rw [splitMean, checkMean_odds hε0 hε1 hw0 hw1 hs k, checkMean_odds hε0 hε1 hw0 hw1 hs (k + 1),
      hodds, mul_div_assoc']
    set c := √(ε * (1 - ε))
    set A := partialMass w k
    set B := partialMass w (k + 1)
    set p := w s
    -- It suffices to compare the numerators.
    have key : ∀ N : ℝ, N - p ≤ (1 / 2 + c) * (1 - p) →
        ∀ X Y : ℝ, μ * X + (1 - μ) * Y = N →
          μ * (X / p - 1) + (1 - μ) * (Y / p - 1) ≤ (1 / 2 + c) * (1 - p) / p := by
      intro N hN X Y hXY
      have e : μ * (X / p - 1) + (1 - μ) * (Y / p - 1) = (N - p) / p := by
        rw [← hXY]
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right hN hs.le
    by_cases hlt : s.val < k
    · have hlt' : s.val < k + 1 := by omega
      simp only [hlt, hlt', ↓reduceIte]
      refine key (1 / 2 + c) ?_ _ _ (by linear_combination (1 - 2 * c) * hbal)
      nlinarith [mul_nonneg hs.le (sub_nonneg.2 hc1)]
    · by_cases hgt : s.val < k + 1
      · -- The position is `k`.
        have hk : k = s.val := by omega
        subst hk
        have hB : B = A + p := partialMass_succ w s
        simp only [hlt, hgt, ↓reduceIte]
        have hA : A = 1 / 2 - (1 - μ) * p := by
          rw [hB] at hbal
          linear_combination hbal
        refine key (μ * (1 - A + 2 * c * A) + (1 - μ) * (B + 2 * c * (1 - B))) ?_ _ _ rfl
        rw [hB, hA]
        nlinarith [mul_nonneg (mul_nonneg hs.le (sub_nonneg.2 hc1)) (sq_nonneg (2 * μ - 1))]
      · simp only [hlt, hgt, ↓reduceIte]
        refine key (1 / 2 + c) ?_ _ _ (by linear_combination (2 * c - 1) * hbal)
        nlinarith [mul_nonneg hs.le (sub_nonneg.2 hc1)]
  · have h0 : odds s w = 0 := by simp [odds, ← hs]
    simp only [splitMean, checkMean, odds_update_of_eq_zero hs.symm, h0]
    simp

/-! ### A balanced rule -/

-- For weights of sum one, a position `k < n` and a probability `μ` with
-- `μ A_k + (1 - μ) A_{k+1} = 1/2`.
private lemma exists_balanced_split {w : Fin n → ℝ} (hw0 : ∀ q, 0 ≤ w q) (hw1 : ∑ q, w q = 1) :
    ∃ k < n, ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧
      μ * partialMass w k + (1 - μ) * partialMass w (k + 1) = 1 / 2 := by
  classical
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hw1
    · exact h
  have hmono : ∀ k, partialMass w k ≤ partialMass w (k + 1) := fun k =>
    sum_le_sum_of_subset_of_nonneg
      (fun q hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega)
      (fun q _ _ => hw0 q)
  have hfull : partialMass w n = 1 := by
    rw [← hw1, partialMass]
    congr 1
    ext q
    simp
  have h0 : partialMass w 0 = 0 := by simp [partialMass]
  have hlast : 1 / 2 ≤ partialMass w (n - 1 + 1) := by
    rw [Nat.sub_add_cancel hn, hfull]
    norm_num
  have hex : ∃ j, 1 / 2 ≤ partialMass w (j + 1) := ⟨n - 1, hlast⟩
  have hkspec : 1 / 2 ≤ partialMass w (Nat.find hex + 1) := Nat.find_spec hex
  have hkle : Nat.find hex ≤ n - 1 := Nat.find_min' hex hlast
  have hAk : partialMass w (Nat.find hex) ≤ 1 / 2 := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, h0]
      norm_num
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel h] at this
      linarith [not_le.1 this]
  refine ⟨Nat.find hex, by omega, ?_⟩
  set A := partialMass w (Nat.find hex)
  set B := partialMass w (Nat.find hex + 1)
  rcases (hmono (Nat.find hex)).lt_or_eq with hlt | heq
  · have hne : B - A ≠ 0 := by
      change ¬ (B - A = 0)
      intro h
      linarith
    refine ⟨(B - 1 / 2) / (B - A), div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · rw [div_le_one (by linarith)]
      linarith
    · field_simp
      ring
  · refine ⟨1, zero_le_one, le_rfl, ?_⟩
    change A = B at heq
    linarith

/-- **A balanced rule exists.** For every $n \in \mathbb{N}$ there are maps $K$ and $M$ from
the weight vectors $w : \{0, \dots, n - 1\} \to \mathbb{R}$ to $\mathbb{N}$ and to $\mathbb{R}$
such that, for every nonnegative $w$ with sum one, $K(w) < n$, $0 \le M(w) \le 1$ and
$$M(w)\, A_{K(w)}(w) + (1 - M(w))\, A_{K(w) + 1}(w) = \tfrac12,$$
where $A_k(w) = \sum_{i < k} w(i)$.

Source: derived here. -/
theorem exists_balanced_rule (n : ℕ) : ∃ (K : (Fin n → ℝ) → ℕ) (M : (Fin n → ℝ) → ℝ),
    ∀ w, (∀ q, 0 ≤ w q) → ∑ q, w q = 1 → K w < n ∧ 0 ≤ M w ∧ M w ≤ 1 ∧
      M w * partialMass w (K w) + (1 - M w) * partialMass w (K w + 1) = 1 / 2 := by
  have h : ∀ w : Fin n → ℝ, ∃ k : ℕ, ∃ μ : ℝ, (∀ q, 0 ≤ w q) → ∑ q, w q = 1 →
      k < n ∧ 0 ≤ μ ∧ μ ≤ 1 ∧ μ * partialMass w k + (1 - μ) * partialMass w (k + 1) = 1 / 2 := by
    intro w
    by_cases hw : (∀ q, 0 ≤ w q) ∧ ∑ q, w q = 1
    · obtain ⟨k, hk, μ, h1, h2, h3⟩ := exists_balanced_split hw.1 hw.2
      exact ⟨k, μ, fun _ _ => ⟨hk, h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose K M hKM using h
  exact ⟨K, M, hKM⟩

/-! ### Many checks -/

-- Weights of sum one, nonnegative, with a positive weight on `s`.
private def Good (s : Fin n) (w : Fin n → ℝ) : Prop :=
  (∀ q, 0 ≤ w q) ∧ ∑ q, w q = 1 ∧ 0 < w s

-- After a reply whose factor at `s` is positive, the weights stay good.
private lemma good_update {ε : ℝ} (hε0 : 0 ≤ ε) {s : Fin n} {w : Fin n → ℝ} (hw : Good s w)
    (k : ℕ) (r : Bool) (hF : 0 < (if decide (s.val < k) = r then √(1 - ε) else √ε)) :
    Good s (update ε w k r) := by
  obtain ⟨hw0, -, hs⟩ := hw
  have hf0 : ∀ j : Fin n, 0 ≤ (if decide (j.val < k) = r then √(1 - ε) else √ε) := fun j => by
    split_ifs
    · exact sqrt_nonneg _
    · exact sqrt_nonneg _
  set Z := ∑ j, w j * (if decide (j.val < k) = r then √(1 - ε) else √ε) with hZ
  have hle : w s * (if decide (s.val < k) = r then √(1 - ε) else √ε) ≤ Z :=
    single_le_sum (f := fun j => w j * (if decide (j.val < k) = r then √(1 - ε) else √ε))
      (fun j _ => mul_nonneg (hw0 j) (hf0 j)) (mem_univ s)
  have hZpos : 0 < Z := lt_of_lt_of_le (mul_pos hs hF) hle
  refine ⟨fun q => ?_, ?_, ?_⟩
  · rw [update_eq hε0]
    exact div_nonneg (mul_nonneg (hw0 q) (hf0 q)) hZpos.le
  · simp only [update_eq hε0]
    rw [← sum_div, div_self hZpos.ne']
  · rw [update_eq hε0]
    exact div_pos (mul_pos hs hF) hZpos

-- Comparison of two functions on good weights carries over to the mean after one check.
private lemma checkMean_mono {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {s : Fin n}
    {g h : (Fin n → ℝ) → ℝ} (hgh : ∀ w, Good s w → g w ≤ h w) {w : Fin n → ℝ} (hw : Good s w)
    (k : ℕ) : checkMean ε s k g w ≤ checkMean ε s k h w := by
  unfold checkMean
  have t1 : (1 - ε) * g (update ε w k (decide (s.val < k))) ≤
      (1 - ε) * h (update ε w k (decide (s.val < k))) := by
    rcases (sub_nonneg.2 hε1).lt_or_eq with hε | hε
    · refine mul_le_mul_of_nonneg_left (hgh _ (good_update hε0 hw k _ ?_)) hε.le
      simp only [↓reduceIte]
      exact sqrt_pos.2 hε
    · rw [← hε]
      simp
  have t2 : ε * g (update ε w k (!decide (s.val < k))) ≤
      ε * h (update ε w k (!decide (s.val < k))) := by
    rcases hε0.lt_or_eq with hε | hε
    · refine mul_le_mul_of_nonneg_left (hgh _ (good_update hε0 hw k _ ?_)) hε.le
      have : (decide (s.val < k) = !decide (s.val < k)) = False := by
        cases decide (s.val < k) <;> simp
      simp only [this, ↓reduceIte]
      exact sqrt_pos.2 hε
    · rw [← hε]
      simp
  linarith

-- Comparison on good weights carries over to the mean after `T` checks.
private lemma meanAfter_mono {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {s : Fin n}
    {K : (Fin n → ℝ) → ℕ} {M : (Fin n → ℝ) → ℝ}
    (hM : ∀ w : Fin n → ℝ, Good s w → 0 ≤ M w ∧ M w ≤ 1) {g h : (Fin n → ℝ) → ℝ}
    (hgh : ∀ w, Good s w → g w ≤ h w) (T : ℕ) :
    ∀ w, Good s w → meanAfter ε s K M T g w ≤ meanAfter ε s K M T h w := by
  induction T with
  | zero => exact hgh
  | succ T ih =>
    intro w hw
    obtain ⟨hM0, hM1⟩ := hM w hw
    simp only [meanAfter, splitMean]
    have h1 := checkMean_mono hε0 hε1 ih hw (K w)
    have h2 := checkMean_mono hε0 hε1 ih hw (K w + 1)
    nlinarith

-- The odds after `T` checks have mean at most `ρ^T` times the odds.
private lemma meanAfter_odds_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {s : Fin n}
    {K : (Fin n → ℝ) → ℕ} {M : (Fin n → ℝ) → ℝ} (hKM : ∀ w : Fin n → ℝ, (∀ q, 0 ≤ w q) →
      ∑ q, w q = 1 → 0 ≤ M w ∧ M w ≤ 1 ∧
        M w * partialMass w (K w) + (1 - M w) * partialMass w (K w + 1) = 1 / 2) (T : ℕ) :
    ∀ w, Good s w →
      meanAfter ε s K M T (odds s) w ≤ (1 / 2 + √(ε * (1 - ε))) ^ T * odds s w := by
  have hM : ∀ w : Fin n → ℝ, Good s w → 0 ≤ M w ∧ M w ≤ 1 := fun w hw =>
    ⟨(hKM w hw.1 hw.2.1).1, (hKM w hw.1 hw.2.1).2.1⟩
  have hρ0 : 0 ≤ 1 / 2 + √(ε * (1 - ε)) := by positivity
  induction T with
  | zero => intro w _; simp [meanAfter]
  | succ T ih =>
    intro w hw
    have hstep := meanAfter_mono hε0 hε1 hM (K := K) (g := meanAfter ε s K M T (odds s))
      (h := fun w' => (1 / 2 + √(ε * (1 - ε))) ^ T * odds s w') ih 1 w hw
    simp only [meanAfter] at hstep
    have hlin : splitMean ε s (K w) (M w) (fun w' => (1 / 2 + √(ε * (1 - ε))) ^ T * odds s w') w =
        (1 / 2 + √(ε * (1 - ε))) ^ T * splitMean ε s (K w) (M w) (odds s) w := by
      simp only [splitMean, checkMean]
      ring
    have hone := splitMean_odds_le hε0 hε1 hw.1 hw.2.1 s (hKM w hw.1 hw.2.1).2.2
    simp only [meanAfter]
    calc splitMean ε s (K w) (M w) (meanAfter ε s K M T (odds s)) w
        ≤ (1 / 2 + √(ε * (1 - ε))) ^ T * splitMean ε s (K w) (M w) (odds s) w :=
          hstep.trans hlin.le
      _ ≤ (1 / 2 + √(ε * (1 - ε))) ^ T * ((1 / 2 + √(ε * (1 - ε))) * odds s w) :=
          mul_le_mul_of_nonneg_left hone (pow_nonneg hρ0 T)
      _ = (1 / 2 + √(ε * (1 - ε))) ^ (T + 1) * odds s w := by ring

-- On good weights, a largest weight away from `s` forces odds at least one.
private lemma wrong_le_odds {s : Fin n} {w : Fin n → ℝ} (hw : Good s w) :
    (if ∃ q, q ≠ s ∧ ∀ j, w j ≤ w q then (1 : ℝ) else 0) ≤ odds s w := by
  obtain ⟨hw0, hw1, hs⟩ := hw
  have hs1 : w s ≤ 1 := hw1 ▸ single_le_sum (fun j _ => hw0 j) (mem_univ s)
  split_ifs with h
  · obtain ⟨q, hi, hmax⟩ := h
    have h2 : w s + w q ≤ 1 := hw1 ▸ add_le_sum (fun j _ => hw0 j) (mem_univ s) (mem_univ q) hi.symm
    rw [odds, le_div_iff₀ hs]
    linarith [hmax s]
  · exact div_nonneg (by linarith) hs.le

/-- **After $T$ checks of a balanced weighted search from uniform weights on $n$ positions, with
replies wrong with probability $\varepsilon$, the error probability is at most $\rho^T (n - 1)$,
where $\rho = 1/2 + \sqrt{\varepsilon (1 - \varepsilon)}$.** Let $n \in \mathbb{N}$, let $0 \le
\varepsilon \le 1$ and $a = \sqrt{\varepsilon} / (\sqrt{\varepsilon} + \sqrt{1 - \varepsilon})$. For
weights $w : \{0, \dots, n - 1\} \to \mathbb{R}$ let $A_k(w) = \sum_{i < k} w(i)$. After the reply
$r \in \{\text{yes}, \text{no}\}$ to the check at $k \in \mathbb{N}$ (is the position less than
$k$?), the weights of the positions $i$ whose answer ($i < k$ or not) agrees with $r$ are multiplied
by $1 - a$, the others by $a$, and all are divided by their new sum. For a position $s$ the odds are
$U_s(w) = (1 - w(s)) / w(s)$, read as $0$ when $w(s) = 0$, and the mean of a function $g$ of the
weights after the check at $k$ is $E_k g(w) = (1 - \varepsilon)\, g(w_{\text{right}}) +
\varepsilon\, g(w_{\text{wrong}})$, where $w_{\text{right}}$ and $w_{\text{wrong}}$ are the weights
after the right and the wrong reply about $s$. Let $s$ be a position, and let $K$ and $M$ be maps
from weight vectors to $\mathbb{N}$ and to $\mathbb{R}$ such that $0 \le M(w) \le 1$ and $M(w)
A_{K(w)}(w) + (1 - M(w)) A_{K(w)+1}(w) = 1/2$ for every nonnegative $w$ with sum one. The mean of
$g$ after $0$ checks is $g(w)$, and after $T + 1$ checks it is $M(w)\, E_{K(w)} h(w) + (1 - M(w))\,
E_{K(w)+1} h(w)$, where $h$ is the mean of $g$ after $T$ checks. Let $\rho = 1/2 + \sqrt{\varepsilon
(1 - \varepsilon)}$, let $u$ be the uniform weights $1/n$, and let the error indicator of $w$ be $1$
if a largest weight of $w$ is at a position other than $s$, and $0$ otherwise. Then:

1. the mean of $U_s$ after $T$ checks from $u$ is at most $\rho^T (n - 1)$;
2. the mean of the error indicator after $T$ checks from $u$, the probability that a largest
   weight is not at $s$, is at most $\rho^T (n - 1)$.

Source: bounds of this form, geometric in the number of checks with the factor $1/2 +
\sqrt{\varepsilon (1 - \varepsilon)}$ for replies wrong with probability $\varepsilon$, are known
for a weighted bisection with noisy replies: M. V. Burnashev and K. Sh. Zigangirov, *An Interval
Estimation Problem for Controlled Observations*, Problems of Information Transmission 10, 1974 (not
read; unverified). Derived here: the bound for the first wrong step, with the rule randomized
between two neighbours, and the proof. -/
theorem noisy_search {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {K : (Fin n → ℝ) → ℕ}
    {M : (Fin n → ℝ) → ℝ} (hKM : ∀ w : Fin n → ℝ, (∀ q, 0 ≤ w q) → ∑ q, w q = 1 →
      0 ≤ M w ∧ M w ≤ 1 ∧ M w * partialMass w (K w) + (1 - M w) * partialMass w (K w + 1) = 1 / 2)
    (s : Fin n) (T : ℕ) :
    meanAfter ε s K M T (odds s) (fun _ => 1 / n) ≤ (1 / 2 + √(ε * (1 - ε))) ^ T * (n - 1) ∧
    meanAfter ε s K M T (fun w => if ∃ q, q ≠ s ∧ ∀ j, w j ≤ w q then 1 else 0)
      (fun _ => 1 / n) ≤ (1 / 2 + √(ε * (1 - ε))) ^ T * (n - 1) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos s)
  have hgood : Good s (fun _ => 1 / (n : ℝ)) := by
    refine ⟨fun _ => by positivity, ?_, by positivity⟩
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hodds : odds s (fun _ => 1 / (n : ℝ)) = n - 1 := by
    simp only [odds]
    field_simp
  have hM : ∀ w : Fin n → ℝ, Good s w → 0 ≤ M w ∧ M w ≤ 1 := fun w hw =>
    ⟨(hKM w hw.1 hw.2.1).1, (hKM w hw.1 hw.2.1).2.1⟩
  have h1 := meanAfter_odds_le hε0 hε1 hKM T _ hgood
  rw [hodds] at h1
  refine ⟨h1, le_trans ?_ h1⟩
  exact meanAfter_mono hε0 hε1 hM (fun w hw => wrong_le_odds hw) T _ hgood

/-- **Enough checks for a given error probability.** Let $n \in \mathbb{N}$, let $0 \le \varepsilon
\le 1$ and $a = \sqrt{\varepsilon} / (\sqrt{\varepsilon} + \sqrt{1 - \varepsilon})$. For weights $w
: \{0, \dots, n - 1\} \to \mathbb{R}$ let $A_k(w) = \sum_{i < k} w(i)$. After the reply $r \in
\{\text{yes}, \text{no}\}$ to the check at $k \in \mathbb{N}$ (is the position less than $k$?), the
weights of the positions $i$ whose answer ($i < k$ or not) agrees with $r$ are multiplied by $1 -
a$, the others by $a$, and all are divided by their new sum. For a position $s$ the odds are
$U_s(w) = (1 - w(s)) / w(s)$, read as $0$ when $w(s) = 0$, and the mean of a function $g$ of the
weights after the check at $k$ is $E_k g(w) = (1 - \varepsilon)\, g(w_{\text{right}}) +
\varepsilon\, g(w_{\text{wrong}})$, where $w_{\text{right}}$ and $w_{\text{wrong}}$ are the weights
after the right and the wrong reply about $s$. Fix a position $s$, and let $K$ and $M$ be maps
from weight vectors to $\mathbb{N}$ and to $\mathbb{R}$ such that $0 \le M(w) \le 1$ and $M(w)
A_{K(w)}(w) + (1 - M(w)) A_{K(w)+1}(w) = 1/2$ for every nonnegative $w$ with sum one. The mean of
$g$ after $0$ checks is $g(w)$, and after $T + 1$ checks it is $M(w)\, E_{K(w)} h(w) + (1 - M(w))\,
E_{K(w)+1} h(w)$, where $h$ is the mean of $g$ after $T$ checks. Let $\rho = 1/2 + \sqrt{\varepsilon
(1 - \varepsilon)}$, let $u$ be the uniform weights $1/n$, and let the error indicator of $w$ be $1$
if a largest weight of $w$ is at a position other than $s$, and $0$ otherwise. Let $\delta > 0$ and
$T \in \mathbb{N}$ with $\log((n - 1) / \delta) \le T \log(1 / \rho)$, where $\log 0$ is read as
$0$. Then the mean of the error indicator after $T$ checks from $u$ is at most $\delta$.

Source: derived here, from the preceding bound, of the form known from M. V. Burnashev and K. Sh.
Zigangirov, *An Interval Estimation Problem for Controlled Observations*, Problems of Information
Transmission 10, 1974 (not read; unverified). -/
theorem noisy_search_checks {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {K : (Fin n → ℝ) → ℕ}
    {M : (Fin n → ℝ) → ℝ} (hKM : ∀ w : Fin n → ℝ, (∀ q, 0 ≤ w q) → ∑ q, w q = 1 →
      0 ≤ M w ∧ M w ≤ 1 ∧ M w * partialMass w (K w) + (1 - M w) * partialMass w (K w + 1) = 1 / 2)
    (s : Fin n) {δ : ℝ} (hδ : 0 < δ) {T : ℕ}
    (hT : Real.log ((n - 1) / δ) ≤ T * Real.log (1 / (1 / 2 + √(ε * (1 - ε))))) :
    meanAfter ε s K M T (fun w => if ∃ q, q ≠ s ∧ ∀ j, w j ≤ w q then 1 else 0)
      (fun _ => 1 / n) ≤ δ := by
  refine (noisy_search hε0 hε1 hKM s T).2.trans ?_
  have hρ : 0 < 1 / 2 + √(ε * (1 - ε)) := by positivity
  have hn1 : 1 ≤ n := Fin.pos s
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : (n : ℝ) - 1 = 0 := by
      rw [show n = 1 by omega]
      simp
    rw [this, mul_zero]
    exact hδ.le
  · have hn' : (0 : ℝ) < n - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hpos : 0 < (1 / 2 + √(ε * (1 - ε))) ^ T * (n - 1) := by positivity
    rw [← Real.log_le_log_iff hpos hδ, Real.log_mul (pow_pos hρ T).ne' hn'.ne', Real.log_pow]
    rw [Real.log_div hn'.ne' hδ.ne', Real.log_div one_ne_zero hρ.ne', Real.log_one] at hT
    linarith

/-- **Bounds on the contraction factor.** Let $0 \le \varepsilon \le 1$ and $\rho = 1/2 +
\sqrt{\varepsilon (1 - \varepsilon)}$. Then $1/2 \le \rho \le 1$; $\rho < 1$ if $\varepsilon \ne
1/2$; and $\rho \le 3/4$ if $\varepsilon \le 1/16$.

Source: derived here. -/
theorem rate_bounds {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 / 2 ≤ 1 / 2 + √(ε * (1 - ε)) ∧ 1 / 2 + √(ε * (1 - ε)) ≤ 1 ∧
      (ε ≠ 1 / 2 → 1 / 2 + √(ε * (1 - ε)) < 1) ∧
      (ε ≤ 1 / 16 → 1 / 2 + √(ε * (1 - ε)) ≤ 3 / 4) := by
  have hu2 : √ε ^ 2 = ε := sq_sqrt hε0
  have hv2 : √(1 - ε) ^ 2 = 1 - ε := sq_sqrt (by linarith)
  have huv : √(ε * (1 - ε)) = √ε * √(1 - ε) := sqrt_mul hε0 _
  refine ⟨by linarith [sqrt_nonneg (ε * (1 - ε))], ?_, fun hne => ?_, fun h16 => ?_⟩
  · rw [huv]
    linarith [two_mul_sqrt_le hε0 hε1]
  · rw [huv]
    have hne' : √ε - √(1 - ε) ≠ 0 := by
      intro h
      have : √ε = √(1 - ε) := by linarith
      apply hne
      have h2 : √ε ^ 2 = √(1 - ε) ^ 2 := by rw [this]
      rw [hu2, hv2] at h2
      linarith
    nlinarith [sq_pos_of_ne_zero hne']
  · have h1 : √(ε * (1 - ε)) ≤ √((1 / 4) ^ 2) :=
      sqrt_le_sqrt (by nlinarith)
    rw [sqrt_sq (by norm_num)] at h1
    linarith

end Cslib.MachineLearning.VerifiableRewards.NoisyStepSearch
