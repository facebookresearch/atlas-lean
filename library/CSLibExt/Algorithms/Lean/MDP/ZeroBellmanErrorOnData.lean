/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import Mathlib.Tactic.TFAE

/-!
# Zero Bellman errors on a dataset

A value function is fitted on logged data, and its Bellman error is zero on every state–action pair
of the dataset: $Q(x) = r(x) + \gamma \sum_{x'} K(x, x') Q(x')$ for every pair $x$ of the data,
where $K(x, x')$ is the probability that the policy moves from the pair $x$ to the pair $x'$. Is $Q$
then the value $Q^\pi$ of the policy on the data? The transition laws and rewards of the pairs of
the data are exact here: there is no sampling noise.

* **Free values outside.** For $0 \le \gamma < 1$, for any values outside the data there is exactly
  one function with zero Bellman error on the data that takes them; its error on the data is at most
  $\gamma$ times its largest error outside the data.
* **When the value is determined.** For $0 < \gamma < 1$, zero Bellman errors on the data determine
  the value of a pair exactly when no pair outside the data can be reached from it by a path of
  transitions of positive probability that start at pairs of the data; otherwise every value is
  possible at that pair.

So there are two readings, for $0 < \gamma < 1$. Zero Bellman error on a dataset closed under the
policy, one that contains every pair that follows one of its pairs with positive probability, gives
the exact values on the data. Otherwise some pair of the data can leave the data, and zero Bellman
error allows every value at such a pair, and at every pair of the data from which it can be reached
inside the data.

## Main statements

* `zeroBellmanErrorOn_free_outside`: free values outside the data and the error bound.
* `tfae_zeroBellmanErrorOn`: when zero Bellman errors determine the value of a pair.

## Proof

* **Free values outside.** A function with zero Bellman error on the data and values $g$ outside is
  the value of the chain that follows $K$ on the data and stays put outside it, with reward
  $(1 - \gamma) g$ there; so it exists and is unique. Its difference $d$ with $Q^\pi$ satisfies
  $d(x) = \gamma \sum_{x'} K(x, x') d(x')$ on the data; at a pair where $|d|$ is largest, either the
  pair is in the data and then $d = 0$, or it is outside and bounds $|d|$ on the data by $\gamma$
  times its value.
* **Determined values.** If every pair reachable from $x$ is in the data, the reachable pairs form a
  closed set on which the difference with $Q^\pi$ satisfies $|d| \le \gamma \max |d|$, so it
  vanishes. Otherwise, the function $h$ with zero Bellman error for the reward $0$ on the data and
  the value $1$ outside is nonnegative and positive along every path that leaves the data, and
  $Q^\pi + c\, h$ has zero Bellman error on the data for every real $c$.

## References

* S. Fujimoto, D. Meger, D. Precup, O. Nachum and S. S. Gu, *Why Should I Trust You, Bellman? The
  Bellman Error is a Poor Replacement for Value Error*, ICML 2022 (not read; unverified).
-/

@[expose] public section

open Finset Matrix
open Cslib.Algorithms.Lean.MarkovDecision.Simplex

namespace Cslib.Algorithms.Lean.MarkovDecision.ZeroBellmanErrorOnData

variable {X : Type*} [Fintype X]

-- The function `Q` has zero Bellman error on the set `D` of pairs, for the chain `K`, the reward
-- `r` and the discount `γ`.
@[nolint docBlame]
def ZeroBellmanErrorOn (K : Matrix X X ℝ) (r : X → ℝ) (γ : ℝ) (D : Set X) (Q : X → ℝ) : Prop :=
  ∀ x ∈ D, Q x = r x + γ * ∑ y, K x y * Q y

/-! ### A one-step bound -/

-- If `d x = γ ∑ K x y d y` with `K x ·` a probability vector, `γ ≥ 0`, and `|d y| ≤ m` wherever
-- `K x y > 0`, then `|d x| ≤ γ m`.
private theorem abs_le_of_eq {K : Matrix X X ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) {x : X} (hK0 : ∀ y, 0 ≤ K x y)
    (hK1 : ∑ y, K x y = 1) {d : X → ℝ} (hd : d x = γ * ∑ y, K x y * d y) {m : ℝ}
    (hm : ∀ y, 0 < K x y → |d y| ≤ m) : |d x| ≤ γ * m := by
  have hsum : |∑ y, K x y * d y| ≤ m := by
    calc |∑ y, K x y * d y| ≤ ∑ y, |K x y * d y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, K x y * |d y| := Finset.sum_congr rfl fun y _ ↦ by
          rw [abs_mul, abs_of_nonneg (hK0 y)]
      _ ≤ ∑ y, K x y * m := Finset.sum_le_sum fun y _ ↦ by
          rcases (hK0 y).lt_or_eq with h | h
          · exact mul_le_mul_of_nonneg_left (hm y h) (hK0 y)
          · rw [← h, zero_mul, zero_mul]
      _ = m := by rw [← Finset.sum_mul, hK1, one_mul]
  rw [hd, abs_mul, abs_of_nonneg hγ0]
  exact mul_le_mul_of_nonneg_left hsum hγ0

variable [DecidableEq X]

/-! ### The chain stopped outside the data -/

open Classical in
-- The chain that follows `K` on `D` and stays put outside `D`.
private noncomputable def stopped (K : Matrix X X ℝ) (D : Set X) : Matrix X X ℝ :=
  fun x y ↦ if x ∈ D then K x y else if x = y then 1 else 0

-- The stopped chain is row-stochastic.
private theorem stopped_mem {K : Matrix X X ℝ} (hK : K ∈ rowStochastic ℝ X) (D : Set X) :
    stopped K D ∈ rowStochastic ℝ X := by
  classical
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · unfold stopped
    split_ifs
    · exact nonneg_of_mem_rowStochastic hK
    · exact zero_le_one
    · exact le_rfl
  · unfold stopped
    split_ifs with hx
    · exact sum_row_of_mem_rowStochastic hK x
    · simp

open Classical in
-- The reward of the stopped chain: `r` on `D`, and `(1 - γ) g` outside, so that the value
-- outside `D` is `g`.
private noncomputable def stoppedReward (r : X → ℝ) (γ : ℝ) (D : Set X) (g : X → ℝ) : X → ℝ :=
  fun x ↦ if x ∈ D then r x else (1 - γ) * g x

-- A function solves the Bellman equation of the stopped chain exactly when it has zero Bellman
-- error on `D` and equals `g` outside `D`.
private theorem bellman_stopped_iff (K : Matrix X X ℝ) (r : X → ℝ) {γ : ℝ} (hγ1 : γ < 1)
    (D : Set X) (g Q : X → ℝ) :
    (∀ x, Q x = stoppedReward r γ D g x + γ * ∑ y, stopped K D x y * Q y) ↔
      ZeroBellmanErrorOn K r γ D Q ∧ ∀ x ∉ D, Q x = g x := by
  classical
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have := h x
      simp only [stoppedReward, stopped, hx, ↓reduceIte] at this
      exact this
    · have := h x
      simp only [stoppedReward, stopped, hx, ↓reduceIte] at this
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at this
      have h1 : (1 - γ) * Q x = (1 - γ) * g x := by linarith
      exact mul_left_cancel₀ (by linarith) h1
  · rintro ⟨h1, h2⟩ x
    by_cases hx : x ∈ D
    · simp only [stoppedReward, stopped, hx, ↓reduceIte]
      exact h1 x hx
    · simp only [stoppedReward, stopped, hx, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [h2 x hx]
      ring

-- The difference between a function with zero Bellman error on `D` and the value solves the
-- Bellman equation without reward on `D`.
private theorem sub_mrpValue_eq {K : Matrix X X ℝ} (hK : K ∈ rowStochastic ℝ X) {r : X → ℝ}
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {D : Set X} {Q : X → ℝ}
    (hQ : ZeroBellmanErrorOn K r γ D Q) {x : X} (hx : x ∈ D) :
    Q x - mrpValue K hK hγ0 hγ1 r x =
      γ * ∑ y, K x y * (Q y - mrpValue K hK hγ0 hγ1 r y) := by
  rw [hQ x hx, mrpValue_eq hK hγ0 hγ1 r x]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-! ### The theorems -/

/-- **For any values outside the data there is exactly one function with zero Bellman error on the
data, and its error on the data is at most γ times its largest error outside.** Let $X$ be a finite
set of state–action pairs and $K$ a matrix on $X$ with nonnegative entries and rows of sum $1$:
$K(x, x')$ is the probability that the pair $x$ is followed by the pair $x'$ under a policy, for
example $K(x, (s', a')) = P(s' \mid x)\, \pi(a' \mid s')$. Let $r$ be a reward on $X$, $\gamma$ a
discount with $0 \le \gamma < 1$, and $Q^\pi$ the value of the policy, the unique solution of
$Q^\pi(x) = r(x) + \gamma \sum_{x'} K(x, x') Q^\pi(x')$ for every $x$. Let $D \subseteq X$ be a
dataset of pairs, and say that a function $Q$ on $X$ has zero Bellman error on $D$ if
$Q(x) = r(x) + \gamma \sum_{x'} K(x, x') Q(x')$ for every $x \in D$. Then:

1. for every function $g$ on $X$ there is exactly one function $Q$ with zero Bellman error on $D$
   and $Q = g$ outside $D$;
2. every function $Q$ with zero Bellman error on $D$ satisfies, for every $x \in D$,
   $|Q(x) - Q^\pi(x)| \le \gamma \sup_{y \notin D} |Q(y) - Q^\pi(y)|$, where the supremum is over
   the pairs outside the data and is read as $0$ when there is none.

Source: derived here. Background: S. Fujimoto, D. Meger, D. Precup, O. Nachum and S. S. Gu, *Why
Should I Trust You, Bellman? The Bellman Error is a Poor Replacement for Value Error*, ICML 2022
(not read; unverified). -/
theorem zeroBellmanErrorOn_free_outside {K : Matrix X X ℝ} (hK : K ∈ rowStochastic ℝ X)
    (r : X → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (D : Set X) :
    (∀ g : X → ℝ, ∃! Q : X → ℝ, ZeroBellmanErrorOn K r γ D Q ∧ ∀ x ∉ D, Q x = g x) ∧
    ∀ Q, ZeroBellmanErrorOn K r γ D Q → ∀ x ∈ D,
      |Q x - mrpValue K hK hγ0 hγ1 r x| ≤
        γ * ⨆ y : {y // y ∉ D}, |Q y - mrpValue K hK hγ0 hγ1 r y| := by
  refine ⟨fun g ↦ ?_, fun Q hQ x hx ↦ ?_⟩
  · have hS := stopped_mem hK D
    refine ⟨mrpValue (stopped K D) hS hγ0 hγ1 (stoppedReward r γ D g),
      (bellman_stopped_iff K r hγ1 D g _).1 (mrpValue_eq hS hγ0 hγ1 _), fun Q hQ ↦ ?_⟩
    exact eq_mrpValue hS hγ0 hγ1 ((bellman_stopped_iff K r hγ1 D g Q).2 hQ)
  · set V := mrpValue K hK hγ0 hγ1 r with hV
    set d : X → ℝ := fun y ↦ Q y - V y with hd
    set M := ⨆ y : {y // y ∉ D}, |d y| with hM
    have hM0 : 0 ≤ M := Real.iSup_nonneg fun y ↦ abs_nonneg _
    have hMle : ∀ y, y ∉ D → |d y| ≤ M := fun y hy ↦
      le_ciSup (f := fun y : {y // y ∉ D} ↦ |d y|) (Set.finite_range _).bddAbove ⟨y, hy⟩
    obtain ⟨y₀, -, hy₀⟩ := Finset.exists_max_image univ (fun y ↦ |d y|) ⟨x, mem_univ x⟩
    have hstep : ∀ y ∈ D, |d y| ≤ γ * |d y₀| := fun y hy ↦
      abs_le_of_eq hγ0 (fun z ↦ nonneg_of_mem_rowStochastic hK) (sum_row_of_mem_rowStochastic hK y)
        (sub_mrpValue_eq hK hγ0 hγ1 hQ hy) fun z _ ↦ hy₀ z (mem_univ z)
    by_cases hy₀D : y₀ ∈ D
    · have h1 := hstep y₀ hy₀D
      have h0 : |d y₀| = 0 := by
        have := abs_nonneg (d y₀)
        nlinarith
      have hx0 : |d x| = 0 := le_antisymm (h0 ▸ hy₀ x (mem_univ x)) (abs_nonneg _)
      change |d x| ≤ γ * M
      rw [hx0]
      exact mul_nonneg hγ0 hM0
    · calc |d x| ≤ γ * |d y₀| := hstep x hx
        _ ≤ γ * M := mul_le_mul_of_nonneg_left (hMle y₀ hy₀D) hγ0

/-- **Zero Bellman errors on the data determine the value of a pair exactly when no pair outside
the data can be reached from it; otherwise every value is possible.** Let $X$ be a finite set of
state–action pairs and $K$ a matrix on $X$ with nonnegative entries and rows of sum $1$: $K(x, x')$
is the probability that the pair $x$ is followed by the pair $x'$ under a policy, for instance
$K(x, (s', a')) = P(s' \mid x)\, \pi(a' \mid s')$. Let $r$ be a reward on $X$, $\gamma$ a discount
with $0 < \gamma < 1$, and $Q^\pi$ the value of the policy, the unique solution of
$Q^\pi(x) = r(x) + \gamma \sum_{x'} K(x, x') Q^\pi(x')$ for every $x$. Let $D \subseteq X$ be a
dataset of pairs, and say that a function $Q$ on $X$ has zero Bellman error on $D$ if
$Q(x) = r(x) + \gamma \sum_{x'} K(x, x') Q(x')$ for every $x \in D$. Let $x$ be a pair, in the data
or not. Call a pair $z$ reachable from $x$ through the data if there is a path
$x = x_0, x_1, \dots, x_k = z$, with $k \ge 0$, whose transitions have positive probability and
start at pairs of the data: $K(x_i, x_{i+1}) > 0$ and $x_i \in D$ for every $i < k$. The following
are equivalent:

1. every function with zero Bellman error on $D$ takes the value $Q^\pi(x)$ at $x$;
2. any two functions with zero Bellman error on $D$ agree at $x$;
3. every pair reachable from $x$ through the data is in $D$.

Moreover, if some pair outside $D$ is reachable from $x$ through the data, then for every real
number $c$ some function with zero Bellman error on $D$ takes the value $c$ at $x$.

Source: derived here. Background: S. Fujimoto, D. Meger, D. Precup, O. Nachum and S. S. Gu, *Why
Should I Trust You, Bellman? The Bellman Error is a Poor Replacement for Value Error*, ICML 2022
(not read; unverified). -/
theorem tfae_zeroBellmanErrorOn {K : Matrix X X ℝ} (hK : K ∈ rowStochastic ℝ X) (r : X → ℝ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (D : Set X) (x : X) :
    [∀ Q, ZeroBellmanErrorOn K r γ D Q → Q x = mrpValue K hK hγ0.le hγ1 r x,
      ∀ Q Q', ZeroBellmanErrorOn K r γ D Q → ZeroBellmanErrorOn K r γ D Q' → Q x = Q' x,
      ∀ z, Relation.ReflTransGen (fun y w ↦ y ∈ D ∧ 0 < K y w) x z → z ∈ D].TFAE ∧
    ((∃ z, Relation.ReflTransGen (fun y w ↦ y ∈ D ∧ 0 < K y w) x z ∧ z ∉ D) →
      ∀ c : ℝ, ∃ Q, ZeroBellmanErrorOn K r γ D Q ∧ Q x = c) := by
  classical
  set V := mrpValue K hK hγ0.le hγ1 r with hV
  set step : X → X → Prop := fun y w ↦ y ∈ D ∧ 0 < K y w with hstep
  have hS := stopped_mem hK D
  -- the function with zero Bellman error for the reward `0` on `D` and the value `1` outside `D`
  set h := mrpValue (stopped K D) hS hγ0.le hγ1 (stoppedReward 0 γ D 1) with hh
  have hbell := (bellman_stopped_iff K 0 hγ1 D 1 h).1 (mrpValue_eq hS hγ0.le hγ1 _)
  have hnn : 0 ≤ h := mrpValue_nonneg hS hγ0.le hγ1 fun y ↦ by
    simp only [stoppedReward, Pi.zero_apply, Pi.one_apply, mul_one]
    split_ifs
    · exact le_rfl
    · linarith
  -- `h` is positive wherever a pair outside `D` can be reached
  have hpos : ∀ y z, Relation.ReflTransGen step y z → z ∉ D → 0 < h y := by
    intro y z hyz hz
    induction hyz using Relation.ReflTransGen.head_induction_on with
    | refl => rw [hbell.2 z hz]; exact one_pos
    | head hstep' _ ih =>
      obtain ⟨hyD, hK'⟩ := hstep'
      rw [hbell.1 _ hyD, Pi.zero_apply, zero_add]
      refine mul_pos hγ0 (lt_of_lt_of_le (mul_pos hK' ih) ?_)
      exact Finset.single_le_sum (f := fun u ↦ K _ u * h u)
        (fun u _ ↦ mul_nonneg (nonneg_of_mem_rowStochastic hK) (hnn u)) (mem_univ _)
  -- `V + c h` has zero Bellman error on `D`
  have hshift : ∀ c : ℝ, ZeroBellmanErrorOn K r γ D (fun y ↦ V y + c * h y) := by
    intro c y hy
    have h1 : V y = r y + γ * ∑ i, K y i * V i := mrpValue_eq hK hγ0.le hγ1 r y
    have h2 : h y = γ * ∑ i, K y i * h i := by
      have := hbell.1 y hy
      simpa using this
    have e : ∑ i, K y i * (V i + c * h i) = ∑ i, K y i * V i + c * ∑ i, K y i * h i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [e]
    linear_combination h1 + c * h2
  have hexit : (∃ z, Relation.ReflTransGen step x z ∧ z ∉ D) →
      ∀ c : ℝ, ∃ Q, ZeroBellmanErrorOn K r γ D Q ∧ Q x = c := by
    rintro ⟨z, hxz, hz⟩ c
    have hx := hpos x z hxz hz
    refine ⟨fun y ↦ V y + (c - V x) / h x * h y, hshift _, ?_⟩
    simp only
    field_simp
    ring
  refine ⟨?_, hexit⟩
  tfae_have 1 → 2 := fun h1 Q Q' hQ hQ' ↦ by rw [h1 Q hQ, h1 Q' hQ']
  tfae_have 2 → 3 := by
    intro h2 z hxz
    by_contra hz
    have hx := hpos x z hxz hz
    have := h2 (fun y ↦ V y + 0 * h y) (fun y ↦ V y + 1 * h y) (hshift 0) (hshift 1)
    simp only [zero_mul, add_zero, one_mul] at this
    linarith
  tfae_have 3 → 1 := by
    intro h3 Q hQ
    set d : X → ℝ := fun y ↦ Q y - V y with hd
    set R := univ.filter fun y ↦ Relation.ReflTransGen step x y with hR
    have hxR : x ∈ R := by simp [hR, Relation.ReflTransGen.refl]
    obtain ⟨y₀, hy₀R, hy₀⟩ := Finset.exists_max_image R (fun y ↦ |d y|) ⟨x, hxR⟩
    have hy₀reach : Relation.ReflTransGen step x y₀ := (mem_filter.1 hy₀R).2
    have hy₀D : y₀ ∈ D := h3 y₀ hy₀reach
    have h1 : |d y₀| ≤ γ * |d y₀| :=
      abs_le_of_eq hγ0.le (fun z ↦ nonneg_of_mem_rowStochastic hK)
        (sum_row_of_mem_rowStochastic hK y₀) (sub_mrpValue_eq hK hγ0.le hγ1 hQ hy₀D)
        fun z hz ↦ hy₀ z (mem_filter.2 ⟨mem_univ z, hy₀reach.tail ⟨hy₀D, hz⟩⟩)
    have h0 : |d y₀| = 0 := by
      have := abs_nonneg (d y₀)
      nlinarith
    have hx0 : |d x| = 0 := le_antisymm (h0 ▸ hy₀ x hxR) (abs_nonneg _)
    have : d x = 0 := abs_eq_zero.1 hx0
    simp only [hd] at this
    linarith
  tfae_finish

end Cslib.Algorithms.Lean.MarkovDecision.ZeroBellmanErrorOnData
