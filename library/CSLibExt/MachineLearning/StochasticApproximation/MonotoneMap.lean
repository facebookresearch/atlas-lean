/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.Contraction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# Convergence of asynchronous stochastic approximation for a monotone map

Tsitsiklis (1994), Theorem 2 (p. 189) and its proof (Section 5, pp. 193-195): for the
asynchronous update with nonfuture reads, Assumption 1 (every delayed index `τ i j t` tends to
infinity), Assumption 2 (measurability, and the noise contract `IsCenteredNoise` with the
envelope `A + B * M₁(t) ^ 2`), steps in `[0, 1]`, Assumption 3, and Assumption 4 (`F` monotone,
continuous, with a unique fixed point `xstar`, and `F x - r ≤ F (x - r) ≤ F (x + r) ≤ F x + r`
for every `r > 0`, shifts taken in every coordinate), if the iterates are bounded almost surely,
then they converge to `xstar` almost surely. Boundedness is a hypothesis, as in the source;
Theorem 1 (`ae_bounded_of_growth`) is one way to supply it. The iteration map is continuous, so
no separate measurability premise is needed.

The proof follows the source. From a bound `xstar - r ≤ x(t) ≤ xstar + r`, the averaged
sequences `U (k + 1) = (U k + F (U k)) / 2` and `L (k + 1) = (L k + F (L k)) / 2` are monotone
(Lemma 4) and converge to `xstar` (Lemma 5). Each coordinate stays below the comparison process
started at `U k` plus the restarted noise (Lemma 6), and once the products of `1 - α` are small
and the restarted noise is small, the box `[L k, U k]` shrinks to `[L (k + 1), U (k + 1)]`
(Lemma 7, `order_box_step`).

`exists_isAsyncIteration_bounded_not_tendsto` shows that the square-summability of the steps
cannot be dropped: with steps `1` and fair `±1` noise every other hypothesis holds, the iterates
are bounded, and almost surely they have no limit. This example is not in the source.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16
  (1994), 185-202.
-/

@[expose] public section

open MeasureTheory Filter Topology

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging

open Cslib.MachineLearning.StochasticApproximation.ScaledIterate

open Cslib.MachineLearning.StochasticApproximation.Contraction

namespace Cslib.MachineLearning.StochasticApproximation.MonotoneMap

variable {Ω ι : Type*}

section Order

/-- **Lemma 4, upper sequence** (Tsitsiklis 1994, p. 193, eq. (16)). For a monotone map `F`, if
`U (k + 1) = (U k + F (U k)) / 2` for every `k` and `F (U 0) ≤ U 0`, then
`F (U k) ≤ U (k + 1) ≤ U k` for every `k`. -/
theorem apply_le_succ_le_of_avg {F : (ι → ℝ) → ι → ℝ} (hmono : Monotone F)
    {U : ℕ → ι → ℝ} (hU : ∀ k, U (k + 1) = fun i => (U k i + F (U k) i) / 2)
    (h0 : F (U 0) ≤ U 0) (k : ℕ) :
    F (U k) ≤ U (k + 1) ∧ U (k + 1) ≤ U k := by
  have hstep : ∀ k, F (U k) ≤ U k → F (U k) ≤ U (k + 1) ∧ U (k + 1) ≤ U k := by
    intro k h
    rw [hU]
    exact ⟨fun i => by linarith [h i], fun i => by linarith [h i]⟩
  induction k with
  | zero => exact hstep 0 h0
  | succ k ih => exact hstep (k + 1) ((hmono ih.2).trans ih.1)

/-- **Lemma 4, lower sequence** (Tsitsiklis 1994, p. 193, eq. (17)). For a monotone map `F`, if
`L (k + 1) = (L k + F (L k)) / 2` for every `k` and `L 0 ≤ F (L 0)`, then
`L k ≤ L (k + 1) ≤ F (L k)` for every `k`. -/
theorem le_succ_le_apply_of_avg {F : (ι → ℝ) → ι → ℝ} (hmono : Monotone F)
    {L : ℕ → ι → ℝ} (hL : ∀ k, L (k + 1) = fun i => (L k i + F (L k) i) / 2)
    (h0 : L 0 ≤ F (L 0)) (k : ℕ) :
    L k ≤ L (k + 1) ∧ L (k + 1) ≤ F (L k) := by
  -- the upper sequence for the map `y ↦ -F (-y)` and the sequence `-L k`
  have h := apply_le_succ_le_of_avg (F := fun y => -F (-y)) (U := fun k => -L k)
    (fun _ _ h => neg_le_neg (hmono (neg_le_neg h)))
    (fun k => by funext i; simp only [hL, Pi.neg_apply, neg_neg]; ring) (by simpa using h0) k
  simpa [and_comm] using h

/-- For a continuous map `F` such that every fixed point of `F` equals `xstar`, if
`U (k + 1) = (U k + F (U k)) / 2` for every `k` and each coordinate `U k i` converges to `V i`,
then `U k` converges to `xstar`. -/
private theorem mm_a_tendsto_of_coord_tendsto {F : (ι → ℝ) → ι → ℝ} (hcont : Continuous F)
    {xstar : ι → ℝ} (huniq : ∀ y, F y = y → y = xstar)
    {U : ℕ → ι → ℝ} (hU : ∀ k, U (k + 1) = fun i => (U k i + F (U k) i) / 2)
    {V : ι → ℝ} (hcoord : ∀ i, Tendsto (fun k => U k i) atTop (𝓝 (V i))) :
    Tendsto U atTop (𝓝 xstar) := by
  have hUlim : Tendsto U atTop (𝓝 V) := tendsto_pi_nhds.mpr hcoord
  -- `U` is the orbit of `U 0` under the averaging map `G`
  let G : (ι → ℝ) → ι → ℝ := fun z i => (z i + F z i) / 2
  have hGcont : Continuous G := continuous_pi fun i =>
    ((continuous_apply i).add ((continuous_apply i).comp hcont)).div_const 2
  have horbit : ∀ k, U k = G^[k] (U 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih, hU k]
  have hGV : G V = V := isFixedPt_of_tendsto_iterate (x := U 0)
    (by rw [← funext horbit]; exact hUlim) hGcont.continuousAt
  have hfixV : F V = V := by
    funext i
    have hi : (V i + F V i) / 2 = V i := congrFun hGV i
    linarith
  rw [← huniq V hfixV]
  exact hUlim

/-- **Lemma 5, upper sequence** (Tsitsiklis 1994, p. 193). For a monotone, continuous map `F`
whose only fixed point is `xstar`, if `U (k + 1) = (U k + F (U k)) / 2` for every `k`,
`F (U 0) ≤ U 0` and `xstar ≤ U 0`, then `U k` converges to `xstar`. -/
theorem tendsto_of_avg_of_apply_le {F : (ι → ℝ) → ι → ℝ} (hmono : Monotone F)
    (hcont : Continuous F) {xstar : ι → ℝ} (hfix : F xstar = xstar)
    (huniq : ∀ y, F y = y → y = xstar)
    {U : ℕ → ι → ℝ} (hU : ∀ k, U (k + 1) = fun i => (U k i + F (U k) i) / 2)
    (h0 : F (U 0) ≤ U 0) (hlow : xstar ≤ U 0) :
    Tendsto U atTop (𝓝 xstar) := by
  have hstep := apply_le_succ_le_of_avg hmono hU h0
  have hanti : Antitone U := antitone_nat_of_succ_le fun k => (hstep k).2
  have hlb : ∀ k, xstar ≤ U k := by
    intro k
    induction k with
    | zero => exact hlow
    | succ k ih => exact (hfix.ge.trans (hmono ih)).trans (hstep k).1
  exact mm_a_tendsto_of_coord_tendsto hcont huniq hU fun i =>
    tendsto_atTop_ciInf (fun _ _ h => hanti h i)
      ⟨xstar i, by rintro _ ⟨k, rfl⟩; exact hlb k i⟩

/-- **Lemma 5, lower sequence** (Tsitsiklis 1994, p. 193). For a monotone, continuous map `F`
whose only fixed point is `xstar`, if `L (k + 1) = (L k + F (L k)) / 2` for every `k`,
`L 0 ≤ F (L 0)` and `L 0 ≤ xstar`, then `L k` converges to `xstar`. -/
theorem tendsto_of_avg_of_le_apply {F : (ι → ℝ) → ι → ℝ} (hmono : Monotone F)
    (hcont : Continuous F) {xstar : ι → ℝ} (hfix : F xstar = xstar)
    (huniq : ∀ y, F y = y → y = xstar)
    {L : ℕ → ι → ℝ} (hL : ∀ k, L (k + 1) = fun i => (L k i + F (L k) i) / 2)
    (h0 : L 0 ≤ F (L 0)) (hup : L 0 ≤ xstar) :
    Tendsto L atTop (𝓝 xstar) := by
  -- the upper sequence for the map `y ↦ -F (-y)`, its fixed point `-xstar` and the sequence `-L k`
  have h := tendsto_of_avg_of_apply_le (F := fun y => -F (-y)) (U := fun k => -L k)
    (xstar := -xstar) (fun _ _ h => neg_le_neg (hmono (neg_le_neg h))) (by fun_prop)
    (by simp [hfix]) (fun y hy => neg_eq_iff_eq_neg.mp (huniq (-y) (neg_eq_iff_eq_neg.mp hy)))
    (fun k => by funext i; simp only [hL, Pi.neg_apply, neg_neg]; ring) (by simpa using h0)
    (neg_le_neg hup)
  simpa using h.neg

end Order

section Pathwise

private theorem mm_b_restart_succ (a w : ℕ → Ω → ℝ) (t₀ n : ℕ) (ω : Ω) :
    restart a w t₀ (n + 1) ω = (1 - a (t₀ + n) ω) * restart a w t₀ n ω +
      a (t₀ + n) ω * w (t₀ + n) ω := by
  simp only [restart]

/-- Scalar comparison for a relaxation recursion. Suppose that for every `n`, `0 ≤ a n ≤ 1`,
`f n ≤ c`, `y (n + 1) = y n + a n * (f n - y n + v n)` and
`R (n + 1) = (1 - a n) * R n + a n * v n`, and that `y 0 ≤ u` and `R 0 = 0`. Then for every `n`,
`y n ≤ c + (u - c) * ∏ s < n, (1 - a s) + R n`. -/
private theorem mm_b_le_comparison {a f v y R : ℕ → ℝ} {c u : ℝ}
    (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hf : ∀ n, f n ≤ c) (hy0 : y 0 ≤ u)
    (hy : ∀ n, y (n + 1) = y n + a n * (f n - y n + v n)) (hR0 : R 0 = 0)
    (hR : ∀ n, R (n + 1) = (1 - a n) * R n + a n * v n) (n : ℕ) :
    y n ≤ c + (u - c) * ∏ s ∈ Finset.range n, (1 - a s) + R n := by
  -- `z n = y n - R n - c` satisfies `z (n + 1) ≤ (1 - a n) * z n`
  have hz : ∀ n ≥ 0, y (n + 1) - R (n + 1) - c ≤ (1 - a n) * (y n - R n - c) + 0 := by
    intro n _
    rw [hy, hR]
    have haf := mul_le_mul_of_nonneg_left (hf n) (ha n).1
    linarith
  have h := discrete_gronwall_prod_general (u := fun n => y n - R n - c) hz
    (fun n _ => sub_nonneg.mpr (ha n).2) (Nat.zero_le n)
  simp only [Nat.Ico_zero_eq_range, zero_mul, Finset.sum_const_zero, add_zero, hR0] at h
  have hprod : 0 ≤ ∏ s ∈ Finset.range n, (1 - a s) :=
    Finset.prod_nonneg fun s _ => sub_nonneg.mpr (ha s).2
  have hz0 := mul_le_mul_of_nonneg_right (show y 0 - 0 - c ≤ u - c by linarith) hprod
  linarith

/-- **Lemma 6, upper comparison** (Tsitsiklis 1994, p. 194, eqs. (20)-(21)). Let `x` follow the
asynchronous update with a monotone map `F` and steps in `[0, 1]` along the path `ω`. If
`x t₀ ≤ U` and every state read at a time `t₀ + n` is at most `U`, then at every time `t₀ + n`
each coordinate is at most the comparison process `X(n) = F U i + (U i - F U i) ∏ s < n,
(1 - α i (t₀ + s))` (eq. (21) from `X(0) = U i`) plus the noise restarted at `t₀`. -/
theorem le_add_restart_of_monotone {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ}
    {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} (hx : IsAsyncIteration F α w τ x)
    (hmono : Monotone F) {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1) {t₀ : ℕ}
    {U : ι → ℝ} (h0 : x t₀ ω ≤ U) (hdel : ∀ i n, delayedState x τ i (t₀ + n) ω ≤ U)
    (i : ι) (n : ℕ) :
    x (t₀ + n) ω i ≤
      F U i + (U i - F U i) * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) +
        restart (α i) (w i) t₀ n ω :=
  mm_b_le_comparison (a := fun s => α i (t₀ + s) ω)
    (f := fun s => F (delayedState x τ i (t₀ + s) ω) i) (v := fun s => w i (t₀ + s) ω)
    (y := fun s => x (t₀ + s) ω i) (R := fun s => restart (α i) (w i) t₀ s ω)
    (fun s => hα i (t₀ + s)) (fun s => hmono (hdel i s) i) (h0 i)
    (fun s => hx (t₀ + s) ω i) rfl (fun s => mm_b_restart_succ (α i) (w i) t₀ s ω) n

/-- **Lemma 6, lower comparison** (Tsitsiklis 1994, p. 195, "symmetrical argument"). Let `x`
follow the asynchronous update with a monotone map `F` and steps in `[0, 1]` along the path `ω`.
If `L ≤ x t₀` and every state read at a time `t₀ + n` is at least `L`, then at every time
`t₀ + n` each coordinate is at least `F L i + (L i - F L i) ∏ s < n, (1 - α i (t₀ + s))` plus the
noise restarted at `t₀`. -/
theorem add_restart_le_of_monotone {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ}
    {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} (hx : IsAsyncIteration F α w τ x)
    (hmono : Monotone F) {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1) {t₀ : ℕ}
    {L : ι → ℝ} (h0 : L ≤ x t₀ ω) (hdel : ∀ i n, L ≤ delayedState x τ i (t₀ + n) ω)
    (i : ι) (n : ℕ) :
    F L i + (L i - F L i) * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) +
        restart (α i) (w i) t₀ n ω ≤ x (t₀ + n) ω i := by
  -- the upper comparison applied to the negated iterates, map values and noise
  have h := mm_b_le_comparison (a := fun s => α i (t₀ + s) ω)
    (f := fun s => -F (delayedState x τ i (t₀ + s) ω) i) (v := fun s => -w i (t₀ + s) ω)
    (y := fun s => -x (t₀ + s) ω i) (R := fun s => -restart (α i) (w i) t₀ s ω)
    (c := -F L i) (u := -L i)
    (fun s => hα i (t₀ + s)) (fun s => neg_le_neg (hmono (hdel i s) i)) (neg_le_neg (h0 i))
    (fun s => by rw [← add_assoc, hx (t₀ + s) ω i]; ring) neg_zero
    (fun s => by rw [mm_b_restart_succ]; ring) n
  linarith

/-- Upper half of the order box step, for one coordinate. Let `a` and `y` be real sequences, let
`R t₀` be a real sequence for every start `t₀`, and let `u` and `f` be real numbers. Suppose that
`a t ∈ [0, 1]` for every `t` and the partial sums of `a` tend to infinity, that `y t ≤ u` for every
late enough `t`, that every late enough `t₀` satisfies
`y (t₀ + n) ≤ f + (u - f) * ∏ s < n, (1 - a (t₀ + s)) + R t₀ n` for every `n`, and that, for every
`δ > 0`, every late enough `t₀` satisfies `|R t₀ n| ≤ δ` for every `n`. Then `y t ≤ (u + f) / 2`
for every late enough `t`. -/
private theorem eventually_le_avg {a y : ℕ → ℝ} {R : ℕ → ℕ → ℝ} {u f : ℝ}
    (ha : ∀ t, a t ∈ Set.Icc (0 : ℝ) 1)
    (hdiv : Tendsto (fun n => ∑ t ∈ Finset.range n, a t) atTop atTop)
    (hyu : ∀ᶠ t in atTop, y t ≤ u)
    (hy : ∀ᶠ t₀ in atTop, ∀ n,
      y (t₀ + n) ≤ f + (u - f) * ∏ s ∈ Finset.range n, (1 - a (t₀ + s)) + R t₀ n)
    (hR : ∀ δ > 0, ∀ᶠ t₀ in atTop, ∀ n, |R t₀ n| ≤ δ) :
    ∀ᶠ t in atTop, y t ≤ (u + f) / 2 := by
  rcases le_or_gt u f with h | h
  · exact hyu.mono fun t ht => by linarith
  obtain ⟨t₀, hy₀, hR₀⟩ := (hy.and (hR ((u - f) / 4) (by linarith))).exists
  have hprod := (tendsto_prod_one_sub_of_tendsto_sum ha hdiv t₀).eventually_le_const
    (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [(tendsto_sub_atTop_nat t₀).eventually hprod, eventually_ge_atTop t₀] with t ht htt
  have hyt := hy₀ (t - t₀)
  rw [Nat.add_sub_cancel' htt] at hyt
  linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h.le), (abs_le.mp (hR₀ (t - t₀))).2]

/-- **Order box step** (Tsitsiklis 1994, p. 195, Lemma 7 and its symmetric form). For finitely
many coordinates, let `x` follow the asynchronous update with a monotone map `F`. Along a path
`ω` on which the steps lie in `[0, 1]` and have divergent sums, every delayed index tends to
infinity (Assumption 1), and for every `δ > 0` the noise restarted at any late enough time stays
within `δ` of `0` in every coordinate, if `L ≤ x t ≤ U` for every `t ≥ T`, then for every late
enough `t`, `(L + F L) / 2 ≤ x t ≤ (U + F U) / 2`. -/
theorem order_box_step [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ}
    {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} (hx : IsAsyncIteration F α w τ x)
    (hmono : Monotone F) {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hτ_lim : ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hW : ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n, |restart (α i) (w i) t₀ n ω| ≤ δ)
    {L U : ι → ℝ} {T : ℕ} (hT : ∀ t ≥ T, L ≤ x t ω ∧ x t ω ≤ U) :
    ∃ T', ∀ t ≥ T', (fun i => (L i + F L i) / 2) ≤ x t ω ∧
      x t ω ≤ fun i => (U i + F U i) / 2 := by
  have hbox : ∀ᶠ t in atTop, L ≤ x t ω ∧ x t ω ≤ U := eventually_atTop.mpr ⟨T, hT⟩
  have hdel : ∀ᶠ t₀ in atTop, ∀ t ≥ t₀, ∀ i j, L ≤ x (τ i j t ω) ω ∧ x (τ i j t ω) ω ≤ U :=
    eventually_forall_ge_atTop.mpr <| eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hτ_lim i j).eventually hbox
  have hR : ∀ i, ∀ δ > 0, ∀ᶠ t₀ in atTop, ∀ n, |restart (α i) (w i) t₀ n ω| ≤ δ :=
    fun i δ hδ => eventually_atTop.mpr ((hW δ hδ).imp fun _ h => h i)
  have hup : ∀ i, ∀ᶠ t in atTop, x t ω i ≤ (U i + F U i) / 2 := fun i =>
    eventually_le_avg (hα i) (hα_div i) (hbox.mono fun t h => h.2 i)
      ((hbox.and hdel).mono fun t₀ h => le_add_restart_of_monotone hx hmono hα h.1.2
        (fun i n j => (h.2 (t₀ + n) (Nat.le_add_right t₀ n) i j).2 j) i) (hR i)
  -- the lower half is the upper half for the negated iterates, map values and noise
  have hlo : ∀ i, ∀ᶠ t in atTop, -x t ω i ≤ (-L i + -F L i) / 2 := fun i =>
    eventually_le_avg (R := fun t₀ n => -restart (α i) (w i) t₀ n ω) (hα i) (hα_div i)
      (hbox.mono fun t h => neg_le_neg (h.1 i))
      ((hbox.and hdel).mono fun t₀ h n => by
        linarith [add_restart_le_of_monotone hx hmono hα h.1.1
          (fun i n j => (h.2 (t₀ + n) (Nat.le_add_right t₀ n) i j).1 j) i n])
      (by simpa using hR i)
  obtain ⟨T', hT'⟩ := eventually_atTop.mp ((eventually_all.mpr hlo).and (eventually_all.mpr hup))
  exact ⟨T', fun t ht => ⟨fun i => by linarith [(hT' t ht).1 i], (hT' t ht).2⟩⟩

/-- **Theorem 2 along one path** (Tsitsiklis 1994, proof of Theorem 2, pp. 193-195). For
finitely many coordinates, let `x` follow the asynchronous update with a monotone, continuous
map `F` whose only fixed point is `xstar` and with `F x - r ≤ F (x - r) ≤ F (x + r) ≤ F x + r`
for every `x` and `r > 0` (Assumption 4). Along a path `ω` on which the steps lie in `[0, 1]`
and have divergent sums, every delayed index tends to infinity, for every `δ > 0` the noise
restarted at any late enough time stays within `δ` of `0` in every coordinate, and the iterates
are bounded, `x(t)` converges to `xstar`. -/
theorem tendsto_of_monotone_of_restart_tail [Finite ι] {F : (ι → ℝ) → ι → ℝ}
    {α w : ι → ℕ → Ω → ℝ} {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} {xstar : ι → ℝ}
    (hx : IsAsyncIteration F α w τ x) (hmono : Monotone F) (hcont : Continuous F)
    (hfix : F xstar = xstar) (huniq : ∀ y, F y = y → y = xstar)
    (h4d : ∀ y r, 0 < r → (fun i => F y i - r) ≤ F (fun i => y i - r) ∧
      F (fun i => y i - r) ≤ F (fun i => y i + r) ∧
      F (fun i => y i + r) ≤ fun i => F y i + r)
    {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hτ_lim : ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hW : ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n, |restart (α i) (w i) t₀ n ω| ≤ δ)
    (hbdd : ∃ K, ∀ t i, |x t ω i| ≤ K) :
    Tendsto (fun t => x t ω) atTop (𝓝 xstar) := by
  obtain ⟨K, hK⟩ := hbdd
  obtain ⟨M, hM⟩ := Finite.exists_le fun j => |xstar j|
  obtain ⟨r, hr, hKr⟩ : ∃ r, 0 < r ∧ K + M ≤ r :=
    ⟨max (K + M) 1, lt_max_of_lt_right one_pos, le_max_left _ _⟩
  let G : (ι → ℝ) → ι → ℝ := fun z i => (z i + F z i) / 2
  have hG : ∀ z k, G^[k + 1] z = fun i => (G^[k] z i + F (G^[k] z) i) / 2 :=
    fun z k => Function.iterate_succ_apply' G k z
  have h4 := h4d xstar r hr
  rw [hfix] at h4
  have hUtend := tendsto_of_avg_of_apply_le (U := fun k => G^[k] fun i => xstar i + r) hmono hcont
    hfix huniq (hG _) h4.2.2 fun i => le_add_of_nonneg_right hr.le
  have hLtend := tendsto_of_avg_of_le_apply (L := fun k => G^[k] fun i => xstar i - r) hmono hcont
    hfix huniq (hG _) h4.1 fun i => sub_le_self _ hr.le
  have hbox : ∀ k, ∃ T, ∀ t ≥ T,
      G^[k] (fun i => xstar i - r) ≤ x t ω ∧ x t ω ≤ G^[k] fun i => xstar i + r := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, fun t _ => ⟨fun i => ?_, fun i => ?_⟩⟩ <;>
        simp only [Function.iterate_zero, id_eq] <;>
        linarith [abs_le.mp (hK t i), abs_le.mp (hM i)]
    | succ k ih =>
      obtain ⟨T, hT⟩ := ih
      rw [hG, hG]
      exact order_box_step hx hmono hα hα_div hτ_lim hW hT
  refine tendsto_pi_nhds.mpr fun i => tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨k, hk⟩ := ((tendsto_pi_nhds.mp hLtend i).eventually_const_lt ha).exists
    obtain ⟨T, hT⟩ := hbox k
    exact eventually_atTop.mpr ⟨T, fun t ht => hk.trans_le ((hT t ht).1 i)⟩
  · obtain ⟨k, hk⟩ := ((tendsto_pi_nhds.mp hUtend i).eventually_lt_const hb).exists
    obtain ⟨T, hT⟩ := hbox k
    exact eventually_atTop.mpr ⟨T, fun t ht => ((hT t ht).2 i).trans_lt hk⟩

end Pathwise

section Main

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
  [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ} {τ : ι → ι → ℕ → Ω → ℕ}
  {x : ℕ → Ω → ι → ℝ} {xstar : ι → ℝ} {A B C : ℝ}

/-- **Tsitsiklis (1994), Theorem 2.** On a probability space with a filtration `ℱ` indexed by
`ℕ`, for finitely many coordinates, let `x` follow the asynchronous update with nonfuture reads,
with every delayed index `τ i j t` tending to infinity almost surely (Assumption 1), with `x 0`,
`α`, `τ` and `w` measurable as in Assumption 2(a)-(c), noise satisfying Assumption 2(d)-(e) in
the form `IsCenteredNoise` with the envelope `A + B * M₁(t) ^ 2`, steps in `[0, 1]`,
Assumption 3 (divergent step sums, every squared-step partial sum at most the deterministic
`C`) and Assumption 4 (`F` monotone and continuous, `xstar` its unique fixed point, and
`F x - r ≤ F (x - r) ≤ F (x + r) ≤ F x + r` for every `x` and `r > 0`). If the iterates are
bounded almost surely, then almost surely `x(t)` converges to `xstar`. -/
theorem ae_tendsto_of_monotone
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hmono : Monotone F) (hcont : Continuous F) (hfix : F xstar = xstar)
    (huniq : ∀ y, F y = y → y = xstar)
    (h4d : ∀ y r, 0 < r → (fun i => F y i - r) ≤ F (fun i => y i - r) ∧
      F (fun i => y i - r) ≤ F (fun i => y i + r) ∧
      F (fun i => y i + r) ≤ fun i => F y i + r)
    (hbdd : ∀ᵐ ω ∂μ, ∃ K, ∀ t i, |x t ω i| ≤ K) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 xstar) := by
  have hx_adapted :=
    hx.stronglyAdapted hcont.measurable hx0 hα_adapted hw_meas hτ_meas hτ_le
  have htail :=
    ae_uniform_tail_restart_of_bounded hx_adapted hw_meas hα_adapted hw hα01
      hα_div hα_sq hbdd
  filter_upwards [hbdd, htail, hα01, hα_div, hτ_lim] with ω hbddω hW hα01ω
    hα_divω hτ_limω
  exact tendsto_of_monotone_of_restart_tail hx hmono hcont hfix huniq h4d
    hα01ω hα_divω hτ_limω hW hbddω

end Main

section Boundary

private noncomputable def mm_d_mu : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

private def mm_d_F : (Unit → ℝ) → Unit → ℝ := 0

private def mm_d_alpha : Unit → ℕ → (ℕ → Bool) → ℝ := fun _ _ _ => 1

private def mm_d_w : Unit → ℕ → (ℕ → Bool) → ℝ :=
  fun _ t ω => if ω (t + 1) then 1 else -1

private def mm_d_tau : Unit → Unit → ℕ → (ℕ → Bool) → ℕ := fun _ _ t _ => t

private def mm_d_x : ℕ → (ℕ → Bool) → Unit → ℝ :=
  fun t ω _ => if t = 0 then 0 else if ω t then 1 else -1

private theorem mm_d_x_zero (ω : ℕ → Bool) (i : Unit) : mm_d_x 0 ω i = 0 := by
  unfold mm_d_x
  simp

private theorem mm_d_x_succ (t : ℕ) (ω : ℕ → Bool) (i : Unit) :
    mm_d_x (t + 1) ω i = mm_d_w i t ω := by
  unfold mm_d_x mm_d_w
  simp

private theorem mm_d_iter :
    IsAsyncIteration mm_d_F mm_d_alpha mm_d_w mm_d_tau mm_d_x := by
  unfold IsAsyncIteration delayedState mm_d_F mm_d_alpha mm_d_tau
  intro t ω i
  simp only [Pi.zero_apply, mm_d_x_succ]
  ring

private theorem mm_d_tau_le (i j : Unit) (t : ℕ) (ω : ℕ → Bool) :
    mm_d_tau i j t ω ≤ t := by
  unfold mm_d_tau
  exact le_rfl

private theorem mm_d_tau_tendsto (i j : Unit) (ω : ℕ → Bool) :
    Tendsto (fun t => mm_d_tau i j t ω) atTop atTop := by
  unfold mm_d_tau
  exact tendsto_id

private theorem mm_d_tau_meas (m : MeasurableSpace (ℕ → Bool)) (i j : Unit) (t : ℕ) :
    Measurable[m] (mm_d_tau i j t) := by
  unfold mm_d_tau
  exact measurable_const

private theorem mm_d_x0_meas (m : MeasurableSpace (ℕ → Bool)) :
    StronglyMeasurable[m] (mm_d_x 0) := by
  have h0 : mm_d_x 0 = fun _ _ => (0 : ℝ) := by
    funext ω i
    exact mm_d_x_zero ω i
  rw [h0]
  exact stronglyMeasurable_const

private theorem mm_d_alpha_adapted {m0 : MeasurableSpace (ℕ → Bool)}
    (ℱ : Filtration ℕ m0) (i : Unit) : StronglyAdapted ℱ (mm_d_alpha i) := by
  intro t
  unfold mm_d_alpha
  exact stronglyMeasurable_const

private theorem mm_d_alpha_mem (i : Unit) (t : ℕ) (ω : ℕ → Bool) :
    mm_d_alpha i t ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mm_d_alpha
  exact ⟨zero_le_one, le_rfl⟩

private theorem mm_d_alpha_div (i : Unit) (ω : ℕ → Bool) :
    Tendsto (fun n => ∑ t ∈ Finset.range n, mm_d_alpha i t ω) atTop atTop := by
  unfold mm_d_alpha
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact tendsto_natCast_atTop_atTop

private theorem mm_d_alpha_sq (i : Unit) (ω : ℕ → Bool) (n : ℕ) :
    ∑ t ∈ Finset.range n, mm_d_alpha i t ω ^ 2 = (n : ℝ) := by
  unfold mm_d_alpha
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private theorem mm_d_F_mono : Monotone mm_d_F := by
  intro _ _ _
  unfold mm_d_F
  exact le_rfl

private theorem mm_d_F_cont : Continuous mm_d_F := continuous_const

private theorem mm_d_F_fix : mm_d_F 0 = 0 := by
  rfl

private theorem mm_d_F_uniq (y : Unit → ℝ) (h : mm_d_F y = y) : y = 0 := h.symm

private theorem mm_d_F_4d (y : Unit → ℝ) (r : ℝ) (hr : 0 < r) :
    (fun i => mm_d_F y i - r) ≤ mm_d_F (fun i => y i - r) ∧
      mm_d_F (fun i => y i - r) ≤ mm_d_F (fun i => y i + r) ∧
      mm_d_F (fun i => y i + r) ≤ fun i => mm_d_F y i + r := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change (0 : ℝ) - r ≤ 0
    exact sub_nonpos.mpr hr.le
  · intro i
    change (0 : ℝ) ≤ 0
    exact le_rfl
  · intro i
    change (0 : ℝ) ≤ 0 + r
    exact le_add_of_nonneg_right hr.le

private theorem mm_d_bounded (t : ℕ) (ω : ℕ → Bool) (i : Unit) :
    |mm_d_x t ω i| ≤ 1 := by
  unfold mm_d_x
  by_cases ht : t = 0
  · simp_all
  · by_cases h : ω t <;> simp_all

private theorem mm_d_not_tendsto_zero (ω : ℕ → Bool) :
    ¬Tendsto (fun t => mm_d_x t ω) atTop (𝓝 0) := by
  intro h
  have h1 : Tendsto (fun t => mm_d_x t ω ()) atTop (𝓝 0) :=
    ((continuous_apply ()).tendsto 0).comp h
  have h2 : Tendsto (fun t => ‖mm_d_x t ω ()‖) atTop (𝓝 0) := by
    have h3 := h1.norm
    simpa using h3
  have hev := h2.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have h3 := hN (N + 1) (by omega : N ≤ N + 1)
  rw [mm_d_x_succ] at h3
  unfold mm_d_w at h3
  by_cases h : ω (N + 1) <;> simp_all <;> norm_num at h3

private noncomputable def mm_db_base : ℕ → Measure Bool :=
  fun _ => (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

private theorem mm_db_add_halves : (2⁻¹ : ENNReal) + 2⁻¹ = 1 := by
  have h2 : (2⁻¹ : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
    have h := ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [ENNReal.ofReal_ofNat] at h
    rw [← h]
    congr 1
    norm_num
  rw [h2, ← ENNReal.ofReal_add (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  have h12 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [h12]
  exact ENNReal.ofReal_one

private theorem mm_db_factor :
    IsProbabilityMeasure ((2⁻¹ : ENNReal) •
      (Measure.dirac true + Measure.dirac false)) := by
  refine ⟨?_⟩
  have h1 : (Measure.dirac true : Measure Bool) Set.univ = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_univ true)
  have h2 : (Measure.dirac false : Measure Bool) Set.univ = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_univ false)
  rw [smul_apply, add_apply, h1, h2, smul_eq_mul, mul_add, mul_one]
  exact mm_db_add_halves

private theorem mm_db_prob : IsProbabilityMeasure mm_d_mu :=
  @Measure.instIsProbabilityMeasureForallInfinitePi ℕ (fun _ => Bool) _
    mm_db_base (fun _ => mm_db_factor)

private theorem mm_db_mu_univ : mm_d_mu Set.univ = 1 := by
  obtain ⟨h⟩ := mm_db_prob
  exact h

private theorem mm_db_finite : IsFiniteMeasure mm_d_mu := by
  refine ⟨?_⟩
  rw [mm_db_mu_univ]
  exact ENNReal.one_lt_top

private theorem mm_db_hfac (j : ℕ) (b : Bool) :
    mm_db_base j {b} = (2⁻¹ : ENNReal) := by
  have dtt : (Measure.dirac true : Measure Bool) {true} = 1 :=
    Measure.dirac_apply_of_mem (by simp)
  have dff : (Measure.dirac false : Measure Bool) {false} = 1 :=
    Measure.dirac_apply_of_mem (by simp)
  have dtf : (Measure.dirac true : Measure Bool) {false} = 0 := by
    rw [Measure.dirac_apply' true (measurableSet_singleton false)]
    simp
  have dft : (Measure.dirac false : Measure Bool) {true} = 0 := by
    rw [Measure.dirac_apply' false (measurableSet_singleton true)]
    simp
  change ((2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)) {b}
    = 2⁻¹
  rw [smul_apply, add_apply]
  cases b
  · rw [dtf, dff]
    simp [smul_eq_mul]
  · rw [dtt, dft]
    simp [smul_eq_mul]

private theorem mm_db_w_meas (i : Unit) (t : ℕ) :
    StronglyMeasurable[MeasureTheory.Filtration.piLE (t + 1)]
      (mm_d_w i t) := by
  rw [MeasureTheory.Filtration.piLE_eq_comap_frestrictLe]
  have hcomp : mm_d_w i t = (fun y : ∀ _ : ↥(Finset.Iic (t + 1)), Bool =>
      if y ⟨t + 1, Finset.mem_Iic.mpr (le_refl _)⟩ then (1 : ℝ)
      else -1) ∘ Preorder.frestrictLe (t + 1) := by
    funext ω
    simp only [mm_d_w, Function.comp_apply, Preorder.frestrictLe_apply]
    rfl
  rw [hcomp]
  apply Measurable.stronglyMeasurable
  have hfrom : Measurable[MeasurableSpace.comap ((Preorder.frestrictLe (t + 1) :
      (ℕ → Bool) → ∀ _ : ↥(Finset.Iic (t + 1)), Bool)) inferInstance]
      ((Preorder.frestrictLe (t + 1) : (ℕ → Bool) →
      ∀ _ : ↥(Finset.Iic (t + 1)), Bool)) := fun u hu => ⟨u, hu, rfl⟩
  apply Measurable.comp _ hfrom
  apply Measurable.ite _ measurable_const measurable_const
  change MeasurableSet ((fun y : ∀ _ : ↥(Finset.Iic (t + 1)), Bool =>
    y ⟨t + 1, Finset.mem_Iic.mpr (le_refl _)⟩) ⁻¹' {true})
  exact measurable_pi_apply _ (measurableSet_singleton true)

private theorem mm_db_factor_int :
    ∫ b : Bool, (if b then (1 : ℝ) else -1)
      ∂((2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false))
      = 0 := by
  have hint1 : MeasureTheory.Integrable
      (fun b : Bool => if b then (1 : ℝ) else -1) (Measure.dirac true) :=
    MeasureTheory.integrable_dirac (by simp)
  have hint2 : MeasureTheory.Integrable
      (fun b : Bool => if b then (1 : ℝ) else -1) (Measure.dirac false) :=
    MeasureTheory.integrable_dirac (by simp)
  rw [MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_add_measure hint1 hint2,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  norm_num [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private theorem mm_db_w_integral (i : Unit) (t : ℕ) :
    ∫ ω : ℕ → Bool, mm_d_w i t ω ∂mm_d_mu = 0 := by
  change ∫ ω : ℕ → Bool, mm_d_w i t ω
    ∂MeasureTheory.Measure.infinitePi mm_db_base = 0
  have hweq : (fun ω : ℕ → Bool => mm_d_w i t ω) = fun ω =>
      (fun b : Bool => if b then (1 : ℝ) else -1) (ω (t + 1)) := by
    funext ω
    unfold mm_d_w
    rfl
  have hgmeas : Measurable (fun b : Bool => if b then (1 : ℝ)
      else -1) := by
    apply Measurable.ite _ measurable_const measurable_const
    change MeasurableSet ({true} : Set Bool)
    exact measurableSet_singleton true
  have hmap : ∫ ω : ℕ → Bool, (fun b : Bool => if b then (1 : ℝ) else -1)
      (ω (t + 1)) ∂MeasureTheory.Measure.infinitePi mm_db_base =
      ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂MeasureTheory.Measure.map
        (fun ω : ℕ → Bool => ω (t + 1))
        (MeasureTheory.Measure.infinitePi mm_db_base) := by
    have hf : AEMeasurable (fun ω : ℕ → Bool => ω (t + 1))
        (MeasureTheory.Measure.infinitePi mm_db_base) :=
      (measurable_pi_apply (t + 1)).aemeasurable
    have hg : AEStronglyMeasurable
        (fun b : Bool => if b then (1 : ℝ) else -1)
        (MeasureTheory.Measure.map (fun ω : ℕ → Bool => ω (t + 1))
          (MeasureTheory.Measure.infinitePi mm_db_base)) :=
      hgmeas.aestronglyMeasurable
    exact (MeasureTheory.integral_map hf hg).symm
  rw [hweq, hmap, @MeasureTheory.Measure.infinitePi_map_eval _ _ _
    mm_db_base (fun _ => mm_db_factor) (t + 1)]
  exact mm_db_factor_int

private theorem mm_db_centered (i : Unit) (t : ℕ) : IsCenteredNoise
    (MeasureTheory.Filtration.piLE t) mm_d_mu (mm_d_w i t)
    (fun ω => 1 + 0 * runMax (fun _ => 1) (fun s => mm_d_x s ω) t ^ 2) := by
  have hle2 := MeasureTheory.Filtration.le
    (@MeasureTheory.Filtration.piLE ℕ _ (fun _ => Bool) _) t
  have hsig : MeasureTheory.SigmaFinite (mm_d_mu.trim hle2) :=
    @MeasureTheory.IsFiniteMeasure.toSigmaFinite _ _ _
      (@MeasureTheory.isFiniteMeasure_trim _ _ _ _ hle2 mm_db_finite)
  have hIcc : ∀ᵐ ω ∂mm_d_mu, mm_d_w i t ω ∈ Set.Icc (-1 : ℝ) 1 := by
    apply Eventually.of_forall
    intro ω
    rw [Set.mem_Icc]
    unfold mm_d_w
    by_cases h : ω (t + 1) <;> simp_all
  have hwmeas_ambient : Measurable (mm_d_w i t) := by
    have hcomp : mm_d_w i t = (fun b : Bool => if b then (1 : ℝ)
      else -1) ∘ (fun ω : ℕ → Bool => ω (t + 1)) := by
      funext ω
      unfold mm_d_w
      rfl
    rw [hcomp]
    have hgmeas : Measurable (fun b : Bool => if b then (1 : ℝ)
        else -1) := by
      apply Measurable.ite _ measurable_const measurable_const
      change MeasurableSet ({true} : Set Bool)
      exact measurableSet_singleton true
    exact hgmeas.comp (measurable_pi_apply (t + 1))
  have hAES : MeasureTheory.AEStronglyMeasurable (mm_d_w i t) mm_d_mu :=
    hwmeas_ambient.aestronglyMeasurable
  have hw2 : MeasureTheory.MemLp (mm_d_w i t) 2 mm_d_mu :=
    @MeasureTheory.memLp_of_bounded _ _ _ mm_db_finite _ _ _ hIcc hAES 2
  have hdisj : Disjoint (Finset.Iic t) ({t + 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Iic] at hj1
    rw [Finset.mem_singleton] at hj2
    omega
  have hiInd := @ProbabilityTheory.iIndepFun_infinitePi ℕ (fun _ => Bool)
    _ (fun _ => Bool) _ mm_db_base (fun _ => mm_db_factor) (fun _ => id)
    (fun _ => measurable_id)
  have hmeas2 : ∀ k : ℕ, Measurable ((fun (j : ℕ) (ω : ℕ → Bool) =>
      (fun _ => id) j (ω j)) k) :=
    fun k => measurable_id.comp (measurable_pi_apply k)
  have hIndepFun := ProbabilityTheory.iIndepFun.indepFun_finset
    (Finset.Iic t) ({t + 1} : Finset ℕ) hdisj hiInd hmeas2
  have hIndep :=
    (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mp hIndepFun
  have hIndep2 : ProbabilityTheory.Indep (MeasurableSpace.comap
      (fun (a : ℕ → Bool) (j : ↥(Finset.Iic t)) => a ↑j)
      MeasurableSpace.pi)
      (MeasurableSpace.comap (fun (a : ℕ → Bool)
        (j : ↥(({t + 1} : Finset ℕ))) => a ↑j) MeasurableSpace.pi)
      mm_d_mu :=
    hIndep
  have hF : (fun (a : ℕ → Bool) (j : ↥(Finset.Iic t)) => a ↑j) =
      Preorder.frestrictLe t := by
    funext a j
    exact (Preorder.frestrictLe_apply t a j).symm
  rw [hF] at hIndep2
  have hIndep3 : ProbabilityTheory.Indep (MeasureTheory.Filtration.piLE t)
      (MeasurableSpace.comap (fun (a : ℕ → Bool)
        (j : ↥(({t + 1} : Finset ℕ))) => a ↑j) MeasurableSpace.pi)
      mm_d_mu := by
    convert hIndep2 using 1
    exact MeasureTheory.Filtration.piLE_eq_comap_frestrictLe t
  have hIndepS := ProbabilityTheory.Indep.symm hIndep3
  have hGmeas : Measurable (fun (a : ℕ → Bool)
      (j : ↥(({t + 1} : Finset ℕ))) => a ↑j) :=
    Measurable.of_eval fun j => measurable_pi_apply _
  have hle1 := measurable_iff_comap_le.mp hGmeas
  have hwG : StronglyMeasurable[MeasurableSpace.comap (fun (a : ℕ → Bool)
      (j : ↥(({t + 1} : Finset ℕ))) => a ↑j) inferInstance] (mm_d_w i t) := by
    have hcomp : mm_d_w i t = (fun y : ∀ _ : ↥(({t + 1} : Finset ℕ)),
        Bool => if y ⟨t + 1, Finset.mem_singleton_self _⟩ then (1 : ℝ)
        else -1) ∘ fun (a : ℕ → Bool) (j : ↥(({t + 1} : Finset ℕ))) =>
        a ↑j := by
      funext ω
      simp only [mm_d_w, Function.comp_apply]
    rw [hcomp]
    apply Measurable.stronglyMeasurable
    have hfrom : Measurable[MeasurableSpace.comap (fun (a : ℕ → Bool)
        (j : ↥(({t + 1} : Finset ℕ))) => a ↑j) inferInstance]
        (fun (a : ℕ → Bool) (j : ↥(({t + 1} : Finset ℕ))) => a ↑j) :=
      fun u hu => ⟨u, hu, rfl⟩
    apply Measurable.comp _ hfrom
    apply Measurable.ite _ measurable_const measurable_const
    change MeasurableSet ((fun y : ∀ _ : ↥(({t + 1} : Finset ℕ)), Bool =>
      y ⟨t + 1, Finset.mem_singleton_self _⟩) ⁻¹' {true})
    exact measurable_pi_apply _ (measurableSet_singleton true)
  have hcond : mm_d_mu[mm_d_w i t | MeasureTheory.Filtration.piLE t]
      =ᵐ[mm_d_mu] fun _ => ∫ ω : ℕ → Bool, mm_d_w i t ω ∂mm_d_mu :=
    @MeasureTheory.condExp_indep_eq _ _ _ _ _ _ _ _ _ _ hle1 hle2 hsig
      hwG hIndepS
  have hmean : mm_d_mu[mm_d_w i t | MeasureTheory.Filtration.piLE t]
      =ᵐ[mm_d_mu] 0 := by
    rw [mm_db_w_integral i t] at hcond
    exact hcond
  have hw2sq : (fun ω : ℕ → Bool => (mm_d_w i t ω) ^ 2) =
      fun _ => (1 : ℝ) := by
    funext ω
    unfold mm_d_w
    by_cases h : ω (t + 1) <;> simp_all
  have hB : (fun ω : ℕ → Bool => 1 + 0 * runMax (fun _ => 1)
      (fun s => mm_d_x s ω) t ^ 2) = fun _ => (1 : ℝ) := by
    funext ω
    simp
  have hconst : mm_d_mu[fun _ => (1 : ℝ) | MeasureTheory.Filtration.piLE t]
      = fun _ => (1 : ℝ) :=
    @MeasureTheory.condExp_const _ _ _ _ _ _ _ hle2 _ mm_db_finite
  have hsq : mm_d_mu[fun ω : ℕ → Bool => (mm_d_w i t ω) ^ 2 |
      MeasureTheory.Filtration.piLE t] ≤ᵐ[mm_d_mu] (fun ω : ℕ → Bool =>
      1 + 0 * runMax (fun _ => 1) (fun s => mm_d_x s ω) t ^ 2) := by
    rw [hw2sq, hB, hconst]
  exact @IsCenteredNoise.of_memLp _ _ _ mm_db_finite _ _ _ hw2 hmean hsq

private theorem mm_db_nosq :
    ¬∃ C : ℝ, ∀ᵐ ω ∂mm_d_mu, ∀ i n,
      ∑ t ∈ Finset.range n, mm_d_alpha i t ω ^ 2 ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hmem : {ω : ℕ → Bool | ∀ i n,
      ∑ t ∈ Finset.range n, mm_d_alpha i t ω ^ 2 ≤ C} ∈ MeasureTheory.ae mm_d_mu := hC
  rw [MeasureTheory.mem_ae_iff] at hmem
  have hne : {ω : ℕ → Bool | ∀ i n,
      ∑ t ∈ Finset.range n, mm_d_alpha i t ω ^ 2 ≤ C} ≠ ∅ := by
    intro hemp
    rw [hemp, Set.compl_empty, mm_db_mu_univ] at hmem
    exact one_ne_zero hmem
  obtain ⟨ω₀, hω₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hle := hω₀ () n
  rw [mm_d_alpha_sq] at hle
  exact absurd (lt_of_le_of_lt hle hn) (lt_irrefl _)

private def mm_db_E (N : ℕ) (b : Bool) : Set (ℕ → Bool) :=
  {ω | ∀ t, N ≤ t → ω t = b}

private theorem mm_db_E_null (N : ℕ) (b : Bool) :
    mm_d_mu (mm_db_E N b) = 0 := by
  have h2half : (2⁻¹ : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
    have h := ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [ENNReal.ofReal_ofNat] at h
    rw [← h]
    congr 1
    norm_num
  have hpow : Filter.Tendsto (fun k => (2⁻¹ : ENNReal) ^ k) Filter.atTop
      (nhds 0) := by
    rw [h2half]
    have hreal := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    have hcomp : Filter.Tendsto
        (ENNReal.ofReal ∘ fun k => (1 / 2 : ℝ) ^ k) Filter.atTop
        (nhds (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    rw [ENNReal.ofReal_zero] at hcomp
    have hfun : (ENNReal.ofReal ∘ fun k => (1 / 2 : ℝ) ^ k) =
        fun k => (ENNReal.ofReal (1 / 2 : ℝ)) ^ k := by
      funext k
      simp only [Function.comp_apply,
        ENNReal.ofReal_pow (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    rw [hfun] at hcomp
    exact hcomp
  have hle : ∀ k : ℕ, mm_d_mu (mm_db_E N b) ≤ (2⁻¹ : ENNReal) ^ k := by
    intro k
    have hsub : mm_db_E N b ⊆ ((↑(Finset.Ico N (N + k)) : Set ℕ).pi
        fun _ => ({b} : Set Bool)) := by
      intro ω hω
      simp only [mm_db_E, Set.mem_ofPred_eq] at hω
      rw [Set.mem_pi]
      intro j hj
      exact Set.mem_singleton_iff.mpr
        (hω j (Finset.mem_Ico.mp (Finset.mem_coe.mp hj)).1)
    have hpi := @MeasureTheory.Measure.infinitePi_pi ℕ (fun _ => Bool) _
      mm_db_base (fun _ => mm_db_factor) (Finset.Ico N (N + k))
      (fun _ => ({b} : Set Bool)) (fun j _ => measurableSet_singleton b)
    have hprod : ∏ j ∈ Finset.Ico N (N + k), mm_db_base j {b} =
        (2⁻¹ : ENNReal) ^ k := by
      rw [Finset.prod_congr rfl (fun j _ => mm_db_hfac j b),
        Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
    calc mm_d_mu (mm_db_E N b)
        ≤ mm_d_mu ((↑(Finset.Ico N (N + k)) : Set ℕ).pi fun _ =>
          ({b} : Set Bool)) := measure_mono hsub
      _ = ∏ j ∈ Finset.Ico N (N + k), mm_db_base j {b} := hpi
      _ = (2⁻¹ : ENNReal) ^ k := hprod
  have h0 : mm_d_mu (mm_db_E N b) ≤ 0 :=
    ge_of_tendsto hpow (Filter.Eventually.of_forall hle)
  exact le_antisymm h0 zero_le

private theorem mm_db_T_null :
    mm_d_mu {ω : ℕ → Bool | ∃ N b, ∀ t, N ≤ t → ω t = b} = 0 := by
  have hunion : {ω : ℕ → Bool | ∃ N b, ∀ t, N ≤ t → ω t = b} =
      ⋃ N, ⋃ b, mm_db_E N b := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mm_db_E]
  rw [hunion]
  apply MeasureTheory.measure_iUnion_null
  intro N
  apply MeasureTheory.measure_iUnion_null
  intro b
  exact mm_db_E_null N b

private theorem mm_db_conv_imp_mem (ω : ℕ → Bool) (l : Unit → ℝ)
    (h : Tendsto (fun t => mm_d_x t ω) atTop (𝓝 l)) :
    ω ∈ {ω : ℕ → Bool | ∃ N b, ∀ t, N ≤ t → ω t = b} := by
  have hcoord : Tendsto (fun t => mm_d_x t ω ()) atTop (𝓝 (l ())) :=
    ((continuous_apply ()).tendsto l).comp h
  have hdist : Tendsto (fun t => dist (mm_d_x t ω ()) (l ())) atTop
      (𝓝 0) := by
    have h := hcoord.dist (tendsto_const_nhds :
      Tendsto (fun _ => l ()) atTop (𝓝 (l ())))
    simpa using h
  have hev := hdist.eventually
    (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hx : ∀ t, t ≠ 0 → mm_d_x t ω () = 1 ∨ mm_d_x t ω () = -1 := by
    intro t ht
    unfold mm_d_x
    by_cases h : ω t <;> simp [ht, h]
  have hM1 : 1 ≤ max N 1 := le_max_right _ _
  have hagree : ∀ t₁ t₂, max N 1 ≤ t₁ → max N 1 ≤ t₂ →
      mm_d_x t₁ ω () = mm_d_x t₂ ω () := by
    intro t₁ t₂ h₁ h₂
    have d1 := hN t₁ (le_trans (le_max_left _ _) h₁)
    have d2 := hN t₂ (le_trans (le_max_left _ _) h₂)
    have htri : dist (mm_d_x t₁ ω ()) (mm_d_x t₂ ω ()) < 1 := by
      have htr := dist_triangle (mm_d_x t₁ ω ()) (l ()) (mm_d_x t₂ ω ())
      rw [dist_comm (l ()) (mm_d_x t₂ ω ())] at htr
      have hadd := add_lt_add d1 d2
      norm_num at hadd
      exact lt_of_le_of_lt htr hadd
    have e1 := hx t₁ (by omega)
    have e2 := hx t₂ (by omega)
    rcases e1 with h1v | h1v <;> rcases e2 with h2v | h2v <;>
      rw [h1v, h2v] at htri ⊢ <;> rw [Real.dist_eq] at htri <;>
      norm_num at htri
  refine ⟨max N 1, ω (max N 1), fun t ht => ?_⟩
  have ht0 : t ≠ 0 := by omega
  have hM0 : max N 1 ≠ 0 := by omega
  have hag := hagree (max N 1) t le_rfl ht
  unfold mm_d_x at hag
  rw [ite_eq_right hM0, ite_eq_right ht0] at hag
  by_cases hM : ω (max N 1) <;> by_cases ht : ω t <;>
    simp [hM, ht] at hag ⊢ <;> norm_num at hag

private theorem mm_db_ae_not_tendsto :
    ∀ᵐ ω ∂mm_d_mu, ¬∃ l, Tendsto (fun t => mm_d_x t ω) atTop (𝓝 l) := by
  have hmem : {ω : ℕ → Bool | ∃ N b, ∀ t, N ≤ t → ω t = b}ᶜ ∈
      MeasureTheory.ae mm_d_mu := by
    rw [MeasureTheory.mem_ae_iff, compl_compl]
    exact mm_db_T_null
  have hall : ∀ᵐ ω ∂mm_d_mu,
      ω ∉ {ω : ℕ → Bool | ∃ N b, ∀ t, N ≤ t → ω t = b} :=
    Filter.eventually_mem_set.mpr hmem
  refine hall.mono fun ω hω hex => hω ?_
  obtain ⟨l, hl⟩ := hex
  exact mm_db_conv_imp_mem ω l hl

/-- **Square-summable steps cannot be dropped** (boundary example; not in the source). On the
space of coin sequences `ℕ → Bool` there are a probability measure, a filtration and a model on
one coordinate (the zero map, steps `1`, no delays, noise `±1`) such that the update holds,
every delayed index tends to infinity, the measurability conditions of Assumption 2(a)-(c) hold,
the noise satisfies `IsCenteredNoise` with the envelope `1 + 0 * M₁(t) ^ 2`, the steps lie in
`[0, 1]` and have divergent sums, the zero map satisfies Assumption 4 with fixed point `0`, and
the iterates are bounded, while no deterministic constant bounds the squared-step partial sums
almost surely (Assumption 3(b) fails); the iterates converge to `0` on no path, and almost surely
they have no limit. The proof's witness is the fair-coin product measure with the filtration of
the first coordinates and the noise `±1` read from the next coordinate. -/
theorem exists_isAsyncIteration_bounded_not_tendsto :
    ∃ (μ : Measure (ℕ → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (F : (Unit → ℝ) → Unit → ℝ) (α w : Unit → ℕ → (ℕ → Bool) → ℝ)
      (τ : Unit → Unit → ℕ → (ℕ → Bool) → ℕ) (x : ℕ → (ℕ → Bool) → Unit → ℝ),
      IsProbabilityMeasure μ ∧ IsAsyncIteration F α w τ x ∧ (∀ i j t ω, τ i j t ω ≤ t) ∧
      (∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop) ∧
      StronglyMeasurable[ℱ 0] (x 0) ∧ (∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t)) ∧
      (∀ i, StronglyAdapted ℱ (α i)) ∧ (∀ i j t, Measurable[ℱ t] (τ i j t)) ∧
      (∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
        fun ω => 1 + 0 * runMax (fun _ => 1) (fun s => x s ω) t ^ 2) ∧
      (∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop) ∧
      (¬∃ C : ℝ, ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C) ∧
      Monotone F ∧ Continuous F ∧ F 0 = 0 ∧ (∀ y, F y = y → y = 0) ∧
      (∀ y r, 0 < r → (fun i => F y i - r) ≤ F (fun i => y i - r) ∧
        F (fun i => y i - r) ≤ F (fun i => y i + r) ∧
        F (fun i => y i + r) ≤ fun i => F y i + r) ∧
      (∀ᵐ ω ∂μ, ∃ K, ∀ t i, |x t ω i| ≤ K) ∧
      (∀ ω, ¬Tendsto (fun t => x t ω) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂μ, ¬∃ l, Tendsto (fun t => x t ω) atTop (𝓝 l) := by
  refine ⟨mm_d_mu, MeasureTheory.Filtration.piLE, mm_d_F, mm_d_alpha, mm_d_w,
    mm_d_tau, mm_d_x, mm_db_prob, mm_d_iter, mm_d_tau_le,
    Eventually.of_forall fun ω i j => mm_d_tau_tendsto i j ω,
    mm_d_x0_meas _, fun i t => mm_db_w_meas i t,
    fun i => mm_d_alpha_adapted _ i, fun i j t => mm_d_tau_meas _ i j t,
    fun i t => mm_db_centered i t,
    Eventually.of_forall fun ω i t => mm_d_alpha_mem i t ω,
    Eventually.of_forall fun ω i => mm_d_alpha_div i ω, mm_db_nosq,
    mm_d_F_mono, mm_d_F_cont, mm_d_F_fix, mm_d_F_uniq, mm_d_F_4d,
    Eventually.of_forall fun ω => ⟨1, fun t i => mm_d_bounded t ω i⟩,
    mm_d_not_tendsto_zero, mm_db_ae_not_tendsto⟩

end Boundary

end Cslib.MachineLearning.StochasticApproximation.MonotoneMap
