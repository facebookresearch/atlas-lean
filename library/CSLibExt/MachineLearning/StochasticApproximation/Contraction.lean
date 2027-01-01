/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.Boundedness

/-!
# Convergence of asynchronous stochastic approximation under a weighted contraction

Tsitsiklis (1994), Theorem 3 (p. 189) and its proof (Section 6, pp. 195-196): for the
asynchronous update with nonfuture reads, Assumption 1 (every delayed index `τ i j t` tends to
infinity), Assumption 2 (measurability, and the noise contract `IsCenteredNoise` with the
envelope `A + B * M₁(t) ^ 2`), steps in `[0, 1]`, Assumption 3 and Assumption 5 (positive
weights `v`, `0 ≤ β < 1` and `‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y`), the iterates
converge to `xstar` almost surely. As in `ae_bounded_of_growth`, the iteration map is assumed
Borel measurable. Assumption 5 bounds only distances to `xstar`, and `xstar` is then the unique
fixed point of `F` (`apply_eq_of_contraction`, `eq_of_apply_eq_of_contraction`).

The proof follows the source. Assumption 5 gives the growth bound (9) of Assumption 6
(`weightedMaxNorm_apply_le_of_contraction`), so Theorem 1 bounds the iterates almost surely. On
bounded paths the noise envelope is bounded, and Lemmas 1 and 2 give one restart threshold for
all coordinates (`ae_uniform_tail_restart_of_bounded`). Along such a path, Lemma 8
(`abs_sub_sub_restart_le`) keeps each coordinate near `xstar` plus the restarted noise, and the
box-shrinking step (`box_shrink`) turns a late bound `D` on `‖x(t) - xstar‖_v` into the bound
`β (1 + 2ε) D` (`tendsto_of_contraction_of_restart_tail`).

The source takes `xstar = 0` and unit weights without loss of generality; the statements here
keep a general `xstar` and general positive weights. The last comparison of the source's proof,
`β (1 + ε) D < β (1 + 2ε) D`, needs `β > 0`; the proof works with `max β (1 / 2)`, which also
satisfies Assumption 5.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16
  (1994), 185-202.
* T. Jaakkola, M. I. Jordan and S. P. Singh, *On the convergence of stochastic iterative dynamic
  programming algorithms*, MIT A.I. Memo No. 1441 (1993), Theorem 1: a related theorem for a
  weighted maximum-norm contraction, with separate gains for the iterate and the noise, no
  delays and almost surely finite square sums of the gains. It is a topic reference, not the
  statement formalized here.
-/

@[expose] public section

open MeasureTheory Filter Topology

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging

open Cslib.MachineLearning.StochasticApproximation.ScaledIterate

open Cslib.MachineLearning.StochasticApproximation.Boundedness

namespace Cslib.MachineLearning.StochasticApproximation.Contraction

variable {Ω ι : Type*}

section Map

/-- For finitely many coordinates and positive weights `v`, the weighted max norm is definite:
if `‖a - b‖_v = 0` then `a = b`. -/
private theorem eq_of_weightedMaxNorm_sub_eq_zero [Finite ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {a b : ι → ℝ} (h : weightedMaxNorm v (a - b) = 0) : a = b := by
  funext i
  have hci := abs_le_mul_weightedMaxNorm hv (a - b) i
  rw [h, mul_zero] at hci
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hci)

/-- For finitely many coordinates and positive weights `v`, a bound `D` on the weighted max norm of
`y` bounds each `|y i|` by `v i * D`. -/
private theorem abs_le_of_weightedMaxNorm_le [Finite ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {y : ι → ℝ} {D : ℝ} (h : weightedMaxNorm v y ≤ D) (i : ι) : |y i| ≤ v i * D :=
  (abs_le_mul_weightedMaxNorm hv y i).trans (mul_le_mul_of_nonneg_left h (hv i).le)

/-- **The center of Assumption 5 is a fixed point.** For finitely many coordinates and positive
weights `v`, if `‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y` (Tsitsiklis 1994,
Assumption 5, eq. (8)), then `F xstar = xstar`, for any real `β`. -/
theorem apply_eq_of_contraction [Finite ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {F : (ι → ℝ) → ι → ℝ} {xstar : ι → ℝ} {β : ℝ}
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar)) :
    F xstar = xstar := by
  have h0 : weightedMaxNorm v (0 : ι → ℝ) = 0 :=
    (weightedMaxNorm_le hv le_rfl (by simp)).antisymm (weightedMaxNorm_nonneg hv 0)
  exact eq_of_weightedMaxNorm_sub_eq_zero hv
    (le_antisymm (by simpa [h0] using hF xstar) (weightedMaxNorm_nonneg hv _))

/-- **The fixed point is unique.** For finitely many coordinates, positive weights `v` and
`β < 1`, if `‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y` (Tsitsiklis 1994, Assumption 5),
then every `y` with `F y = y` equals `xstar`. -/
theorem eq_of_apply_eq_of_contraction [Finite ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {F : (ι → ℝ) → ι → ℝ} {xstar : ι → ℝ} {β : ℝ} (hβ1 : β < 1)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar))
    {y : ι → ℝ} (hy : F y = y) : y = xstar := by
  have h := hF y
  rw [hy] at h
  have hnn := weightedMaxNorm_nonneg hv (y - xstar)
  exact eq_of_weightedMaxNorm_sub_eq_zero hv (le_antisymm (by nlinarith) hnn)

/-- **Assumption 5 gives the growth bound (9)** (Tsitsiklis 1994, proof of Theorem 3, p. 195,
where Theorem 1 is applied). For finitely many coordinates, positive weights `v` and `β ≥ 0`, if
`‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y`, then
`‖F y‖_v ≤ β ‖y‖_v + (1 + β) ‖xstar‖_v` for every `y`: Assumption 6 with the same `v` and `β`
and `D = (1 + β) ‖xstar‖_v`. -/
theorem weightedMaxNorm_apply_le_of_contraction [Finite ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {F : (ι → ℝ) → ι → ℝ} {xstar : ι → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar))
    (y : ι → ℝ) :
    weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + (1 + β) * weightedMaxNorm v xstar := by
  have hNy : 0 ≤ weightedMaxNorm v y := weightedMaxNorm_nonneg hv y
  have hNx : 0 ≤ weightedMaxNorm v xstar := weightedMaxNorm_nonneg hv xstar
  have hdiff : weightedMaxNorm v (y - xstar) ≤ weightedMaxNorm v y + weightedMaxNorm v xstar := by
    refine weightedMaxNorm_le hv (add_nonneg hNy hNx) fun j => ?_
    rw [Pi.sub_apply, mul_add]
    exact (abs_sub _ _).trans
      (add_le_add (abs_le_mul_weightedMaxNorm hv y j) (abs_le_mul_weightedMaxNorm hv xstar j))
  refine weightedMaxNorm_le hv (by positivity) fun i => ?_
  have hFy := abs_le_of_weightedMaxNorm_le hv
    ((hF y).trans (mul_le_mul_of_nonneg_left hdiff hβ)) i
  have hstar := abs_le_mul_weightedMaxNorm hv xstar i
  have htri := abs_sub_abs_le_abs_sub (F y i) (xstar i)
  rw [Pi.sub_apply] at hFy
  linarith only [hFy, hstar, htri]

end Map

section Pathwise

/-- **Products of `1 - a` vanish** (Tsitsiklis 1994, p. 195: Assumption 3(a) makes the infinite
product of `1 - α_i(τ)` vanish). If `a t ∈ [0, 1]` for every `t` and the partial sums of `a`
tend to infinity, then for every start `t₀` the products `∏ s < n, (1 - a (t₀ + s))` tend
to `0`. -/
theorem tendsto_prod_one_sub_of_tendsto_sum {a : ℕ → ℝ} (ha : ∀ t, a t ∈ Set.Icc (0 : ℝ) 1)
    (hdiv : Tendsto (fun n => ∑ t ∈ Finset.range n, a t) atTop atTop) (t₀ : ℕ) :
    Tendsto (fun n => ∏ s ∈ Finset.range n, (1 - a (t₀ + s))) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => ∑ s ∈ Finset.range n, a (t₀ + s)) atTop atTop := by
    have h := (tendsto_add_atTop_iff_nat t₀).2 hdiv
    simp_rw [add_comm _ t₀, Finset.sum_range_add] at h
    simpa using tendsto_atTop_add_const_left _ (-∑ t ∈ Finset.range t₀, a t) h
  have h0 (s : ℕ) : 0 ≤ 1 - a (t₀ + s) := sub_nonneg.2 (ha _).2
  refine squeeze_zero (fun n => Finset.prod_nonneg fun s _ => h0 s) (fun n => ?_)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hs)
  simp only [Function.comp, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun s _ => h0 s) fun s _ => Real.one_sub_le_exp_neg _

/-- **Lemma 8** (Tsitsiklis 1994, p. 196, eq. (25)), centered at `xstar` and with weights `v`.
For finitely many coordinates, let `x` follow the asynchronous update, with positive weights
`v`, `β ≥ 0` and `‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y`, and with steps in `[0, 1]`
along the path `ω`. If `‖x(t₀) - xstar‖_v ≤ D` and every state read at a time `t₀ + n` lies
within `D` of `xstar` in `‖·‖_v`, then at every time `t₀ + n` each coordinate differs from
`xstar i` plus the noise restarted at `t₀` by at most `v i * Y(n)`, where
`Y(n) = β D + (1 - β) D ∏ s < n, (1 - α i (t₀ + s))` solves the recursion (24) from
`Y(0) = D`. -/
theorem abs_sub_sub_restart_le [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ}
    {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} {v xstar : ι → ℝ} {β D : ℝ}
    (hx : IsAsyncIteration F α w τ x) (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar))
    {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1) {t₀ : ℕ}
    (h0 : weightedMaxNorm v (x t₀ ω - xstar) ≤ D)
    (hdel : ∀ i n, weightedMaxNorm v (delayedState x τ i (t₀ + n) ω - xstar) ≤ D)
    (i : ι) (n : ℕ) :
    |x (t₀ + n) ω i - xstar i - restart (α i) (w i) t₀ n ω| ≤
      v i * (β * D + (1 - β) * D * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω)) := by
  induction n with
  | zero => simpa [restart, ← add_mul] using abs_le_of_weightedMaxNorm_le hv h0 i
  | succ n ih =>
    obtain ⟨ha0, ha1⟩ := hα i (t₀ + n)
    have hFb := abs_le_of_weightedMaxNorm_le hv
      ((hF _).trans (mul_le_mul_of_nonneg_left (hdel i n) hβ)) i
    have he : x (t₀ + (n + 1)) ω i - xstar i - restart (α i) (w i) t₀ (n + 1) ω =
        (1 - α i (t₀ + n) ω) * (x (t₀ + n) ω i - xstar i - restart (α i) (w i) t₀ n ω) +
          α i (t₀ + n) ω * (F (delayedState x τ i (t₀ + n) ω) - xstar) i := by
      rw [← add_assoc, hx, restart, Pi.sub_apply]
      ring
    rw [he, Finset.prod_range_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ha1), abs_of_nonneg ha0]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 ha1))
      (mul_le_mul_of_nonneg_left hFb ha0)).trans_eq ?_
    ring

/-- **Box-shrinking step** (Tsitsiklis 1994, proof of Theorem 3, pp. 195-196). For finitely many
coordinates, let `x` follow the asynchronous update, with positive weights `v`, `β > 0` and
`‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y`. Along a path `ω` on which the steps lie in
`[0, 1]` and have divergent sums, every delayed index `τ i j t` tends to infinity
(Assumption 1), and for every `δ > 0` the noise restarted at any late enough time stays within
`δ` of `0` in every coordinate, let `ε > 0`, `D > 0` and `‖x(t) - xstar‖_v ≤ D` for every
`t ≥ T`. Then `‖x(t) - xstar‖_v ≤ β (1 + 2ε) D` for every late enough `t`. -/
theorem box_shrink [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ}
    {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} {v xstar : ι → ℝ} {β ε D : ℝ}
    (hx : IsAsyncIteration F α w τ x) (hv : ∀ i, 0 < v i) (hβ : 0 < β)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar))
    {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hτ_lim : ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hW : ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n, |restart (α i) (w i) t₀ n ω| ≤ δ)
    (hε : 0 < ε) (hD : 0 < D) {T : ℕ}
    (hT : ∀ t ≥ T, weightedMaxNorm v (x t ω - xstar) ≤ D) :
    ∃ T', ∀ t ≥ T', weightedMaxNorm v (x t ω - xstar) ≤ β * (1 + 2 * ε) * D := by
  have hnoise : ∀ᶠ t₀ in atTop, ∀ i n, |restart (α i) (w i) t₀ n ω| ≤ v i * (ε * β * D) :=
    eventually_all.2 fun i => by
      obtain ⟨T, hT⟩ := hW _ (mul_pos (hv i) (by positivity : 0 < ε * β * D))
      exact eventually_atTop.2 ⟨T, hT i⟩
  have hτ : ∀ᶠ t in atTop, ∀ i j, T ≤ τ i j t ω :=
    eventually_all.2 fun i => eventually_all.2 fun j => (hτ_lim i j).eventually_ge_atTop T
  obtain ⟨t₀, ht₀, hnoise₀, hdelay⟩ := ((eventually_ge_atTop T).and
    (hnoise.and (eventually_forall_ge_atTop.2 hτ))).exists
  have hdel i n : weightedMaxNorm v (delayedState x τ i (t₀ + n) ω - xstar) ≤ D :=
    weightedMaxNorm_le hv hD.le fun j =>
      abs_le_of_weightedMaxNorm_le hv (hT _ (hdelay _ (Nat.le_add_right ..) i j)) j
  have hprod : ∀ᶠ n in atTop, ∀ i,
      (1 - β) * D * ∏ s ∈ Finset.range n, (1 - α i (t₀ + s) ω) ≤ ε * β * D :=
    eventually_all.2 fun i => by
      have h := (tendsto_prod_one_sub_of_tendsto_sum (hα i) (hα_div i) t₀).const_mul ((1 - β) * D)
      rw [mul_zero] at h
      exact h.eventually_le_const (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hprod
  refine ⟨t₀ + N, fun t ht => weightedMaxNorm_le hv (by positivity) fun i => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (by omega : t₀ ≤ t)
  have hpath := abs_sub_sub_restart_le hx hv hβ.le hF hα (hT t₀ ht₀) hdel i n
  have htail := mul_le_mul_of_nonneg_left (hN n (by omega) i) (hv i).le
  have htri := abs_sub_abs_le_abs_sub (x (t₀ + n) ω i - xstar i) (restart (α i) (w i) t₀ n ω)
  rw [Pi.sub_apply]
  linarith only [hpath, htail, htri, hnoise₀ i n]

/-- **Theorem 3 along one path** (Tsitsiklis 1994, proof of Theorem 3, pp. 195-196). For finitely
many coordinates, let `x` follow the asynchronous update, with positive weights `v`, `β < 1` and
`‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y`. Along a path `ω` on which the steps lie in
`[0, 1]` and have divergent sums, every delayed index tends to infinity, for every `δ > 0` the
noise restarted at any late enough time stays within `δ` of `0` in every coordinate, and the
iterates are bounded, `x(t)` converges to `xstar`. -/
theorem tendsto_of_contraction_of_restart_tail [Finite ι] {F : (ι → ℝ) → ι → ℝ}
    {α w : ι → ℕ → Ω → ℝ} {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ} {v xstar : ι → ℝ}
    {β : ℝ} (hx : IsAsyncIteration F α w τ x) (hv : ∀ i, 0 < v i) (hβ1 : β < 1)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar))
    {ω : Ω} (hα : ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hτ_lim : ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hW : ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n, |restart (α i) (w i) t₀ n ω| ≤ δ)
    (hbdd : ∃ K, ∀ t i, |x t ω i| ≤ K) :
    Tendsto (fun t => x t ω) atTop (𝓝 xstar) := by
  obtain ⟨β', hββ', hβ'0, hβ'1⟩ : ∃ β', β ≤ β' ∧ 0 < β' ∧ β' < 1 :=
    ⟨max β (1 / 2), le_max_left _ _, by positivity, max_lt hβ1 (by norm_num)⟩
  have hF' y : weightedMaxNorm v (F y - xstar) ≤ β' * weightedMaxNorm v (y - xstar) :=
    (hF y).trans (mul_le_mul_of_nonneg_right hββ' (weightedMaxNorm_nonneg hv _))
  have hq : β' * (1 + 2 * ((1 - β') / (4 * β'))) = (1 + β') / 2 := by
    field_simp
    ring
  obtain ⟨K, hK⟩ := hbdd
  obtain ⟨M, hM⟩ := Finite.bddAbove_range fun i => (K + |xstar i|) / v i
  have hiter n : ∃ T, ∀ t ≥ T,
      weightedMaxNorm v (x t ω - xstar) ≤ ((1 + β') / 2) ^ n * max M 1 := by
    induction n with
    | zero =>
      refine ⟨0, fun t _ => weightedMaxNorm_le hv (by positivity) fun i => ?_⟩
      have h := (hM (Set.mem_range_self i)).trans (le_max_left M 1)
      rw [div_le_iff₀' (hv i)] at h
      rw [pow_zero, one_mul]
      exact (abs_sub _ _).trans ((add_le_add_left (hK t i) _).trans h)
    | succ n ih =>
      obtain ⟨T, hT⟩ := ih
      have h := box_shrink hx hv hβ'0 hF' hα hα_div hτ_lim hW
        (div_pos (sub_pos.2 hβ'1) (by positivity : 0 < 4 * β')) (by positivity) hT
      rwa [hq, ← mul_assoc, ← pow_succ'] at h
  have hN : Tendsto (fun t => weightedMaxNorm v (x t ω - xstar)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun t =>
      ha.trans_le (weightedMaxNorm_nonneg hv _), fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ (1 + β') / 2)
      (by linarith)).mul_const (max M 1)).eventually_lt_const (by simpa using ha)).exists
    obtain ⟨T, hT⟩ := hiter n
    exact eventually_atTop.2 ⟨T, fun t ht => (hT t ht).trans_lt hn⟩
  exact tendsto_pi_nhds.2 fun i => tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm
    (fun t => abs_le_mul_weightedMaxNorm hv (x t ω - xstar) i) (by simpa using hN.const_mul (v i))

end Pathwise

section Main

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
  [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ} {τ : ι → ι → ℕ → Ω → ℕ}
  {x : ℕ → Ω → ι → ℝ} {v xstar : ι → ℝ} {β A B C : ℝ}

/-- **Noise averaging on bounded paths** (Tsitsiklis 1994, proofs of Theorems 2 and 3: Lemma 1
for the processes (22) and (23), restarted as in Lemma 2). On a probability space with a
filtration `ℱ` indexed by `ℕ`, for finitely many coordinates, let the iterates be adapted, the
noise be `ℱ (t + 1)`-measurable and satisfy `IsCenteredNoise` with the envelope
`A + B * M₁(t) ^ 2`, and the steps be adapted, lie in `[0, 1]` and have divergent sums, with
every squared-step partial sum at most the deterministic `C`. If the iterates are bounded almost
surely, then almost surely, for every `δ > 0`, one time `T` serves all coordinates: the noise
restarted at any `t₀ ≥ T` stays within `δ` of `0` forever. -/
theorem ae_uniform_tail_restart_of_bounded (hx_adapted : StronglyAdapted ℱ x)
    (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i))
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hbdd : ∀ᵐ ω ∂μ, ∃ K, ∀ t i, |x t ω i| ≤ K) :
    ∀ᵐ ω ∂μ, ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n, |restart (α i) (w i) t₀ n ω| ≤ δ := by
  have hmain := ae_tendsto_zero_and_uniform_tail_fintype
    (W := fun i t ω => restart (α i) (w i) 0 t ω)
    (B := fun i t ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    hα_adapted
    (fun _ t =>
      (((stronglyAdapted_runMax hx_adapted (fun _ => 1) t).pow 2).const_mul B).const_add A)
    hw_meas hw hα01 hα_div hα_sq ?_ (.of_forall fun ω i t => by simp [restart])
  · filter_upwards [hmain] with ω hω using hω.2
  filter_upwards [hbdd] with ω ⟨K, hK⟩ i
  refine ⟨A + |B| * |K| ^ 2, Set.forall_mem_range.2 fun t => add_le_add_right ?_ _⟩
  have h0 : 0 ≤ runMax (fun _ => 1) (fun s => x s ω) t :=
    (weightedMaxNorm_nonneg (fun _ => one_pos) _).trans
      (weightedMaxNorm_le_runMax _ _ (Nat.zero_le t))
  have h1 : runMax (fun _ => 1) (fun s => x s ω) t ≤ |K| := runMax_le _ _ fun s _ =>
    weightedMaxNorm_le (fun _ => one_pos) (abs_nonneg K) fun i =>
      by simpa using (hK s i).trans (le_abs_self K)
  exact (mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (abs_nonneg B))

/-- **Tsitsiklis (1994), Theorem 3.** On a probability space with a filtration `ℱ` indexed by
`ℕ`, for finitely many coordinates, let `x` follow the asynchronous update with nonfuture reads,
with every delayed index `τ i j t` tending to infinity almost surely (Assumption 1), with `x 0`,
`α`, `τ` and `w` measurable as in Assumption 2(a)-(c), noise satisfying Assumption 2(d)-(e) in
the form `IsCenteredNoise` with the envelope `A + B * M₁(t) ^ 2`, steps in `[0, 1]`,
Assumption 3 (divergent step sums, every squared-step partial sum at most the deterministic
`C`), Assumption 5 (positive weights `v`, `0 ≤ β < 1` and `‖F y - xstar‖_v ≤ β ‖y - xstar‖_v`
for every `y`) and a Borel iteration map. Then almost surely `x(t)` converges to `xstar`. -/
theorem ae_tendsto_of_contraction
    (hx : IsAsyncIteration F α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hF_meas : Measurable F)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 xstar) := by
  have hbdd := ae_bounded_of_growth hx hτ_le hx0 hw_meas hα_adapted hτ_meas hF_meas hw hα01 hα_div
    hα_sq hv hβ hβ1 (weightedMaxNorm_apply_le_of_contraction hv hβ hF)
  have htail := ae_uniform_tail_restart_of_bounded
    (hx.stronglyAdapted hF_meas hx0 hα_adapted hw_meas hτ_meas hτ_le) hw_meas hα_adapted hw hα01
    hα_div hα_sq hbdd
  filter_upwards [hbdd, htail, hα01, hα_div, hτ_lim] with ω hK hW hα hαd hτl
  exact tendsto_of_contraction_of_restart_tail hx hv hβ1 hF hα hαd hτl hW hK

end Main

end Cslib.MachineLearning.StochasticApproximation.Contraction
