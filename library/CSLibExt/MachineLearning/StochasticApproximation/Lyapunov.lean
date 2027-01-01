/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.Boundedness
public import CSLibExt.MachineLearning.StochasticApproximation.Contraction
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Stochastic approximation with a Lyapunov function

Synchronous stochastic approximation $x_{t+1} = x_t + \alpha_t (d_t + w_t)$ in $\mathbb R^\iota$,
for a finite set $\iota$: one random step $\alpha_t \in [0, 1]$ for all coordinates, a drift $d_t$
known at time $t$ and a noise $w_t$ that is centred given the past.

* `ae_tendsto_of_lyapunov`: if a function $V \ge 0$, Lipschitz for the maximum norm and at least
  $c\|x - x^*\|$, decreases along one noiseless step from any point,
  $V(y + \alpha_t(x_t + d_t - y)) \le (1 - \kappa\alpha_t) V(y) + C\alpha_t\|x_t - y\|$, and the
  conditional variance of the noise is at most $A + B \max_{s \le t} V(x_s)^2$, then almost
  surely $V(x_t)$ stays bounded and $x_t \to x^*$.
* `ae_tendsto_of_seminorm_contraction`: if $F$ contracts towards $x^*$ in some norm on
  $\mathbb R^\iota$, the iterates $x_{t+1} = x_t + \alpha_t(F(x_t) - x_t + w_t)$ converge to $x^*$
  almost surely. The norm need not be a weighted maximum norm.

## Implementation notes

Both proofs work along paths. The iterate minus the average of the noise restarted at a time $t_0$
follows the noiseless update from $t_0$ on, so the inequality on $V$ applies to it. For boundedness
the noise is first divided by the box radius of the running maximum of $V(x_t)$, which moves to the
least power of $2$ above that maximum when the maximum exceeds twice the radius; once the restarted
scaled noise stays small, the radius stops growing. With bounded iterates the restarted noise itself
becomes small, and $V(x_t)$ tends to $0$. The norm of the second theorem is a definite seminorm; its
equivalence with the maximum norm is proved here.

## References

* [J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16
  (1994), 185–202][tsitsiklis1994asynchronous] (not read; unverified).
* Z. Chen, S. T. Maguluri, S. Shakkottai and K. Shanmugam, *Finite-Sample Analysis of Contractive
  Stochastic Approximation Using Smooth Convex Envelopes*, Advances in Neural Information
  Processing Systems 33, 2020 (not read; unverified).
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.Boundedness
open Cslib.MachineLearning.StochasticApproximation.Contraction
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

namespace Cslib.MachineLearning.StochasticApproximation.Lyapunov

variable {Ω ι : Type*} [Fintype ι]

/-! ### Deterministic steps along one path -/

-- The vector of restarted averages `W(t₀ + n; t₀)` of the noise, one coordinate at a time.
private noncomputable def rv (α : ℕ → Ω → ℝ) (w : ℕ → Ω → ι → ℝ) (t₀ n : ℕ) (ω : Ω) : ι → ℝ :=
  fun i => restart α (fun t ω => w t ω i) t₀ n ω

omit [Fintype ι] in
-- The restarted averages start at `0`.
private lemma rv_zero (α : ℕ → Ω → ℝ) (w : ℕ → Ω → ι → ℝ) (t₀ : ℕ) (ω : Ω) :
    rv α w t₀ 0 ω = 0 := rfl

omit [Fintype ι] in
-- One step of the restarted averages.
private lemma rv_succ (α : ℕ → Ω → ℝ) (w : ℕ → Ω → ι → ℝ) (t₀ n : ℕ) (ω : Ω) :
    rv α w t₀ (n + 1) ω =
      (1 - α (t₀ + n) ω) • rv α w t₀ n ω + α (t₀ + n) ω • w (t₀ + n) ω := by
  funext i
  simp [rv, restart]

omit [Fintype ι] in
-- The iterate minus the restarted noise follows the noiseless update:
-- `y⁺ = y + α (x + d - y)` for `y = x - g W` when the noise is `g` times the averaged one.
private lemma shifted_step {x d w : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ℝ}
    (hx : ∀ t ω, x (t + 1) ω = x t ω + α t ω • (d t ω + w t ω)) (ω : Ω) (t₀ n : ℕ) {g : ℝ}
    (W W' : ι → ℝ) (hW' : g • W' = (1 - α (t₀ + n) ω) • (g • W) + α (t₀ + n) ω • w (t₀ + n) ω) :
    x (t₀ + n + 1) ω - g • W' = (x (t₀ + n) ω - g • W) +
      α (t₀ + n) ω • (x (t₀ + n) ω + d (t₀ + n) ω - (x (t₀ + n) ω - g • W)) := by
  rw [hx, hW']
  module

-- The running maximum `max_{s ≤ t} V(x_s)` along the path `ω`.
private noncomputable def vmax (V : (ι → ℝ) → ℝ) (x : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (range (t + 1)).sup' nonempty_range_add_one fun s => V (x s ω)

-- The box radius of the running maximum, with `G₀ = 1` and `ε = 1`: it is kept while the maximum is
-- at most twice the radius, and otherwise moves to the least power of `2` above the maximum.
private noncomputable def box (V : (ι → ℝ) → ℝ) (x : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  boxRadius 1 1 (fun s => vmax V x s ω) t

omit [Fintype ι] in
-- Each value is below the running maximum.
private lemma le_vmax (V : (ι → ℝ) → ℝ) (x : ℕ → Ω → ι → ℝ) {s t : ℕ} (hst : s ≤ t) (ω : Ω) :
    V (x s ω) ≤ vmax V x t ω :=
  le_sup' (fun s => V (x s ω)) (mem_range.2 (Nat.lt_succ_of_le hst))

omit [Fintype ι] in
-- The running maximum is below every bound of the values.
private lemma vmax_le (V : (ι → ℝ) → ℝ) (x : ℕ → Ω → ι → ℝ) {t : ℕ} {ω : Ω} {r : ℝ}
    (h : ∀ s ≤ t, V (x s ω) ≤ r) : vmax V x t ω ≤ r :=
  sup'_le _ _ fun s hs => h s (Nat.le_of_lt_succ (mem_range.1 hs))

-- While the restarted scaled noise stays below `δ`, the box radius found at a start `t₀` with
-- `M(t₀) ≤ G(t₀)` never changes: `y = x - G W` stays in the sublevel set `V ≤ G`.
private lemma box_freeze {x d w : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ℝ} {V : (ι → ℝ) → ℝ}
    {κ C L δ : ℝ} (hx : ∀ t ω, x (t + 1) ω = x t ω + α t ω • (d t ω + w t ω)) (ω : Ω)
    (hα : ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1)
    (hVL : ∀ y z, V y ≤ V z + L * ‖y - z‖) (hκ1 : κ ≤ 1) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hCδ : C * δ ≤ κ) (hLδ : L * δ ≤ 1)
    (hH : ∀ t y, V (y + α t ω • (x t ω + d t ω - y)) ≤
      (1 - κ * α t ω) * V y + C * α t ω * ‖x t ω - y‖)
    {t₀ : ℕ} (ht₀ : vmax V x t₀ ω ≤ box V x t₀ ω)
    (hW : ∀ n, ‖rv α (fun t ω i => w t ω i / box V x t ω) t₀ n ω‖ ≤ δ) (n : ℕ) :
    box V x (t₀ + n) ω = box V x t₀ ω := by
  set g := box V x t₀ ω with hg
  have hg1 : 1 ≤ g := le_boxRadius one_pos one_pos _ t₀
  have hg0 : 0 < g := by linarith
  set R := fun n => rv α (fun t ω i => w t ω i / box V x t ω) t₀ n ω with hR
  have key : ∀ n, box V x (t₀ + n) ω = g ∧ V (x (t₀ + n) ω - g • R n) ≤ g ∧
      vmax V x (t₀ + n) ω ≤ 2 * g := by
    intro n
    induction n with
    | zero =>
      refine ⟨rfl, ?_, by simp only [add_zero]; linarith⟩
      simp only [hR, rv_zero, smul_zero, sub_zero, add_zero]
      exact (le_vmax V x le_rfl ω).trans ht₀
    | succ n ih =>
      obtain ⟨hbox, hY, hM⟩ := ih
      have ha0 := (hα (t₀ + n)).1
      have ha1 := (hα (t₀ + n)).2
      -- The restarted noise, rescaled by the frozen radius `g`.
      have hRs : g • R (n + 1) =
          (1 - α (t₀ + n) ω) • (g • R n) + α (t₀ + n) ω • w (t₀ + n) ω := by
        simp only [hR, rv_succ]
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbox]
        field_simp
      have hstep := shifted_step hx ω t₀ n (R n) (R (n + 1)) hRs
      have hnR : ∀ k, ‖g • R k‖ ≤ g * δ := fun k => by
        rw [norm_smul, Real.norm_of_nonneg hg0.le]
        exact mul_le_mul_of_nonneg_left (hW k) hg0.le
      -- The sublevel set `V ≤ g` is kept.
      have hY' : V (x (t₀ + n + 1) ω - g • R (n + 1)) ≤ g := by
        rw [hstep]
        refine (hH (t₀ + n) _).trans ?_
        have e : x (t₀ + n) ω - (x (t₀ + n) ω - g • R n) = g • R n := by abel
        rw [e]
        have h1 : 0 ≤ 1 - κ * α (t₀ + n) ω := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left hY h1
        have h3 := mul_le_mul_of_nonneg_left (hnR n) (mul_nonneg hC ha0)
        nlinarith [mul_nonneg ha0 hg0.le]
      have hVx : V (x (t₀ + n + 1) ω) ≤ 2 * g := by
        have h1 := hVL (x (t₀ + n + 1) ω) (x (t₀ + n + 1) ω - g • R (n + 1))
        have e : x (t₀ + n + 1) ω - (x (t₀ + n + 1) ω - g • R (n + 1)) = g • R (n + 1) := by
          abel
        rw [e] at h1
        have h2 := mul_le_mul_of_nonneg_left (hnR (n + 1)) hL
        nlinarith
      have hM' : vmax V x (t₀ + n + 1) ω ≤ 2 * g := by
        refine vmax_le V x fun s hs => ?_
        rcases Nat.lt_or_ge s (t₀ + n + 1) with h | h
        · exact (le_vmax V x (Nat.le_of_lt_succ h) ω).trans hM
        · have : s = t₀ + n + 1 := by omega
          rw [this]
          exact hVx
      have hbox' : box V x (t₀ + n + 1) ω = g := by
        have hle : vmax V x (t₀ + n + 1) ω ≤ (1 + 1) * box V x (t₀ + n) ω := by
          rw [hbox]
          linarith
        exact (boxRadius_succ_of_le (G₀ := 1) (ε := 1) (M := fun s => vmax V x s ω)
          (t := t₀ + n) hle).trans hbox
      exact ⟨hbox', hY', hM'⟩
  exact (key n).1

-- With the restarted noise below `δ` from `t₀` on, `V(x)` ends below
-- `C δ / κ + L δ + η`, for every `η > 0`.
private lemma eventually_le_of_restart {x d w : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ℝ}
    {V : (ι → ℝ) → ℝ} {κ C L δ η : ℝ}
    (hx : ∀ t ω, x (t + 1) ω = x t ω + α t ω • (d t ω + w t ω)) (ω : Ω)
    (hα : ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : Tendsto (fun n => ∑ t ∈ range n, α t ω) atTop atTop)
    (hVL : ∀ y z, V y ≤ V z + L * ‖y - z‖) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 ≤ C)
    (hL : 0 ≤ L)
    (hH : ∀ t y, V (y + α t ω • (x t ω + d t ω - y)) ≤
      (1 - κ * α t ω) * V y + C * α t ω * ‖x t ω - y‖)
    {t₀ : ℕ} (hW : ∀ n, ‖rv α w t₀ n ω‖ ≤ δ) (hη : 0 < η) :
    ∀ᶠ n in atTop, V (x (t₀ + n) ω) ≤ C * δ / κ + L * δ + η := by
  set R := fun n => rv α w t₀ n ω with hR
  set b := C * δ / κ with hb
  set Y := fun n => x (t₀ + n) ω - (1 : ℝ) • R n with hY
  -- `V(y) - b` contracts by the factor `1 - κ α`.
  have hz : ∀ n, V (Y (n + 1)) - b ≤ (1 - κ * α (t₀ + n) ω) * (V (Y n) - b) := by
    intro n
    have hRs : (1 : ℝ) • R (n + 1) =
        (1 - α (t₀ + n) ω) • ((1 : ℝ) • R n) + α (t₀ + n) ω • w (t₀ + n) ω := by
      simp only [one_smul, hR, rv_succ]
    have hstep := shifted_step hx ω t₀ n (R n) (R (n + 1)) hRs
    have h1 : V (Y (n + 1)) ≤ (1 - κ * α (t₀ + n) ω) * V (Y n) + C * α (t₀ + n) ω * δ := by
      have hYs : Y (n + 1) = x (t₀ + n + 1) ω - (1 : ℝ) • R (n + 1) := rfl
      rw [hYs, hstep]
      refine (hH (t₀ + n) _).trans ?_
      have e : x (t₀ + n) ω - (x (t₀ + n) ω - (1 : ℝ) • R n) = R n := by
        rw [one_smul]
        abel
      rw [e]
      have := mul_le_mul_of_nonneg_left (hW n) (mul_nonneg hC (hα (t₀ + n)).1)
      have hYn : Y n = x (t₀ + n) ω - (1 : ℝ) • R n := rfl
      rw [← hYn]
      linarith
    have hκb : κ * b = C * δ := by
      rw [hb]
      field_simp
    have e : κ * α (t₀ + n) ω * b = C * α (t₀ + n) ω * δ := by
      linear_combination α (t₀ + n) ω * hκb
    linarith
  -- The positive part of `V(y) - b` is bounded by a vanishing product.
  set a := fun t => κ * α t ω with ha
  have ha01 : ∀ t, a t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg hκ0.le (hα t).1, by nlinarith [(hα t).1, (hα t).2]⟩
  have hprod : ∀ n, max (V (Y n) - b) 0 ≤
      (∏ s ∈ range n, (1 - a (t₀ + s))) * max (V (Y 0) - b) 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 : 0 ≤ 1 - a (t₀ + n) := by linarith [(ha01 (t₀ + n)).2]
      rw [prod_range_succ]
      calc max (V (Y (n + 1)) - b) 0 ≤ (1 - a (t₀ + n)) * max (V (Y n) - b) 0 := by
            refine max_le ((hz n).trans ?_) (mul_nonneg h0 (le_max_right _ _))
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) h0
        _ ≤ (1 - a (t₀ + n)) * ((∏ s ∈ range n, (1 - a (t₀ + s))) * max (V (Y 0) - b) 0) :=
            mul_le_mul_of_nonneg_left ih h0
        _ = _ := by ring
  have hdiv : Tendsto (fun n => ∑ t ∈ range n, a t) atTop atTop := by
    simp only [ha, ← mul_sum]
    exact hα_div.const_mul_atTop hκ0
  have hlim := (tendsto_prod_one_sub_of_tendsto_sum ha01 hdiv t₀).mul_const
    (max (V (Y 0) - b) 0)
  rw [zero_mul] at hlim
  filter_upwards [hlim.eventually (ge_mem_nhds hη)] with n hn
  have h1 := (le_max_left _ _).trans ((hprod n).trans hn)
  have h2 := hVL (x (t₀ + n) ω) (Y n)
  have e : x (t₀ + n) ω - Y n = R n := by
    simp only [hY, one_smul]
    abel
  rw [e] at h2
  have h3 := mul_le_mul_of_nonneg_left (hW n) hL
  linarith

/-! ### Measurability -/

section Measurability

variable {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}

omit [Fintype ι] in
-- The iterates are adapted.
private lemma stronglyAdapted_x {x d w : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ℝ}
    (hx : ∀ t ω, x (t + 1) ω = x t ω + α t ω • (d t ω + w t ω))
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hd : ∀ t, StronglyMeasurable[ℱ t] (d t))
    (hw : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t)) (hα : StronglyAdapted ℱ α) :
    StronglyAdapted ℱ x := by
  intro t
  induction t with
  | zero => exact hx0
  | succ t ih =>
    have e : x (t + 1) = fun ω => x t ω + α t ω • (d t ω + w t ω) := funext (hx t)
    rw [e]
    have h1 := ih.mono (ℱ.mono (Nat.le_succ t))
    have h2 := (hα t).mono (ℱ.mono (Nat.le_succ t))
    have h3 := (hd t).mono (ℱ.mono (Nat.le_succ t))
    exact h1.add (h2.smul (h3.add (hw t)))

omit [Fintype ι] in
-- The running maximum of `V(x)` is adapted.
private lemma stronglyAdapted_vmax [Finite ι] {x : ℕ → Ω → ι → ℝ} {V : (ι → ℝ) → ℝ}
    (hV : Continuous V) (hx : StronglyAdapted ℱ x) : StronglyAdapted ℱ (vmax V x) := by
  intro t
  let _ : MeasurableSpace Ω := ℱ t
  have h : Measurable fun ω => (range (t + 1)).sup' nonempty_range_add_one fun s => V (x s ω) :=
    Finset.measurable_range_sup'' fun s hs =>
      hV.measurable.comp ((hx s).mono (ℱ.mono hs)).measurable
  exact h.stronglyMeasurable

omit [Fintype ι] in
-- The box radius is adapted.
private lemma stronglyAdapted_box [Finite ι] {x : ℕ → Ω → ι → ℝ} {V : (ι → ℝ) → ℝ}
    (hV : Continuous V) (hx : StronglyAdapted ℱ x) : StronglyAdapted ℱ (box V x) := by
  have hR := stronglyAdapted_vmax hV hx
  intro t
  induction t with
  | zero =>
    change StronglyMeasurable[ℱ 0] fun ω => boxRadius 1 1 (fun s => vmax V x s ω) 0
    simp only [boxRadius_zero]
    exact ((hR 0).measurable.max measurable_const).stronglyMeasurable
  | succ t ih =>
    change StronglyMeasurable[ℱ (t + 1)]
      fun ω => boxRadius 1 1 (fun s => vmax V x s ω) (t + 1)
    simp only [boxRadius_succ]
    apply Measurable.stronglyMeasurable
    have hih : Measurable[ℱ (t + 1)] fun ω => boxRadius 1 1 (fun s => vmax V x s ω) t :=
      (ih.mono (ℱ.mono (Nat.le_succ t))).measurable
    refine Measurable.ite ?_ hih ?_
    · exact measurableSet_le (hR (t + 1)).measurable (hih.const_mul (1 + 1))
    · have hpow : Measurable (fun n : ℕ => (1 : ℝ) * (1 + 1) ^ n) := Measurable.of_discrete
      exact hpow.comp ((measurable_sInf_le_mul_pow one_pos one_pos).comp (hR (t + 1)).measurable)

end Measurability

/-! ### The theorem -/

/-- **Stochastic approximation converges under a Lyapunov function.** Let
$(\mathcal F_t)_{t \ge 0}$ be a filtration on a probability space, let $\iota$ be a finite set and
$\|y\| = \max_i |y_i|$ for $y \in \mathbb R^\iota$. Let random vectors $x_t, d_t, w_t$ in
$\mathbb R^\iota$ and random real steps $\alpha_t$ satisfy $x_{t+1} = x_t + \alpha_t(d_t + w_t)$
for every $t \ge 0$, where $x_0$ is $\mathcal F_0$-measurable, $d_t$ and $\alpha_t$ are
$\mathcal F_t$-measurable and $w_t$ is $\mathcal F_{t+1}$-measurable. Let
$V : \mathbb R^\iota \to \mathbb R$ and $x^* \in \mathbb R^\iota$, and write
$M_t = \max_{s \le t} V(x_s)$. Suppose that:

1. for real constants $A$ and $B$, every coordinate $i$ and every $t$, given $\mathcal F_t$ the
   positive and negative parts of $w_{t,i}$ have equal conditional expectations and $w_{t,i}^2$
   has conditional expectation at most $\max(A + B M_t^2, 0)$ (conditional expectations of
   functions with values in $[0, \infty]$, so no integrability is assumed);
2. almost surely $\alpha_t \in [0, 1]$ for every $t$, $\sum_t \alpha_t = \infty$, and
   $\sum_{t < n} \alpha_t^2 \le C_0$ for every $n$, for a real constant $C_0$;
3. for real constants $L$ and $c > 0$ and all $y, z$,
   $|V(y) - V(z)| \le L\|y - z\|$ and $c\|y - x^*\| \le V(y)$;
4. for real constants $\kappa > 0$ and $C$, almost surely, for every $t$ and every $y$,
   $V(y + \alpha_t(x_t + d_t - y)) \le (1 - \kappa\alpha_t)V(y) + C\alpha_t\|x_t - y\|$.

Then almost surely $V(x_t)$ is bounded over $t$ and $x_t \to x^*$.

Condition 4 asks one noiseless step from any point $y$, driven by the drift at the current
iterate, to decrease $V$ by the factor $1 - \kappa\alpha_t$, up to an error proportional to the
distance from $y$ to the iterate.

Source: derived here. Background: [J. N. Tsitsiklis, *Asynchronous stochastic approximation and
Q-learning*, Machine Learning 16 (1994), 185–202][tsitsiklis1994asynchronous] (not read;
unverified), for maximum norms with positive weights. -/
theorem ae_tendsto_of_lyapunov {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {x d w : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ℝ} {V : (ι → ℝ) → ℝ}
    {xstar : ι → ℝ} {A B C₀ L c κ C : ℝ}
    (hx : ∀ t ω, x (t + 1) ω = x t ω + α t ω • (d t ω + w t ω))
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hd : ∀ t, StronglyMeasurable[ℱ t] (d t))
    (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t)) (hα_adapted : StronglyAdapted ℱ α)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (fun ω => w t ω i) fun ω =>
      A + B * (range (t + 1)).sup' nonempty_range_add_one (fun s => V (x s ω)) ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ t ∈ range n, α t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ n, ∑ t ∈ range n, α t ω ^ 2 ≤ C₀)
    (hVL : ∀ y z, |V y - V z| ≤ L * ‖y - z‖) (hc : 0 < c)
    (hVc : ∀ y, c * ‖y - xstar‖ ≤ V y) (hκ : 0 < κ)
    (hH : ∀ᵐ ω ∂μ, ∀ t y, V (y + α t ω • (x t ω + d t ω - y)) ≤
      (1 - κ * α t ω) * V y + C * α t ω * ‖x t ω - y‖) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun t => V (x t ω)) ∧
      Tendsto (fun t => x t ω) atTop (𝓝 xstar) := by
  have hV0 : ∀ y, 0 ≤ V y := fun y => (mul_nonneg hc.le (norm_nonneg _)).trans (hVc y)
  -- Constants with `0 < κ' ≤ 1`, `C' ≥ 0` and `L' ≥ 0`.
  set κ' := min κ 1 with hκ'
  set C' := max C 0 with hC'def
  set L' := max L 0 with hL'def
  have hκ'0 : 0 < κ' := lt_min hκ one_pos
  have hκ'1 : κ' ≤ 1 := min_le_right _ _
  have hC' : 0 ≤ C' := le_max_right _ _
  have hL' : 0 ≤ L' := le_max_right _ _
  have hVL' : ∀ y z, V y ≤ V z + L' * ‖y - z‖ := fun y z => by
    have h1 := (abs_le.1 (hVL y z)).2
    have h2 : L * ‖y - z‖ ≤ L' * ‖y - z‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    linarith
  have hH' : ∀ᵐ ω ∂μ, ∀ t y, V (y + α t ω • (x t ω + d t ω - y)) ≤
      (1 - κ' * α t ω) * V y + C' * α t ω * ‖x t ω - y‖ := by
    filter_upwards [hH, hα01] with ω h h01 t y
    have ha0 := (h01 t).1
    refine (h t y).trans ?_
    have h1 : (1 - κ * α t ω) * V y ≤ (1 - κ' * α t ω) * V y :=
      mul_le_mul_of_nonneg_right (by nlinarith [min_le_left κ 1]) (hV0 y)
    have h2 : C * α t ω * ‖x t ω - y‖ ≤ C' * α t ω * ‖x t ω - y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) ha0)
        (norm_nonneg _)
    linarith
  have hVcont : Continuous V := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨L', hL'⟩) fun y z => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact (hVL y z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hxa : StronglyAdapted ℱ x := stronglyAdapted_x hx hx0 hd hw_meas hα_adapted
  have hMa : StronglyAdapted ℱ (vmax V x) := stronglyAdapted_vmax hVcont hxa
  have hGa : StronglyAdapted ℱ (box V x) := stronglyAdapted_box hVcont hxa
  have hG1 : ∀ t ω, 1 ≤ box V x t ω := fun t ω => le_boxRadius one_pos one_pos _ t
  have hM0 : ∀ t ω, 0 ≤ vmax V x t ω := fun t ω => (hV0 _).trans (le_vmax V x (Nat.zero_le t) ω)
  have hwi : ∀ (i : ι) t, StronglyMeasurable[ℱ (t + 1)] (fun ω => w t ω i) := fun i t =>
    (continuous_apply i).comp_stronglyMeasurable (hw_meas t)
  have hα01' : ∀ᵐ ω ∂μ, ∀ (_ : ι) t, α t ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hα01] with ω h using fun _ t => h t
  have hα_div' : ∀ᵐ ω ∂μ, ∀ _ : ι, Tendsto (fun n => ∑ t ∈ range n, α t ω) atTop atTop := by
    filter_upwards [hα_div] with ω h using fun _ => h
  have hα_sq' : ∀ᵐ ω ∂μ, ∀ (_ : ι) n, ∑ t ∈ range n, α t ω ^ 2 ≤ C₀ := by
    filter_upwards [hα_sq] with ω h using fun _ n => h n
  -- Step 1: the noise rescaled by the box radius has uniform tails.
  have hscaled : ∀ᵐ ω ∂μ, ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n,
      |restart α (fun t ω => w t ω i / box V x t ω) t₀ n ω| ≤ δ := by
    have hB_adapted : ∀ _ : ι, StronglyAdapted ℱ
        (fun t ω => (A + B * vmax V x t ω ^ 2) / box V x t ω ^ 2) := fun _ t =>
      ((((hMa t).pow 2).const_mul B).const_add A).div ((hGa t).pow 2)
    have hw_meas' : ∀ (i : ι) t, StronglyMeasurable[ℱ (t + 1)]
        (fun ω => w t ω i / box V x t ω) := fun i t =>
      (hwi i t).div ((hGa t).mono (ℱ.mono (Nat.le_succ t)))
    have hw' : ∀ (i : ι) t, IsCenteredNoise (ℱ t) μ (fun ω => w t ω i / box V x t ω)
        (fun ω => (A + B * vmax V x t ω ^ 2) / box V x t ω ^ 2) := fun i t =>
      IsCenteredNoise.div ((hwi i t).mono (ℱ.le (t + 1))).measurable (hGa t) one_pos
        (Eventually.of_forall fun ω => hG1 t ω) (hw i t)
    have hB_bdd : ∀ᵐ ω ∂μ, ∀ _ : ι, BddAbove (Set.range fun t =>
        (A + B * vmax V x t ω ^ 2) / box V x t ω ^ 2) := by
      refine Eventually.of_forall fun ω _ => ⟨|A| + |B| * 4, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hG := hG1 t ω
      have hM2 : vmax V x t ω ≤ 2 * box V x t ω := by
        have := le_one_add_mul_boxRadius one_pos one_pos (fun s => vmax V x s ω) t
        change vmax V x t ω ≤ (1 + 1) * box V x t ω at this
        linarith
      have hsq : vmax V x t ω ^ 2 ≤ 4 * box V x t ω ^ 2 := by nlinarith [hM0 t ω]
      have hG2 : 1 ≤ box V x t ω ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      have h1 : B * vmax V x t ω ^ 2 ≤ |B| * (4 * box V x t ω ^ 2) :=
        (mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hsq (abs_nonneg B))
      have h2 : A ≤ |A| * box V x t ω ^ 2 :=
        (le_abs_self A).trans (le_mul_of_one_le_right (abs_nonneg A) hG2)
      nlinarith
    have hW : ∀ᵐ ω ∂μ, ∀ (i : ι) t,
        restart α (fun t ω => w t ω i / box V x t ω) 0 (t + 1) ω =
          (1 - α t ω) * restart α (fun t ω => w t ω i / box V x t ω) 0 t ω +
            α t ω * (w t ω i / box V x t ω) :=
      Eventually.of_forall fun ω i t => by simp [restart]
    filter_upwards [ae_tendsto_zero_and_uniform_tail_fintype (α := fun _ => α)
      (w := fun i t ω => w t ω i / box V x t ω)
      (B := fun _ t ω => (A + B * vmax V x t ω ^ 2) / box V x t ω ^ 2)
      (W := fun i => restart α (fun t ω => w t ω i / box V x t ω) 0)
      (fun _ => hα_adapted) hB_adapted hw_meas' hw' hα01' hα_div' hα_sq' hB_bdd hW]
      with ω h using h.2
  -- Step 2: the running maximum of `V(x)` is bounded.
  have hbdd : ∀ᵐ ω ∂μ, BddAbove (Set.range fun t => vmax V x t ω) := by
    filter_upwards [hscaled, hH', hα01] with ω hs hHω h01
    by_contra hnb
    set δ := min (κ' / (C' + 1)) (1 / (L' + 1)) with hδ
    have hδ0 : 0 < δ := lt_min (div_pos hκ'0 (by linarith)) (div_pos one_pos (by linarith))
    have hCδ : C' * δ ≤ κ' := by
      have h1 : δ ≤ κ' / (C' + 1) := min_le_left _ _
      rw [le_div_iff₀ (by linarith)] at h1
      nlinarith
    have hLδ : L' * δ ≤ 1 := by
      have h1 : δ ≤ 1 / (L' + 1) := min_le_right _ _
      rw [le_div_iff₀ (by linarith)] at h1
      nlinarith
    obtain ⟨T, hT⟩ := hs δ hδ0
    obtain ⟨t₀, ht₀T, ht₀⟩ := exists_ge_le_boxRadius one_pos one_pos hnb T
    have hnorm : ∀ n, ‖rv α (fun t ω i => w t ω i / box V x t ω) t₀ n ω‖ ≤ δ := fun n =>
      (pi_norm_le_iff_of_nonneg hδ0.le).2 fun i => by
        rw [Real.norm_eq_abs]
        exact hT i t₀ ht₀T n
    have hfr := box_freeze hx ω h01 hVL' hκ'1 hC' hL' hCδ hLδ hHω ht₀ hnorm
    exact hnb ⟨(1 + 1) * box V x t₀ ω, by
      rintro _ ⟨t, rfl⟩
      exact le_one_add_mul_boxRadius_of_forall_eq one_pos one_pos hfr t⟩
  -- Step 3: on bounded paths the noise itself has uniform tails.
  have htail : ∀ᵐ ω ∂μ, ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n,
      |restart α (fun t ω => w t ω i) t₀ n ω| ≤ δ := by
    have hB_adapted : ∀ _ : ι, StronglyAdapted ℱ (fun t ω => A + B * vmax V x t ω ^ 2) :=
      fun _ t => (((hMa t).pow 2).const_mul B).const_add A
    have hB_bdd : ∀ᵐ ω ∂μ, ∀ _ : ι, BddAbove (Set.range fun t => A + B * vmax V x t ω ^ 2) := by
      filter_upwards [hbdd] with ω hb _
      obtain ⟨K, hK⟩ := hb
      refine ⟨A + |B| * K ^ 2, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hle : vmax V x t ω ≤ K := hK ⟨t, rfl⟩
      have hsq : vmax V x t ω ^ 2 ≤ K ^ 2 := by nlinarith [hM0 t ω]
      nlinarith [(mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg (vmax V x t ω))),
        mul_le_mul_of_nonneg_left hsq (abs_nonneg B)]
    have hW : ∀ᵐ ω ∂μ, ∀ (i : ι) t,
        restart α (fun t ω => w t ω i) 0 (t + 1) ω =
          (1 - α t ω) * restart α (fun t ω => w t ω i) 0 t ω + α t ω * w t ω i :=
      Eventually.of_forall fun ω i t => by simp [restart]
    filter_upwards [ae_tendsto_zero_and_uniform_tail_fintype (α := fun _ => α)
      (w := fun i t ω => w t ω i) (B := fun _ t ω => A + B * vmax V x t ω ^ 2)
      (W := fun i => restart α (fun t ω => w t ω i) 0)
      (fun _ => hα_adapted) hB_adapted hwi (fun i t => hw i t) hα01' hα_div' hα_sq' hB_bdd hW]
      with ω h using h.2
  -- Step 4: convergence on each good path.
  filter_upwards [hbdd, htail, hH', hα01, hα_div] with ω hb ht hHω h01 hdiv
  obtain ⟨K, hK⟩ := hb
  refine ⟨⟨K, ?_⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (le_vmax V x le_rfl ω).trans (hK ⟨t, rfl⟩)
  have hV : Tendsto (fun t => V (x t ω)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set k := C' / κ' + L' + 1 with hk
    have hk0 : 0 < k := by positivity
    set δ := ε / (4 * k) with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨T, hT⟩ := ht δ hδ0
    have hnorm : ∀ n, ‖rv α w T n ω‖ ≤ δ := fun n =>
      (pi_norm_le_iff_of_nonneg hδ0.le).2 fun i => by
        rw [Real.norm_eq_abs]
        exact hT i T le_rfl n
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_le_of_restart hx ω h01 hdiv hVL' hκ'0
      hκ'1 hC' hL' hHω hnorm (by positivity : (0 : ℝ) < ε / 4))
    refine ⟨T + N, fun t ht => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, t = T + n := ⟨t - T, by omega⟩
    have h1 := hN n (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hV0 _)]
    have h2 : C' * δ / κ' + L' * δ ≤ ε / 4 := by
      have e : C' * δ / κ' + L' * δ = (C' / κ' + L') * δ := by ring
      rw [e]
      calc (C' / κ' + L') * δ ≤ k * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
        _ = ε / 4 := by rw [hδ]; field_simp
    linarith
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _)
    (fun t => ?_) (by simpa using hV.div_const c))
  rw [le_div_iff₀ hc, mul_comm]
  exact hVc _

/-! ### Contractions in a norm -/

-- A definite seminorm on `ι → ℝ` is equivalent to the maximum norm.
private lemma seminorm_equiv (N : Seminorm ℝ (ι → ℝ)) (hN : ∀ z, N z = 0 → z = 0) :
    ∃ c L, 0 < c ∧ 0 ≤ L ∧ ∀ z, c * ‖z‖ ≤ N z ∧ N z ≤ L * ‖z‖ := by
  classical
  set e : ι → ι → ℝ := fun i j => if i = j then 1 else 0 with he
  set L := ∑ i, N (e i) with hL
  have hL0 : 0 ≤ L := sum_nonneg fun i _ => apply_nonneg N _
  have hup : ∀ z, N z ≤ L * ‖z‖ := by
    intro z
    calc N z = N (∑ i, z i • e i) := by rw [← pi_eq_sum_univ z]
      _ ≤ ∑ i, N (z i • e i) :=
        Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
      _ = ∑ i, ‖z i‖ * N (e i) := by simp only [map_smul_eq_mul]
      _ ≤ ∑ i, ‖z‖ * N (e i) := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (apply_nonneg N _)
      _ = L * ‖z‖ := by rw [← mul_sum, mul_comm]
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, L, one_pos, hL0, fun z => ⟨?_, hup z⟩⟩
    rw [Subsingleton.elim z 0, norm_zero, mul_zero]
    exact apply_nonneg N _
  have hcont : Continuous N := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL0⟩) fun y z => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    refine abs_le.2 ⟨?_, ?_⟩
    · have h1 : N z ≤ N (z - y) + N y := by
        have := map_add_le_add N (z - y) y
        rwa [sub_add_cancel] at this
      have h2 := hup (z - y)
      rw [norm_sub_rev] at h2
      change -(L * ‖y - z‖) ≤ N y - N z
      linarith
    · have h1 : N y ≤ N (y - z) + N z := by
        have := map_add_le_add N (y - z) z
        rwa [sub_add_cancel] at this
      have h2 := hup (y - z)
      change N y - N z ≤ L * ‖y - z‖
      linarith
  have hS : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty :=
    ⟨fun _ => 1, by simp [pi_norm_const]⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  have hc : 0 < N z₀ := by
    refine lt_of_le_of_ne (apply_nonneg N z₀) fun h => ?_
    have h0 := hN z₀ h.symm
    rw [h0, mem_sphere_iff_norm, sub_zero, norm_zero] at hz₀
    exact zero_ne_one hz₀
  refine ⟨N z₀, L, hc, hL0, fun z => ⟨?_, hup z⟩⟩
  rcases eq_or_ne z 0 with hz | hz
  · rw [hz, norm_zero, mul_zero]
    exact apply_nonneg N _
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hmem : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    rw [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnz.ne']
  have h1 := isMinOn_iff.1 hmin _ hmem
  rw [map_smul_eq_mul, norm_inv, norm_norm] at h1
  calc N z₀ * ‖z‖ ≤ (‖z‖⁻¹ * N z) * ‖z‖ := mul_le_mul_of_nonneg_right h1 hnz.le
    _ = N z := by field_simp

-- A larger envelope keeps the noise contract.
omit [Fintype ι] in
private lemma isCenteredNoise_mono {m0 m : MeasurableSpace Ω} {μ : Measure[m0] Ω}
    {w B B' : Ω → ℝ} (h : IsCenteredNoise m μ w B) (hle : ∀ ω, B ω ≤ B' ω) :
    IsCenteredNoise m μ w B' :=
  ⟨h.condLExp_sq_le.trans (Eventually.of_forall fun ω => ENNReal.ofReal_le_ofReal (hle ω)),
    h.condLExp_pos_eq_neg⟩

omit [Fintype ι] in
/-- **Stochastic approximation converges for a contraction in any norm.** Let
$(\mathcal F_t)_{t \ge 0}$ be a filtration on a probability space, let $\iota$ be a finite set, let
$N$ be a norm on $\mathbb R^\iota$, and let $F : \mathbb R^\iota \to \mathbb R^\iota$ be Borel
measurable with $N(F(y) - x^*) \le \beta N(y - x^*)$ for every $y$, where $x^* \in \mathbb R^\iota$
and $\beta < 1$. Let random vectors $x_t, w_t$ in $\mathbb R^\iota$ and random real steps
$\alpha_t$ satisfy $x_{t+1} = x_t + \alpha_t(F(x_t) - x_t + w_t)$ for every $t \ge 0$, where $x_0$
is $\mathcal F_0$-measurable, $\alpha_t$ is $\mathcal F_t$-measurable and $w_t$ is
$\mathcal F_{t+1}$-measurable. Suppose that, for real constants $A$ and $B$, every coordinate $i$
and every $t$, given $\mathcal F_t$ the positive and negative parts of $w_{t,i}$ have equal
conditional expectations and $w_{t,i}^2$ has conditional expectation at most $\max(A + B R_t^2, 0)$,
where $R_t = \max_{s \le t} \max_j |x_{s,j}|$; and that almost surely $\alpha_t \in [0, 1]$ for
every $t$, $\sum_t \alpha_t = \infty$, and $\sum_{t < n} \alpha_t^2 \le C_0$ for every $n$, for a
real constant $C_0$. Then almost surely $x_t \to x^*$.

Source: derived here. Background: [J. N. Tsitsiklis, *Asynchronous stochastic approximation and
Q-learning*, Machine Learning 16 (1994), 185–202][tsitsiklis1994asynchronous] (not read;
unverified), for maximum norms with positive weights; Z. Chen, S. T. Maguluri, S. Shakkottai and K.
Shanmugam, *Finite-Sample Analysis of Contractive Stochastic Approximation Using Smooth Convex
Envelopes*, Advances in Neural Information Processing Systems 33, 2020 (not read; unverified). -/
theorem ae_tendsto_of_seminorm_contraction [Finite ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {x w : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ℝ}
    {F : (ι → ℝ) → ι → ℝ} {xstar : ι → ℝ} {N : Seminorm ℝ (ι → ℝ)} {β A B C₀ : ℝ}
    (hN : ∀ z, N z = 0 → z = 0) (hβ1 : β < 1)
    (hF : ∀ y, N (F y - xstar) ≤ β * N (y - xstar)) (hF_meas : Measurable F)
    (hx : ∀ t ω, x (t + 1) ω = x t ω + α t ω • (F (x t ω) - x t ω + w t ω))
    (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t)) (hα_adapted : StronglyAdapted ℱ α)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (fun ω => w t ω i)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ t ∈ range n, α t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ n, ∑ t ∈ range n, α t ω ^ 2 ≤ C₀) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 xstar) := by
  obtain ⟨β, hβ0, hβ1, hF⟩ : ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ y, N (F y - xstar) ≤ b * N (y - xstar) :=
    ⟨max β 0, le_max_right _ _, max_lt hβ1 one_pos, fun y => (hF y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg N _))⟩
  have := Fintype.ofFinite ι
  obtain ⟨c, L, hc, hL, hNe⟩ := seminorm_equiv N hN
  -- The iterates are adapted, hence so is the drift `F(x) - x`.
  have hxa : ∀ t, StronglyMeasurable[ℱ t] (x t) := by
    intro t
    induction t with
    | zero => exact hx0
    | succ t ih =>
      have e : x (t + 1) = fun ω => x t ω + α t ω • (F (x t ω) - x t ω + w t ω) := funext (hx t)
      rw [e]
      have h1 := ih.mono (ℱ.mono (Nat.le_succ t))
      have h2 := (hα_adapted t).mono (ℱ.mono (Nat.le_succ t))
      have h3 : StronglyMeasurable[ℱ (t + 1)] fun ω => F (x t ω) :=
        (hF_meas.comp h1.measurable).stronglyMeasurable
      exact h1.add (h2.smul ((h3.sub h1).add (hw_meas t)))
  have hd : ∀ t, StronglyMeasurable[ℱ t] (fun ω => F (x t ω) - x t ω) := fun t =>
    (hF_meas.comp (hxa t).measurable).stronglyMeasurable.sub (hxa t)
  -- The envelope in terms of `V = N(· - x*)`.
  have hw' : ∀ i t, IsCenteredNoise (ℱ t) μ (fun ω => w t ω i) fun ω =>
      (|A| + 2 * |B| * ‖xstar‖ ^ 2) + 2 * |B| / c ^ 2 *
        (range (t + 1)).sup' nonempty_range_add_one (fun s => N (x s ω - xstar)) ^ 2 := by
    intro i t
    refine isCenteredNoise_mono (hw i t) fun ω => ?_
    set M := (range (t + 1)).sup' nonempty_range_add_one (fun s => N (x s ω - xstar))
    have hM0 : 0 ≤ M := (apply_nonneg N _).trans
      (le_sup' (fun s => N (x s ω - xstar)) (mem_range.2 (Nat.succ_pos t)))
    have hR : runMax (fun _ => 1) (fun s => x s ω) t ≤ ‖xstar‖ + M / c := by
      refine runMax_le _ _ fun s hs => ?_
      rw [weightedMaxNorm_one_eq_norm]
      have h1 : ‖x s ω‖ ≤ ‖xstar‖ + ‖x s ω - xstar‖ := by
        have := norm_add_le xstar (x s ω - xstar)
        rwa [add_sub_cancel] at this
      have h2 : c * ‖x s ω - xstar‖ ≤ M :=
        (hNe _).1.trans (le_sup' (fun s => N (x s ω - xstar)) (mem_range.2 (Nat.lt_succ_of_le hs)))
      have h3 : ‖x s ω - xstar‖ ≤ M / c := by rw [le_div_iff₀ hc, mul_comm]; exact h2
      linarith
    have hR0 : 0 ≤ runMax (fun _ => 1) (fun s => x s ω) t :=
      (weightedMaxNorm_nonneg (fun _ => one_pos) _).trans
        (weightedMaxNorm_le_runMax _ _ (Nat.zero_le t))
    have hsq : runMax (fun _ => 1) (fun s => x s ω) t ^ 2 ≤ 2 * ‖xstar‖ ^ 2 + 2 * (M / c) ^ 2 := by
      nlinarith [sq_nonneg (‖xstar‖ - M / c), norm_nonneg xstar, div_nonneg hM0 hc.le]
    have h1 : B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2 ≤
        |B| * (2 * ‖xstar‖ ^ 2 + 2 * (M / c) ^ 2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsq (abs_nonneg B))
    have h2 : |B| * (2 * (M / c) ^ 2) = 2 * |B| / c ^ 2 * M ^ 2 := by
      field_simp
    nlinarith [le_abs_self A]
  -- The Lyapunov inequality with `κ = 1 - β` and `C = β L`.
  have hH : ∀ᵐ ω ∂μ, ∀ t y, N (y + α t ω • (x t ω + (F (x t ω) - x t ω) - y) - xstar) ≤
      (1 - (1 - β) * α t ω) * N (y - xstar) + β * L * α t ω * ‖x t ω - y‖ := by
    filter_upwards [hα01] with ω h01 t y
    have ha0 := (h01 t).1
    have ha1 := (h01 t).2
    have e : y + α t ω • (x t ω + (F (x t ω) - x t ω) - y) - xstar =
        (1 - α t ω) • (y - xstar) + α t ω • (F (x t ω) - xstar) := by module
    rw [e]
    have h1 := map_add_le_add N ((1 - α t ω) • (y - xstar)) (α t ω • (F (x t ω) - xstar))
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg ha0] at h1
    have h2 : N (x t ω - xstar) ≤ N (y - xstar) + N (x t ω - y) := by
      have := map_add_le_add N (y - xstar) (x t ω - y)
      rwa [show y - xstar + (x t ω - y) = x t ω - xstar by abel] at this
    have h3 := (hNe (x t ω - y)).2
    have h4 := hF (x t ω)
    have h5 := mul_le_mul_of_nonneg_left h4 ha0
    have h6 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl h3))
      (mul_nonneg ha0 hβ0)
    nlinarith
  have hVL : ∀ y z, |N (y - xstar) - N (z - xstar)| ≤ L * ‖y - z‖ := by
    intro y z
    have e : y - xstar - (z - xstar) = y - z := by abel
    refine abs_le.2 ⟨?_, ?_⟩
    · have h1 : N (z - xstar) ≤ N (z - y) + N (y - xstar) := by
        have := map_add_le_add N (z - y) (y - xstar)
        rwa [show z - y + (y - xstar) = z - xstar by abel] at this
      have h2 := (hNe (z - y)).2
      rw [norm_sub_rev] at h2
      linarith
    · have h1 : N (y - xstar) ≤ N (y - z) + N (z - xstar) := by
        have := map_add_le_add N (y - z) (z - xstar)
        rwa [show y - z + (z - xstar) = y - xstar by abel] at this
      have h2 := (hNe (y - z)).2
      linarith
  exact (ae_tendsto_of_lyapunov (V := fun y => N (y - xstar)) (d := fun t ω => F (x t ω) - x t ω)
    (κ := 1 - β) (C := β * L) (L := L) (c := c) hx hx0 hd hw_meas hα_adapted hw' hα01 hα_div
    hα_sq hVL hc (fun y => (hNe _).1) (by linarith) hH).mono
    fun ω h => h.2

end Cslib.MachineLearning.StochasticApproximation.Lyapunov
