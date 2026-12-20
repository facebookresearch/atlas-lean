/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.Birkhoff
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Birkhoff's ergodic theorem in `L¹` (ergodic case)

For an ergodic measure-preserving transformation `T` of a probability space
and an integrable observable `g`, the Birkhoff averages
`(1/n) ∑_{k<n} g ∘ T^[k]` converge to the space average `∫ g` in `L¹`.

Source: `v1/Atlas/TheoryOfProbability/code/BirkhoffErgodic.lean`,
`birkhoff_ergodic_theorem_L1` (Lecture 33, Birkhoff's ergodic theorem).
In `v1` the theorem is stated for a general measure-preserving `T` with
limit the conditional expectation onto the invariant `σ`-algebra, and its
proof is left unproved in v1. Here we prove the ergodic case, where the invariant
`σ`-algebra is trivial and the limit is the constant `∫ g`; this is the
case already available in `MathlibExt` in a.s. form
(`MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic`).
The general non-ergodic `L¹` statement is not claimed.

The proof is the standard density argument: Birkhoff averages are
`L¹`-contractions, so it suffices to prove `L¹` convergence for bounded
observables, where it follows from a.s. convergence plus dominated
convergence; general integrable observables are approximated in `L¹` by
their truncations.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Topology

namespace MathlibExt.Probability.BirkhoffErgodicL1

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {T : α → α}

/-- **Integrability of Birkhoff sums.** Let $\mu$ be a measure on a measurable space $\alpha$,
let $T : \alpha \to \alpha$ preserve $\mu$, and let $g : \alpha \to \mathbb{R}$ be
$\mu$-integrable. Then for every $n \in \mathbb{N}$ the Birkhoff sum
$x \mapsto \sum_{k=0}^{n-1} g(T^k x)$ is $\mu$-integrable. -/
theorem integrable_birkhoffSum_of_measurePreserving
    (hmp : MeasurePreserving T μ μ) {g : α → ℝ} (hg : Integrable g μ) (n : ℕ) :
    Integrable (birkhoffSum T g n) μ := by
  induction n with
  | zero => simp [birkhoffSum_zero]
  | succ n ih =>
    rw [birkhoffSum_succ']
    exact hg.add (hmp.integrable_comp_of_integrable ih)

/-- **Integrability of Birkhoff averages.** Let $\mu$ be a measure on a measurable space
$\alpha$, let $T : \alpha \to \alpha$ preserve $\mu$, and let $g : \alpha \to \mathbb{R}$ be
$\mu$-integrable. Then for every $n \in \mathbb{N}$ the Birkhoff average
$x \mapsto \frac{1}{n} \sum_{k=0}^{n-1} g(T^k x)$ is $\mu$-integrable (for $n = 0$ it is the
zero function). -/
theorem integrable_birkhoffAverage_of_measurePreserving
    (hmp : MeasurePreserving T μ μ) {g : α → ℝ} (hg : Integrable g μ) (n : ℕ) :
    Integrable (birkhoffAverage ℝ T g n) μ := by
  have h := integrable_birkhoffSum_of_measurePreserving hmp hg n
  exact Integrable.smul ((n : ℝ)⁻¹) h

/-- **Invariance of the integral under iterates.** Let $\mu$ be a measure on a measurable space
$\alpha$, let $T : \alpha \to \alpha$ preserve $\mu$, and let $u : \alpha \to \mathbb{R}$ be
$\mu$-integrable. Then for every $k \in \mathbb{N}$, writing $T^k$ for the $k$-th iterate of
$T$, we have $\int u(T^k x) \, d\mu(x) = \int u \, d\mu$. -/
theorem integral_comp_iterate_of_measurePreserving
    (hmp : MeasurePreserving T μ μ) {u : α → ℝ} (hu : Integrable u μ) (k : ℕ) :
    ∫ x, u (T^[k] x) ∂μ = ∫ x, u x ∂μ := by
  have hmpk := hmp.iterate k
  have haes : AEStronglyMeasurable u (Measure.map (T^[k]) μ) := by
    rw [hmpk.map_eq]
    exact hu.aestronglyMeasurable
  have h1 : ∫ y, u y ∂(Measure.map (T^[k]) μ) = ∫ x, u (T^[k] x) ∂μ :=
    integral_map hmpk.measurable.aemeasurable haes
  rw [hmpk.map_eq] at h1
  exact h1.symm

/-- **Birkhoff averages preserve the integral.** Let $\mu$ be a measure on a measurable space
$\alpha$, let $T : \alpha \to \alpha$ preserve $\mu$, and let $u : \alpha \to \mathbb{R}$ be
$\mu$-integrable. Then for every $n \ge 1$,
$\int \frac{1}{n} \sum_{k=0}^{n-1} u(T^k x) \, d\mu(x) = \int u \, d\mu$. -/
theorem integral_birkhoffAverage_of_measurePreserving
    (hmp : MeasurePreserving T μ μ) {u : α → ℝ} (hu : Integrable u μ)
    {n : ℕ} (hn : 0 < n) :
    ∫ x, birkhoffAverage ℝ T u n x ∂μ = ∫ x, u x ∂μ := by
  have hsum : ∫ x, birkhoffSum T u n x ∂μ = (n : ℝ) * ∫ x, u x ∂μ := by
    have hint : ∀ k ∈ Finset.range n,
        Integrable (fun x => u (T^[k] x)) μ := by
      intro k _
      exact (hmp.iterate k).integrable_comp_of_integrable hu
    rw [show (fun x => birkhoffSum T u n x) = fun x => ∑ k ∈ Finset.range n, u (T^[k] x)
      from rfl]
    rw [integral_finsetSum _ hint]
    simp_rw [integral_comp_iterate_of_measurePreserving hmp hu]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have havg : ∫ x, birkhoffAverage ℝ T u n x ∂μ
      = (n : ℝ)⁻¹ • ∫ x, birkhoffSum T u n x ∂μ :=
    integral_smul ((n : ℝ)⁻¹) (birkhoffSum T u n)
  rw [havg, hsum, smul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast hn.ne') _

omit [MeasurableSpace α] in
/-- **Triangle inequality for Birkhoff averages.** Let $T : \alpha \to \alpha$ be a map. For
$f : \alpha \to \mathbb{R}$ and $n \ge 1$ write $A_n f(x) = \frac{1}{n} \sum_{k=0}^{n-1} f(T^k x)$
for the $n$-th Birkhoff average of $f$, and $A_0 f = 0$. Then for every
$u : \alpha \to \mathbb{R}$, every $n \in \mathbb{N}$ and every $x \in \alpha$, writing $|u|$ for
the function $y \mapsto |u(y)|$, we have $|A_n u(x)| \le A_n |u|(x)$. -/
theorem norm_birkhoffAverage_le_birkhoffAverage_norm
    {u : α → ℝ} (n : ℕ) (x : α) :
    ‖birkhoffAverage ℝ T u n x‖ ≤ birkhoffAverage ℝ T (fun y => ‖u y‖) n x := by
  by_cases hn : n = 0
  · subst hn
    simp [birkhoffAverage]
  · have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    show ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u (T^[k] x)‖ ≤
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ‖u (T^[k] x)‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_sum_le (Finset.range n) (fun k => u (T^[k] x)))
      (inv_nonneg.mpr hn'.le)

omit [MeasurableSpace α] in
/-- **Monotonicity of Birkhoff averages.** Let $T : \alpha \to \alpha$ be a map. For
$u : \alpha \to \mathbb{R}$, $n \ge 1$ and $x \in \alpha$, write
$A_n u(x) = \frac{1}{n} \sum_{k=0}^{n-1} u(T^k x)$ for the $n$-th Birkhoff average of $u$ at
$x$, and $A_0 u(x) = 0$. If $u, v : \alpha \to \mathbb{R}$ satisfy $u(y) \le v(y)$ for every
$y \in \alpha$, then $A_n u(x) \le A_n v(x)$ for every $n \in \mathbb{N}$ and every
$x \in \alpha$. -/
theorem birkhoffAverage_le_birkhoffAverage
    {u v : α → ℝ} (h : ∀ y, u y ≤ v y) (n : ℕ) (x : α) :
    birkhoffAverage ℝ T u n x ≤ birkhoffAverage ℝ T v n x := by
  by_cases hn : n = 0
  · subst hn
    simp [birkhoffAverage]
  · have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    show (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u (T^[k] x) ≤
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, v (T^[k] x)
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h _)
      (inv_nonneg.mpr hn'.le)

omit [MeasurableSpace α] in
/-- **Birkhoff averages of a bounded function are bounded.** Let $T : \alpha \to \alpha$ be a
map, let $M \ge 0$, and let $g : \alpha \to \mathbb{R}$ satisfy $|g(x)| \le M$ for every
$x \in \alpha$. Then for every $n \in \mathbb{N}$ and every $x \in \alpha$, the Birkhoff average
$\frac{1}{n} \sum_{k=0}^{n-1} g(T^k x)$ (taken to be $0$ for $n = 0$) has absolute value at
most $M$. -/
theorem norm_birkhoffAverage_le_of_bounded
    {g : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hgb : ∀ x, ‖g x‖ ≤ M) (n : ℕ) (x : α) :
    ‖birkhoffAverage ℝ T g n x‖ ≤ M := by
  refine (norm_birkhoffAverage_le_birkhoffAverage_norm n x).trans ?_
  refine (birkhoffAverage_le_birkhoffAverage hgb n x).trans ?_
  by_cases hn : n = 0
  · subst hn
    simp [birkhoffAverage, hM]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hcomp : (fun _ : α => M) ∘ T = fun _ : α => M := rfl
    have h := birkhoffAverage_apply_of_comp_eq ℝ hcomp hn' x
    exact h.le

/-- **Birkhoff averages are $L^1$-contractions.** Let $\mu$ be a measure on a measurable space
$\alpha$, let $T : \alpha \to \alpha$ preserve $\mu$, and let $g, h : \alpha \to \mathbb{R}$ be
$\mu$-integrable. For a function $f : \alpha \to \mathbb{R}$ and $n \ge 1$ write
$A_n f(x) = \frac{1}{n} \sum_{k=0}^{n-1} f(T^k x)$, and $A_0 f = 0$. Then for every
$n \in \mathbb{N}$,
$\int |A_n g(x) - A_n h(x)| \, d\mu(x) \le \int |g(x) - h(x)| \, d\mu(x)$. -/
theorem integral_norm_birkhoffAverage_sub_le
    (hmp : MeasurePreserving T μ μ) {g h : α → ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (n : ℕ) :
    ∫ x, ‖birkhoffAverage ℝ T g n x - birkhoffAverage ℝ T h n x‖ ∂μ ≤
      ∫ x, ‖g x - h x‖ ∂μ := by
  by_cases hn : n = 0
  · subst hn
    simp only [birkhoffAverage_zero_apply, sub_self, norm_zero, integral_zero]
    exact integral_nonneg (fun x => norm_nonneg _)
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hpoint : ∀ x, ‖birkhoffAverage ℝ T g n x - birkhoffAverage ℝ T h n x‖
        ≤ birkhoffAverage ℝ T (fun y => ‖(g - h) y‖) n x := by
      intro x
      rw [← birkhoffAverage_sub_apply]
      exact norm_birkhoffAverage_le_birkhoffAverage_norm n x
    have hL : Integrable (fun x => ‖birkhoffAverage ℝ T g n x
        - birkhoffAverage ℝ T h n x‖) μ :=
      ((integrable_birkhoffAverage_of_measurePreserving hmp hg n).sub
        (integrable_birkhoffAverage_of_measurePreserving hmp hh n)).norm
    have hR : Integrable (birkhoffAverage ℝ T (fun y => ‖(g - h) y‖) n) μ :=
      integrable_birkhoffAverage_of_measurePreserving hmp (hg.sub hh).norm n
    calc ∫ x, ‖birkhoffAverage ℝ T g n x - birkhoffAverage ℝ T h n x‖ ∂μ
        ≤ ∫ x, birkhoffAverage ℝ T (fun y => ‖(g - h) y‖) n x ∂μ :=
          integral_mono_ae hL hR (Filter.Eventually.of_forall hpoint)
      _ = ∫ x, ‖(g - h) x‖ ∂μ :=
          integral_birkhoffAverage_of_measurePreserving hmp (hg.sub hh).norm hn'
      _ = ∫ x, ‖g x - h x‖ ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [Pi.sub_apply])

/-- **Dominated convergence in $L^1$.** Let $\mu$ be a measure on a measurable space $\alpha$,
let $F_n : \alpha \to \mathbb{R}$ ($n \in \mathbb{N}$) and $f : \alpha \to \mathbb{R}$ be
$\mu$-integrable, and let $b : \alpha \to \mathbb{R}$ be $\mu$-integrable with
$|F_n(x)| \le b(x)$ for every $n$ and $\mu$-a.e. $x$. If $F_n(x) \to f(x)$ for
$\mu$-a.e. $x$, then $\int |F_n(x) - f(x)| \, d\mu(x) \to 0$ as $n \to \infty$. -/
private lemma tendsto_integral_norm_sub_of_dominated {F : ℕ → α → ℝ} {f : α → ℝ}
    {bound : α → ℝ} (hF : ∀ n, Integrable (F n) μ) (hf : Integrable f μ)
    (hbound : Integrable bound μ) (h_bound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x)
    (h_lim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂μ) atTop (𝓝 0) := by
  have hDCT := tendsto_lintegral_norm_of_dominated_convergence
    (fun n => (hF n).aestronglyMeasurable) hbound.hasFiniteIntegral h_bound h_lim
  have h := (ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp hDCT
  rw [ENNReal.toReal_zero] at h
  refine h.congr fun n => ?_
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => norm_nonneg (F n x - f x))
    ((hF n).sub hf).norm.aestronglyMeasurable).symm

/-- **Birkhoff's ergodic theorem in $L^1$ for bounded functions.** Let $\mu$ be a probability
measure on a measurable space $\alpha$, let $T : \alpha \to \alpha$ be ergodic with respect to
$\mu$ (in particular $T$ preserves $\mu$), let $M \ge 0$, and let $g : \alpha \to \mathbb{R}$ be
$\mu$-integrable with $|g(x)| \le M$ for every $x \in \alpha$. For $n \ge 1$ let
$A_n g(x) = \frac{1}{n} \sum_{k=0}^{n-1} g(T^k x)$. Then
$\int \left| A_n g(x) - \int g \, d\mu \right| d\mu(x) \to 0$ as $n \to \infty$.

This follows from the almost-everywhere ergodic theorem and dominated convergence. -/
theorem tendsto_integral_norm_birkhoffAverage_of_bounded
    [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {g : α → ℝ} (hg : Integrable g μ)
    {M : ℝ} (hM : 0 ≤ M) (hgb : ∀ x, ‖g x‖ ≤ M) :
    Tendsto (fun n => ∫ x, ‖birkhoffAverage ℝ T g n x - ∫ y, g y ∂μ‖ ∂μ)
      atTop (𝓝 0) := by
  exact tendsto_integral_norm_sub_of_dominated (bound := fun _ => M)
    (integrable_birkhoffAverage_of_measurePreserving hT.toMeasurePreserving hg)
    (integrable_const _) (integrable_const M)
    (fun n => Filter.Eventually.of_forall (norm_birkhoffAverage_le_of_bounded hM hgb n))
    (MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic hT hg)

/-- **Birkhoff's ergodic theorem in $L^1$ (ergodic case).** Let $\mu$ be a probability measure
on a measurable space $\alpha$, let $T : \alpha \to \alpha$ be ergodic with respect to $\mu$ (in
particular $T$ preserves $\mu$), and let $g : \alpha \to \mathbb{R}$ be $\mu$-integrable. For
$n \ge 1$ let $A_n g(x) = \frac{1}{n} \sum_{k=0}^{n-1} g(T^k x)$ be the Birkhoff averages of
$g$. Then $\int \left| A_n g(x) - \int g \, d\mu \right| d\mu(x) \to 0$ as $n \to \infty$; that
is, the Birkhoff averages of $g$ converge to the constant $\int g \, d\mu$ in $L^1(\mu)$. -/
theorem birkhoff_ergodic_theorem_L1
    [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {g : α → ℝ} (hg : Integrable g μ) :
    Tendsto (fun n => ∫ x, ‖birkhoffAverage ℝ T g n x - ∫ y, g y ∂μ‖ ∂μ)
      atTop (𝓝 0) := by
  classical
  -- Reduce to a measurable representative of `g`.
  obtain ⟨g', hg'meas, hg'ae, hg'int⟩ :
      ∃ g' : α → ℝ, Measurable g' ∧ g =ᵐ[μ] g' ∧ Integrable g' μ :=
    ⟨hg.aestronglyMeasurable.mk, hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hg.aestronglyMeasurable.ae_eq_mk, hg.congr hg.aestronglyMeasurable.ae_eq_mk⟩
  have htransfer : ∀ n, (∫ x, ‖birkhoffAverage ℝ T g n x - ∫ y, g y ∂μ‖ ∂μ)
      = ∫ x, ‖birkhoffAverage ℝ T g' n x - ∫ y, g' y ∂μ‖ ∂μ := by
    intro n
    have hint : ∫ y, g y ∂μ = ∫ y, g' y ∂μ := integral_congr_ae hg'ae
    have havg : (fun x => ‖birkhoffAverage ℝ T g n x - ∫ y, g y ∂μ‖)
        =ᵐ[μ] fun x => ‖birkhoffAverage ℝ T g' n x - ∫ y, g' y ∂μ‖ := by
      filter_upwards
        [MeasureTheory.Measure.QuasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ
          hT.toMeasurePreserving.quasiMeasurePreserving hg'ae n] with x hx
      rw [hx, hint]
    exact integral_congr_ae havg
  simp_rw [htransfer]
  -- Now `g'` is measurable. Argue by truncation.
  -- Truncations of `g'`.
  set htrunc : ℕ → α → ℝ := fun k x => max (-(k : ℝ)) (min (k : ℝ) (g' x)) with htrunc_def
  have htrunc_meas : ∀ k, Measurable (htrunc k) := by
    intro k
    exact measurable_const.max (measurable_const.min hg'meas)
  have htrunc_norm : ∀ k x, ‖htrunc k x‖ ≤ ‖g' x‖ := by
    intro k x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : -|g' x| ≤ htrunc k x := by
      refine le_trans ?_ (le_max_right _ _)
      exact le_min (by linarith [abs_nonneg (g' x)]) (neg_abs_le _)
    have h2 : htrunc k x ≤ |g' x| := by
      refine max_le ?_ ?_
      · linarith [abs_nonneg (g' x)]
      · exact (min_le_right _ _).trans (le_abs_self _)
    exact abs_le.mpr ⟨h1, h2⟩
  have htrunc_bound : ∀ k x, ‖htrunc k x‖ ≤ (k : ℝ) := by
    intro k x
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : -(k : ℝ) ≤ htrunc k x := le_max_left _ _
    have h2 : htrunc k x ≤ (k : ℝ) := max_le (by linarith) (min_le_left _ _)
    exact abs_le.mpr ⟨h1, h2⟩
  have htrunc_int : ∀ k, Integrable (htrunc k) μ := by
    intro k
    exact Integrable.mono hg'int (htrunc_meas k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => htrunc_norm k x)
  have htrunc_eq_of_le : ∀ (k : ℕ) (x : α), ‖g' x‖ ≤ (k : ℝ) → htrunc k x = g' x := by
    intro k x hxk
    have hxk' : |g' x| ≤ (k : ℝ) := by rwa [Real.norm_eq_abs] at hxk
    have h1 : -(k : ℝ) ≤ g' x := by
      have hneg := neg_abs_le (g' x)
      linarith
    have h2 : g' x ≤ (k : ℝ) := le_trans (le_abs_self _) hxk'
    rw [htrunc_def]
    simp only
    rw [min_eq_right h2, max_eq_right h1]
  have htrunc_L1 : Tendsto (fun k => ∫ x, ‖g' x - htrunc k x‖ ∂μ) atTop (𝓝 0) := by
    simp_rw [norm_sub_rev (g' _)]
    refine tendsto_integral_norm_sub_of_dominated (bound := fun x => ‖g' x‖)
      htrunc_int hg'int hg'int.norm
      (fun k => Filter.Eventually.of_forall (htrunc_norm k)) ?_
    filter_upwards with x
    obtain ⟨K, hK⟩ := exists_nat_ge ‖g' x‖
    refine tendsto_atTop_of_eventually_const (i₀ := K) (fun k hk => ?_)
    exact htrunc_eq_of_le k x (le_trans hK (by exact_mod_cast hk))
  -- `ε/3` argument.
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : (0 : ℝ) < ε / 3 := by linarith
  obtain ⟨K, hKall⟩ := Metric.tendsto_atTop.mp htrunc_L1 (ε / 3) hε3
  have hK := hKall K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg (fun x => norm_nonneg _))] at hK
  have hBoundedK := tendsto_integral_norm_birkhoffAverage_of_bounded hT (htrunc_int K)
    (Nat.cast_nonneg K) (fun x => htrunc_bound K x)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hBoundedK (ε / 3) hε3
  refine ⟨N, fun n hn => ?_⟩
  have hN' := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg (fun x => norm_nonneg _))] at hN'
  -- Three-term triangle estimate.
  have htri : ∀ x, ‖birkhoffAverage ℝ T g' n x - ∫ y, g' y ∂μ‖
      ≤ ‖birkhoffAverage ℝ T g' n x - birkhoffAverage ℝ T (htrunc K) n x‖
        + ‖birkhoffAverage ℝ T (htrunc K) n x - ∫ y, htrunc K y ∂μ‖
        + ‖∫ y, htrunc K y ∂μ - ∫ y, g' y ∂μ‖ := by
    intro x
    have heq : birkhoffAverage ℝ T g' n x - ∫ y, g' y ∂μ
        = (birkhoffAverage ℝ T g' n x - birkhoffAverage ℝ T (htrunc K) n x)
          + (birkhoffAverage ℝ T (htrunc K) n x - ∫ y, htrunc K y ∂μ)
          + (∫ y, htrunc K y ∂μ - ∫ y, g' y ∂μ) := by ring
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
  have hL : Integrable (fun x => ‖birkhoffAverage ℝ T g' n x - ∫ y, g' y ∂μ‖) μ :=
    ((integrable_birkhoffAverage_of_measurePreserving hT.toMeasurePreserving hg'int n).sub
      (integrable_const _)).norm
  have hR1 : Integrable (fun x => ‖birkhoffAverage ℝ T g' n x
      - birkhoffAverage ℝ T (htrunc K) n x‖) μ :=
    ((integrable_birkhoffAverage_of_measurePreserving hT.toMeasurePreserving hg'int n).sub
      (integrable_birkhoffAverage_of_measurePreserving hT.toMeasurePreserving
        (htrunc_int K) n)).norm
  have hR2 : Integrable (fun x => ‖birkhoffAverage ℝ T (htrunc K) n x
      - ∫ y, htrunc K y ∂μ‖) μ :=
    ((integrable_birkhoffAverage_of_measurePreserving hT.toMeasurePreserving
      (htrunc_int K) n).sub (integrable_const _)).norm
  have hR3 : Integrable (fun _ => ‖∫ y, htrunc K y ∂μ - ∫ y, g' y ∂μ‖) μ :=
    integrable_const _
  have hIntTri : ∫ x, ‖birkhoffAverage ℝ T g' n x - ∫ y, g' y ∂μ‖ ∂μ
      ≤ ∫ x, ‖birkhoffAverage ℝ T g' n x - birkhoffAverage ℝ T (htrunc K) n x‖ ∂μ
        + ∫ x, ‖birkhoffAverage ℝ T (htrunc K) n x - ∫ y, htrunc K y ∂μ‖ ∂μ
        + ‖∫ y, htrunc K y ∂μ - ∫ y, g' y ∂μ‖ := by
    have hR : Integrable (fun x => ‖birkhoffAverage ℝ T g' n x
        - birkhoffAverage ℝ T (htrunc K) n x‖
        + ‖birkhoffAverage ℝ T (htrunc K) n x - ∫ y, htrunc K y ∂μ‖
        + ‖∫ y, htrunc K y ∂μ - ∫ y, g' y ∂μ‖) μ :=
      (hR1.add hR2).add hR3
    have hmono := integral_mono_ae hL hR (Filter.Eventually.of_forall htri)
    have hsplit : ∫ x, (‖birkhoffAverage ℝ T g' n x
        - birkhoffAverage ℝ T (htrunc K) n x‖
        + ‖birkhoffAverage ℝ T (htrunc K) n x - ∫ y, htrunc K y ∂μ‖
        + ‖∫ y, htrunc K y ∂μ - ∫ y, g' y ∂μ‖) ∂μ
        = ∫ x, ‖birkhoffAverage ℝ T g' n x - birkhoffAverage ℝ T (htrunc K) n x‖ ∂μ
          + ∫ x, ‖birkhoffAverage ℝ T (htrunc K) n x - ∫ y, htrunc K y ∂μ‖ ∂μ
          + ‖∫ y, htrunc K y ∂μ - ∫ y, g' y ∂μ‖ := by
      have e1 : ∫ x, (‖birkhoffAverage ℝ T g' n x
          - birkhoffAverage ℝ T (htrunc K) n x‖
          + ‖birkhoffAverage ℝ T (htrunc K) n x - ∫ y, htrunc K y ∂μ‖
          + ‖∫ y, htrunc K y ∂μ - ∫ y, g' y ∂μ‖) ∂μ
          = ∫ x, (‖birkhoffAverage ℝ T g' n x
              - birkhoffAverage ℝ T (htrunc K) n x‖
            + ‖birkhoffAverage ℝ T (htrunc K) n x - ∫ y, htrunc K y ∂μ‖) ∂μ
            + ∫ _, ‖∫ y, htrunc K y ∂μ - ∫ y, g' y ∂μ‖ ∂μ :=
        integral_add (hR1.add hR2) hR3
      have e2 : ∫ x, (‖birkhoffAverage ℝ T g' n x
          - birkhoffAverage ℝ T (htrunc K) n x‖
          + ‖birkhoffAverage ℝ T (htrunc K) n x - ∫ y, htrunc K y ∂μ‖) ∂μ
          = ∫ x, ‖birkhoffAverage ℝ T g' n x - birkhoffAverage ℝ T (htrunc K) n x‖ ∂μ
            + ∫ x, ‖birkhoffAverage ℝ T (htrunc K) n x - ∫ y, htrunc K y ∂μ‖ ∂μ :=
        integral_add hR1 hR2
      rw [e1, e2, integral_const, probReal_univ, one_smul]
    rw [hsplit] at hmono
    exact hmono
  have hContract := integral_norm_birkhoffAverage_sub_le hT.toMeasurePreserving hg'int
    (htrunc_int K) n
  have hMean : ‖∫ y, htrunc K y ∂μ - ∫ y, g' y ∂μ‖ ≤ ∫ x, ‖g' x - htrunc K x‖ ∂μ := by
    have hsub : ∫ y, htrunc K y ∂μ - ∫ y, g' y ∂μ
        = ∫ y, (htrunc K y - g' y) ∂μ := (integral_sub (htrunc_int K) hg'int).symm
    rw [hsub]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae ((htrunc_int K).sub hg'int).norm (hg'int.sub (htrunc_int K)).norm
      (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_sub_rev _ _).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg (fun x => norm_nonneg _))]
  calc ∫ x, ‖birkhoffAverage ℝ T g' n x - ∫ y, g' y ∂μ‖ ∂μ
      ≤ ∫ x, ‖birkhoffAverage ℝ T g' n x - birkhoffAverage ℝ T (htrunc K) n x‖ ∂μ
        + ∫ x, ‖birkhoffAverage ℝ T (htrunc K) n x - ∫ y, htrunc K y ∂μ‖ ∂μ
        + ‖∫ y, htrunc K y ∂μ - ∫ y, g' y ∂μ‖ := hIntTri
    _ ≤ ∫ x, ‖g' x - htrunc K x‖ ∂μ + ε / 3 + ∫ x, ‖g' x - htrunc K x‖ ∂μ := by
        exact add_le_add (add_le_add hContract (le_of_lt hN') ) hMean
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hK]
    _ = ε := by ring

end MathlibExt.Probability.BirkhoffErgodicL1
