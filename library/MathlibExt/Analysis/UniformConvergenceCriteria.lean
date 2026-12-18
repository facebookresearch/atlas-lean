/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UnitInterval

/-!
# Criteria for uniform convergence of real functions

Comparison with a uniformly null sequence, squeezing between two sequences with the same
uniform limit, and, for continuous functions converging pointwise to a continuous limit on
$[a,b]$, monotonicity of the distance to the limit (with Dini's theorem) each force uniform
convergence. Averages over shrinking intervals of a function continuous on $[a,b]$ and extended
by constants converge uniformly on $[a,b]$, while the geometric series converges uniformly on
each $[-c,c]$ with $0\le c<1$ but not on $(-1,1)$.
-/

public section

open Filter Set Topology intervalIntegral
open scoped Interval

namespace Real

variable {α : Type*}

/-- **Uniform convergence by comparison with a uniformly null sequence.** Let $A$ be a set and
let $g_n:A\to\mathbb R$ converge uniformly to $0$ on $A$. If $f_n,f:A\to\mathbb R$ satisfy
$|f_n(x)-f(x)|\le g_n(x)$ for all $n$ and all $x\in A$, then $f_n\to f$ uniformly on $A$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.1.7, p. 233,
https://www.jirka.org/ra/. -/
theorem tendstoUniformlyOn_of_abs_sub_le {f g : ℕ → α → ℝ} {F : α → ℝ} {A : Set α}
    (hg : TendstoUniformlyOn g 0 atTop A) (h : ∀ n, ∀ x ∈ A, |f n x - F x| ≤ g n x) :
    TendstoUniformlyOn f F atTop A := by
  rw [Metric.tendstoUniformlyOn_iff] at hg ⊢
  intro ε hε
  filter_upwards [hg ε hε] with n hn x hx
  have h1 := hn x hx
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at h1
  rw [Real.dist_eq, abs_sub_comm]
  exact (h n x hx).trans_lt ((le_abs_self _).trans_lt h1)

/-- **Squeeze criterion for uniform convergence.** Let $A$ be a set and let
$f_n,g_n,h_n,f:A\to\mathbb R$. Suppose $f_n\to f$ and $h_n\to f$ uniformly on $A$, and
$f_n(x)\le g_n(x)\le h_n(x)$ for all $n$ and all $x\in A$. Then $g_n\to f$ uniformly on $A$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.1.8, p. 233,
https://www.jirka.org/ra/; the exercise is on a closed bounded interval, and the version on an
arbitrary set is derived here. -/
theorem tendstoUniformlyOn_of_le_of_le {f g h : ℕ → α → ℝ} {F : α → ℝ} {A : Set α}
    (hf : TendstoUniformlyOn f F atTop A) (hh : TendstoUniformlyOn h F atTop A)
    (hfg : ∀ n, ∀ x ∈ A, f n x ≤ g n x) (hgh : ∀ n, ∀ x ∈ A, g n x ≤ h n x) :
    TendstoUniformlyOn g F atTop A := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hh ⊢
  intro ε hε
  filter_upwards [hf ε hε, hh ε hε] with n hfn hhn x hx
  have h1 := hfn x hx
  have h2 := hhn x hx
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  have h3 := hfg n x hx
  have h4 := hgh n x hx
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Increasing functions pinned at both ends converge uniformly to zero.** Let
$f_n:[0,1]\to\mathbb R$ be increasing functions with $f_n(0)=0$ for every $n$ and
$f_n(1)\to0$. Then $f_n\to0$ uniformly on $[0,1]$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.1.9, p. 233,
https://www.jirka.org/ra/. -/
theorem tendstoUniformlyOn_zero_of_monotoneOn {f : ℕ → ℝ → ℝ}
    (hmono : ∀ n, MonotoneOn (f n) (Icc 0 1)) (h0 : ∀ n, f n 0 = 0)
    (h1 : Tendsto (fun n ↦ f n 1) atTop (𝓝 0)) :
    TendstoUniformlyOn f 0 atTop (Icc 0 1) := by
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine tendstoUniformlyOn_of_le_of_le (f := fun _ _ ↦ (0 : ℝ)) (h := fun n _ ↦ f n 1)
    (tendsto_const_nhds.tendstoUniformlyOn_const _) (h1.tendstoUniformlyOn_const _)
    (fun n x hx ↦ ?_) (fun n x hx ↦ hmono n hx h1mem hx.2)
  simpa [h0 n] using hmono n h0mem hx hx.1

/-- **Averages over shrinking intervals converge uniformly.** Let $a\le b$ and let
$h:[a,b]\to\mathbb R$ be continuous. Extend it to $f:\mathbb R\to\mathbb R$ by $f=h$ on
$[a,b]$, $f(x)=h(a)$ for $x<a$ and $f(x)=h(b)$ for $x>b$. Then $f$ is continuous, and the
functions $f_n(x)=\frac n2\int_{x-1/n}^{x+1/n}f$ converge to $h$ uniformly on $[a,b]$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.1.11, p. 233,
https://www.jirka.org/ra/. The singleton case $a=b$ is included here. -/
theorem continuous_and_tendstoUniformlyOn_average {a b : ℝ} (hab : a ≤ b) {h F : ℝ → ℝ}
    (hh : ContinuousOn h (Icc a b)) (hF : ∀ x ∈ Icc a b, F x = h x)
    (hFa : ∀ x < a, F x = h a) (hFb : ∀ x, b < x → F x = h b) :
    Continuous F ∧ TendstoUniformlyOn
      (fun (n : ℕ) x ↦ ((n : ℝ) / 2) * ∫ t in (x - 1 / n)..(x + 1 / n), F t) h atTop
      (Icc a b) := by
  have hproj : ∀ x, F x = h (projIcc a b hab x) := by
    intro x
    rcases lt_or_ge x a with hxa | hxa
    · rw [hFa x hxa, projIcc_of_le_left hab hxa.le]
    rcases le_or_gt x b with hxb | hxb
    · rw [hF x ⟨hxa, hxb⟩, projIcc_of_mem hab ⟨hxa, hxb⟩]
    · rw [hFb x hxb, projIcc_of_right_le hab hxb.le]
  have hcont : Continuous F := by
    have : Continuous (fun x ↦ h (projIcc a b hab x)) :=
      hh.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun x ↦ (projIcc a b hab x).2
    exact this.congr fun x ↦ (hproj x).symm
  refine ⟨hcont, ?_⟩
  have hunif :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hh)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hunif (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn x hx
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn' : 1 / (n : ℝ) < δ :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by omega : N + 1 ≤ n))) hN
  -- the integrand differs from `h x` by less than `ε / 2` on the interval of integration
  have hbound : ∀ t ∈ Ι (x - 1 / n) (x + 1 / n), ‖F t - h x‖ ≤ ε / 2 := by
    intro t ht
    rw [uIoc_of_le (by have : (0 : ℝ) < 1 / n := (by positivity); linarith)] at ht
    have hdist : dist (projIcc a b hab t : ℝ) x < δ := by
      calc dist (projIcc a b hab t : ℝ) x
          = |(projIcc a b hab t : ℝ) - projIcc a b hab x| := by
            rw [Real.dist_eq, projIcc_of_mem hab hx]
        _ ≤ |t - x| := abs_projIcc_sub_projIcc hab
        _ ≤ 1 / n := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        _ < δ := hn'
    rw [hproj t, Real.norm_eq_abs, ← Real.dist_eq]
    exact (hδ' _ (projIcc a b hab t).2 x hx hdist).le
  have hint : IntervalIntegrable F MeasureTheory.volume (x - 1 / n) (x + 1 / n) :=
    hcont.intervalIntegrable _ _
  have hkey : ((n : ℝ) / 2) * (∫ t in (x - 1 / n)..(x + 1 / n), F t) - h x =
      ((n : ℝ) / 2) * ∫ t in (x - 1 / n)..(x + 1 / n), (F t - h x) := by
    rw [integral_sub hint intervalIntegrable_const, integral_const, smul_eq_mul]
    field_simp
    ring
  have hle := norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, show x + 1 / n - (x - 1 / n) = 2 / (n : ℝ) by ring,
    abs_of_pos (by positivity : (0 : ℝ) < 2 / n)] at hle
  rw [Real.dist_eq, abs_sub_comm, hkey, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n / 2)]
  calc (n : ℝ) / 2 * |∫ t in (x - 1 / n)..(x + 1 / n), (F t - h x)|
      ≤ (n : ℝ) / 2 * (ε / 2 * (2 / n)) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- **Uniform convergence of the geometric series on a smaller interval.** Let $0\le c<1$.
The partial sums $\sum_{k=0}^{n-1}x^k$ converge to $1/(1-x)$ uniformly on $[-c,c]$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.1.14(a), p. 233, with the sum
$1/(1-x)$ from Example 6.1.3, p. 228, https://www.jirka.org/ra/. -/
theorem tendstoUniformlyOn_geom_sum_Icc {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, x ^ k) (fun x ↦ 1 / (1 - x)) atTop
      (Icc (-c) c) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ c ^ n / (1 - c)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).div_const (1 - c)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x hx
  have hx1 : x ≠ 1 := by linarith [hx.2]
  have hpos : 0 < 1 - x := by linarith [hx.2]
  have hxc : |x| ≤ c := abs_le.mpr hx
  rw [geom_sum_eq hx1, Real.dist_eq]
  have heq : 1 / (1 - x) - (x ^ n - 1) / (x - 1) = x ^ n / (1 - x) := by
    have : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hpos, abs_pow]
  calc |x| ^ n / (1 - x) ≤ c ^ n / (1 - c) := by
        gcongr
        linarith [hx.2]
    _ < ε := hn

/-- **The geometric series does not converge uniformly on $(-1,1)$.** There is no function
$F$ such that the partial sums $\sum_{k=0}^{n-1}x^k$ converge to $F$ uniformly on $(-1,1)$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.1.14(b), p. 233,
https://www.jirka.org/ra/. -/
theorem not_tendstoUniformlyOn_geom_sum_Ioo (F : ℝ → ℝ) :
    ¬ TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, x ^ k) F atTop (Ioo (-1) 1) := by
  intro hF
  -- a uniform limit is the pointwise limit `1 / (1 - x)`
  have hEq : EqOn F (fun x ↦ 1 / (1 - x)) (Ioo (-1) 1) := by
    intro x hx
    have habs : |x| < 1 := abs_lt.mpr hx
    have h1 := (hasSum_geometric_of_abs_lt_one habs).tendsto_sum_nat
    have h2 := hF.tendsto_at hx
    change F x = 1 / (1 - x)
    rw [one_div]
    exact tendsto_nhds_unique h2 h1
  have h := Metric.tendstoUniformlyOn_iff.mp (hF.congr_right hEq) 1 one_pos
  obtain ⟨n, hn⟩ := (h.and (eventually_ge_atTop 1)).exists
  -- at `x = 1 - 1 / (2 n)` the error is at least `1`
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn.2
  set x : ℝ := 1 - 1 / (2 * n) with hxdef
  have hx0 : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hx1 : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn.2
    linarith
  have hxmem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have herr := hn.1 x hxmem
  have hxne : x ≠ 1 := by linarith
  rw [geom_sum_eq hxne, Real.dist_eq] at herr
  have hpos : 0 < 1 - x := by linarith
  have heq : 1 / (1 - x) - (x ^ n - 1) / (x - 1) = x ^ n / (1 - x) := by
    have : x - 1 ≠ 0 := sub_ne_zero.mpr hxne
    field_simp
    ring
  rw [heq, abs_of_nonneg (div_nonneg (pow_nonneg (by linarith) _) hpos.le),
    div_lt_one hpos] at herr
  -- Bernoulli's inequality gives `x ^ n ≥ 1 / 2 ≥ 1 - x`
  have hber := one_add_mul_le_pow (show -2 ≤ -(1 / (2 * (n : ℝ))) by linarith) n
  have hcalc : (n : ℝ) * -(1 / (2 * n)) = -(1 / 2) := by field_simp
  have hbase : (1 + -(1 / (2 * (n : ℝ)))) = x := by rw [hxdef]; ring
  rw [hcalc, hbase] at hber
  linarith

/-- **Monotone distance to a continuous limit gives uniform convergence.** Let
$f_n,f:[a,b]\to\mathbb R$ be continuous with $f_n(x)\to f(x)$ for every $x\in[a,b]$. Suppose that
for every $x\in[a,b]$ the sequence $(|f_n(x)-f(x)|)_n$ is monotone (increasing or decreasing,
possibly depending on $x$). Then $f_n\to f$ uniformly on $[a,b]$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.2.11, p. 244,
https://www.jirka.org/ra/. The formulation also covers a singleton and, when $b<a$, the empty
interval. -/
theorem tendstoUniformlyOn_Icc_of_monotone_abs_sub {a b : ℝ} {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hf : ∀ n, ContinuousOn (f n) (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hlim : ∀ x ∈ Icc a b, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x)))
    (hmono : ∀ x ∈ Icc a b,
      Monotone (fun n ↦ |f n x - F x|) ∨ Antitone (fun n ↦ |f n x - F x|)) :
    TendstoUniformlyOn f F atTop (Icc a b) := by
  have hzero : ∀ x ∈ Icc a b, Tendsto (fun n ↦ |f n x - F x|) atTop (𝓝 0) := by
    intro x hx
    simpa using ((hlim x hx).sub_const (F x)).abs
  -- an increasing nonnegative sequence tending to zero vanishes, so every sequence decreases
  have hanti : ∀ x ∈ Icc a b, Antitone (fun n ↦ |f n x - F x|) := by
    intro x hx
    rcases hmono x hx with hm | ha
    · have hle := hm.ge_of_tendsto (hzero x hx)
      intro m n _
      have h1 : |f n x - F x| = 0 := le_antisymm (hle n) (abs_nonneg _)
      have h2 : |f m x - F x| = 0 := le_antisymm (hle m) (abs_nonneg _)
      simp only [h1, h2, le_refl]
    · exact ha
  have hdini : TendstoUniformlyOn (fun n x ↦ |f n x - F x|) 0 atTop (Icc a b) :=
    Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
      (fun n ↦ ((hf n).sub hF).abs) hanti continuousOn_const hzero
  exact tendstoUniformlyOn_of_abs_sub_le hdini fun n x _ ↦ le_rfl

end Real
