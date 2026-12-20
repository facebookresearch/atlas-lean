/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Irrational

/-!
# A pointwise derivative limit discontinuous exactly at the rationals

The functions $f_n(x)=x/(1+(nx)^2)$ tend to zero uniformly while their derivatives, bounded by
one, tend to the indicator of the origin. Summing translates of $f_n$ by an enumeration of the
rationals with weights $2^{-(k+1)}$ keeps uniform convergence to zero, but the derivatives then
converge to a function which is discontinuous exactly at the rationals.
-/

public section

open Filter Set Topology

namespace Real

/-- The derivative of `x / (1 + (n x) ^ 2)`. -/
private noncomputable def fd (n : ℕ) (x : ℝ) : ℝ := (1 - (n * x) ^ 2) / (1 + (n * x) ^ 2) ^ 2

private theorem one_add_sq_pos (n : ℕ) (x : ℝ) : 0 < 1 + ((n : ℝ) * x) ^ 2 := by positivity

private theorem hasDerivAt_f (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y / (1 + ((n : ℝ) * y) ^ 2)) (fd n x) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ 1 + ((n : ℝ) * y) ^ 2)
      (((2 : ℕ) : ℝ) * ((n : ℝ) * x) ^ (2 - 1) * ((n : ℝ) * 1)) x :=
    (((hasDerivAt_id x).const_mul (n : ℝ)).pow 2).const_add 1
  convert (hasDerivAt_id x).div hd (one_add_sq_pos n x).ne' using 1
  · rfl
  · have h := (one_add_sq_pos n x).ne'
    simp only [fd, id_eq]
    field_simp
    ring

private theorem deriv_f (n : ℕ) (x : ℝ) :
    deriv (fun y : ℝ ↦ y / (1 + ((n : ℝ) * y) ^ 2)) x = fd n x :=
  (hasDerivAt_f n x).deriv

private theorem abs_fd_le_inv (n : ℕ) (x : ℝ) : |fd n x| ≤ 1 / (1 + ((n : ℝ) * x) ^ 2) := by
  have hu : 0 ≤ ((n : ℝ) * x) ^ 2 := sq_nonneg _
  have hpos := one_add_sq_pos n x
  rw [fd, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + ((n : ℝ) * x) ^ 2) ^ 2),
    div_le_div_iff₀ (by positivity) hpos, one_mul]
  have : |1 - ((n : ℝ) * x) ^ 2| ≤ 1 + ((n : ℝ) * x) ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  nlinarith

private theorem abs_f_le (n : ℕ) (hn : 1 ≤ n) (y : ℝ) :
    |y / (1 + ((n : ℝ) * y) ^ 2)| ≤ 1 / (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos := one_add_sq_pos n y
  rw [abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (by linarith), one_mul]
  have h1 : (n : ℝ) * |y| ≤ 1 + ((n : ℝ) * y) ^ 2 := by
    have : ((n : ℝ) * y) ^ 2 = ((n : ℝ) * |y|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [this]
    nlinarith [sq_nonneg ((n : ℝ) * |y| - 1)]
  linarith [mul_comm (n : ℝ) |y|]

private theorem tendsto_one_div_nat_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 / (n : ℝ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  refine ⟨by omega, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hN⟩
  exact_mod_cast hn

/-- **A uniformly null sequence of rational functions.** The functions
$f_n(x)=x/(1+(nx)^2)$ converge to $0$ uniformly on $\mathbb R$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.21(a), p. 245, https://www.jirka.org/ra/. -/
theorem tendstoUniformly_div_one_add_sq :
    TendstoUniformly (fun (n : ℕ) (x : ℝ) ↦ x / (1 + ((n : ℝ) * x) ^ 2)) 0 atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [tendsto_one_div_nat_eventually hε] with n hn x
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
  exact (abs_f_le n hn.1 x).trans_lt hn.2

/-- **Bounded derivatives with a discontinuous pointwise limit.** For
$f_n(x)=x/(1+(nx)^2)$ one has $|f_n'(x)|\le1$ for all $n$ and $x$. Moreover $f_n'(x)\to1$ if
$x=0$ and $f_n'(x)\to0$ if $x\ne0$, and this pointwise limit is discontinuous at the origin.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.2.21(b,c) (posed as exercises),
p. 245, https://www.jirka.org/ra/. Part (b) asks for the derivative bound and part (c) for a
pointwise limit discontinuous at zero. The explicit limit values and the bound at the extra
initial index $n=0$ are derived here. -/
theorem abs_deriv_le_one_and_tendsto_deriv :
    (∀ (n : ℕ) (x : ℝ), |deriv (fun y : ℝ ↦ y / (1 + ((n : ℝ) * y) ^ 2)) x| ≤ 1) ∧
    (∀ x : ℝ, Tendsto (fun n : ℕ ↦ deriv (fun y : ℝ ↦ y / (1 + ((n : ℝ) * y) ^ 2)) x) atTop
      (𝓝 (if x = 0 then 1 else 0))) ∧
    ¬ ContinuousAt (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) 0 := by
  refine ⟨fun n x ↦ ?_, fun x ↦ ?_, fun hc ↦ ?_⟩
  · rw [deriv_f]
    refine (abs_fd_le_inv n x).trans ?_
    rw [div_le_one (one_add_sq_pos n x)]
    linarith [sq_nonneg ((n : ℝ) * x)]
  · simp_rw [deriv_f]
    by_cases hx : x = 0
    · subst hx
      simp [fd]
    · rw [ite_eq_right hx]
      have hinf : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) * x) ^ 2) atTop atTop := by
        have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ)) ^ 2) atTop atTop :=
          (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
        have h3 := h2.atTop_mul_const (sq_pos_of_ne_zero hx)
        refine tendsto_atTop_add_const_left _ 1 (h3.congr fun n ↦ ?_)
        ring
      have hlim : Tendsto (fun n : ℕ ↦ 1 / (1 + ((n : ℝ) * x) ^ 2)) atTop (𝓝 0) := by
        exact (tendsto_inv_atTop_zero.comp hinf).congr fun n ↦ by simp [one_div]
      exact squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact abs_fd_le_inv n x) hlim
  · have h := hc.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : (fun n : ℕ ↦ (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) (1 / ((n : ℝ) + 1))) =
        fun _ ↦ 0 := by
      funext n
      change (if (1 / ((n : ℝ) + 1)) = 0 then (1 : ℝ) else 0) = 0
      rw [ite_eq_right (by positivity)]
    rw [Function.comp_def, h0, ite_eq_left rfl] at h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

/-- **Weighted rational translates preserve uniform convergence to zero.** Let
$(a_k)_{k\ge0}$ be any sequence of rational numbers and
$g_n(x)=\sum_{k=0}^{n-1}2^{-(k+1)}f_n(x-a_k)$, where $f_n(x)=x/(1+(nx)^2)$. Then $g_n\to0$
uniformly on $\mathbb R$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.2.21(d) (posed as an exercise), p. 245,
https://www.jirka.org/ra/. Lebl uses a one-based enumeration of the rationals. The zero-based
formula for an arbitrary rational sequence, without injectivity or surjectivity, is derived here. -/
theorem tendstoUniformly_sum_translates (a : ℕ → ℚ) :
    TendstoUniformly (fun (n : ℕ) (x : ℝ) ↦ ∑ k ∈ Finset.range n,
      (1 / 2 : ℝ) ^ (k + 1) * ((x - a k) / (1 + ((n : ℝ) * (x - a k)) ^ 2))) 0 atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [tendsto_one_div_nat_eventually hε] with n hn x
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
  refine lt_of_le_of_lt ?_ hn.2
  calc |∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) *
        ((x - a k) / (1 + ((n : ℝ) * (x - a k)) ^ 2))|
      ≤ ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) * (1 / n) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (abs_f_le n hn.1 _) (by positivity)
    _ = (1 / 2) * (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) * (1 / n) := by
        rw [← Finset.sum_mul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (1 / 2) * 2 * (1 / n) := by
        gcongr
        exact sum_geometric_two_le n
    _ = 1 / n := by ring

/-- **Derivatives converging to a function discontinuous exactly at the rationals.** Let
$a_0,a_1,a_2,\ldots$ enumerate $\mathbb Q$ bijectively, let $f_n(x)=x/(1+(nx)^2)$ and
$g_n(x)=\sum_{k=0}^{n-1}2^{-(k+1)}f_n(x-a_k)$. There is a function $\psi:\mathbb R\to\mathbb R$
with $g_n'(x)\to\psi(x)$ for every real $x$, such that $\psi$ is discontinuous at every rational
point, continuous at every irrational point, and $\psi(q)\ne0$ for every rational $q$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.21(e), p. 245, https://www.jirka.org/ra/; the book indexes the enumeration and the weights
from $1$. -/
theorem exists_tendsto_deriv_sum_translates (a : ℕ → ℚ) (ha : Function.Bijective a) :
    ∃ ψ : ℝ → ℝ,
      (∀ x : ℝ, Tendsto (fun n : ℕ ↦ deriv (fun y : ℝ ↦ ∑ k ∈ Finset.range n,
        (1 / 2 : ℝ) ^ (k + 1) * ((y - a k) / (1 + ((n : ℝ) * (y - a k)) ^ 2))) x) atTop
        (𝓝 (ψ x))) ∧
      (∀ q : ℚ, ¬ ContinuousAt ψ q) ∧ (∀ x : ℝ, Irrational x → ContinuousAt ψ x) ∧
      ∀ q : ℚ, ψ q ≠ 0 := by
  let w (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)
  have hw : ∀ k, 0 < w k := fun k ↦ by positivity
  have hsum : Summable w := by
    simpa [w, pow_succ] using (summable_geometric_two).mul_right (1 / 2 : ℝ)
  let ψ (x : ℝ) : ℝ := ∑' k, w k * (if x = (a k : ℝ) then 1 else 0)
  -- the value of `ψ` at a point of the enumeration, and elsewhere
  have hψa : ∀ j, ψ (a j) = w j := by
    intro j
    rw [show ψ (a j) = ∑' k, w k * (if (a j : ℝ) = (a k : ℝ) then 1 else 0) from rfl,
      tsum_eq_single j]
    · simp
    · intro k hk
      rw [ite_eq_right, mul_zero]
      intro h
      exact hk (ha.1 (by exact_mod_cast h)).symm
  have hψ0 : ∀ x : ℝ, (∀ k, x ≠ (a k : ℝ)) → ψ x = 0 := by
    intro x hx
    simp [ψ, hx]
  have hψnonneg : ∀ x, 0 ≤ ψ x := fun x ↦
    tsum_nonneg fun k ↦ mul_nonneg (hw k).le (by split_ifs <;> norm_num)
  have hψirr : ∀ x : ℝ, Irrational x → ψ x = 0 := fun x hx ↦
    hψ0 x fun k h ↦ hx ⟨a k, h.symm⟩
  refine ⟨ψ, fun x ↦ ?_, fun q hq ↦ ?_, fun x hx ↦ ?_, fun q ↦ ?_⟩
  · -- differentiate termwise, then pass to the limit by dominated convergence
    have hder : ∀ n : ℕ, deriv (fun y : ℝ ↦ ∑ k ∈ Finset.range n,
        (1 / 2 : ℝ) ^ (k + 1) * ((y - a k) / (1 + ((n : ℝ) * (y - a k)) ^ 2))) x =
        ∑' k, (if k < n then w k * fd n (x - a k) else 0) := by
      intro n
      have h : HasDerivAt (fun y : ℝ ↦ ∑ k ∈ Finset.range n,
          (1 / 2 : ℝ) ^ (k + 1) * ((y - a k) / (1 + ((n : ℝ) * (y - a k)) ^ 2)))
          (∑ k ∈ Finset.range n, w k * fd n (x - a k)) x := by
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hc : HasDerivAt (fun y : ℝ ↦ y - (a k : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
        have := ((hasDerivAt_f n (x - a k)).comp x hc).const_mul (w k)
        simpa [Function.comp_def, w] using this
      rw [h.deriv, tsum_eq_sum (s := Finset.range n)]
      · exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_range.mp hk)]
      · intro k hk
        rw [ite_eq_right (fun h ↦ hk (Finset.mem_range.mpr h))]
    simp_rw [hder]
    refine tendsto_tsum_of_dominated_convergence hsum (fun k ↦ ?_) (Eventually.of_forall
      fun n k ↦ ?_)
    · have hlim := (abs_deriv_le_one_and_tendsto_deriv.2.1 (x - a k)).const_mul (w k)
      simp_rw [deriv_f] at hlim
      have heq : (fun n : ℕ ↦ w k * fd n (x - a k)) =ᶠ[atTop]
          (fun n ↦ if k < n then w k * fd n (x - a k) else 0) := by
        filter_upwards [eventually_gt_atTop k] with n hn
        rw [ite_eq_left hn]
      have hval : w k * (if x - (a k : ℝ) = 0 then 1 else 0) =
          w k * (if x = (a k : ℝ) then 1 else 0) := by
        by_cases h : x = (a k : ℝ) <;> simp [h, sub_eq_zero]
      exact hval ▸ hlim.congr' heq
    · split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw k)]
        have h1 := abs_deriv_le_one_and_tendsto_deriv.1 n (x - a k)
        rw [deriv_f] at h1
        nlinarith [hw k]
      · simp [(hw k).le]
  · -- near a rational point there are irrational points, where `ψ` vanishes
    obtain ⟨j, rfl⟩ := ha.2 q
    have h := hq.tendsto
    have hfreq : ∃ᶠ y in 𝓝 ((a j : ℚ) : ℝ), Irrational y :=
      mem_closure_iff_frequently.mp (dense_irrational _)
    rw [hψa j] at h
    have hev := h.eventually (lt_mem_nhds (half_lt_self (hw j)))
    obtain ⟨y, hy1, hy2⟩ := (hfreq.and_eventually hev).exists
    rw [hψirr y hy1] at hy2
    linarith [half_pos (hw j)]
  · -- away from finitely many rationals, `ψ` is small
    rw [ContinuousAt, hψirr x hx]
    refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun y ↦
      hb.trans_le (hψnonneg y), fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hne : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.range N, y ≠ (a k : ℝ) :=
      (Finset.eventually_all _).2 fun k _ ↦ eventually_ne_nhds fun h ↦ hx ⟨a k, h.symm⟩
    filter_upwards [hne] with y hy
    by_cases hya : ∃ k, y = (a k : ℝ)
    · obtain ⟨k, rfl⟩ := hya
      rw [hψa k]
      have hk : N ≤ k := by
        by_contra hk
        exact hy k (Finset.mem_range.mpr (by omega)) rfl
      calc w k = (1 / 2 : ℝ) ^ (k + 1) := rfl
        _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ < ε := hN
    · push Not at hya
      rw [hψ0 y hya]
      exact hε
  · obtain ⟨j, rfl⟩ := ha.2 q
    rw [hψa j]
    exact (hw j).ne'

end Real
