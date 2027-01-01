/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauRight
import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsHasSumLogDerivZero

/-!
# Landau's formula for the zeros of Selberg derivatives

Let `F` be a function in the Selberg class with a nonzero Dirichlet coefficient `a(n)`, `n ≥ 2`,
let `k ≥ 1` and let `x > 1` be real. As `T → ∞`, `SelbergClassFunction.sum_zero_pow` gives, up to
an error `O(log T)`, the sum of `x ^ ρ`, with multiplicity, over the zeros `ρ` of `F^(k)` in an
open vertical strip with `0 < Im ρ < T`, when `F^(k)` has no zeros to the right of the strip and
none of large height to its left. The formula for the points where `F^(k)` takes a nonzero value
is `SelbergClassFunction.sum_aPoint_pow_of_ne_zero`.

The theorem was proved by M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui in
*On the a-Points of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024),
Article A11, Theorem 2. This formalisation makes no claim of independence or priority.
-/

namespace MetaMathlibExt

open Filter Asymptotics

/-- For fixed `x` and `ℓ > 0`, only finitely many of the numbers
`log x + (l + 1) log ℓ - log n`, for natural numbers `l` and `n ≥ ℓ (ℓ + 1) ^ l`, lie in
`[-1, 1]`. -/
private lemma finite_log_nat_mul_pow_frequencies {ℓ : ℕ} (hℓ : 0 < ℓ) (x : ℝ) :
    {u : ℝ | |u| ≤ 1 ∧ ∃ l n : ℕ, ℓ * (ℓ + 1) ^ l ≤ n ∧
      u = Real.log x + (l + 1) * Real.log ℓ - Real.log n}.Finite := by
  have hℓ₀ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hδ : 0 < Real.log (ℓ + 1) - Real.log ℓ :=
    sub_pos.mpr (Real.log_lt_log hℓ₀ (lt_add_one _))
  let L := ⌈(Real.log x + 1) / (Real.log (ℓ + 1) - Real.log ℓ)⌉₊
  let N := ⌈Real.exp (Real.log x + 1 + (L + 1) * Real.log ℓ)⌉₊
  apply (((Set.finite_Iic L).prod (Set.finite_Iic N)).image
    fun p : ℕ × ℕ ↦ Real.log x + (p.1 + 1) * Real.log ℓ - Real.log p.2).subset
  rintro _ ⟨hu, l, n, hn, rfl⟩
  have hu := (abs_le.mp hu).1
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have hlog : Real.log ℓ + l * Real.log (ℓ + 1) ≤ Real.log n := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hn)
  have hl : (l : ℝ) ≤ L := ((le_div_iff₀ hδ).mpr (by linarith)).trans (Nat.le_ceil _)
  have hnN : (n : ℝ) ≤ N := by
    refine ((Real.log_le_iff_le_exp hn₀).mp ?_).trans (Nat.le_ceil _)
    linarith [mul_le_mul_of_nonneg_right hl (Real.log_natCast_nonneg ℓ)]
  exact ⟨(l, n), ⟨Nat.cast_le.mp hl, Nat.cast_le.mp hnN⟩, rfl⟩

/-- **Landau-type formula for the zeros of the k-th derivative (Theorem 2, zeros case).** Let $F$
be a function in the Selberg class with Dirichlet coefficients $a(n)$, write $F^{(k)}$ for the
$k$-th derivative of $F$, let $k \ge 1$, let $\ell \ge 2$ be such that $a(\ell) \ne 0$ and
$a(n) = 0$ for $2 \le n < \ell$, and let $x > 1$ be real. Let $E_1$, $E_2$ and $\tau$ be real
numbers such that $F^{(k)}(s) \ne 0$ whenever $\operatorname{Re} s \ge E_1$, and whenever
$\operatorname{Re} s \le E_2$ and $|\operatorname{Im} s| \ge \tau$. Put

$$c = \sum_{l \ge 0} \sum_{n_0, \dots, n_l} \left(\frac{-1}{a(\ell) (\log \ell)^k}\right)^{l+1}
(\log n_0)^{k+1} (\log n_1 \cdots \log n_l)^k a(n_0) \cdots a(n_l),$$

the inner sum over the natural numbers $n_0 \ge \ell$ and $n_1, \dots, n_l \ge \ell + 1$ with
$n_0 \cdots n_l = x \ell^{l+1}$ (a finite sum, since $n_0 \cdots n_l \ge \ell (\ell + 1)^l$).
Then, as $T \to \infty$,

$$\sum_{\rho} m(\rho) x^{\rho} = \frac{T}{2\pi} c + O(\log T),$$

where $\rho$ runs over the zeros of $F^{(k)}$ with $E_2 < \operatorname{Re} \rho < E_1$ and
$0 < \operatorname{Im} \rho < T$, and $m(\rho)$ is the order of the zero of $F^{(k)}$ at $\rho$.

The paper takes $E_1$, $E_2$, $\tau$ from Lemmas 1 and 3. Its closing remark that the sum is
empty when $\ell^n x \notin \mathbb{Z}$ for all $n$ is not stated separately.

Source: M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui, *On the a-Points
of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024), Article A11,
Theorem 2 (`integers-2024-A11-thm-2`). -/
public theorem SelbergClassFunction.sum_zero_pow (F : SelbergClassFunction) (k : ℕ)
    (hk : 1 ≤ k) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hℓF : F.coeff ℓ ≠ 0)
    (hmin : ∀ n, 2 ≤ n → n < ℓ → F.coeff n = 0) (x : ℝ) (hx : 1 < x) (E₂ E₁ τ : ℝ)
    (h₁ : ∀ s : ℂ, E₁ ≤ s.re → iteratedDeriv k F.toFun s ≠ 0)
    (h₂ : ∀ s : ℂ, s.re ≤ E₂ → τ ≤ |s.im| → iteratedDeriv k F.toFun s ≠ 0) :
    let c : ℂ := ∑' p : (Σ l : ℕ, Fin (l + 1) → ℕ),
      if ℓ ≤ p.2 0 ∧ (∀ i : Fin p.1, ℓ + 1 ≤ p.2 i.succ) ∧
          ((∏ i, p.2 i : ℕ) : ℝ) = x * (ℓ : ℝ) ^ (p.1 + 1) then
        (-1 / (F.coeff ℓ * (Real.log ℓ : ℂ) ^ k)) ^ (p.1 + 1) *
          (Real.log (p.2 0 : ℝ) : ℂ) ^ (k + 1) *
          (∏ i : Fin p.1, (Real.log (p.2 i.succ : ℝ) : ℂ) ^ k) * ∏ i, F.coeff (p.2 i)
      else 0
    (fun T : ℝ ↦ (∑ᶠ ρ ∈ {ρ : ℂ | E₂ < ρ.re ∧ ρ.re < E₁ ∧ 0 < ρ.im ∧ ρ.im < T ∧
          iteratedDeriv k F.toFun ρ = 0},
        (analyticOrderNatAt (fun z ↦ iteratedDeriv k F.toFun z - 0) ρ : ℂ) * (x : ℂ) ^ ρ) -
        ((T / (2 * Real.pi) : ℝ) : ℂ) * c)
      =O[atTop] Real.log := by
  classical
  intro c
  obtain ⟨E, hE⟩ := F.hasSum_logDeriv_zero k hk ℓ hℓ hℓF hmin
  let P (p : Σ l : ℕ, Fin (l + 1) → ℕ) := ℓ ≤ p.2 0 ∧ ∀ i : Fin p.1, ℓ + 1 ≤ p.2 i.succ
  let n (p : Σ l : ℕ, Fin (l + 1) → ℕ) := ∏ i, p.2 i
  -- Tuples outside the range of summation get the weight `0` and a frequency away from zero.
  let u (p : Σ l : ℕ, Fin (l + 1) → ℕ) : ℝ :=
    if P p then Real.log x + (p.1 + 1) * Real.log ℓ - Real.log (n p) else 2
  let w (p : Σ l : ℕ, Fin (l + 1) → ℕ) : ℂ :=
    if P p then
      (-1 / (F.coeff ℓ * (Real.log ℓ : ℂ) ^ k)) ^ (p.1 + 1) *
        (Real.log (p.2 0 : ℝ) : ℂ) ^ (k + 1) *
        (∏ i : Fin p.1, (Real.log (p.2 i.succ : ℝ) : ℂ) ^ k) * ∏ i, F.coeff (p.2 i)
    else 0
  have hx₀ := zero_lt_one.trans hx
  have hℓ₀ : 0 < ℓ := by omega
  have hn {p} (hp : P p) : ℓ * (ℓ + 1) ^ p.1 ≤ n p := by
    simp only [n, Fin.prod_univ_succ]
    refine Nat.mul_le_mul hp.1 ?_
    simpa using Finset.univ.pow_card_le_prod (fun i : Fin p.1 ↦ p.2 i.succ) _ fun i _ ↦ hp.2 i
  have hc : c = ∑' p, if u p = 0 then w p else 0 := by
    apply tsum_congr
    intro p
    by_cases hp : P p
    · have hnp : 0 < (n p : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) (hn hp))
      have hu : u p = Real.log (x * (ℓ : ℝ) ^ (p.1 + 1)) - Real.log (n p) := by
        rw [Real.log_mul hx₀.ne' (by positivity), Real.log_pow, Nat.cast_add_one]
        exact ite_eq_left hp
      have he : u p = 0 ↔ (n p : ℝ) = x * (ℓ : ℝ) ^ (p.1 + 1) := by
        rw [hu, sub_eq_zero, eq_comm,
          Real.log_injOn_pos.eq_iff hnp (Set.mem_Ioi.mpr (by positivity))]
      simp only [he, w, n, ite_eq_left hp, hp.1, hp.2, implies_true, true_and]
    · rw [ite_eq_right fun h ↦ hp ⟨h.1, h.2.1⟩]
      simp only [w, ite_eq_right hp, ite_self]
  rw [hc]
  refine F.landau_of_frequencies k 0 (E := E) hx h₁ h₂ u w ?_ ?_
  · refine (finite_log_nat_mul_pow_frequencies hℓ₀ x).subset ?_
    rintro _ ⟨p, hu, rfl⟩
    by_cases hp : P p
    · exact ⟨hu, p.1, n p, hn hp, ite_eq_left hp⟩
    · norm_num [u, hp] at hu
  intro s hs
  rw [sub_zero]
  apply ((hE s hs).mul_left ((x : ℂ) ^ s)).congr_fun
  intro p
  by_cases hp : P p
  · have hp₁ : ∀ i, 1 ≤ p.2 i :=
      Fin.cases (hℓ₀.trans_le hp.1) fun i ↦ ℓ.succ_pos.trans_le (hp.2 i)
    have hexp : Complex.exp (u p * s) =
        (x : ℂ) ^ s * (ℓ : ℂ) ^ (((p.1 + 1 : ℕ) : ℂ) * s) / ∏ i, (p.2 i : ℂ) ^ s := by
      rw [← exp_log_nat_prod_mul p.2 hp₁ s,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx₀.ne'),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hℓ₀.ne'), ← Complex.exp_add,
        ← Complex.exp_sub, ← Complex.ofReal_log hx₀.le, ← Complex.natCast_log]
      simp only [u, ite_eq_left hp, n]
      push_cast
      ring_nf
    simp only [w, ite_eq_left hp, hexp]
    rw [ite_eq_left hp]
    ring
  · simp only [w, ite_eq_right hp, zero_mul]
    rw [ite_eq_right hp, mul_zero]

end MetaMathlibExt
