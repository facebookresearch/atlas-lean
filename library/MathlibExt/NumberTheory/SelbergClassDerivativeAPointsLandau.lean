/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauRight

/-!
# Landau's formula for nonzero values of Selberg derivatives

The frequencies in the logarithmic derivative expansion are indexed by integer products.
Only finitely many products can give frequencies near zero, regardless of the tuple length.
-/

namespace MetaMathlibExt

open Filter Asymptotics

private lemma finite_log_nat_frequencies {ι : Type*} (n : ι → ℕ) (x : ℝ) :
    let u (i : ι) := Real.log x - Real.log (n i)
    (u '' {i | |u i| ≤ 1}).Finite := by
  intro u
  let N := ⌈Real.exp (Real.log x + 1)⌉₊
  apply ((Set.finite_Iic N).image (fun m : ℕ ↦ Real.log x - Real.log m)).subset
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨n i, ?_, rfl⟩
  change n i ≤ N
  by_cases hn : n i = 0
  · simp [hn]
  have h : Real.log (n i) ≤ Real.log x + 1 := by
    change |Real.log x - Real.log (n i)| ≤ 1 at hi
    linarith [(abs_le.mp hi).1]
  have hle := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mp h
  exact_mod_cast hle.trans (Nat.le_ceil _)

/-- **Landau-type formula for the a-points of the k-th derivative (Theorem 2, a ≠ 0).** Let $F$ be
a function in the Selberg class with Dirichlet coefficients $a_F(n)$, write $F^{(k)}$ for the
$k$-th derivative of $F$, let $k \ge 1$, let $a \ne 0$ be a complex number and let $x > 1$ be
real. Let $E_1$, $E_2$ and $\tau$ be real numbers such that $F^{(k)}(s) \ne a$ whenever
$\operatorname{Re} s \ge E_1$, and whenever $\operatorname{Re} s \le E_2$ and
$|\operatorname{Im} s| \ge \tau$. Put

$$c = \sum_{l \ge 0} \sum_{n_0 \cdots n_l = x} \frac{(-1)^{k(l+1)}}{a^{l+1}} (\log n_0)^{k+1}
(\log n_1 \cdots \log n_l)^k a_F(n_0) \cdots a_F(n_l),$$

the inner sum over the natural numbers $n_0, \dots, n_l \ge 1$ with product $x$ (only finitely
many terms are nonzero, since a term vanishes when some $n_i = 1$). Then, as $T \to \infty$,

$$\sum_{\rho} m(\rho) x^{\rho} = \frac{T}{2\pi} c + O(\log T),$$

where $\rho$ runs over the points with $F^{(k)}(\rho) = a$, $E_2 < \operatorname{Re} \rho < E_1$
and $0 < \operatorname{Im} \rho < T$, and $m(\rho)$ is the order of the zero of $F^{(k)} - a$ at
$\rho$.

The paper takes $E_1$, $E_2$, $\tau$ from Lemmas 1 and 3 and restricts to $n_i \ge \ell$, where
$\ell \ge 2$ is least with $a_F(\ell) \ne 0$; the added terms vanish. Its closing remark that the
sum is empty for $x \notin \mathbb{Z}$ is immediate from the condition on the $n_i$.

Source: M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui, *On the a-Points
of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024), Article A11,
Theorem 2 (`integers-2024-A11-thm-2`). -/
public theorem SelbergClassFunction.sum_aPoint_pow_of_ne_zero (F : SelbergClassFunction)
    (k : ℕ) (hk : 1 ≤ k) (a : ℂ) (ha : a ≠ 0) (x : ℝ) (hx : 1 < x) (E₂ E₁ τ : ℝ)
    (h₁ : ∀ s : ℂ, E₁ ≤ s.re → iteratedDeriv k F.toFun s ≠ a)
    (h₂ : ∀ s : ℂ, s.re ≤ E₂ → τ ≤ |s.im| → iteratedDeriv k F.toFun s ≠ a) :
    let c : ℂ := ∑' p : (Σ l : ℕ, Fin (l + 1) → ℕ),
      if (∀ i, 1 ≤ p.2 i) ∧ ((∏ i, p.2 i : ℕ) : ℝ) = x then
        (-1) ^ (k * (p.1 + 1)) / a ^ (p.1 + 1) * (Real.log (p.2 0 : ℝ) : ℂ) ^ (k + 1) *
          (∏ i : Fin p.1, (Real.log (p.2 i.succ : ℝ) : ℂ) ^ k) * ∏ i, F.coeff (p.2 i)
      else 0
    (fun T : ℝ ↦ (∑ᶠ ρ ∈ {ρ : ℂ | E₂ < ρ.re ∧ ρ.re < E₁ ∧ 0 < ρ.im ∧ ρ.im < T ∧
          iteratedDeriv k F.toFun ρ = a},
        (analyticOrderNatAt (fun z ↦ iteratedDeriv k F.toFun z - a) ρ : ℂ) * (x : ℂ) ^ ρ) -
        ((T / (2 * Real.pi) : ℝ) : ℂ) * c)
      =O[atTop] Real.log := by
  intro c
  obtain ⟨E, hE⟩ := F.hasSum_logDeriv_aPoint_of_ne_zero k hk a ha
  let n (p : Σ l : ℕ, Fin (l + 1) → ℕ) := ∏ i, p.2 i
  let u (p : Σ l : ℕ, Fin (l + 1) → ℕ) := Real.log x - Real.log (n p)
  let w (p : Σ l : ℕ, Fin (l + 1) → ℕ) : ℂ :=
    if ∀ i, 1 ≤ p.2 i then
      (-1) ^ (k * (p.1 + 1)) / a ^ (p.1 + 1) * (Real.log (p.2 0 : ℝ) : ℂ) ^ (k + 1) *
        (∏ i : Fin p.1, (Real.log (p.2 i.succ : ℝ) : ℂ) ^ k) * ∏ i, F.coeff (p.2 i)
    else 0
  have hx₀ := zero_lt_one.trans hx
  have hc : c = ∑' p, if u p = 0 then w p else 0 := by
    apply tsum_congr
    intro p
    by_cases hp : ∀ i, 1 ≤ p.2 i
    · have hn : 0 < (n p : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ hp i)
      have he : u p = 0 ↔ (n p : ℝ) = x := by
        rw [show u p = Real.log x - Real.log (n p) from rfl, sub_eq_zero]
        exact ⟨fun h ↦ (Real.log_injOn_pos hx₀ hn h).symm, fun h ↦ by rw [h]⟩
      simp [w, hp, he, n]
    · simp [w, hp]
  rw [hc]
  refine F.landau_of_frequencies k a (E := E) hx h₁ h₂ u w (finite_log_nat_frequencies n x) ?_
  intro s hs
  apply ((hE s hs).mul_left ((x : ℂ) ^ s)).congr_fun
  intro p
  by_cases hp : ∀ i, 1 ≤ p.2 i
  · simp only [w, ite_eq_left hp, u, n, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      exp_log_nat_prod_mul p.2 hp, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx₀.ne'),
      Complex.ofReal_log hx₀.le]
    ring
  · simp [hp, w]

end MetaMathlibExt
