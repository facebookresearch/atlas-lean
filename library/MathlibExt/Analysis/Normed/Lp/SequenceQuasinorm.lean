/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The sequence quasinorm and its power metric below exponent one

For $0 < p < 1$, the gauge $Q(x) = \left(\sum_n |x_n|^p\right)^{1/p}$ on the space
$\ell^p(\mathbb N)$ of complex sequences satisfies the triangle inequality only up to the constant
$2^{1/p - 1}$, while $S(x) = \sum_n |x_n|^p$ gives a metric $d(x, y) = S(x - y)$ on
$\ell^p(\mathbb N)$ with the same neighbourhoods as $Q$.

## Conventions

* $\ell^p(\mathbb N)$ is the set of `x : ℕ → ℂ` with Mathlib's `Memℓp x (ENNReal.ofReal p)`.
* $S(x)$ is the sum `∑' n, ‖x n‖ ^ p`, and $Q(x) = S(x)^{1/p}$.

Related declarations: `LpNormExamples.not_triangle_rpow_sum`,
`MeasureTheory.eLpNorm'_add_le_of_le_one`, `MeasureTheory.inhmgELpNorm_add_le`,
`MeasureTheory.eLpNorm_add_rpow_le_two_rpow_max` and `NNReal.rpow_add_le_mul_rpow_add_rpow`.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger
  Operators*][teschl2014mathematical] (not read; unverified)
-/

public section

namespace MathlibExt

/-- **The sequence quasinorm and its power metric below exponent one.** Let $0 < p < 1$, let
$\ell^p(\mathbb N)$ be the set of complex sequences $x$ for which $S(x) = \sum_n |x_n|^p$ is
finite, and put $Q(x) = S(x)^{1/p}$. Then $\ell^p(\mathbb N)$ is a vector space: it contains $0$
and is closed under sums and complex multiples. On $\ell^p(\mathbb N)$, the function $Q$ vanishes
only at $0$ and satisfies $Q(cx) = |c|\,Q(x)$ for complex $c$, but it does not satisfy the
triangle inequality; it satisfies the relaxed triangle inequality

$$
Q(x + y) \le 2^{1/p - 1}\bigl(Q(x) + Q(y)\bigr).
$$

The function $S = Q^p$ satisfies the triangle inequality $S(x + y) \le S(x) + S(y)$ and is
homogeneous of degree $p$, $S(cx) = |c|^p S(x)$, not of degree one. The function
$d(x, y) = S(x - y)$ is a metric on $\ell^p(\mathbb N)$: it is nonnegative, vanishes exactly when
$x = y$, is symmetric and satisfies the triangle inequality. It gives the same neighbourhoods as
$Q$: at every point $x$ of $\ell^p(\mathbb N)$, a set contains a ball
$\{y \in \ell^p(\mathbb N) : Q(x - y) < r\}$ with $r > 0$ exactly when it contains a ball
$\{y \in \ell^p(\mathbb N) : d(x, y) < \varepsilon\}$ with $\varepsilon > 0$.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger
Operators* (§0.2, Problem 0.17, p. 20) (not read; unverified)][teschl2014mathematical]. -/
theorem seq_quasinorm_and_power_metric_of_lt_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    let ℓp : Set (ℕ → ℂ) := {x | Memℓp x (ENNReal.ofReal p)}
    let S : (ℕ → ℂ) → ℝ := fun x => ∑' n, ‖x n‖ ^ p
    let Q : (ℕ → ℂ) → ℝ := fun x => S x ^ (1 / p)
    let d : (ℕ → ℂ) → (ℕ → ℂ) → ℝ := fun x y => S (x - y)
    ((0 : ℕ → ℂ) ∈ ℓp ∧ (∀ x ∈ ℓp, ∀ y ∈ ℓp, x + y ∈ ℓp) ∧ ∀ c : ℂ, ∀ x ∈ ℓp, c • x ∈ ℓp) ∧
    (∀ x ∈ ℓp, Q x = 0 ↔ x = 0) ∧ (∀ c : ℂ, ∀ x ∈ ℓp, Q (c • x) = ‖c‖ * Q x) ∧
    ¬ (∀ x ∈ ℓp, ∀ y ∈ ℓp, Q (x + y) ≤ Q x + Q y) ∧
    (∀ x ∈ ℓp, ∀ y ∈ ℓp, Q (x + y) ≤ 2 ^ (1 / p - 1) * (Q x + Q y)) ∧
    (∀ x ∈ ℓp, S x = Q x ^ p) ∧
    (∀ x ∈ ℓp, ∀ y ∈ ℓp, S (x + y) ≤ S x + S y) ∧
    (∀ c : ℂ, ∀ x ∈ ℓp, S (c • x) = ‖c‖ ^ p * S x) ∧
    ¬ (∀ c : ℂ, ∀ x ∈ ℓp, S (c • x) = ‖c‖ * S x) ∧
    (∀ x ∈ ℓp, ∀ y ∈ ℓp, 0 ≤ d x y ∧ (d x y = 0 ↔ x = y) ∧ d x y = d y x) ∧
    (∀ x ∈ ℓp, ∀ y ∈ ℓp, ∀ z ∈ ℓp, d x z ≤ d x y + d y z) ∧
    ∀ x ∈ ℓp, ∀ U : Set (ℕ → ℂ),
      (∃ r > 0, {y | y ∈ ℓp ∧ Q (x - y) < r} ⊆ U) ↔
        ∃ ε > 0, {y | y ∈ ℓp ∧ d x y < ε} ⊆ U := by
  intro ℓp S Q d
  have hpR : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp₀.le
  have hpos : 0 < (ENNReal.ofReal p).toReal := by rw [hpR]; exact hp₀
  have hp0 : p ≠ 0 := hp₀.ne'
  have hq : (1 : ℝ) ≤ 1 / p := one_le_one_div hp₀ hp₁.le
  -- Membership in `ℓp` is the summability of the `p`-th powers of the terms.
  have mem_iff : ∀ x, x ∈ ℓp ↔ Summable fun n => ‖x n‖ ^ p := by
    intro x
    change Memℓp x (ENNReal.ofReal p) ↔ _
    rw [memℓp_gen_iff hpos, hpR]
  have term_nonneg : ∀ (x : ℕ → ℂ) n, 0 ≤ ‖x n‖ ^ p :=
    fun x n => Real.rpow_nonneg (norm_nonneg _) _
  have S_nonneg : ∀ x, 0 ≤ S x := fun x => tsum_nonneg (term_nonneg x)
  have Q_nonneg : ∀ x, 0 ≤ Q x := fun x => Real.rpow_nonneg (S_nonneg x) _
  -- On `ℓp`, `Q` is the norm of Mathlib's `lp`, and `S` is its `p`-th power.
  have Q_eq : ∀ x (hx : x ∈ ℓp), Q x = ‖(⟨x, hx⟩ : lp (fun _ : ℕ => ℂ) (ENNReal.ofReal p))‖ := by
    intro x hx
    have h := lp.norm_eq_tsum_rpow hpos (⟨x, hx⟩ : lp (fun _ : ℕ => ℂ) (ENNReal.ofReal p))
    rw [hpR] at h
    exact h.symm
  have S_eq_Q_pow : ∀ x ∈ ℓp, S x = Q x ^ p := by
    intro x hx
    have h := lp.norm_rpow_eq_tsum hpos (⟨x, hx⟩ : lp (fun _ : ℕ => ℂ) (ENNReal.ofReal p))
    rw [hpR] at h
    rw [Q_eq x hx]
    exact h.symm
  have Q_smul : ∀ (c : ℂ), ∀ x ∈ ℓp, Q (c • x) = ‖c‖ * Q x := by
    intro c x hx
    rw [Q_eq x hx, Q_eq (c • x) (Memℓp.const_smul hx c)]
    exact lp.norm_const_smul (ENNReal.ofReal_pos.2 hp₀).ne' (c := c) ⟨x, hx⟩
  have Q_zero_iff : ∀ x ∈ ℓp, Q x = 0 ↔ x = 0 := by
    intro x hx
    rw [Q_eq x hx, lp.norm_eq_zero_iff, lp.eq_zero_iff_coeFn_eq_zero, lp.coe_mk]
  have S_zero_iff : ∀ x ∈ ℓp, S x = 0 ↔ x = 0 := by
    intro x hx
    rw [S_eq_Q_pow x hx, Real.rpow_eq_zero_iff_of_nonneg (Q_nonneg x), and_iff_left hp0,
      Q_zero_iff x hx]
  have S_add : ∀ x ∈ ℓp, ∀ y ∈ ℓp, S (x + y) ≤ S x + S y := by
    intro x hx y hy
    have hsx := (mem_iff x).1 hx
    have hsy := (mem_iff y).1 hy
    have hsxy := (mem_iff (x + y)).1 (Memℓp.add hx hy)
    change ∑' n, ‖(x + y) n‖ ^ p ≤ ∑' n, ‖x n‖ ^ p + ∑' n, ‖y n‖ ^ p
    rw [← hsx.tsum_add hsy]
    refine hsxy.tsum_le_tsum (fun n => ?_) (hsx.add hsy)
    calc ‖(x + y) n‖ ^ p ≤ (‖x n‖ + ‖y n‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp₀.le
      _ ≤ ‖x n‖ ^ p + ‖y n‖ ^ p :=
          Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp₀.le hp₁.le
  have S_smul : ∀ (c : ℂ), ∀ x ∈ ℓp, S (c • x) = ‖c‖ ^ p * S x := by
    intro c x hx
    rw [S_eq_Q_pow (c • x) (Memℓp.const_smul hx c), Q_smul c x hx,
      Real.mul_rpow (norm_nonneg _) (Q_nonneg x), ← S_eq_Q_pow x hx]
  have ball : ∀ z, ∀ r : ℝ, 0 < r → (Q z < r ↔ S z < r ^ p) := by
    intro z r hr
    change S z ^ (1 / p) < r ↔ S z < r ^ p
    rw [one_div]
    exact Real.rpow_inv_lt_iff_of_pos (S_nonneg z) hr.le hp₀
  -- The unit sequences `e k`.
  let e : ℕ → ℕ → ℂ := fun k n => if n = k then 1 else 0
  have e_pow : ∀ k n, ‖e k n‖ ^ p = if n = k then 1 else 0 := by
    intro k n
    by_cases h : n = k <;> simp [e, h, Real.zero_rpow hp0]
  have e_mem : ∀ k, e k ∈ ℓp := by
    intro k
    rw [mem_iff]
    simp_rw [e_pow]
    exact (hasSum_ite_eq k 1).summable
  have S_e : ∀ k, S (e k) = 1 := by
    intro k
    change ∑' n, ‖e k n‖ ^ p = 1
    simp_rw [e_pow]
    exact tsum_ite_eq k 1
  have S_e01 : S (e 0 + e 1) = 2 := by
    change ∑' n, ‖(e 0 + e 1) n‖ ^ p = 2
    have h : ∀ n, ‖(e 0 + e 1) n‖ ^ p = (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) := by
      intro n
      rcases n with _ | _ | n <;> simp [e, Real.zero_rpow hp0]
    simp_rw [h]
    rw [(hasSum_ite_eq 0 (1 : ℝ)).summable.tsum_add (hasSum_ite_eq 1 (1 : ℝ)).summable,
      tsum_ite_eq, tsum_ite_eq]
    norm_num
  refine ⟨⟨zero_memℓp, fun x hx y hy => Memℓp.add hx hy, fun c x hx => Memℓp.const_smul hx c⟩,
    Q_zero_iff, Q_smul, ?_, ?_, S_eq_Q_pow, S_add, S_smul, ?_, ?_, ?_, ?_⟩
  · -- `Q` fails the triangle inequality on `e 0` and `e 1`.
    intro h
    have h1 := h (e 0) (e_mem 0) (e 1) (e_mem 1)
    have hQe : ∀ k, Q (e k) = 1 := fun k => by
      change S (e k) ^ (1 / p) = 1
      rw [S_e, Real.one_rpow]
    have hQ01 : Q (e 0 + e 1) = 2 ^ (1 / p) := by
      change S (e 0 + e 1) ^ (1 / p) = _
      rw [S_e01]
    rw [hQ01, hQe, hQe] at h1
    have h2 : (2 : ℝ) ^ (1 : ℝ) < 2 ^ (1 / p) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by rw [lt_div_iff₀ hp₀]; linarith)
    rw [Real.rpow_one] at h2
    linarith
  · -- The relaxed triangle inequality.
    intro x hx y hy
    change S (x + y) ^ (1 / p) ≤ 2 ^ (1 / p - 1) * (S x ^ (1 / p) + S y ^ (1 / p))
    calc S (x + y) ^ (1 / p) ≤ (S x + S y) ^ (1 / p) :=
          Real.rpow_le_rpow (S_nonneg _) (S_add x hx y hy) (by positivity)
      _ ≤ 2 ^ (1 / p - 1) * (S x ^ (1 / p) + S y ^ (1 / p)) := by
          have h := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨S x, S_nonneg x⟩ ⟨S y, S_nonneg y⟩ hq
          rw [← NNReal.coe_le_coe] at h
          push_cast at h
          exact h
  · -- `S` is not homogeneous of degree one.
    intro h
    have h2 := h 2 (e 0) (e_mem 0)
    rw [S_smul 2 (e 0) (e_mem 0), S_e] at h2
    have h3 : (2 : ℝ) ^ p < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp₁
    rw [Real.rpow_one] at h3
    norm_num at h2
    linarith
  · -- `d` is nonnegative, vanishes exactly on the diagonal and is symmetric.
    intro x hx y hy
    refine ⟨S_nonneg _, ?_, ?_⟩
    · change S (x - y) = 0 ↔ x = y
      rw [S_zero_iff _ (Memℓp.sub hx hy), sub_eq_zero]
    · change ∑' n, ‖(x - y) n‖ ^ p = ∑' n, ‖(y - x) n‖ ^ p
      congr 1
      funext n
      rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]
  · -- The triangle inequality for `d`.
    intro x hx y hy z hz
    change S (x - z) ≤ S (x - y) + S (y - z)
    have h := S_add (x - y) (Memℓp.sub hx hy) (y - z) (Memℓp.sub hy hz)
    rwa [sub_add_sub_cancel] at h
  · -- `d` and `Q` give the same neighbourhoods.
    intro x _ U
    constructor
    · rintro ⟨r, hr, hU⟩
      exact ⟨r ^ p, Real.rpow_pos_of_pos hr p, fun y hy => hU ⟨hy.1, (ball _ r hr).2 hy.2⟩⟩
    · rintro ⟨ε, hε, hU⟩
      refine ⟨ε ^ (1 / p), Real.rpow_pos_of_pos hε _, fun y hy => hU ⟨hy.1, ?_⟩⟩
      have h := (ball _ _ (Real.rpow_pos_of_pos hε (1 / p))).1 hy.2
      rwa [← Real.rpow_mul hε.le, one_div_mul_cancel hp0, Real.rpow_one] at h

end MathlibExt
