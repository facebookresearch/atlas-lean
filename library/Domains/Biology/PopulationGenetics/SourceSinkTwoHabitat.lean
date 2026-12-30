/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Monomorphic source–sink equilibrium in two habitats -/

namespace Domains.Biology.PopulationGenetics

/-- With no mutation, both habitats concentrated at the source optimum $-\theta$, and no
migration back to the source, write $a = r_2 - 4s_2\theta^2$ for the growth rate at that trait in
the sink. Here $r_1,r_2$ are the growth rates at the respective optima, $s_2$ is the sink's
quadratic selection coefficient, and $\kappa_1,\kappa_2>0$ are the competition coefficients.
The population-size rates are
$N_1(r_1-\kappa_1 N_1)-m_1N_1$ and $N_2(a-\kappa_2 N_2)+m_1N_1$.

If the source emigration rate satisfies $0<m_1<r_1$, the only equilibrium with $N_1>0$ and
$N_2\ge 0$ has $N_1=(r_1-m_1)/\kappa_1$ and $N_2=B(m_1)>0$, where

$$
B(m)=\frac{a+\sqrt{a^2+4\kappa_2 m (r_1-m)/\kappa_1}}{2\kappa_2}.
$$

Without immigration the same branch has value $B(0)=\max(a,0)/\kappa_2$.

Source: [S. Mirrahimi and S. Gandon, *Evolution of specialization in heterogeneous environments:
equilibrium between selection, mutation and migration* (§2, equations (1)–(5), and §3,
source–sink case)][mirrahimi2020specialization] (not read; unverified). -/
public theorem source_sink_two_habitat_equilibrium (r₁ r₂ κ₁ κ₂ s₂ θ m₁ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hm₁ : 0 < m₁) (hmr : m₁ < r₁) :
    let a := r₂ - 4 * s₂ * θ ^ 2
    let source := (r₁ - m₁) / κ₁
    let sink (m : ℝ) := (a + Real.sqrt (a ^ 2 + 4 * κ₂ * (m * ((r₁ - m) / κ₁)))) / (2 * κ₂)
    0 < sink m₁ ∧
      (∀ N₁ N₂ : ℝ,
        (0 < N₁ ∧ 0 ≤ N₂ ∧
          N₁ * (r₁ - κ₁ * N₁) - m₁ * N₁ = 0 ∧ N₂ * (a - κ₂ * N₂) + m₁ * N₁ = 0) ↔
        N₁ = source ∧ N₂ = sink m₁) ∧
      sink 0 = max a 0 / κ₂ := by
  intro a source sink
  have hsource_pos : 0 < source := div_pos (sub_pos.mpr hmr) hκ₁
  have hsource (N : ℝ) : (0 < N ∧ N * (r₁ - κ₁ * N) - m₁ * N = 0) ↔ N = source := by
    constructor
    · rintro ⟨hN, h⟩
      have hf : N * (r₁ - m₁ - κ₁ * N) = 0 := by linarith only [h]
      have hh := (mul_eq_zero.mp hf).resolve_left hN.ne'
      exact (eq_div_iff hκ₁.ne').mpr (by linarith only [hh])
    · rintro rfl
      have h : source * κ₁ = r₁ - m₁ := div_mul_cancel₀ _ hκ₁.ne'
      have hh : r₁ - κ₁ * source = m₁ := by linarith only [h]
      exact ⟨hsource_pos, by rw [hh, mul_comm source m₁, sub_self]⟩
  let b := m₁ * source
  let d := Real.sqrt (a ^ 2 + 4 * κ₂ * b)
  have hb : 0 < b := mul_pos hm₁ hsource_pos
  have hdisc : a ^ 2 < a ^ 2 + 4 * κ₂ * b := by
    exact lt_add_of_pos_right _ (mul_pos (mul_pos (by norm_num) hκ₂) hb)
  have hdabs : |a| < d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) hdisc
  have hden : 0 < 2 * κ₂ := mul_pos (by norm_num) hκ₂
  have hsink : sink m₁ = (a + d) / (2 * κ₂) := rfl
  have hsink_pos : 0 < sink m₁ := by
    rw [hsink, add_comm a d]
    exact div_pos (neg_lt_iff_pos_add.mp ((neg_le_abs a).trans_lt hdabs)) hden
  have hneg : (a - d) / (2 * κ₂) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr ((le_abs_self a).trans_lt hdabs)) hden
  have hdelta : discrim κ₂ (-a) (-b) = d * d := by
    dsimp only [d]
    rw [Real.mul_self_sqrt ((sq_nonneg a).trans hdisc.le)]
    unfold discrim
    ring
  have hsink_iff (N : ℝ) (hN : 0 ≤ N) : N * (a - κ₂ * N) + b = 0 ↔ N = sink m₁ := by
    have hquad : N * (a - κ₂ * N) + b = 0 ↔ κ₂ * (N * N) + (-a) * N + (-b) = 0 := by
      constructor <;> intro h <;> linarith only [h]
    rw [hquad, quadratic_eq_zero_iff hκ₂.ne' hdelta]
    simpa only [neg_neg, hsink] using (or_iff_left (ne_of_gt (hneg.trans_le hN)))
  refine ⟨hsink_pos, ?_, ?_⟩
  · intro N₁ N₂
    constructor
    · rintro ⟨hN₁, hN₂, hf₁, hf₂⟩
      have h := (hsource N₁).mp ⟨hN₁, hf₁⟩
      exact ⟨h, (hsink_iff N₂ hN₂).mp (by simpa only [h] using hf₂)⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨hsource_pos, hsink_pos.le, ((hsource source).mpr rfl).2,
        (hsink_iff (sink m₁) hsink_pos.le).mpr rfl⟩
  · simp only [sink, zero_mul, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      field_simp
      ring
    · simp [abs_of_nonpos h, max_eq_right h]

end Domains.Biology.PopulationGenetics
