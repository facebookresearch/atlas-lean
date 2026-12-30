/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CAR T cells and lymphoma in a lymph node

The dimensionless planar field, the reduction of its equilibrium equations to a quadratic
in the lymphoma load, and the real-root and sign tests for the two branches.
-/

public section

namespace Domains.Biology.CARTLymphoma

/-- **CAR T-cell and lymphoma dynamics.** For real rates $m_1,\ldots,m_5$ the dimensionless
field at CAR T-cell count $C$ and lymphoma load $L$ is

$$
\left(1+\frac{m_1CL}{1+L}-\frac{m_2CL}{1+m_3C}-m_4C,\ L-m_5CL\right).
$$

The model uses $C,L,m_1,m_3\ge 0$ and $m_2,m_4,m_5>0$. Its extension to the plane takes
ratios with zero denominator to be zero.

Source: [S. Sabir et al., *Mathematical Model of CAR T-Cell Therapy for a B-Cell Lymphoma
Lymph Node*, Bulletin of Mathematical Biology 87 (2025), 40
(Eqs. (2)–(8)) (not read; unverified)][sabir2025lymphoma]. -/
noncomputable abbrev vectorField (m₁ m₂ m₃ m₄ m₅ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 + m₁ * x 0 * x 1 / (1 + x 1) - m₂ * x 0 * x 1 / (1 + m₃ * x 0) - m₄ * x 0,
    x 1 - m₅ * x 0 * x 1]

/-- **Equilibria of the CAR T-cell field.** For $m_3\ge0$, $m_4,m_5>0$ and any real
$m_1,m_2$, set $k=m_2/(1+m_3/m_5)$. A state $(C,L)$ with $L\ge0$ is stationary exactly
when it is $(1/m_4,0)$ or $C=1/m_5$ and
$-kL^2+(m_1+m_5-m_4-k)L+m_5-m_4=0$. The alternatives can overlap.

Source: [S. Sabir et al., *Mathematical Model of CAR T-Cell Therapy for a B-Cell Lymphoma
Lymph Node*, Bulletin of Mathematical Biology 87 (2025), 40
(Propositions 2–3) (not read; unverified)][sabir2025lymphoma]. The extension to arbitrary
$m_1,m_2$ and real $C$ is derived here. -/
theorem equilibrium_iff (m₁ m₂ m₃ m₄ m₅ C L : ℝ) (h₃ : 0 ≤ m₃) (h₄ : 0 < m₄)
    (h₅ : 0 < m₅) (hL : 0 ≤ L) :
    let k := m₂ / (1 + m₃ / m₅)
    vectorField m₁ m₂ m₃ m₄ m₅ ![C, L] = 0 ↔
      (C = 1 / m₄ ∧ L = 0) ∨
        C = 1 / m₅ ∧ -k * L ^ 2 + (m₁ + m₅ - m₄ - k) * L + (m₅ - m₄) = 0 := by
  intro k
  have coords (x y : ℝ) : (![x, y] : Fin 2 → ℝ) = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩
      funext i
      fin_cases i <;> rfl
  simp only [vectorField, Matrix.cons_val_zero, Matrix.cons_val_one, coords]
  by_cases h : L = 0
  · subst L
    simp only [mul_zero, zero_div, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
      and_true, eq_div_iff h₄.ne', eq_div_iff h₅.ne']
    constructor
    · intro he
      left
      linarith
    · rintro (he | ⟨he, heq⟩)
      · linarith
      · rw [← sub_eq_zero.mp heq]
        linarith
  have hc : L - m₅ * C * L = 0 ↔ C = 1 / m₅ := by
    rw [eq_div_iff h₅.ne', show L - m₅ * C * L = (1 - C * m₅) * L by ring,
      mul_eq_zero, or_iff_left h, sub_eq_zero, eq_comm]
  rw [hc, and_comm]
  simp only [h, and_false, false_or]
  apply and_congr_right
  intro he
  subst C
  have hs : 0 < m₅ * (1 + L) := by positivity
  have hm : 0 < 1 + m₃ / m₅ := by positivity
  have heq : m₂ * (1 / m₅) * L / (1 + m₃ * (1 / m₅)) = k * L / m₅ := by
    rw [show m₃ * (1 / m₅) = m₃ / m₅ by ring, div_eq_iff hm.ne']
    dsimp [k]
    field_simp
  rw [heq, ← mul_eq_zero_iff_left hs.ne']
  apply iff_of_eq
  congr 1
  field_simp
  ring

/-- **Real and nonnegative lymphoma loads.** For expansion rate $m_1\ge0$, effective
inactivation $k>0$ and real killing surplus $c$, put $b=m_1+c-k$ and $D=b^2+4kc$.
The quadratic $-kL^2+bL+c$ has real roots precisely when $D\ge0$: either $c\ge0$ or
$c<0$ and $k$ lies outside the open interval with endpoints $m_1-c\pm2\sqrt{m_1(-c)}$.
For $D\ge0$ the larger root $(-b-\sqrt D)/(-2k)$ is nonnegative exactly when $c\ge0$
or $k\le m_1+c$; the smaller $(-b+\sqrt D)/(-2k)$ is nonnegative exactly when $c\le0$
and $k\le m_1+c$. Equal roots are allowed.

Source: [S. Sabir et al., *Mathematical Model of CAR T-Cell Therapy for a B-Cell Lymphoma
Lymph Node*, Bulletin of Mathematical Biology 87 (2025), 40
(Propositions 3–4) (not read; unverified)][sabir2025lymphoma]. -/
theorem coexistence_roots (m₁ k c : ℝ) (h₁ : 0 ≤ m₁) (hk : 0 < k) :
    let a := -k
    let b := m₁ + c - k
    let D := discrim a b c
    let L₂ := (-b - √D) / (2 * a)
    let L₃ := (-b + √D) / (2 * a)
    (0 ≤ D ↔ 0 ≤ c ∨ c < 0 ∧
      (k ≤ m₁ - c - 2 * √(m₁ * -c) ∨ m₁ - c + 2 * √(m₁ * -c) ≤ k)) ∧
    (∀ L : ℝ, a * L ^ 2 + b * L + c = 0 ↔ 0 ≤ D ∧ (L = L₂ ∨ L = L₃)) ∧
    (0 ≤ D → (0 ≤ L₂ ↔ 0 ≤ c ∨ k ≤ m₁ + c) ∧ (0 ≤ L₃ ↔ k ≤ m₁ + c ∧ c ≤ 0)) := by
  intro a b D L₂ L₃
  have ha : a < 0 := neg_neg_of_pos hk
  have hd : D = b ^ 2 + 4 * k * c := by simp [D, discrim, a]
  refine ⟨?_, ?_, ?_⟩
  · rcases le_or_gt 0 c with hc | hc
    · exact iff_of_true (hd.symm ▸ add_nonneg (sq_nonneg b) (by positivity)) (Or.inl hc)
    have hs := Real.sq_sqrt (mul_nonneg h₁ (neg_nonneg.mpr hc.le))
    have hp := Real.sqrt_nonneg (m₁ * -c)
    have hfac : D = (k - (m₁ - c - 2 * √(m₁ * -c))) * (k - (m₁ - c + 2 * √(m₁ * -c))) := by
      rw [hd]
      dsimp [b]
      nlinarith only [hs]
    rw [hfac, mul_nonneg_iff]
    grind
  · intro L
    rw [sq]
    constructor
    · intro h
      have hD : 0 ≤ D := by rw [show D = _ from discrim_eq_sq_of_quadratic_eq_zero h]; positivity
      exact ⟨hD, ((quadratic_eq_zero_iff ha.ne (Real.mul_self_sqrt hD).symm L).mp h).symm⟩
    · rintro ⟨hD, h⟩
      exact (quadratic_eq_zero_iff ha.ne (Real.mul_self_sqrt hD).symm L).mpr h.symm
  · intro hD
    have hs := Real.sq_sqrt hD
    have hp := Real.sqrt_nonneg D
    have hn : 2 * a < 0 := by linarith
    dsimp only [L₂, L₃]
    rw [le_div_iff_of_neg hn, le_div_iff_of_neg hn, zero_mul]
    have hb : k ≤ m₁ + c ↔ 0 ≤ b := sub_nonneg.symm
    rw [hb]
    constructor
    · rcases le_or_gt 0 b with h | h
      · exact iff_of_true (by linarith) (Or.inr h)
      rw [or_iff_left (not_le.mpr h)]
      constructor
      · intro hle
        by_contra! hc
        nlinarith [mul_neg_of_pos_of_neg hk hc]
      · intro hc
        nlinarith [mul_nonneg hk.le hc]
    · constructor
      · intro h
        refine ⟨by linarith, ?_⟩
        by_contra! hc
        nlinarith [mul_pos hk hc]
      · rintro ⟨hb', hc⟩
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le hc]

end Domains.Biology.CARTLymphoma
