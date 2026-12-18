/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.Pharmacodynamics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero interaction potency and Bliss independence

For normalized Hill curves the two baseline-shifted predictions agree, and their common
value is the Bliss independence reference applied to the single-agent responses.
-/

namespace Domains.Biology.Biophysics.ZIPReference

open MathlibExt.Biology.Biophysics.Pharmacodynamics (response response_eq)

/-- **The zero interaction potency reference is Bliss independence of the fitted Hill curves.**
Let $m_1,m_2>0$ be the half-saturation doses, $\lambda_1,\lambda_2>0$ the Hill exponents, and
$x_1,x_2\ge 0$ the doses. With real powers, set $A=(x_1/m_1)^{\lambda_1}$ and
$B=(x_2/m_2)^{\lambda_2}$.
The single-agent responses have baseline $0$ and maximal increment $1$, hence are
$y_1=A/(1+A)$ and $y_2=B/(1+B)$.

The drug-1-centric zero interaction potency prediction keeps $m_1,\lambda_1$ unchanged,
raises the baseline to $y_2$, and keeps the ceiling at $1$, giving $y_2+(1-y_2)y_1$.
The drug-2-centric prediction is $y_1+(1-y_1)y_2$. Both predictions have the same value:

$$
\frac{1+A+B}{1+A+B+AB}\,\frac{A+B+AB}{1+A+B}
=\frac{A+B+AB}{(1+A)(1+B)}=y_1+y_2-y_1y_2.
$$

The final expression is the Bliss independence reference. The model's positive Hill exponent
hypotheses are retained as `_hh₁` and `_hh₂`; the algebraic identity only needs the powers of
the nonnegative dose ratios to be nonnegative.

Source: B. Yadav, K. Wennerberg, T. Aittokallio and J. Tang, *Searching for drug synergy in
complex dose–response landscapes using an interaction potency model*, Comput. Struct. Biotechnol.
J. 13 (2015), 504–513, §2.2, Eqs. (12)–(16) and Appendix A1,
https://doi.org/10.1016/j.csbj.2015.09.001. Derived here: the factorization uses
nonnegative dose-to-potency ratios and applies at zero dose without taking reciprocal doses. -/
public theorem zipReference_eq_bliss (m₁ m₂ h₁ h₂ x₁ x₂ : ℝ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (_hh₁ : 0 < h₁) (_hh₂ : 0 < h₂)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    let A := (x₁ / m₁) ^ h₁
    let B := (x₂ / m₂) ^ h₂
    let y₁ := response 0 1 m₁ h₁ x₁
    let y₂ := response 0 1 m₂ h₂ x₂
    let zip₁ := response y₂ (1 - y₂) m₁ h₁ x₁
    let zip₂ := response y₁ (1 - y₁) m₂ h₂ x₂
    let factored := (1 + A + B) / (1 + A + B + A * B) * ((A + B + A * B) / (1 + A + B))
    let reduced := (A + B + A * B) / ((1 + A) * (1 + B))
    zip₁ = zip₂ ∧ zip₁ = factored ∧ factored = reduced ∧ reduced = y₁ + y₂ - y₁ * y₂ := by
  have response_ratio {m h x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (base inc : ℝ) :
      response base inc m h x = base + inc * ((x / m) ^ h / (1 + (x / m) ^ h)) := by
    rw [response_eq, Real.div_rpow hx hm.le]
    have hmPow : 0 < m ^ h := Real.rpow_pos_of_pos hm h
    have hxPow : 0 ≤ x ^ h := Real.rpow_nonneg hx h
    have hsum : 0 < m ^ h + x ^ h := by positivity
    have hratio : 0 < 1 + x ^ h / m ^ h := by positivity
    field_simp [hmPow.ne', hsum.ne', hratio.ne']
  have hA₀ : 0 ≤ (x₁ / m₁) ^ h₁ := Real.rpow_nonneg (div_nonneg hx₁ hm₁.le) h₁
  have hB₀ : 0 ≤ (x₂ / m₂) ^ h₂ := Real.rpow_nonneg (div_nonneg hx₂ hm₂.le) h₂
  dsimp only
  simp only [response_ratio hm₁ hx₁, response_ratio hm₂ hx₂, zero_add, one_mul]
  generalize (x₁ / m₁) ^ h₁ = A at hA₀ ⊢
  generalize (x₂ / m₂) ^ h₂ = B at hB₀ ⊢
  have hA : 0 < 1 + A := by positivity
  have hB : 0 < 1 + B := by positivity
  have hsum : 0 < 1 + A + B := by positivity
  have hsumProd : 0 < 1 + A + B + A * B := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    field_simp [hA.ne', hB.ne', hsum.ne', hsumProd.ne'] <;> ring

end Domains.Biology.Biophysics.ZIPReference
