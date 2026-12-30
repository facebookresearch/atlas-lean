/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Steinhaus.GridCoordinates
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Three fractional-linear values in arithmetic progression

Reparametrize three fractional-linear functions by the first value. Unless
the progression is affine in that value, multiplication by it preserves
the span of one and the first two values. The determinant trick then
contradicts transcendence.
-/

noncomputable section

namespace MathlibExt.Geometry.Steinhaus

variable {F : Subfield ℂ} {x y z : ℂ}

private def Fractional (F : Subfield ℂ) (x y : ℂ) : Prop :=
  ∃ a b c d : F, (c : ℂ) + d * x ≠ 0 ∧ y * (c + d * x) = a + b * x

/-- Over a complex subfield excluding `x`, a vanishing affine relation at `x`
has both coefficients zero by `LinearIndependent.pair_iff'` and
`LinearIndependent.eq_zero_of_pair`. -/
private theorem affine_zero (hx : x ∉ F) (a b : F) (h : (a : ℂ) + b * x = 0) :
    a = 0 ∧ b = 0 := by
  have hi : LinearIndependent F ![1, x] :=
    (LinearIndependent.pair_iff' one_ne_zero).mpr fun c hc =>
      hx (by rw [← hc]; change (c : ℂ) * 1 ∈ F; simp)
  apply hi.eq_zero_of_pair
  change (a : ℂ) * 1 + b * x = 0
  rwa [mul_one]

private theorem fractional_of_dependent (hx : x ∉ F)
    (h : ¬LinearIndependent F ![1, x, y, x * y]) : Fractional F x y := by
  obtain ⟨g, he, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  rw [Fin.sum_univ_four] at he
  change (g 0 : ℂ) * 1 + g 1 * x + g 2 * y + g 3 * (x * y) = 0 at he
  refine ⟨-g 0, -g 1, g 2, g 3, ?_, ?_⟩
  · intro hd
    obtain ⟨h2, h3⟩ := affine_zero hx _ _ hd
    rw [h2, h3] at he
    simp only [Subfield.coe_zero, zero_mul, add_zero, mul_one] at he
    obtain ⟨h0, h1⟩ := affine_zero hx _ _ he
    exact hi (by fin_cases i <;> assumption)
  · push_cast
    linear_combination he

private theorem Fractional.reparametrize (hy : Fractional F x y) (hz : Fractional F x z)
    (h : y ∉ F) : Fractional F y z := by
  obtain ⟨a, b, c, d, h₀, h₁⟩ := hy
  obtain ⟨e, f, g, k, h₂, h₃⟩ := hz
  have hn : -(b : ℂ) + d * y ≠ 0 := by
    intro he
    obtain ⟨hb, hd⟩ := affine_zero h (-b) d he
    rw [hd, neg_eq_zero.mp hb] at h₁
    rw [hd] at h₀
    simp only [Subfield.coe_zero, zero_mul, add_zero] at h₀ h₁
    exact h (by rw [(eq_div_iff h₀).mpr h₁]; exact div_mem a.property c.property)
  have ht (u v : F) :
      ((-(u * b) + v * a : F) : ℂ) + ((u * d - v * c : F) : ℂ) * y =
        (u + v * x) * (-(b : ℂ) + d * y) := by
    push_cast
    linear_combination -(v : ℂ) * h₁
  refine ⟨-(e * b) + f * a, e * d - f * c, -(g * b) + k * a, g * d - k * c, ?_, ?_⟩
  · rw [ht]
    exact mul_ne_zero h₂ hn
  · rw [ht, ht, ← mul_assoc, h₃]

private theorem Fractional.product_mem (h : Fractional F y z)
    (ha : ¬∃ a b : F, z = a + b * y) {S : Submodule F ℂ}
    (h1 : (1 : ℂ) ∈ S) (hy : y ∈ S) (hz : z ∈ S) : y * z ∈ S := by
  obtain ⟨a, b, c, d, h₀, h₁⟩ := h
  by_cases hd : (d : ℂ) = 0
  · rw [hd, zero_mul, add_zero] at h₀ h₁
    apply (ha ⟨a / c, b / c, ?_⟩).elim
    push_cast
    field_simp
    exact h₁
  have he : y * z = d⁻¹ • (a • (1 : ℂ) + b • y - c • z) := by
    change _ = (↑(d⁻¹ : F) : ℂ) * (a * (1 : ℂ) + b * y - c * z)
    rw [Subfield.coe_inv, ← div_eq_inv_mul, eq_div_iff hd]
    linear_combination h₁
  rw [he]
  exact S.smul_mem _ (S.sub_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ hy)) (S.smul_mem _ hz))

/-- Let `x` lie outside a complex subfield `F` and `y` be transcendental over
`F`. If the four entries `1, x, t, x*t` are dependent over `F` for each of
`t = y, z, 2*z-y`, then `z` is affine in `y` over `F`. -/
public theorem affine_of_pencil (hx : x ∉ F) (hy : Transcendental F y)
    (h₀ : ¬LinearIndependent F ![1, x, y, x * y])
    (h₁ : ¬LinearIndependent F ![1, x, z, x * z])
    (h₂ : ¬LinearIndependent F ![1, x, 2 * z - y, x * (2 * z - y)]) :
    ∃ a b : F, z = a + b * y := by
  by_contra ha
  have hb : ¬∃ a b : F, 2 * z - y = a + b * y := by
    rintro ⟨a, b, h⟩
    refine ha ⟨a / 2, (b + 1) / 2, ?_⟩
    rw [show (2 : F) = 1 + 1 by ring]
    push_cast
    linear_combination h / 2
  have hn : y ∉ F := fun h => hy (isAlgebraic_algebraMap (A := ℂ) (⟨y, h⟩ : F))
  let S := Submodule.span F ({1, y, z} : Set ℂ)
  have h1 : (1 : ℂ) ∈ S := Submodule.subset_span (by simp)
  have hy' : y ∈ S := Submodule.subset_span (by simp)
  have hz : z ∈ S := Submodule.subset_span (by simp)
  have ht : 2 * z - y ∈ S := by rw [two_mul]; exact S.sub_mem (S.add_mem hz hz) hy'
  have hf := fractional_of_dependent hx h₀
  have hzy := (hf.reparametrize (fractional_of_dependent hx h₁) hn).product_mem ha h1 hy' hz
  have hty := (hf.reparametrize (fractional_of_dependent hx h₂) hn).product_mem hb h1 hy' ht
  have hyy : y * y ∈ S := by
    rw [show y * y = y * z + y * z - y * (2 * z - y) by ring]
    exact S.sub_mem (S.add_mem hzy hzy) hty
  have hs : S ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  apply hy
  apply IsIntegral.isAlgebraic
  apply isIntegral_of_smul_mem_submodule S hs (Submodule.fg_span (by simp))
  intro w hw
  change y * w ∈ S
  induction hw using Submodule.span_induction with
  | mem a ha =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · simpa
    · exact hyy
    · exact hzy
  | zero => simp
  | add _ _ _ _ hi hj => rw [mul_add]; exact S.add_mem hi hj
  | smul a _ _ hi => rw [mul_smul_comm]; exact S.smul_mem a hi

end MathlibExt.Geometry.Steinhaus
