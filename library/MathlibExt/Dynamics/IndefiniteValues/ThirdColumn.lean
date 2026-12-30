/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.IntegerSigns
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Completing two columns to an indefinite ternary restriction

After completing the first two squares, the residual form cannot vanish
identically. Otherwise the original form would factor through a pair of
linear functionals. In dimension at least three their common kernel would
contradict nondegeneracy. Approximate a nonvanishing direction by an
integer column.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

variable {n : ℕ}

private theorem residual_ne_zero (Q : QuadraticForm ℝ (Fin n → ℝ)) (hn : 3 ≤ n)
    (h : ∀ x, (∀ v, Q (v + x) = Q (v - x)) → x = 0)
    (f g : (Fin n → ℝ) →ₗ[ℝ] ℝ) (A B : ℝ) :
    ∃ c : Fin n → ℤ,
      let w := fun i => (c i : ℝ)
      Q w - A * f w ^ 2 - B * g w ^ 2 ≠ 0 := by
  have hh : ∃ w, Q w - A * f w ^ 2 - B * g w ^ 2 ≠ 0 := by
    by_contra! he
    have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := f.prod g)
      (by simp [Module.finrank_prod]; omega)
    obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have he' : (f x, g x) = (0, 0) := LinearMap.mem_ker.mp hx
    obtain ⟨hf, hg⟩ := Prod.mk.inj he'
    apply hne
    apply h x
    intro v
    have h1 := he (v + x)
    have h2 := he (v - x)
    simp only [map_add f, map_sub f, map_add g, map_sub g, hf, hg, add_zero, sub_zero] at h1 h2
    linarith
  obtain ⟨v, hv⟩ := hh
  have hc : Continuous (fun w => Q w - A * f w ^ 2 - B * g w ^ 2) := by
    have := continuous_form Q
    have hf := f.continuous_of_finiteDimensional
    have hg := g.continuous_of_finiteDimensional
    fun_prop
  obtain ⟨r, c, -, he⟩ := integer_direction
    ((isOpen_ne_fun hc continuous_const).mem_nhds
      (show v ∈ {w | Q w - A * f w ^ 2 - B * g w ^ 2 ≠ 0} from hv))
  let w (i : Fin n) := (c i : ℝ)
  refine ⟨c, fun h0 => he ?_⟩
  change Q (r • w) - A * f (r • w) ^ 2 - B * g (r • w) ^ 2 = 0
  change Q w - A * f w ^ 2 - B * g w ^ 2 = 0 at h0
  rw [Q.map_smul, map_smul f, map_smul g, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination r ^ 2 * h0

private theorem triple_value (Q : QuadraticForm ℝ (Fin n → ℝ)) (a b c : Fin n → ℝ)
    (x y z : ℝ) :
    Q (x • a + y • b + z • c) =
      Q a * x ^ 2 + Q b * y ^ 2 + Q c * z ^ 2 +
      2 * Q.associated a b * x * y + 2 * Q.associated a c * x * z +
      2 * Q.associated b c * y * z := by
  rw [← QuadraticMap.associated_eq_self_apply ℝ Q (x • a + y • b + z • c)]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    QuadraticMap.associated_eq_self_apply, QuadraticMap.associated_isSymm ℝ Q b a,
    QuadraticMap.associated_isSymm ℝ Q c a, QuadraticMap.associated_isSymm ℝ Q c b]
  unfold QuadraticMap.associated
  ring

/-- For a nondegenerate real form in at least three variables and two real
arguments `a,b` of positive and negative value respectively, there is an
integer third column `c` giving a triangular sum of squares with nonzero
pivots, the second negative. Use `LinearMap.ker_ne_bot_of_finrank_lt`
to rule out a vanishing residual. -/
theorem third_column (Q : QuadraticForm ℝ (Fin n → ℝ)) (hn : 3 ≤ n)
    (h : ∀ x, (∀ v, Q (v + x) = Q (v - x)) → x = 0) {a b : Fin n → ℝ}
    (ha : 0 < Q a) (hb : Q b < 0) :
    ∃ (c : Fin n → ℤ) (B C p q r : ℝ), B < 0 ∧ C ≠ 0 ∧ ∀ x y z : ℝ,
      Q (x • a + y • b + z • (fun i => (c i : ℝ))) =
        Q a * (x + p * y + q * z) ^ 2 + B * (y + r * z) ^ 2 + C * z ^ 2 := by
  let p := Q.associated a b / Q a
  let B := Q b - Q a * p ^ 2
  have hp : Q.associated a b = Q a * p := (mul_div_cancel₀ _ ha.ne').symm
  have hB : B < 0 := sub_neg_of_lt (hb.trans_le (by positivity))
  let f := (Q a)⁻¹ • Q.associated a
  let g := B⁻¹ • (Q.associated b - p • Q.associated a)
  obtain ⟨c, hc⟩ := residual_ne_zero Q hn h f g (Q a) B
  let w (i : Fin n) := (c i : ℝ)
  have hq : Q.associated a w = Q a * f w := by
    simp only [f, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hr : Q.associated b w = B * g w + p * (Q a * f w) := by
    rw [← hq]
    simp only [g, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hB.ne, one_mul, sub_add_cancel]
  refine ⟨c, B, _, p, f w, g w, hB, hc, fun x y z => ?_⟩
  rw [triple_value, hp, hq, hr]
  change Q a * x ^ 2 + Q b * y ^ 2 + Q w * z ^ 2 + _ + _ + _ = _
  have he : Q b = B + Q a * p ^ 2 := (sub_add_cancel _ _).symm
  rw [he]
  ring

end MathlibExt.Dynamics.IndefiniteValues
