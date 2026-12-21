/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Local polynomial factorizations for Goldfeld's condition (C2)

* `MetaMathlibExt.goldfeld_eulerFactor_shape`: for a prime `p`, `χ_p ∈ {0, 1, -1}` and real `a`
  with `|a| ≤ 2√p`, `(1 + aX + pX²)/(1 - χ_p aX + χ_p² pX²)` is
  `(1 + αX)(1 + βX)/((1 + α'X)(1 + β'X))` with `|α|, |β|, |α'|, |β'| ≤ √p`, and likewise
  `(1 + aX)/(1 - χ_p aX)` for `|a| ≤ 1`.

For real `a` with `|a| ≤ 2√p`, `1 + aX + pX² = (1 + γX)(1 + γ'X)` with `γ, γ'` complex conjugate of
absolute value `√p`, and then `1 - χ_p aX + χ_p² pX² = (1 - χ_p γX)(1 - χ_p γ'X)`.

These are identities of polynomials in `X`. Applying them to the Euler factors of
`L(f ⊗ χ, s) / L(f ⊗ λ, s)` for a weight-two newform `f` needs, as inputs not proved here, the
identification of those factors with these quotients and the bounds on `a_p(f)`.
-/

@[expose] public section

open Complex

namespace MetaMathlibExt

-- A real `a` with `|a| ≤ 2√p` is `γ + γ'` with `γ γ' = p` and `|γ| = |γ'| = √p`.
private lemma exists_roots_of_abs_le {p : ℝ} (hp : 0 ≤ p) {a : ℝ} (ha : |a| ≤ 2 * Real.sqrt p) :
    ∃ γ γ' : ℂ, ‖γ‖ = Real.sqrt p ∧ ‖γ'‖ = Real.sqrt p ∧ γ + γ' = a ∧ γ * γ' = p := by
  have hsq : a ^ 2 ≤ 4 * p := by
    have h := (abs_le.1 ha)
    have hs := Real.sq_sqrt hp
    nlinarith [Real.sqrt_nonneg p]
  set b := Real.sqrt (4 * p - a ^ 2)
  have hb : b ^ 2 = 4 * p - a ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨⟨a / 2, b / 2⟩, ⟨a / 2, -b / 2⟩, ?_, ?_, ?_, ?_⟩
  · rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    nlinarith
  · rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    nlinarith
  · apply Complex.ext <;> simp; ring
  · apply Complex.ext <;> simp <;> nlinarith

/-- **Local polynomial factorizations for Goldfeld's condition (C2).**
Let `p` be a prime, `χ_p ∈ {0, 1, -1}`, and write `X = p^{-s}`.

* If `a` is real with `|a| ≤ 2√p`, there are complex numbers `α, β, α', β'` of absolute value at
  most `√p` with
  $$\frac{1 + a X + p X^2}{1 - \chi_p a X + \chi_p^2 p X^2}
    = \frac{(1 + \alpha X)(1 + \beta X)}{(1 + \alpha' X)(1 + \beta' X)},$$
  stated as an identity of polynomials in `X` after clearing denominators.
* If `|a| ≤ 1`, the same holds for `(1 + a X)/(1 - χ_p a X)`.

*Application.* Let `f` be a normalized newform of weight two on `Γ₀(N)`, `χ` the quadratic
character of a discriminant prime to `N`, and `λ` completely multiplicative with `λ(p) = -1`.
Assume, as inputs that this lemma does not prove, that the Euler-product formulas identify the
Euler factors of `L(f ⊗ χ, s) / L(f ⊗ λ, s)` at `p ∤ N` and at `p ∣ N` with the two quotients
above for `a = a_p(f)`, and that `a_p(f)` is real with `|a_p(f)| ≤ 2√p` at `p ∤ N` and
`|a_p(f)| ≤ 1` at `p ∣ N`. Then those Euler factors have the shape of Oesterlé's condition (C2).

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, condition (C2) of §3 and §§2.1–2.2. -/
theorem goldfeld_eulerFactor_shape (p : ℕ) (hp : p.Prime) (χp : ℝ)
    (hχ : χp = 0 ∨ χp = 1 ∨ χp = -1) :
    (∀ a : ℝ, |a| ≤ 2 * Real.sqrt p → ∃ α β α' β' : ℂ,
      ‖α‖ ≤ Real.sqrt p ∧ ‖β‖ ≤ Real.sqrt p ∧ ‖α'‖ ≤ Real.sqrt p ∧ ‖β'‖ ≤ Real.sqrt p ∧
      ∀ X : ℂ, (1 + a * X + p * X ^ 2) * ((1 + α' * X) * (1 + β' * X)) =
        ((1 + α * X) * (1 + β * X)) * (1 - χp * a * X + χp ^ 2 * p * X ^ 2)) ∧
    (∀ a : ℝ, |a| ≤ 1 → ∃ α β α' β' : ℂ,
      ‖α‖ ≤ Real.sqrt p ∧ ‖β‖ ≤ Real.sqrt p ∧ ‖α'‖ ≤ Real.sqrt p ∧ ‖β'‖ ≤ Real.sqrt p ∧
      ∀ X : ℂ, (1 + a * X) * ((1 + α' * X) * (1 + β' * X)) =
        ((1 + α * X) * (1 + β * X)) * (1 - χp * a * X)) := by
  have hχabs : ‖(χp : ℂ)‖ ≤ 1 := by
    rcases hχ with h | h | h <;> simp [h]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨γ, γ', hγ, hγ', hsum, hprod⟩ := exists_roots_of_abs_le (Nat.cast_nonneg p) ha
    refine ⟨γ, γ', -χp * γ, -χp * γ', hγ.le, hγ'.le, ?_, ?_, fun X => ?_⟩
    · rw [norm_mul, norm_neg, ← hγ]
      exact mul_le_of_le_one_left (norm_nonneg _) hχabs
    · rw [norm_mul, norm_neg, ← hγ']
      exact mul_le_of_le_one_left (norm_nonneg _) hχabs
    · have h1 : (a : ℂ) = γ + γ' := hsum.symm
      have h2 : (p : ℂ) = γ * γ' := by exact_mod_cast hprod.symm
      rw [h1, h2]
      ring
  · have h1 : (1 : ℝ) ≤ Real.sqrt p := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hp.one_lt.le)
    have ha' : ‖(a : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha
    refine ⟨a, 0, -χp * a, 0, ha'.trans h1, by simp, ?_, by simp, fun X => by ring⟩
    rw [norm_mul, norm_neg]
    exact ((mul_le_mul hχabs ha' (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)).trans h1

end MetaMathlibExt
