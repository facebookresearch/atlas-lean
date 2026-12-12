/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleBoundForJUStar
public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormsFundamentalCard
public import MathlibExt.NumberTheory.LSeries.OesterleParameter

/-!
# Oesterlé's (3.5.5): the upper bound for `J(U*)`

From Oesterlé's bound for `J(U*)` and (3.5.1) in the form
`∑_q a(q)^{-1} ≤ α₁ ∏_{p ∈ P(d)} (1 + 1/p)`,
`|J(U*)| ≤ c₅ α₅ h ∏_{p ∈ P(d)} (1 + 1/p)`
(`MetaMathlibExt.OesterleFundamentalIdentity.norm_oesterleIntegral_le_closingAlphaFive`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex
open scoped LSeries.notation

/-- **Oesterlé's (3.5.5).** Let `-d` be a fundamental discriminant, `h = h(-d)` its class number,
`Q_d^{réd}` the set of Gauss-reduced forms `q = (a, b, c)` of discriminant `-d` and `a(q) = a`,
and `P(d)` the set of primes dividing `d` other than the largest one. Assume the hypotheses of
Oesterlé's bound for `J(U*)` (`norm_oesterleIntegral_le_bound`: `M > 0`, `U ≥ 1`, `σ > 1`,
condition (C1) in coefficient form), with its constants `c₄ = M/72`, `c₅ = (2π⁴/3) M^{3/2}` and
`c₆ = 4π² e M^{3/2} sup(2, log 4M)`. Let `α₁` be a real number with
`∑_{q ∈ Q_d^{réd}} a(q)^{-1} ≤ α₁ ∏_{p ∈ P(d)} (1 + 1/p)` (Oesterlé's (3.5.1)). Then
`|J(U*)| ≤ c₅ α₅ h ∏_{p ∈ P(d)} (1 + 1/p)`, where
`α₅ = α₁ + (c₄/c₅) (h/√U) (|log(dM/U)| + 3)⁴ + (c₆/c₅) (h/√d)`.

The two error terms of the bound for `J(U*)` are multiplied by `∏_{p ∈ P(d)} (1 + 1/p) ≥ 1`.

In the name, `closingAlphaFive` stands for Oesterlé's `α₅`, which the statement writes out; it is
not a separate definition.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, (3.5.5) and `α₅` (pp. 318–319), with
the constants of the bound for `J(U*)`. -/
theorem norm_oesterleIntegral_le_closingAlphaFive {d : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d))
    {M : ℝ} (hM : 0 < M) {U : ℝ} (hU : 1 ≤ U) {σ : ℝ} (hσ : 1 < σ) (ψ g : ℕ → ℂ)
    (hψ : ∀ n ≠ 0, ‖ψ n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ zetaTwoSqCoeffs n)
    (hg : ∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
      (reducedFormsCoeffs (reducedFormsOfDiscriminant (-d)) ⍟
        reducedFormsCoeffs (reducedFormsOfDiscriminant (-d))) n)
    {α₁ : ℝ} (hC1 : ∑ q ∈ reducedFormsOfDiscriminant (-d), ((q.1 : ℝ))⁻¹ ≤
      α₁ * ∏ p ∈ d.natAbs.primeFactors.erase (d.natAbs.primeFactors.sup id), (1 + 1 / (p : ℝ))) :
    ‖oesterleIntegral (d : ℝ) M ψ
        (L fun n => if n ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g n) (σ + 1 / 2)‖ ≤
      2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ) *
        (α₁ + M / 72 / (2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ)) * (gaussClassNumber (-d) / √U) *
            (|Real.log (d * M / U)| + 3) ^ 4 +
          4 * Real.pi ^ 2 * Real.exp 1 * M ^ (3 / 2 : ℝ) * max 2 (Real.log (4 * M)) /
            (2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ)) * (gaussClassNumber (-d) / √(d : ℝ))) *
        gaussClassNumber (-d) *
        ∏ p ∈ d.natAbs.primeFactors.erase (d.natAbs.primeFactors.sup id), (1 + 1 / (p : ℝ)) := by
  have hd : 0 < d := by have := hD.1; omega
  have hb := norm_oesterleIntegral_le_bound hd hM hU hσ ψ g hψ hg
  rw [card_reducedFormsOfDiscriminant_of_isFundamental hD] at hb
  set h : ℝ := (gaussClassNumber (-d) : ℝ)
  set P₀ := ∏ p ∈ d.natAbs.primeFactors.erase (d.natAbs.primeFactors.sup id), (1 + 1 / (p : ℝ))
  set S := ∑ q ∈ reducedFormsOfDiscriminant (-d), ((q.1 : ℝ))⁻¹
  set c₅ := 2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ)
  set X := (|Real.log (d * M / U)| + 3) ^ 4
  set c₆ := 4 * Real.pi ^ 2 * Real.exp 1 * M ^ (3 / 2 : ℝ) * max 2 (Real.log (4 * M))
  have hP₀ : 1 ≤ P₀ := Finset.one_le_prod₀ fun p _ => by
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith
  have hc₅ : 0 < c₅ := by positivity
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hX : 0 ≤ X := by positivity
  have hc₆ : 0 ≤ c₆ := by
    have : (0 : ℝ) ≤ max 2 (Real.log (4 * M)) := le_max_of_le_left (by norm_num)
    positivity
  have hsU : 0 < √U := Real.sqrt_pos.2 (by linarith)
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hA : 0 ≤ M / 72 * h ^ 2 / √U * X := by positivity
  have hC : 0 ≤ c₆ * h ^ 2 / √(d : ℝ) := by positivity
  have hrhs : c₅ * (α₁ + M / 72 / c₅ * (h / √U) * X + c₆ / c₅ * (h / √(d : ℝ))) * h * P₀ =
      c₅ * h * (α₁ * P₀) + (M / 72 * h ^ 2 / √U * X) * P₀ + (c₆ * h ^ 2 / √(d : ℝ)) * P₀ := by
    field_simp
  rw [hrhs]
  refine hb.trans ?_
  have h1 : c₅ * h * S ≤ c₅ * h * (α₁ * P₀) :=
    mul_le_mul_of_nonneg_left hC1 (mul_nonneg hc₅.le hh)
  have h2 : M / 72 * h ^ 2 / √U * X ≤ (M / 72 * h ^ 2 / √U * X) * P₀ :=
    le_mul_of_one_le_right hA hP₀
  have h3 : c₆ * h ^ 2 / √(d : ℝ) ≤ (c₆ * h ^ 2 / √(d : ℝ)) * P₀ := le_mul_of_one_le_right hC hP₀
  calc M / 72 * h ^ 2 / √U * X + c₅ * h * S + c₆ * h ^ 2 / √(d : ℝ)
      ≤ (M / 72 * h ^ 2 / √U * X) * P₀ + c₅ * h * (α₁ * P₀) + (c₆ * h ^ 2 / √(d : ℝ)) * P₀ := by
        linarith
    _ = _ := by ring

/-- **The upper bound for `J(U*)`.** There is a constant `c₄` depending only on `M` with the
following property. Let `-d` be a fundamental discriminant with `d > 4`, `h = h(-d)`,
`Q_d^{réd}` the set of Gauss-reduced forms `q = (a, b, c)` of discriminant `-d` and `a(q) = a`, and
let `U = (√d/2)^{1/m}` be Oesterlé's parameter (`oesterleU`, with `m = oesterleM h`),
`V = (d/4)^{1/h}` and `P(d)` the set of primes dividing `d` other than the largest one. Let `M > 0`,
`σ > 1`, and let `Ψ = ∑ ψ_n n^{-s}` and `G = ∑ g_n n^{-s}` satisfy Oesterlé's condition (C1) in the
coefficient form of the bound for `J(U*)` (`norm_oesterleIntegral_le_bound`), whose `J(U*)`,
`c₅ = (2π⁴/3) M^{3/2}` and `c₆ = 4π² e M^{3/2} sup(2, log 4M)` are those here. Then for every real
`α₁` with `∑_{q ∈ Q_d^{réd}} a(q)^{-1} ≤ α₁ ∏_{p ∈ P(d)} (1 + 1/p)`,
$$|J(U^*)| \le c_5 \alpha_5 h \prod_{p \in P(d)} (1 + 1/p), \qquad \alpha_5 = \alpha_1 +
\frac{c_4}{c_5}
  \frac{h}{\sqrt U}\Bigl(\Bigl|\log \frac{dM}{U}\Bigr| + 3\Bigr)^4 + \frac{c_6}{c_5} \frac{h}{\sqrt
d}.$$

Oesterlé's Proposition 1 gives the value `c₄ = M/96`; `norm_oesterleIntegral_le_closingAlphaFive`
proves the bound with `c₄ = M/72`, which is the constant taken here. Its instance at Oesterlé's
parameter, which is at least `1` for `d > 4`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, (3.5.5) and `α₅` (pp. 318–319). -/
theorem exists_norm_oesterleIntegral_le_closingAlphaFive_of_oesterleU :
    ∃ c₄ : ℝ → ℝ, ∀ {d : ℤ},
        ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d) → 4 < d →
      ∀ {M : ℝ}, 0 < M → ∀ {σ : ℝ}, 1 < σ → ∀ ψ g : ℕ → ℂ,
      (∀ n ≠ 0, ‖ψ n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ zetaTwoSqCoeffs n) →
      (∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
        (reducedFormsCoeffs (reducedFormsOfDiscriminant (-d)) ⍟
          reducedFormsCoeffs (reducedFormsOfDiscriminant (-d))) n) →
      ∀ {α₁ : ℝ}, ∑ q ∈ reducedFormsOfDiscriminant (-d), ((q.1 : ℝ))⁻¹ ≤
        α₁ * ∏ p ∈ d.natAbs.primeFactors.erase (d.natAbs.primeFactors.sup id), (1 + 1 / (p : ℝ)) →
      ‖oesterleIntegral (d : ℝ) M ψ
        (L fun n => if n ∈ Nat.smoothNumbers ⌈oesterleU d.natAbs (gaussClassNumber (-d))⌉₊ then 0
          else g n) (σ + 1 / 2)‖ ≤
      2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ) *
        (α₁ + c₄ M / (2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ)) * (gaussClassNumber (-d) /
            √(oesterleU d.natAbs (gaussClassNumber (-d)))) *
            (|Real.log (d * M / oesterleU d.natAbs (gaussClassNumber (-d)))| + 3) ^ 4 +
          4 * Real.pi ^ 2 * Real.exp 1 * M ^ (3 / 2 : ℝ) * max 2 (Real.log (4 * M)) /
            (2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ)) * (gaussClassNumber (-d) / √(d : ℝ))) *
        gaussClassNumber (-d) *
        ∏ p ∈ d.natAbs.primeFactors.erase (d.natAbs.primeFactors.sup id), (1 + 1 / (p : ℝ)) := by
  refine ⟨fun M => M / 72, fun {d} hD hd {M} hM {σ} hσ ψ g hψ hg {α₁} hC1 => ?_⟩
  have hU : 1 ≤ oesterleU d.natAbs (gaussClassNumber (-d)) :=
    ((oesterleM_spec _).2.2.1 d.natAbs (by omega)).1.le
  exact norm_oesterleIntegral_le_closingAlphaFive hD hM hU hσ ψ g hψ hg hC1

end OesterleFundamentalIdentity
end MetaMathlibExt
