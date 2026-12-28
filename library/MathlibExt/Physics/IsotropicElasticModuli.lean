/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.Field

/-!
# Bulk and shear moduli from Young's modulus and Poisson's ratio

## Implementation notes

The proof applies the Hooke hypothesis with $Q = 1$ to the hydrostatic and uniaxial stresses,
which are diagonal, and with the rotation by $\pi / 4$ about the $z$-axis to the pure shear,
whose principal stresses are $g$, $-g$ and $0$; the rotation's entries are $0$, $1$ and $\pm c$
with $c^2 = 1 / 2$. The inverse formulas and the uniqueness of $(Y, \sigma)$ are algebra, and each
limit composes the limit of $x^{-1}$ as $x \to 0^+$ with a denominator that tends to $0$ from
above.
-/

open Filter Topology Matrix

namespace WantedExt.Physics

/-- For an isotropic linear elastic solid with Young's modulus `Y > 0` and Poisson's ratio
`-1 < σ < 1/2`, let `strain` send a (symmetric, tension-positive) stress matrix to its strain
matrix, with the principal axes of strain equal to those of stress: for every orthogonal `Q`
(`Qᵀ * Q = 1`) and principal stresses `s`, the stress `Q * diagonal s * Qᵀ` has strain
`Q * diagonal ε * Qᵀ`, where `ε i = (s i - σ * (s j + s k)) / Y` for the two other indices `j`, `k`
(written `∑ j, s j - s i` for their sum). The matrices are `3 × 3` over `ℝ`, indexed by `Fin 3`
in the order `x, y, z`. Let `K = Y / (3 * (1 - 2 * σ))` and `μ = Y / (2 * (1 + σ))`. Then:

1. `K > 0` and `μ > 0`, and every hydrostatic stress `-P • 1`, `P : ℝ`, has volume strain
   `trace (strain (-P • 1)) = -P / K`.
2. Every pure shear stress `g`, with `S 0 1 = S 1 0 = g` and all other components zero, has shear
   angle `θ = 2 * strain S 0 1` with `g = μ * θ`.
3. For principal stresses `s₁ s₂ s₃` whose principal strains satisfy `ε₂ = ε₃ = 0` (uniaxial
   strain), `s₂ = s₃ = σ / (1 - σ) * s₁` and
   `s₁ = (1 - σ) * Y / ((1 + σ) * (1 - 2 * σ)) * ε₁`.
4. Conversely `Y = 9 * K * μ / (3 * K + μ)` and `σ = (3 * K - 2 * μ) / (2 * (3 * K + μ))`, and every
   pair of positive reals `K, μ` is the pair of moduli of exactly one `(Y, σ)` with `Y > 0` and
   `-1 < σ < 1/2`.
5. At the ends of the range the law degenerates: for fixed `Y > 0`, `K` tends to infinity as
   `σ → 1/2` from below, and `μ` tends to infinity as `σ → -1` from above.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Sections 38-1 and 38-2, Eqs. (38.6)–(38.20), and
Section 39-2. -/
public theorem isotropic_elastic_moduli {Y σ : ℝ} (hY : 0 < Y) (hσ₁ : -1 < σ)
    (hσ₂ : σ < 1 / 2) (strain : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hHooke : ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ), Qᵀ * Q = 1 →
      strain (Q * diagonal s * Qᵀ) =
        Q * diagonal (fun i => (s i - σ * (∑ j, s j - s i)) / Y) * Qᵀ) :
    let K := Y / (3 * (1 - 2 * σ))
    let μ := Y / (2 * (1 + σ))
    (0 < K ∧ 0 < μ ∧ ∀ P : ℝ, trace (strain ((-P) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) = -P / K) ∧
    (∀ g : ℝ, g = μ * (2 * strain !![0, g, 0; g, 0, 0; 0, 0, 0] 0 1)) ∧
    (∀ s₁ s₂ s₃ : ℝ, strain (diagonal ![s₁, s₂, s₃]) 1 1 = 0 →
      strain (diagonal ![s₁, s₂, s₃]) 2 2 = 0 →
      s₂ = σ / (1 - σ) * s₁ ∧ s₃ = σ / (1 - σ) * s₁ ∧
      s₁ = (1 - σ) * Y / ((1 + σ) * (1 - 2 * σ)) * strain (diagonal ![s₁, s₂, s₃]) 0 0) ∧
    (Y = 9 * K * μ / (3 * K + μ) ∧ σ = (3 * K - 2 * μ) / (2 * (3 * K + μ))) ∧
    (∀ K' μ' : ℝ, 0 < K' → 0 < μ' → ∃! p : ℝ × ℝ, 0 < p.1 ∧ -1 < p.2 ∧ p.2 < 1 / 2 ∧
      p.1 / (3 * (1 - 2 * p.2)) = K' ∧ p.1 / (2 * (1 + p.2)) = μ') ∧
    Tendsto (fun τ : ℝ => Y / (3 * (1 - 2 * τ))) (𝓝[<] (1 / 2)) atTop ∧
    Tendsto (fun τ : ℝ => Y / (2 * (1 + τ))) (𝓝[>] (-1)) atTop := by
  intro K μ
  have h12 : 0 < 1 - 2 * σ := by linarith
  have h1p : 0 < 1 + σ := by linarith
  have h1m : 0 < 1 - σ := by linarith
  have hK : 0 < K := div_pos hY (by linarith)
  have hμ : 0 < μ := div_pos hY (by linarith)
  have h12' : 1 - 2 * σ ≠ 0 := h12.ne'
  have h12s : 1 - σ * 2 ≠ 0 := by rw [mul_comm]; exact h12'
  have h1p' : 1 + σ ≠ 0 := h1p.ne'
  have h1m' : 1 - σ ≠ 0 := h1m.ne'
  -- Hooke's law along the coordinate axes.
  have hdiag : ∀ s : Fin 3 → ℝ, strain (diagonal s) =
      diagonal (fun i => (s i - σ * (∑ j, s j - s i)) / Y) := by
    intro s
    simpa using hHooke 1 s (by simp)
  refine ⟨⟨hK, hμ, fun P => ?_⟩, fun g => ?_, fun s₁ s₂ s₃ h₁ h₂ => ?_, ⟨?_, ?_⟩,
    fun K' μ' hK' hμ' => ?_, ?_, ?_⟩
  · -- The hydrostatic stress is diagonal.
    rw [smul_one_eq_diagonal, hdiag]
    simp only [trace_diagonal, Fin.sum_univ_three, K]
    field_simp
    ring
  · -- The pure shear is diagonal in the axes rotated by `π / 4` about the `z`-axis.
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c ^ 2 = 1 / 2 := ⟨Real.sqrt (1 / 2), Real.sq_sqrt (by norm_num)⟩
    have hQ : (!![c, -c, 0; c, c, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        !![c, -c, 0; c, c, 0; 0, 0, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hc]
    have hS : (!![0, g, 0; g, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) =
        !![c, -c, 0; c, c, 0; 0, 0, 1] * diagonal ![g, -g, 0] *
          (!![c, -c, 0; c, c, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal] <;>
          linear_combination (-2 * g) * hc
    rw [hS, hHooke _ _ hQ]
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal, μ]
    field_simp
    linear_combination (-2 * g * (1 + σ)) * hc
  · -- The uniaxial strain is diagonal.
    rw [hdiag] at h₁ h₂ ⊢
    simp only [Fin.sum_univ_three, Fin.isValue, cons_val_zero, cons_val_one, cons_val,
      diagonal_apply_eq, div_eq_zero_iff, hY.ne', or_false, add_sub_cancel_right] at h₁ h₂ ⊢
    have h23 : s₂ = s₃ := by
      have h : (1 + σ) * (s₂ - s₃) = 0 := by linear_combination h₁ - h₂
      rcases mul_eq_zero.1 h with h | h
      · linarith
      · linarith
    subst h23
    have hs : s₂ = σ / (1 - σ) * s₁ := by
      field_simp
      linear_combination h₁
    refine ⟨hs, hs, ?_⟩
    rw [hs]
    field_simp [h12', h1p', h1m']
    ring
  · rw [eq_div_iff (by linarith : (0 : ℝ) < 3 * K + μ).ne']
    simp only [K, μ]
    field_simp
    ring
  · rw [eq_div_iff (by linarith : (0 : ℝ) < 2 * (3 * K + μ)).ne']
    simp only [K, μ]
    field_simp
    ring
  · -- The pair `(Y, σ)` is recovered from `(K, μ)` by the inverse formulas.
    have hsum : 0 < 3 * K' + μ' := by linarith
    have hsum' : 3 * K' + μ' ≠ 0 := hsum.ne'
    have hx₁ : -1 < (3 * K' - 2 * μ') / (2 * (3 * K' + μ')) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hx₂ : (3 * K' - 2 * μ') / (2 * (3 * K' + μ')) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    refine ⟨(9 * K' * μ' / (3 * K' + μ'), (3 * K' - 2 * μ') / (2 * (3 * K' + μ'))),
      ⟨by positivity, hx₁, hx₂, ?_, ?_⟩, ?_⟩
    · rw [div_eq_iff (by linarith :
        (0 : ℝ) < 3 * (1 - 2 * ((3 * K' - 2 * μ') / (2 * (3 * K' + μ'))))).ne']
      field_simp
      ring
    · rw [div_eq_iff (by linarith :
        (0 : ℝ) < 2 * (1 + (3 * K' - 2 * μ') / (2 * (3 * K' + μ')))).ne']
      field_simp
      ring
    · rintro ⟨y, t⟩ ⟨hy, ht₁, ht₂, hyK, hyμ⟩
      have e₁ : y = K' * (3 * (1 - 2 * t)) := (div_eq_iff (by linarith)).1 hyK
      have e₂ : y = μ' * (2 * (1 + t)) := (div_eq_iff (by linarith)).1 hyμ
      have hkey : K' * (3 * (1 - 2 * t)) = μ' * (2 * (1 + t)) := e₁.symm.trans e₂
      have ht : t * (2 * (3 * K' + μ')) = 3 * K' - 2 * μ' := by linear_combination -hkey
      refine Prod.ext ?_ ?_
      · rw [eq_div_iff hsum.ne']
        linear_combination (3 * K' + μ') * e₂ + μ' * ht
      · rw [eq_div_iff (by positivity)]
        exact ht
  · -- `3 (1 - 2 τ)` tends to `0` from above as `τ → 1 / 2` from below.
    have h : Tendsto (fun τ : ℝ => 3 * (1 - 2 * τ)) (𝓝[<] (1 / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ => ?_⟩
      · have hc : Continuous fun τ : ℝ => 3 * (1 - 2 * τ) := by fun_prop
        have := hc.tendsto (1 / 2)
        norm_num at this
        exact this.mono_left nhdsWithin_le_nhds
      · simp only [Set.mem_Ioi]
        have : τ < 1 / 2 := hτ
        linarith
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop hY
  · -- `2 (1 + τ)` tends to `0` from above as `τ → -1` from above.
    have h : Tendsto (fun τ : ℝ => 2 * (1 + τ)) (𝓝[>] (-1)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ => ?_⟩
      · have hc : Continuous fun τ : ℝ => 2 * (1 + τ) := by fun_prop
        have := hc.tendsto (-1)
        norm_num at this
        exact this.mono_left nhdsWithin_le_nhds
      · simp only [Set.mem_Ioi]
        have : -1 < τ := hτ
        linarith
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop hY

end WantedExt.Physics
