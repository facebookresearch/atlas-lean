/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Griffith energy balance for brittle fracture

For positive Young's modulus and surface energy, the total energy is a concave quadratic
with a unique maximum for every nonzero stress. For positive crack length and tensile stress,
the extension criterion agrees with the fracture stress and the strain energy release rate.

Source: D. Roylance, [*Introduction to Fracture Mechanics*][roylance], course module, Department of
Materials Science and Engineering, MIT (2001), "The energy-balance approach" (pp. 2–5), for the
energies `U` and `S`, the critical crack length beyond which growth lowers `S + U`, and the fracture
stress `σ_f` from `∂(S + U)/∂a = 0`. The concavity, the unique maximum at `a_c`, the monotonicity on
either side of it, the extension criterion, and the release-rate identity and criterion are derived
here.

[roylance]: http://web.mit.edu/course/3/3.11/www/modules/frac.pdf
-/

open Set

namespace MathlibExt.Physics

open Real

private theorem quadratic_energy {c γ k : ℝ} (hc : 0 < c) (hk : c * k = γ) :
    ConcaveOn ℝ univ (fun x => 2 * γ * x - c * x ^ 2) ∧
    (∀ x : ℝ, 2 * γ * x - c * x ^ 2 ≤ 2 * γ * k - c * k ^ 2 ∧
      (2 * γ * x - c * x ^ 2 = 2 * γ * k - c * k ^ 2 ↔ x = k)) ∧
    StrictMonoOn (fun x => 2 * γ * x - c * x ^ 2) (Iic k) ∧
    StrictAntiOn (fun x => 2 * γ * x - c * x ^ 2) (Ici k) := by
  have hdiff (x y : ℝ) :
      (2 * γ * y - c * y ^ 2) - (2 * γ * x - c * x ^ 2) =
        c * (y - x) * (2 * k - (x + y)) := by
    rw [← hk]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ α β hα hβ hsum
    simp only [smul_eq_mul]
    have hid :
        (2 * γ * (α * x + β * y) - c * (α * x + β * y) ^ 2) -
          (α * (2 * γ * x - c * x ^ 2) + β * (2 * γ * y - c * y ^ 2)) =
        c * α * β * (x - y) ^ 2 := by
      have hβeq : β = 1 - α := by linarith
      rw [hβeq]
      ring
    have hnonneg := mul_nonneg (mul_nonneg (mul_nonneg hc.le hα) hβ)
      (sq_nonneg (x - y))
    linarith
  · intro x
    have hid :
        (2 * γ * k - c * k ^ 2) - (2 * γ * x - c * x ^ 2) = c * (x - k) ^ 2 := by
      rw [← hk]
      ring
    refine ⟨?_, ?_⟩
    · have hnonneg := mul_nonneg hc.le (sq_nonneg (x - k))
      linarith
    · constructor
      · intro heq
        have hz : c * (x - k) ^ 2 = 0 := by linarith
        have hs : (x - k) ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left hc.ne'
        nlinarith [sq_nonneg (x - k)]
      · rintro rfl
        rfl
  · intro x hx y hy hxy
    have hpos : 0 < c * (y - x) * (2 * k - (x + y)) :=
      mul_pos (mul_pos hc (sub_pos.mpr hxy)) (by
        change x ≤ k at hx
        change y ≤ k at hy
        linarith)
    linarith [hdiff x y]
  · intro x hx y hy hxy
    have hneg : c * (y - x) * (2 * k - (x + y)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hc (sub_pos.mpr hxy)) (by
        change k ≤ x at hx
        change k ≤ y at hy
        linarith)
    linarith [hdiff x y]

/-- Consider a linear elastic plate of unit thickness with Young's modulus `E > 0` and surface
energy `γ > 0` per unit area, containing a crack of length `a` and loaded in plane stress by a
remote tensile stress `σ` normal to the crack. In Griffith's energy model, opening the crack
releases the strain energy `U a σ = -π * σ ^ 2 * a ^ 2 / (2 * E)`, creating its two faces costs
the surface energy `S a = 2 * γ * a`, and the total energy is `Π a σ = S a + U a σ`. Then:

1. for fixed `σ ≠ 0`, `Π · σ` is concave on `ℝ` and is maximized, uniquely, at the critical length
   `a_c = 2 * E * γ / (π * σ ^ 2)`; it is strictly increasing on `(-∞, a_c]` and strictly
   decreasing on `[a_c, ∞)`, so for `a < a_c` a small extension raises `Π` and for `a ≥ a_c` every
   extension lowers it;
2. for fixed `a > 0` and `σ > 0`, every extension of the crack lowers `Π` if and only if `σ` is at
   least the fracture stress `σ_f = √(2 * E * γ / (π * a))`;
3. the strain energy release rate is `G = -dU/da = π * σ ^ 2 * a / E`, and `G ≥ 2 * γ` if and only
   if `σ ≥ σ_f`, for `a > 0` and `σ > 0`.

The criterion concerns a single crack in a homogeneous brittle solid.

Source: D. Roylance, [*Introduction to Fracture Mechanics*][roylance], course module, Department of
Materials Science and Engineering, MIT (2001), "The energy-balance approach" (pp. 2–5), for the
energies `U` and `S`, the critical crack length beyond which growth lowers `S + U`, and the fracture
stress `σ_f` from `∂(S + U)/∂a = 0`. The concavity, the unique maximum at `a_c`, the monotonicity on
either side of it, the equivalence in item 2, and the release-rate identity and criterion in item 3
are derived here.

[roylance]: http://web.mit.edu/course/3/3.11/www/modules/frac.pdf -/
public theorem griffith_energy_balance {E γ : ℝ} (hE : 0 < E) (hγ : 0 < γ) :
    let U : ℝ → ℝ → ℝ := fun a σ => -(π * σ ^ 2 * a ^ 2) / (2 * E)
    let Pi : ℝ → ℝ → ℝ := fun a σ => 2 * γ * a + U a σ
    (∀ σ : ℝ, σ ≠ 0 →
      ConcaveOn ℝ univ (fun a => Pi a σ) ∧
      (∀ a : ℝ, Pi a σ ≤ Pi (2 * E * γ / (π * σ ^ 2)) σ ∧
        (Pi a σ = Pi (2 * E * γ / (π * σ ^ 2)) σ ↔ a = 2 * E * γ / (π * σ ^ 2))) ∧
      StrictMonoOn (fun a => Pi a σ) (Iic (2 * E * γ / (π * σ ^ 2))) ∧
      StrictAntiOn (fun a => Pi a σ) (Ici (2 * E * γ / (π * σ ^ 2)))) ∧
    (∀ a σ : ℝ, 0 < a → 0 < σ →
      ((∀ a' : ℝ, a < a' → Pi a' σ < Pi a σ) ↔ √(2 * E * γ / (π * a)) ≤ σ) ∧
      (-deriv (fun a' => U a' σ) a = π * σ ^ 2 * a / E) ∧
      (2 * γ ≤ π * σ ^ 2 * a / E ↔ √(2 * E * γ / (π * a)) ≤ σ))
    := by
  dsimp only
  have hquad (σ : ℝ) (hσ : σ ≠ 0) :
      ConcaveOn ℝ univ (fun a => 2 * γ * a + -(π * σ ^ 2 * a ^ 2) / (2 * E)) ∧
      (∀ a : ℝ,
        2 * γ * a + -(π * σ ^ 2 * a ^ 2) / (2 * E) ≤
          2 * γ * (2 * E * γ / (π * σ ^ 2)) +
            -(π * σ ^ 2 * (2 * E * γ / (π * σ ^ 2)) ^ 2) / (2 * E) ∧
        (2 * γ * a + -(π * σ ^ 2 * a ^ 2) / (2 * E) =
          2 * γ * (2 * E * γ / (π * σ ^ 2)) +
            -(π * σ ^ 2 * (2 * E * γ / (π * σ ^ 2)) ^ 2) / (2 * E) ↔
          a = 2 * E * γ / (π * σ ^ 2))) ∧
      StrictMonoOn (fun a => 2 * γ * a + -(π * σ ^ 2 * a ^ 2) / (2 * E))
        (Iic (2 * E * γ / (π * σ ^ 2))) ∧
      StrictAntiOn (fun a => 2 * γ * a + -(π * σ ^ 2 * a ^ 2) / (2 * E))
        (Ici (2 * E * γ / (π * σ ^ 2))) := by
    let c := π * σ ^ 2 / (2 * E)
    have hc : 0 < c := div_pos (mul_pos pi_pos (sq_pos_of_ne_zero hσ)) (by linarith)
    have hk : c * (2 * E * γ / (π * σ ^ 2)) = γ := by
      dsimp [c]
      field_simp
    have hf : (fun a : ℝ => 2 * γ * a + -(π * σ ^ 2 * a ^ 2) / (2 * E)) =
        (fun a => 2 * γ * a - c * a ^ 2) := by
      funext a
      dsimp [c]
      ring
    have he (a : ℝ) := congrFun hf a
    simpa only [← hf, ← he] using quadratic_energy hc hk
  refine ⟨hquad, ?_⟩
  intro a σ ha hσ
  have hq := hquad σ hσ.ne'
  have hden : 0 < π * σ ^ 2 := mul_pos pi_pos (sq_pos_of_ne_zero hσ.ne')
  have hstress :
      √(2 * E * γ / (π * a)) ≤ σ ↔ 2 * E * γ ≤ π * σ ^ 2 * a := by
    rw [sqrt_le_left hσ.le, div_le_iff₀ (mul_pos pi_pos ha)]
    constructor <;> intro h <;> nlinarith
  have hcritical :
      2 * E * γ / (π * σ ^ 2) ≤ a ↔ √(2 * E * γ / (π * a)) ≤ σ := by
    rw [div_le_iff₀ hden, hstress]
    constructor <;> intro h <;> nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← hcritical]
    constructor
    · intro hext
      by_contra h
      have hlt := lt_of_not_ge h
      have hraise := hq.2.2.1 (show a ∈ Iic (2 * E * γ / (π * σ ^ 2)) from hlt.le)
        (show 2 * E * γ / (π * σ ^ 2) ∈ Iic (2 * E * γ / (π * σ ^ 2)) from le_rfl) hlt
      have hlower := hext (2 * E * γ / (π * σ ^ 2)) hlt
      linarith
    · intro h a' haa'
      exact hq.2.2.2 h (h.trans haa'.le) haa'
  · have hd := ((hasDerivAt_pow 2 a).const_mul (-(π * σ ^ 2))).div_const (2 * E) |>.deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, neg_mul] at hd
    rw [hd]
    field_simp
  · rw [hstress, le_div_iff₀ hE]
    constructor <;> intro h <;> nlinarith

end MathlibExt.Physics
