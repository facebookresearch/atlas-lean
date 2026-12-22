/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.Analysis.Fourier.PiecewiseSmooth

open Filter Set Topology MathlibExt.Analysis.Fourier

namespace MathlibExtTest.Analysis.Fourier.PiecewiseSmooth

-- On a piece where `f` agrees with a function that is `C¹` on `ℝ`, every condition on the piece
-- holds.
private theorem piece_of_eqOn_contDiff {f g : ℝ → ℝ} {c d : ℝ} (hg : ContDiff ℝ 1 g)
    (h : EqOn f g (Ioo c d)) :
    ContDiffOn ℝ 1 f (Ioo c d) ∧ (∃ l, Tendsto f (𝓝[Ioo c d] c) (𝓝 l)) ∧
      (∃ l, Tendsto f (𝓝[Ioo c d] d) (𝓝 l)) ∧
      (∃ l, Tendsto (deriv f) (𝓝[Ioo c d] c) (𝓝 l)) ∧
      (∃ l, Tendsto (deriv f) (𝓝[Ioo c d] d) (𝓝 l)) := by
  have hd : EqOn (deriv f) (deriv g) (Ioo c d) := fun x hx =>
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) h)
  have hgc : Continuous g := hg.continuous
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  refine ⟨hg.contDiffOn.congr h, ⟨g c, ?_⟩, ⟨g d, ?_⟩, ⟨deriv g c, ?_⟩, ⟨deriv g d, ?_⟩⟩
  · exact ((hgc.tendsto c).mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun x hx => (h hx).symm)
  · exact ((hgc.tendsto d).mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun x hx => (h hx).symm)
  · exact ((hdc.tendsto c).mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun x hx => (hd hx).symm)
  · exact ((hdc.tendsto d).mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun x hx => (hd hx).symm)

-- A subdivision of `[a, b]` with at least one piece starts with a piece `(a, t₁)`, `a < t₁`.
private theorem first_piece {k : ℕ} {t : Fin (k + 1) → ℝ} {a b : ℝ} (h0 : t 0 = a)
    (h1 : t (Fin.last k) = b) (hmono : StrictMono t) (hab : a ≠ b) :
    ∃ (k' : ℕ) (_ : k = k' + 1), ∀ (j : Fin k), j.val = 0 →
      t j.castSucc = a ∧ a < t j.succ := by
  obtain _ | k' := k
  · exact absurd (h0.symm.trans h1) hab
  · refine ⟨k', rfl, fun j hj => ?_⟩
    have hj0 : j.castSucc = 0 := Fin.ext hj
    have hlt : t j.castSucc < t j.succ := hmono (Fin.castSucc_lt_succ (i := j))
    rw [hj0, h0] at hlt
    exact ⟨hj0 ▸ h0, hlt⟩

/-! ### Two piecewise smooth functions (Lebl, §4.3.2, Examples 4.3.2 and 4.3.3) -/

-- The square wave, equal to `0` on `(-π, 0]` and to `π` on `(0, π]`, is piecewise smooth on
-- `[-π, π]`: it jumps at `0`.
example : IsPiecewiseSmooth (fun t : ℝ => if t ≤ 0 then 0 else Real.pi) (-Real.pi) Real.pi := by
  have hπ := Real.pi_pos
  refine ⟨2, ![-Real.pi, 0, Real.pi], rfl, rfl, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [hπ]
  · intro j
    fin_cases j
    · exact piece_of_eqOn_contDiff (g := fun _ => 0) contDiff_const fun x hx => by
        simp at hx
        simp [hx.2.le]
    · exact piece_of_eqOn_contDiff (g := fun _ => Real.pi) contDiff_const fun x hx => by
        simp at hx
        simp [hx.1.not_ge]

-- The absolute value is piecewise smooth on `[-1, 1]`: it has a corner at `0`.
example : IsPiecewiseSmooth (fun t : ℝ => |t|) (-1) 1 := by
  refine ⟨2, ![-1, 0, 1], rfl, rfl, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num
  · intro j
    fin_cases j
    · exact piece_of_eqOn_contDiff (g := fun x => -x) contDiff_neg fun x hx => by
        simp at hx
        simp [abs_of_neg hx.2]
    · exact piece_of_eqOn_contDiff (g := fun x => x) contDiff_id fun x hx => by
        simp at hx
        simp [abs_of_pos hx.1]

/-! ### Two functions that are not piecewise smooth (Lebl, §4.3.2, Examples 4.3.4 and 4.3.5)

Lebl's examples use $[-1, 1]$ and mention every interval that contains $0$; the tests use
$[0, 1]$. -/

-- `1 / t` fails to be piecewise smooth on `[0, 1]`: it tends to `+∞` at `0` from the right.
example : ¬ IsPiecewiseSmooth (fun t : ℝ => 1 / t) 0 1 := by
  rintro ⟨k, t, h0, h1, hmono, hpieces⟩
  obtain ⟨k', rfl, hfirst⟩ := first_piece h0 h1 hmono zero_ne_one
  obtain ⟨hc, hpos⟩ := hfirst 0 rfl
  obtain ⟨-, ⟨l, hl⟩, -⟩ := hpieces 0
  rw [hc, nhdsWithin_Ioo_eq_nhdsGT hpos] at hl
  have htop : Tendsto (fun t : ℝ => 1 / t) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  exact not_tendsto_atTop_of_tendsto_nhds hl htop

-- `t ^ (1 / 3)` fails to be piecewise smooth on `[0, 1]`: its derivative tends to `+∞` at `0` from
-- the right.
example : ¬ IsPiecewiseSmooth (fun t : ℝ => t ^ (1 / 3 : ℝ)) 0 1 := by
  rintro ⟨k, t, h0, h1, hmono, hpieces⟩
  obtain ⟨k', rfl, hfirst⟩ := first_piece h0 h1 hmono zero_ne_one
  obtain ⟨hc, hpos⟩ := hfirst 0 rfl
  obtain ⟨-, -, -, ⟨l, hl⟩, -⟩ := hpieces 0
  rw [hc, nhdsWithin_Ioo_eq_nhdsGT hpos] at hl
  have hderiv : deriv (fun t : ℝ => t ^ (1 / 3 : ℝ)) = fun x => 1 / 3 * x ^ (-(2 / 3) : ℝ) := by
    funext x
    rw [Real.deriv_rpow_const]
    norm_num
  rw [hderiv] at hl
  have htop : Tendsto (fun x : ℝ => 1 / 3 * x ^ (-(2 / 3) : ℝ)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).const_mul_atTop (by norm_num)
  exact not_tendsto_atTop_of_tendsto_nhds hl htop

/-! ### The degenerate cases of the definition -/

-- With `k = 0`, every function is piecewise smooth on `[a, a]`.
example (f : ℝ → ℝ) (a : ℝ) : IsPiecewiseSmooth f a a :=
  ⟨0, fun _ => a, rfl, rfl, Subsingleton.strictMono (α := Fin 1) _, fun j => j.elim0⟩

-- When `b < a`, no function is piecewise smooth on `[a, b]`.
example (f : ℝ → ℝ) {a b : ℝ} (h : b < a) : ¬ IsPiecewiseSmooth f a b := by
  rintro ⟨k, t, h0, h1, hmono, -⟩
  have hle := hmono.monotone (Fin.zero_le (Fin.last k))
  rw [h0, h1] at hle
  exact absurd hle (not_le.2 h)

end MathlibExtTest.Analysis.Fourier.PiecewiseSmooth
