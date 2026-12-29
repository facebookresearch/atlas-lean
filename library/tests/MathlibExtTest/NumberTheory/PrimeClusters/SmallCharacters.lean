/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClusters.SmallCharacters
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.PrimeClusters

-- The strip includes the central point even on the smallest admissible scale.
example {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hq : (q : ℝ) ≤ Real.exp 16) : ‖χ.LFunction 1‖ ≤ 6 * Real.exp 12 * 16 := by
  exact norm_LFunction_strip hχ le_rfl hq (by simp [le_of_lt (Real.exp_pos 16)]) (by norm_num)

-- Distinct primitive quadratic levels cannot both yield exceptional values.
example {p q : ℕ} [NeZero p] [NeZero q] (χ : DirichletCharacter ℂ p)
    (ψ : DirichletCharacter ℂ q) (hpq : p ≠ q) (hc : χ.IsPrimitive) (hd : ψ.IsPrimitive)
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) {J : ℝ} (hJ : 16 ≤ J) (hC : 6 * Real.exp 12 ≤ J)
    (hp : (p : ℝ) ≤ Real.exp (J / 2)) (hq : (q : ℝ) ≤ Real.exp (J / 2))
    (hx : ‖χ.LFunction ((1 + 1 / J ^ 12 : ℝ) : ℂ)‖ < 1 / J ^ 8) :
    1 / J ^ 8 ≤ ‖ψ.LFunction ((1 + 1 / J ^ 12 : ℝ) : ℂ)‖ :=
  le_of_not_gt fun hy ↦ hpq (exceptional_level_unique hc hd hχ hψ hJ hC hp hq hx hy)

-- No real-point bound is needed for a nonquadratic character.
example {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hn : ¬χ.IsQuadratic)
    {J : ℝ} (hJ : 16 ≤ J) (hC : 12 * Real.exp 12 ≤ J) (hq : (q : ℝ) ≤ Real.exp J)
    {s : ℂ} (ht : 2 * |s.im| ≤ Real.exp J) (hs : |s.re - 1| ≤ 1 / J ^ 80) :
    1 / J ^ 70 ≤ ‖χ.LFunction s‖ :=
  norm_LFunction_lower hχ hJ hC hq ht hs (fun h ↦ (hn h).elim)

-- A fixed modulus may contain prime powers. The omitted prime stays outside it.
open Filter in
example : ∀ᶠ J : ℝ in atTop, ∃ e : ℕ, e.Prime ∧ 12 < e ∧
    ∀ (q : ℕ) [NeZero q], q ∣ 12 → (q : ℝ) ≤ Real.exp (J / 2) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 → χ.IsQuadratic →
        1 / J ^ 8 ≤ ‖χ.LFunction ((1 + 1 / J ^ 12 : ℝ) : ℂ)‖ := by
  filter_upwards [eventually_exists_omitted_prime 12 1 (by decide)] with J h
  obtain ⟨e,he,hl,hgood⟩ := h
  exact ⟨e,he,hl,fun q _ hq ↦ hgood 1 q squarefree_one he.not_dvd_one (by simpa using hq)⟩

-- With d = 1, every fixed primitive nonprincipal character has arbitrary log savings.
open Filter in
example {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    (A : ℕ) : ∀ᶠ X : ℝ in atTop,
      ‖∑ n ∈ Finset.range (⌊X⌋₊ + 1), χ n * (ArithmeticFunction.vonMangoldt n : ℂ) *
        triangle X n‖ ≤ X / Real.log X ^ A := by
  filter_upwards [small_character_savings A 1 q 1 (NeZero.pos q),
    Real.tendsto_log_atTop.eventually_ge_atTop q] with X hx hq
  obtain ⟨e,he,_,h⟩ := hx
  exact h 1 q squarefree_one he.not_dvd_one (dvd_mul_right _ _) (by simpa using hq) χ hp hn
