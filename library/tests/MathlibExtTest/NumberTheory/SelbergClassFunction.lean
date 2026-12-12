/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassFunction

/-! # Tests for `MathlibExt.NumberTheory.SelbergClassFunction` -/

namespace MathlibExtTest.NumberTheory.SelbergClassFunction

open MetaMathlibExt

/-- The constant function $1$, as a function in the Selberg class: its Dirichlet
coefficients are $a(1) = 1$ and $a(n) = 0$ for $n \ne 1$, it has no Gamma factors,
conductor $1$ and root number $1$. -/
private noncomputable def oneFunction : SelbergClassFunction where
  coeff := LSeries.delta
  toFun := fun _ ↦ 1
  coeff_one := by simp [LSeries.delta]
  lseries := by
    intro s _
    have hHas : HasSum (fun n : ℕ ↦ if n = 1 then (1 : ℂ) else 0) 1 :=
      hasSum_ite_eq 1 1
    have hfun : LSeries.term LSeries.delta s =
        fun n : ℕ ↦ if n = 1 then (1 : ℂ) else 0 := funext (LSeries.term_delta s)
    refine ⟨?_, ?_⟩
    · have h2 : HasSum (LSeries.term LSeries.delta s) 1 := by
        rw [hfun]
        exact hHas
      exact h2.summable
    · show ∑' n, LSeries.term LSeries.delta s n = 1
      rw [hfun]
      exact hHas.tsum_eq
  ramanujan := by
    intro ε _
    refine ⟨1, fun n ↦ ?_⟩
    by_cases hn : n = 1
    · simp [hn, LSeries.delta]
    · have h0 : LSeries.delta n = 0 := by simp [LSeries.delta, hn]
      rw [h0]
      simp only [norm_zero]
      positivity
  eulerProduct := by
    refine ⟨0, fun n hb ↦ by simp at hb, ⟨0, by norm_num, 0, fun n ↦ by simp⟩,
      0, fun s _ ↦ ⟨by simp, by simp⟩⟩
  analyticContinuation := by
    refine ⟨0, fun _ ↦ 1, differentiable_const 1, ⟨0, 1, fun s ↦ ?_⟩,
      fun s _ ↦ by simp⟩
    have h1 : ‖(1 : ℂ)‖ = 1 := by simp
    rw [h1]
    calc (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      _ = 1 * Real.exp (‖s‖ ^ (0 : ℝ)) := by simp
  r := 0
  Q := 1
  Q_pos := one_pos
  lam := fun j ↦ j.elim0
  lam_pos := fun j ↦ j.elim0
  mu := fun j ↦ j.elim0
  mu_re_nonneg := fun j ↦ j.elim0
  omega := 1
  norm_omega := by simp
  functionalEquation := by
    intro s _ _ _
    simp

-- Reduce the projections of the test fixture in one place only.
private lemma oneFunction_data :
    oneFunction.coeff = LSeries.delta ∧ oneFunction.toFun = (fun _ ↦ 1) := by
  constructor <;> with_unfolding_all rfl

private example : oneFunction.coeff 1 = 1 := oneFunction.coeff_one

private example : oneFunction.coeff 2 = 0 := by simp [oneFunction_data.1, LSeries.delta]

/-- For the constant function $1$, there is no nonzero Dirichlet coefficient with
index at least $2$: this is the excluded case of the no-$a$-points lemma. -/
private theorem oneFunction_no_coeff_ge_two :
    ¬∃ n, 2 ≤ n ∧ oneFunction.coeff n ≠ 0 := by
  rintro ⟨n, hn, hne⟩
  exact hne (by simp [oneFunction_data.1, LSeries.delta, show n ≠ 1 by omega])

/-- The no-$a$-points lemma applied to the constant function $1$ and a nonzero $a$. -/
private theorem exists_no_aPoint_right_one (a : ℂ) (ha : a ≠ 0) :
    ∃ E₁ : ℝ, 1 ≤ E₁ ∧
      ∀ s : ℂ, E₁ ≤ s.re → iteratedDeriv 1 oneFunction.toFun s ≠ a :=
  oneFunction.exists_no_aPoint_right 1 le_rfl a (Or.inl ha)

private noncomputable def oneFunctionSummand (s : ℂ) (p : Σ l : ℕ, Fin (l + 1) → ℕ) : ℂ :=
  if ∀ i, 1 ≤ p.2 i then
    (-1) ^ (1 * (p.1 + 1)) / (1 : ℂ) ^ (p.1 + 1) * (Real.log (p.2 0 : ℝ) : ℂ) ^ (1 + 1) *
      (∏ i : Fin p.1, (Real.log (p.2 i.succ : ℝ) : ℂ) ^ 1) *
      (∏ i, oneFunction.coeff (p.2 i)) / ∏ i, ((p.2 i : ℕ) : ℂ) ^ s
  else 0

-- At k = 1, a = 1 and s = 4, compute both the entire tuple series and the quotient.
example : HasSum (oneFunctionSummand 4) 0 ∧
    iteratedDeriv 2 oneFunction.toFun 4 / (iteratedDeriv 1 oneFunction.toFun 4 - 1) = 0 := by
  constructor
  · classical
    refine (hasSum_zero (α := ℂ)).congr_fun ?_
    rintro ⟨l, n⟩
    unfold oneFunctionSummand
    split_ifs
    · by_cases h : n 0 = 1
      · simp [h]
      · have hcoeff : oneFunction.coeff (n 0) = 0 := by simp [oneFunction_data.1, LSeries.delta, h]
        have hprod : (∏ i, oneFunction.coeff (n i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ 0) hcoeff
        simp [hprod]
    · rfl
  · simp [oneFunction_data.2, iteratedDeriv_const]

-- Client of the public theorem at the same derivative order and target value.
example : ∃ E : ℝ, ∀ s : ℂ, E ≤ s.re → HasSum (oneFunctionSummand s)
    (iteratedDeriv 2 oneFunction.toFun s / (iteratedDeriv 1 oneFunction.toFun s - 1)) :=
  oneFunction.hasSum_logDeriv_aPoint_of_ne_zero 1 le_rfl 1 one_ne_zero

end MathlibExtTest.NumberTheory.SelbergClassFunction
