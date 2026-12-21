/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DoobLpInequality

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace MathlibExtTest.Probability.DoobLpInequality

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {f : ℕ → Ω → ℝ}

/-- The general API restates with the exact public signature. -/
example (hmart : Martingale f ℱ μ) (hL2 : ∀ n, MemLp (f n) 2 μ) (n : ℕ) :
    ∫ ω, ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k => |f k ω|) ^ 2 ∂μ ≤
    4 * ∫ ω, (f n ω) ^ 2 ∂μ :=
  hmart.doob_sq_maximal_ineq hL2 n

/-- The zero martingale satisfies the bound, with both sides `0`. -/
example (n : ℕ) :
    ∫ ω, ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k => |(0 : ℕ → Ω → ℝ) k ω|) ^ 2 ∂μ ≤
    4 * ∫ ω, ((0 : ℕ → Ω → ℝ) n ω) ^ 2 ∂μ :=
  (martingale_zero ℝ ℱ μ).doob_sq_maximal_ineq (fun _ => MemLp.zero) n

/-- A constant martingale satisfies the bound, with both sides `c²` and `4c²`. -/
example (c : ℝ) (n : ℕ) :
    ∫ ω, ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k => |(fun _ _ => c) k ω|) ^ 2 ∂μ ≤
    4 * ∫ ω, ((fun _ _ => c) n ω) ^ 2 ∂μ :=
  (martingale_const ℱ μ c).doob_sq_maximal_ineq (fun _ => memLp_const c) n

/-- The predictable quadratic variation of a constant process is `0`: all
increments vanish. This is why the book's `A`-form of the maximal inequality
needs the extra hypothesis `f 0 = 0` a.e. — for a nonzero constant
martingale, `A_n = 0` while the running maximum is `|c|`. -/
example (c : ℝ) (n : ℕ) :
    predictableQuadraticVariation μ ℱ (fun _ _ => c) n = 0 := by
  funext ω
  simp [predictableQuadraticVariation]

/-- The predictable quadratic variation at time `0` is `0` for any process:
the sum over `range 0` is empty. -/
example : predictableQuadraticVariation μ ℱ f 0 = 0 := by
  funext ω
  simp [predictableQuadraticVariation]

/-- The telescoping identity on the zero martingale: both sides are `0`. -/
example (n : ℕ) :
    ∫ ω, predictableQuadraticVariation μ ℱ (0 : ℕ → Ω → ℝ) n ω ∂μ =
      ∫ ω, ((0 : ℕ → Ω → ℝ) n ω) ^ 2 ∂μ - ∫ ω, ((0 : ℕ → Ω → ℝ) 0 ω) ^ 2 ∂μ :=
  (martingale_zero ℝ ℱ μ).integral_predictableQuadraticVariation (fun _ => MemLp.zero) n

/-- The `A`-form of the bound on the zero martingale, whose initial value is `0`. -/
example (n : ℕ) :
    ∫ ω, ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k => |(0 : ℕ → Ω → ℝ) k ω|) ^ 2 ∂μ ≤
    4 * ∫ ω, predictableQuadraticVariation μ ℱ (0 : ℕ → Ω → ℝ) n ω ∂μ :=
  (martingale_zero ℝ ℱ μ).doob_sq_maximal_ineq_predictableQuadraticVariation
    (fun _ => MemLp.zero) (EventuallyEq.refl (ae μ) _) n

/-- The infinite-horizon `A`-form on the zero martingale. -/
example :
    ∫⁻ ω, ⨆ n, ENNReal.ofReal (|(0 : ℕ → Ω → ℝ) n ω| ^ 2) ∂μ ≤
      4 * ∫⁻ ω, ⨆ n, ENNReal.ofReal
        (predictableQuadraticVariation μ ℱ (0 : ℕ → Ω → ℝ) n ω) ∂μ :=
  (martingale_zero ℝ ℱ μ).doob_sq_maximal_ineq_iSup (fun _ => MemLp.zero)
    (EventuallyEq.refl (ae μ) _)

/-- Boundary case `n = 0`: the running maximum is just `|f 0|`. -/
example (ω : Ω) :
    ((Finset.range (0 + 1)).sup' Finset.nonempty_range_add_one
      fun k => |f k ω|) = |f 0 ω| := by
  apply le_antisymm
  · apply Finset.sup'_le Finset.nonempty_range_add_one (fun k => |f k ω|)
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hk)
    rw [hk0]
  · exact Finset.le_sup' (fun k => |f k ω|) (Finset.mem_range.mpr (Nat.zero_lt_succ 0))

-- A deterministic increasing process is a submartingale even though it starts negative.
-- At the first step its positive-part maximum is 1, not its absolute maximum 2.
example : let X := fun (k : ℕ) (_ : Ω) ↦ 3 * (k : ℝ) - 2
    (∫⁻ ω, ENNReal.ofReal ((Finset.range 2).sup' (by decide) (fun k ↦ (X k ω)⁺)) ^ (3 / 2 : ℝ)
      ∂μ) ≤ ENNReal.ofReal ((3 : ℝ) ^ (3 / 2 : ℝ)) *
        ∫⁻ ω, ENNReal.ofReal ((X 1 ω)⁺) ^ (3 / 2 : ℝ) ∂μ := by
  intro X
  have hX : Submartingale X ℱ μ := submartingale_of_setIntegral_le
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ integrable_const _) (fun i j hij s _ ↦
      integral_mono (integrable_const _) (integrable_const _) (fun _ ↦ by
        dsimp [X]; gcongr))
  have h := hX.doob_lp_maximal_ineq (p := 3 / 2) (by norm_num) 1
  rwa [show (3 / 2 : ℝ) / (3 / 2 - 1) = 3 by norm_num] at h

-- With p=3 the coefficient is 27/8, also when the terminal third moment is infinite.
example (Y : Ω → ℝ) (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ |(μ[Y | ℱ k]) ω|)) ^ (3 : ℕ) ∂μ) ≤
      ENNReal.ofReal (27 / 8 : ℝ) * ∫⁻ ω, ENNReal.ofReal |(μ[Y | ℱ n]) ω| ^ (3 : ℕ) ∂μ := by
  have h := (martingale_condExp Y ℱ μ).doob_lp_maximal_ineq (p := 3) (by norm_num) n
  norm_num [ENNReal.rpow_ofNat, Real.rpow_natCast] at h ⊢
  exact h

-- On (0,1), x ↦ x^(-1/2) is integrable but has infinite third moment. Used as a
-- time-constant martingale, it exercises the extended-real statement outside L³.
example : let P := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    let g := fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))
    let F := Filtration.const ℕ (inferInstance : MeasurableSpace ℝ) le_rfl
    Martingale (fun _ : ℕ ↦ g) F P ∧ (∫⁻ x, ENNReal.ofReal |g x| ^ (3 : ℝ) ∂P) = ∞ ∧
      ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun _ ↦ |g x|)) ^ (3 : ℝ) ∂P) ≤
        ENNReal.ofReal ((3 / (3 - 1) : ℝ) ^ (3 : ℝ)) * ∫⁻ x, ENNReal.ofReal |g x| ^ (3 : ℝ) ∂P := by
  intro P g F
  have : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hg : Integrable g P :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num)
  have hm : Martingale (fun _ : ℕ ↦ g) F P := martingale_const_fun F P
    (show StronglyMeasurable g by dsimp [g]; fun_prop) hg
  refine ⟨hm, ?_, fun n ↦ hm.doob_lp_maximal_ineq (by norm_num : (1 : ℝ) < 3) n⟩
  have hx : ∀ᵐ x ∂P, 0 ≤ x := (ae_restrict_mem measurableSet_Ioo).mono (fun _ h ↦ h.1.le)
  have he : (∫⁻ x, ENNReal.ofReal |g x| ^ (3 : ℝ) ∂P) =
      ∫⁻ x, ENNReal.ofReal (x ^ (-(3 / 2 : ℝ))) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hx] with x hx
    rw [abs_of_nonneg (Real.rpow_nonneg hx _), ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx _)
      (by norm_num)]
    congr 1
    rw [← Real.rpow_mul hx]; norm_num
  rw [he, ← not_lt_top_iff]
  intro hlt
  have hfin := (hasFiniteIntegral_iff_ofReal (hx.mono fun x hx ↦ Real.rpow_nonneg hx _)).2 hlt
  have hint : Integrable (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) P := ⟨by fun_prop, hfin⟩
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hint
  linarith

end MathlibExtTest.Probability.DoobLpInequality
