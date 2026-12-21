/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.MultigroupAdaptiveSIS
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the multigroup adaptive NIMFA model

Two communities with curing rates `1`, every infection rate `b > 0`, link-breaking and
link-creation rates `1`, link-breaking awareness `f^br(a, c, d) = a + c + d` and link-creation
awareness `1` (`params b`):

* `params b` satisfies the hypotheses of `Params` (non-vacuity); its awareness functions satisfy
  the monotonicity and continuity hypotheses of item 5 of `reproductionNumber_and_equilibria` and
  of `Params.exists_endemic_of_sum`, and its link creation is positive;
* `z^DFE = 1` and `R₀ = 2 b`; every row sum of `F` is `2 b`;
* for `b = 1/4`, `R₀ = 1/2 < 1`, and the main theorem gives a Lyapunov stable disease-free
  equilibrium attracting every solution; the constant disease-free trajectory is a solution;
* for `b = 1`, `R₀ = 2`: `y = (1/5, 1/5)`, `z_ij = 5/8` is an equilibrium with positive
  prevalences, and the constant trajectory at it is a solution, so the disease-free equilibrium
  does not attract every solution; `y = (1/2, 1/2)`, `z_ij = 1` is not an equilibrium;
* the awareness functions of `params b` are twice continuously differentiable on `[0, 1]³`, so for
  `b = 1` the main theorem shows that the disease-free equilibrium is not Lyapunov stable; and for
  every `b > 0`, every feasible state is the initial state of a solution (the field is polynomial
  and points inward on the feasible box), so `Params.not_isStableDFE` shows it too for `b = 1`.

Positive link creation cannot be dropped from `Params.exists_endemic_of_sum` and
`Params.exists_endemic_of_one_lt_R0`, so the source's Theorem 5 and its Conjecture 6 are false as
stated: in `paramsC`, two communities with
`β = [[10, 1], [4, 1/2]]`, curing rates `1`, rates `ζ = ξ = 1`, `f^br_10 = 1`,
`f^cr_10(a, c, d) = max 0 (1 - 2 c)` and `f^br = 0`, `f^cr = 1` on the other links, the awareness
functions are continuous and monotone, every row sum and every column sum of `F` exceeds `1` (the
row sums are `11` and `5/2`, the column sums `12` and `3/2`), and no equilibrium has both
prevalences positive, while `y = (9/10, 0)` is an equilibrium; its `R₀` exceeds `1`.
-/

open Set Matrix Filter

namespace DomainsTest.Biology.Epidemiology.MultigroupAdaptiveSIS

open Domains.Biology.Epidemiology.MultigroupAdaptiveSIS
open MathlibExt.Biology.Ecology

/-- The link-breaking awareness `f^br(a, c, d) = a + c + d`. -/
def fbrSum : ℝ × ℝ × ℝ → ℝ := fun x => x.1 + x.2.1 + x.2.2

theorem fbrSum_nonneg : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 ≤ fbrSum x := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := mem_cube_iff.1 hx
  simp only [fbrSum]
  linarith [h1.1, h2.1, h3.1]

theorem isIrreducible_const {b : ℝ} (hb : 0 < b) :
    (of fun _ _ => b : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducible := by
  refine ⟨fun _ _ => hb.le, fun i j => ?_⟩
  let _ := toQuiver (of fun _ _ => b : Matrix (Fin 2) (Fin 2) ℝ)
  exact ⟨Quiver.Hom.toPath (PLift.up (by simpa using hb)), by
    rw [Quiver.Path.length_toPath]; exact one_pos⟩

/-- Two communities with curing rates `1`, every infection rate `b`, link-breaking and
link-creation rates `1`, link-breaking awareness `a + c + d` and link-creation awareness `1`. -/
noncomputable def params (b : ℝ) (hb : 0 < b) : Params (Fin 2) where
  δ := fun _ => 1
  β := of fun _ _ => b
  ζ := fun _ _ => 1
  ξ := fun _ _ => 1
  fbr := fun _ _ => fbrSum
  fcr := fun _ _ _ => 1
  δ_pos := fun _ => one_pos
  β_irreducible := isIrreducible_const hb
  ζ_pos := fun _ _ => one_pos
  ξ_pos := fun _ _ => one_pos
  fbr_nonneg := fun _ _ => fbrSum_nonneg
  fcr_nonneg := fun _ _ _ _ => zero_le_one
  rate_pos := fun _ _ => by simp [fbrSum]

theorem params_mono (b : ℝ) (hb : 0 < b) (i j : Fin 2) :
    MonotoneOn ((params b hb).fbr i j) (Icc 0 1) ∧
      AntitoneOn ((params b hb).fcr i j) (Icc 0 1) := by
  refine ⟨fun x _ x' _ hxx' => ?_, fun _ _ _ _ _ => le_rfl⟩
  obtain ⟨h1, h2, h3⟩ : x.1 ≤ x'.1 ∧ x.2.1 ≤ x'.2.1 ∧ x.2.2 ≤ x'.2.2 :=
    ⟨hxx'.1, hxx'.2.1, hxx'.2.2⟩
  simp only [params, fbrSum]
  linarith

theorem params_continuousOn (b : ℝ) (hb : 0 < b) (i j : Fin 2) :
    ContinuousOn ((params b hb).fbr i j) (Icc 0 1) ∧
      ContinuousOn ((params b hb).fcr i j) (Icc 0 1) := by
  refine ⟨Continuous.continuousOn ?_, continuousOn_const⟩
  show Continuous fun x : ℝ × ℝ × ℝ => x.1 + x.2.1 + x.2.2
  fun_prop

theorem params_fcr_pos (b : ℝ) (hb : 0 < b) :
    ∀ i j, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < (params b hb).fcr i j x :=
  fun _ _ _ _ => one_pos

theorem params_zDFE (b : ℝ) (hb : 0 < b) (i j : Fin 2) : (params b hb).zDFE i j = 1 := by
  simp [Params.zDFE, params, fbrSum]

/-- `R₀ = 2 b`. -/
theorem params_R0 (b : ℝ) (hb : 0 < b) : (params b hb).R0 = 2 * b := by
  rw [(params b hb).R0_homogeneous (δ₀ := 1) (β₀ := b) (ζ₀ := 1) (ξ₀ := 1) (f := fbrSum)
    (g := fun _ => 1) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)]
  simp [fbrSum]

/-- Every row sum of `F` is `2 b`. -/
theorem params_rowSum (b : ℝ) (hb : 0 < b) (i : Fin 2) :
    ∑ j, (params b hb).nextGenMatrix i j = 2 * b := by
  simp [Params.nextGenMatrix, params_zDFE, Fin.sum_univ_two]
  simp [params]
  ring

/-- For `b = 1/4` (`R₀ = 1/2`, by `params_R0`), the disease-free equilibrium is Lyapunov stable
and attracts every solution. -/
example : (params (1 / 4) (by norm_num)).IsStableDFE ∧
    (params (1 / 4) (by norm_num)).IsGloballyAttractingDFE := by
  refine (reproductionNumber_and_equilibria (params (1 / 4) (by norm_num))).2.2.2.2.1
    (params_mono _ _) (fun i j => ⟨((params_continuousOn _ _ i j).1 0 zero_mem_cube),
      ((params_continuousOn _ _ i j).2 0 zero_mem_cube)⟩) ?_
  rw [params_R0]
  norm_num

/-- The constant trajectory at the disease-free equilibrium is a solution. -/
example (b : ℝ) (hb : 0 < b) :
    (params b hb).IsSolution (fun _ => 0) (fun _ => (params b hb).zDFE) := by
  have hz := params_zDFE b hb
  refine ⟨fun _ _ => ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun i j => ?_⟩, fun t _ i => ?_,
    fun t _ i j => ?_⟩
  · rw [hz]; exact ⟨zero_le_one, le_rfl⟩
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ) using 1
    simp [Params.prevalenceRate]
  · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) ((params b hb).zDFE i j) using 1
    rw [Params.linkRate_zero, hz, sub_self, mul_zero, neg_zero]

/-- For `b = 1`, `y = (1/5, 1/5)` with every `z_ij = 5/8` is an equilibrium. -/
theorem params_one_isEquilibrium :
    (params 1 one_pos).IsEquilibrium (fun _ => 1 / 5) (fun _ _ => 5 / 8) := by
  refine ⟨⟨fun _ => ⟨by norm_num, by norm_num⟩, fun _ _ => ⟨by norm_num, by norm_num⟩⟩,
    fun i => ?_, fun i j => ?_⟩
  · simp [Params.prevalenceRate, params]
    norm_num
  · simp [Params.linkRate, params, awareness, fbrSum]
    norm_num

/-- For `b = 1`, `Params.exists_endemic_of_sum` gives an equilibrium with every prevalence
positive (every row sum of `F` is `2 > 1`, by `params_rowSum`). -/
example : ∃ (y : Fin 2 → ℝ) (z : Fin 2 → Fin 2 → ℝ),
    (params 1 one_pos).IsEquilibrium y z ∧ ∀ i, 0 < y i := by
  refine (params 1 one_pos).exists_endemic_of_sum
    (params_continuousOn 1 one_pos) (params_fcr_pos 1 one_pos) (Or.inl fun i => ?_)
  rw [params_rowSum]
  norm_num

/-- The constant trajectory at the endemic equilibrium of `b = 1` is a solution. -/
theorem params_one_isSolution_endemic :
    (params 1 one_pos).IsSolution (fun _ _ => 1 / 5) (fun _ _ _ => 5 / 8) := by
  obtain ⟨hfeas, hy, hz⟩ := params_one_isEquilibrium
  refine ⟨fun _ _ => hfeas, fun t _ i => ?_, fun t _ i j => ?_⟩
  · rw [hy i]; exact hasDerivWithinAt_const t _ _
  · rw [hz i j]; exact hasDerivWithinAt_const t _ _

/-- For `b = 1`, the disease-free equilibrium does not attract every solution: the constant
trajectory at `y = (1/5, 1/5)`, `z_ij = 5/8` does not tend to it. -/
example : ¬ (params 1 one_pos).IsGloballyAttractingDFE := by
  intro h
  have hy := tendsto_const_nhds_iff.1 (h _ _ params_one_isSolution_endemic).1
  have := congrFun hy 0
  norm_num at this

/-- `y = (1/2, 1/2)` with every link density `1` is not an equilibrium for `b = 1`. -/
example : ¬ (params 1 one_pos).IsEquilibrium (fun _ => 1 / 2) (fun _ _ => 1) := by
  rintro ⟨-, -, hz⟩
  have h := hz 0 0
  simp [Params.linkRate, params, awareness, fbrSum] at h
  norm_num at h

/-! ### Every feasible state starts a solution -/

/-- The model's right-hand sides for `params b` on the flattened state space. -/
noncomputable def flatField (b : ℝ) (hb : 0 < b) (x : Fin 2 ⊕ Fin 2 × Fin 2 → ℝ) :
    Fin 2 ⊕ Fin 2 × Fin 2 → ℝ :=
  Sum.elim
    (fun i => (params b hb).prevalenceRate (fun k => x (Sum.inl k))
      (fun k l => x (Sum.inr (k, l))) i)
    (fun ij => (params b hb).linkRate (fun k => x (Sum.inl k))
      (fun k l => x (Sum.inr (k, l))) ij.1 ij.2)

theorem contDiff_flatField (b : ℝ) (hb : 0 < b) : ContDiff ℝ 1 (flatField b hb) := by
  refine contDiff_pi.2 fun k => ?_
  cases k with
  | inl i =>
    simp only [flatField, Sum.elim_inl, Params.prevalenceRate, params, of_apply]
    fun_prop
  | inr ij =>
    simp only [flatField, Sum.elim_inr, Params.linkRate, params, awareness, fbrSum]
    fun_prop

theorem flatField_inward (b : ℝ) (hb : 0 < b) :
    ∀ x ∈ Icc (0 : Fin 2 ⊕ Fin 2 × Fin 2 → ℝ) 1, ∀ k,
      (x k = (0 : Fin 2 ⊕ Fin 2 × Fin 2 → ℝ) k → 0 ≤ flatField b hb x k) ∧
        (x k = (1 : Fin 2 ⊕ Fin 2 × Fin 2 → ℝ) k → flatField b hb x k ≤ 0) := by
  intro x hx k
  have h0 : ∀ m, 0 ≤ x m := fun m => hx.1 m
  have h1 : ∀ m, x m ≤ 1 := fun m => hx.2 m
  cases k with
  | inl i =>
    simp only [flatField, Sum.elim_inl, Params.prevalenceRate, params, of_apply, Pi.zero_apply,
      Pi.one_apply]
    constructor
    · intro hxi
      rw [hxi]
      simp only [mul_zero, neg_zero, sub_zero, one_mul, zero_add]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg hb.le (h0 _)) (h0 _)
    · intro hxi
      rw [hxi]
      norm_num
  | inr ij =>
    have hc : awareness (fun k => x (Sum.inl k)) ij.1 ij.2 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      awareness_mem_cube (fun m => ⟨h0 _, h1 _⟩) _ _
    have hf := fbrSum_nonneg _ hc
    simp only [flatField, Sum.elim_inr, Params.linkRate, params, Pi.zero_apply, Pi.one_apply]
    constructor
    · intro hxi
      rw [hxi]
      norm_num
    · intro hxi
      rw [hxi]
      linarith

/-- Every feasible state of `params b` is the initial state of a solution. -/
theorem params_exists_solution (b : ℝ) (hb : 0 < b) (y₀ : Fin 2 → ℝ) (z₀ : Fin 2 → Fin 2 → ℝ)
    (h₀ : IsFeasible y₀ z₀) :
    ∃ (y : ℝ → Fin 2 → ℝ) (z : ℝ → Fin 2 → Fin 2 → ℝ),
      (params b hb).IsSolution y z ∧ y 0 = y₀ ∧ z 0 = z₀ := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : Fin 2 ⊕ Fin 2 × Fin 2 → ℝ) 1))
    (contDiff_flatField b hb).locallyLipschitz.locallyLipschitzOn
  set x₀ : Fin 2 ⊕ Fin 2 × Fin 2 → ℝ := Sum.elim y₀ fun ij => z₀ ij.1 ij.2 with hx₀
  have hx₀m : x₀ ∈ Icc (0 : Fin 2 ⊕ Fin 2 × Fin 2 → ℝ) 1 := by
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> cases k with
      | inl i => simp [hx₀, (h₀.1 i).1, (h₀.1 i).2]
      | inr ij => simp [hx₀, (h₀.2 ij.1 ij.2).1, (h₀.2 ij.1 ij.2).2]
  obtain ⟨x, hx0, hxbox, hx⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc
    zero_le_one hK (flatField_inward b hb) 0 hx₀m
  refine ⟨fun t i => x t (Sum.inl i), fun t i j => x t (Sum.inr (i, j)), ⟨fun t ht => ⟨fun i =>
    ⟨(hxbox t ht).1 _, (hxbox t ht).2 _⟩, fun i j => ⟨(hxbox t ht).1 _, (hxbox t ht).2 _⟩⟩,
    fun t ht i => ?_, fun t ht i j => ?_⟩, ?_, ?_⟩
  · exact (hasDerivAt_pi.1 (hx t ht) (Sum.inl i)).hasDerivWithinAt
  · exact (hasDerivAt_pi.1 (hx t ht) (Sum.inr (i, j))).hasDerivWithinAt
  · funext i
    simp [hx0, hx₀]
  · funext i j
    simp [hx0, hx₀]

/-- For `b = 1` (`R₀ = 2`), `Params.not_isStableDFE` gives the instability from the existence of
solutions, with no regularity of the awareness functions used. -/
example : ¬ (params 1 one_pos).IsStableDFE :=
  (params 1 one_pos).not_isStableDFE (by rw [params_R0]; norm_num)
    (params_exists_solution 1 one_pos)

/-- The awareness functions of `params b` are twice continuously differentiable on `[0, 1]³`. -/
theorem params_contDiffOn (b : ℝ) (hb : 0 < b) (i j : Fin 2) :
    ContDiffOn ℝ 2 ((params b hb).fbr i j) (Icc 0 1) ∧
      ContDiffOn ℝ 2 ((params b hb).fcr i j) (Icc 0 1) := by
  refine ⟨ContDiff.contDiffOn ?_, contDiffOn_const⟩
  show ContDiff ℝ 2 fun x : ℝ × ℝ × ℝ => x.1 + x.2.1 + x.2.2
  fun_prop

/-- For `b = 1` (`R₀ = 2`, by `params_R0`), the disease-free equilibrium is not Lyapunov
stable. -/
example : ¬ (params 1 one_pos).IsStableDFE := by
  refine (reproductionNumber_and_equilibria (params 1 one_pos)).2.2.2.2.2 ?_
    (params_contDiffOn 1 one_pos)
  rw [params_R0]
  norm_num

/-! ### Positive link creation cannot be dropped from `Params.exists_endemic_of_sum` -/

/-- Link-breaking awareness of `paramsC`: `1` on the links from community `0` to community `1`,
`0` on the others. -/
noncomputable def fbrC (i j : Fin 2) : ℝ × ℝ × ℝ → ℝ :=
  fun _ => if i = 1 ∧ j = 0 then 1 else 0

/-- Link-creation awareness of `paramsC`: `max 0 (1 - 2 c)` of `(a, c, d)` on the links from
community `0` to community `1`, `1` on the others. -/
noncomputable def fcrC (i j : Fin 2) : ℝ × ℝ × ℝ → ℝ :=
  fun x => if i = 1 ∧ j = 0 then max 0 (1 - 2 * x.2.1) else 1

/-- The infection rates `β = [[10, 1], [4, 1/2]]`. -/
noncomputable def βC : Matrix (Fin 2) (Fin 2) ℝ := !![10, 1; 4, 1 / 2]

theorem βC_isIrreducible : βC.IsIrreducible := by
  refine (isIrreducible_iff_exists_pow_pos fun i j => ?_).2 fun i j => ⟨2, two_pos, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [βC]
  · fin_cases i <;> fin_cases j <;> norm_num [βC, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two communities with infection rates `[[10, 1], [4, 1/2]]`, curing rates `1`, rates
`ζ = ξ = 1`, and the awareness functions `fbrC`, `fcrC`. -/
noncomputable def paramsC : Params (Fin 2) where
  δ := fun _ => 1
  β := βC
  ζ := fun _ _ => 1
  ξ := fun _ _ => 1
  fbr := fbrC
  fcr := fcrC
  δ_pos := fun _ => one_pos
  β_irreducible := βC_isIrreducible
  ζ_pos := fun _ _ => one_pos
  ξ_pos := fun _ _ => one_pos
  fbr_nonneg := fun i j x _ => by unfold fbrC; split_ifs <;> norm_num
  fcr_nonneg := fun i j x _ => by unfold fcrC; split_ifs <;> simp
  rate_pos := fun i j => by unfold fbrC fcrC; split_ifs <;> norm_num

theorem paramsC_continuousOn (i j : Fin 2) :
    ContinuousOn (paramsC.fbr i j) (Icc 0 1) ∧ ContinuousOn (paramsC.fcr i j) (Icc 0 1) := by
  refine ⟨continuousOn_const, Continuous.continuousOn ?_⟩
  show Continuous fun x : ℝ × ℝ × ℝ => if i = 1 ∧ j = 0 then max 0 (1 - 2 * x.2.1) else 1
  split_ifs
  · fun_prop
  · fun_prop

theorem paramsC_mono (i j : Fin 2) :
    MonotoneOn (paramsC.fbr i j) (Icc 0 1) ∧ AntitoneOn (paramsC.fcr i j) (Icc 0 1) := by
  refine ⟨fun _ _ _ _ _ => le_rfl, fun x _ x' _ hxx' => ?_⟩
  simp only [paramsC, fcrC]
  split_ifs
  · exact max_le_max le_rfl (by linarith [hxx'.2.1])
  · exact le_rfl

/-- The row sums of `F` for `paramsC` are `11` and `5/2`. -/
theorem paramsC_rowSum :
    ∑ j, paramsC.nextGenMatrix 0 j = 11 ∧ ∑ j, paramsC.nextGenMatrix 1 j = 5 / 2 := by
  constructor <;>
    norm_num [Params.nextGenMatrix, Params.zDFE, paramsC, βC, fbrC, fcrC, Fin.sum_univ_two]

/-- The column sums of `F` for `paramsC` are `12` and `3/2`. -/
theorem paramsC_colSum :
    ∑ i, paramsC.nextGenMatrix i 0 = 12 ∧ ∑ i, paramsC.nextGenMatrix i 1 = 3 / 2 := by
  constructor <;>
    norm_num [Params.nextGenMatrix, Params.zDFE, paramsC, βC, fbrC, fcrC, Fin.sum_univ_two]

/-- Every row sum of `F` exceeds `1` for `paramsC`. -/
theorem one_lt_paramsC_rowSum (i : Fin 2) : 1 < ∑ j, paramsC.nextGenMatrix i j := by
  obtain ⟨h0, h1⟩ := paramsC_rowSum
  match i with
  | 0 => rw [h0]; norm_num
  | 1 => rw [h1]; norm_num

/-- Every column sum of `F` exceeds `1` for `paramsC`. -/
theorem one_lt_paramsC_colSum (j : Fin 2) : 1 < ∑ i, paramsC.nextGenMatrix i j := by
  obtain ⟨h0, h1⟩ := paramsC_colSum
  match j with
  | 0 => rw [h0]; norm_num
  | 1 => rw [h1]; norm_num

/-- `paramsC` has no equilibrium with both prevalences positive. -/
theorem paramsC_no_endemic :
    ¬ ∃ (y : Fin 2 → ℝ) (z : Fin 2 → Fin 2 → ℝ), paramsC.IsEquilibrium y z ∧ ∀ i, 0 < y i := by
  rintro ⟨y, z, ⟨⟨hy, hz⟩, hprev, hlink⟩, hpos⟩
  -- the link densities of the links other than `0 → 1` equal `1`
  have hz00 : z 0 0 = 1 := by
    have h := hlink 0 0
    simp [Params.linkRate, paramsC, fbrC, fcrC] at h
    linarith
  have hz01 : z 0 1 = 1 := by
    have h := hlink 0 1
    simp [Params.linkRate, paramsC, fbrC, fcrC] at h
    linarith
  -- community `0` sustains itself only with `y 0 ≥ 9/10`
  have h0 := hprev 0
  simp [Params.prevalenceRate, paramsC, βC, Fin.sum_univ_two, hz00, hz01] at h0
  have hy0 : 9 / 10 ≤ y 0 := by
    nlinarith [hpos 0, hpos 1, (hy 0).2, (hy 1).1]
  -- so no link from community `0` to community `1` is created, and `z 1 0 = 0`
  have hz10 : z 1 0 = 0 := by
    have h := hlink 1 0
    have hmax : max 0 (1 - 2 * y 0) = 0 := max_eq_left (by linarith)
    simp [Params.linkRate, paramsC, fbrC, fcrC, awareness, hmax] at h
    linarith
  -- and community `1` cannot be infected: its equation reads `-y 1 (1 + y 1) / 2 = 0`
  have hz11 : z 1 1 = 1 := by
    have h := hlink 1 1
    simp [Params.linkRate, paramsC, fbrC, fcrC] at h
    linarith
  have h1 := hprev 1
  simp [Params.prevalenceRate, paramsC, βC, Fin.sum_univ_two, hz10, hz11] at h1
  nlinarith [hpos 1]

/-- `y = (9/10, 0)`, with `z_10 = 0` and the other link densities `1`, is an equilibrium of
`paramsC`. -/
example : paramsC.IsEquilibrium ![9 / 10, 0] (fun i j => if i = 1 ∧ j = 0 then 0 else 1) := by
  refine ⟨⟨fun i => ?_, fun i j => ?_⟩, fun i => ?_, fun i j => ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Params.prevalenceRate, paramsC, βC, Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j <;>
      norm_num [Params.linkRate, paramsC, fbrC, fcrC, awareness, Fin.sum_univ_two]

/-- `paramsC` contradicts the source's Conjecture 6 as stated (an equilibrium with every prevalence
positive whenever `R₀ > 1`): its row sums exceed `1`, so `R₀ > 1`, and no equilibrium has both
prevalences positive. -/
example : 1 < paramsC.R0 ∧
    ¬ ∃ (y : Fin 2 → ℝ) (z : Fin 2 → Fin 2 → ℝ), paramsC.IsEquilibrium y z ∧ ∀ i, 0 < y i :=
  ⟨paramsC.one_lt_R0_of_sum (Or.inl one_lt_paramsC_rowSum), paramsC_no_endemic⟩

end DomainsTest.Biology.Epidemiology.MultigroupAdaptiveSIS
