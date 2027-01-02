/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Concentration.HoeffdingPartlyDependent
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.HoeffdingPartlyDependent

namespace MathlibExtTest.Probability.Concentration.HoeffdingPartlyDependent

/-! ## Independent variables: one group per variable gives the Hoeffding inequality -/

-- With groups of one variable each ($m = 1$) the third theorem is the Hoeffding inequality for
-- averages of independent variables with values in $[a, b]$.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n : ℕ} {Z : Fin n → Ω → ℝ}
    (h_indep : iIndepFun Z μ) (hmeas : ∀ i, AEMeasurable (Z i) μ) {a b : ℝ}
    (hZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (1 / n : ℝ) * ∑ i, Z i ω - (1 / n : ℝ) * ∑ i, μ[Z i]} ≤
      exp (-2 * n * t ^ 2 / (b - a) ^ 2) := by
  have h := (measureReal_avg_sub_ge_le_of_groups (m := 1) hmeas hZ id
    (fun γ ↦ by simp [Finset.filter_eq'])
    (fun S _ ↦ h_indep.precomp Subtype.val_injective) ht).1
  simpa using h

/-! ## Two copies of each of two independent fair coins -/

-- Two independent fair coins.
noncomputable def coins : Measure (Fin 2 → Bool) := Measure.pi fun _ ↦ uniformOn Set.univ

-- The value $0$ or $1$ of coin $k$.
noncomputable def coin (k : Fin 2) (ω : Fin 2 → Bool) : ℝ := if ω k then 1 else 0

-- Variables $0, 1$ repeat the first coin and variables $2, 3$ the second one.
def grp : Fin 4 → Fin 2 := ![0, 0, 1, 1]

theorem coin_iIndepFun : iIndepFun coin coins :=
  iIndepFun_pi (X := fun _ (b : Bool) ↦ if b = true then (1 : ℝ) else 0)
    fun _ ↦ Measurable.of_discrete.aemeasurable

theorem coin_measurable (k : Fin 2) : Measurable (coin k) :=
  (Measurable.of_discrete (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp
    (measurable_pi_apply k)

theorem uniform_bool (x : Bool) : (uniformOn (Set.univ : Set Bool)).real {x} = 1 / 2 := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div]
  simp

theorem integral_coin (k : Fin 2) : ∫ ω, coin k ω ∂coins = 1 / 2 := by
  have hmap : coins.map (fun ω ↦ ω k) = uniformOn Set.univ :=
    (measurePreserving_eval (fun _ ↦ uniformOn (Set.univ : Set Bool)) k).map_eq
  have h := integral_map (μ := coins) (measurable_pi_apply k).aemeasurable
    (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)
    Measurable.of_discrete.aestronglyMeasurable
  rw [hmap] at h
  change ∫ ω, (fun b : Bool ↦ if b = true then (1 : ℝ) else 0) (ω k) ∂coins = 1 / 2
  rw [← h, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, Fintype.sum_bool, uniform_bool]
  norm_num

-- The exact upper tail of the average at $t = 1/2$ is $1/4$: both coins must show $1$.
theorem tail_exact :
    coins.real {ω | (1 / 2 : ℝ) ≤ (1 / (4 : ℕ) : ℝ) * ∑ i, coin (grp i) ω -
      (1 / (4 : ℕ) : ℝ) * ∑ i, coins[coin (grp i)]} = 1 / 4 := by
  have hset : {ω | (1 / 2 : ℝ) ≤ (1 / (4 : ℕ) : ℝ) * ∑ i, coin (grp i) ω -
      (1 / (4 : ℕ) : ℝ) * ∑ i, coins[coin (grp i)]} = Set.univ.pi fun _ ↦ {true} := by
    ext ω
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, grp, integral_coin, Set.mem_ofPred_eq,
      Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, forall_const, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, coin]
    rcases Bool.eq_false_or_eq_true (ω 0) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (ω 1) with h1 | h1 <;> simp [h0, h1] <;> norm_num
  rw [hset, measureReal_def, coins, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, uniform_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num

-- The bound of the third theorem with $n = 4$, $m = 2$: $\exp(-1) \ge 1/4$.
theorem tail_bound :
    coins.real {ω | (1 / 2 : ℝ) ≤ (1 / (4 : ℕ) : ℝ) * ∑ i, coin (grp i) ω -
      (1 / (4 : ℕ) : ℝ) * ∑ i, coins[coin (grp i)]} ≤
      exp (-2 * (((4 : ℕ) : ℝ) / (2 : ℕ)) * (1 / 2) ^ 2 / (1 - 0) ^ 2) := by
  refine (measureReal_avg_sub_ge_le_of_groups (X := fun i ↦ coin (grp i))
    (fun i ↦ (coin_measurable _).aemeasurable) (a := 0) (b := 1)
    (fun i ↦ ae_of_all _ fun ω ↦ ?_) grp (fun γ ↦ ?_) (fun S hS ↦ ?_) (by norm_num)).1
  · simp only [coin]
    split_ifs <;> norm_num
  · fin_cases γ <;> decide
  · exact coin_iIndepFun.precomp (g := fun i : S ↦ grp i) fun x y h ↦ Subtype.ext (hS x.2 y.2 h)

-- The factor $m$ cannot be dropped: the bound for $4$ independent variables, $\exp(-2)$, is
-- smaller than the exact tail $1/4$.
example : exp (-2 * (4 : ℕ) * (1 / 2 : ℝ) ^ 2 / (1 - 0) ^ 2) < 1 / 4 := by
  have h1 : 2 < exp 1 := by linarith [add_one_lt_exp (one_ne_zero (α := ℝ))]
  have h2 : exp (-2 * (4 : ℕ) * (1 / 2 : ℝ) ^ 2 / (1 - 0) ^ 2) = (exp 1 ^ 2)⁻¹ := by
    rw [← exp_nat_mul, ← exp_neg]
    norm_num
  rw [h2, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith

example : (1 / 4 : ℝ) ≤ exp (-2 * (((4 : ℕ) : ℝ) / (2 : ℕ)) * (1 / 2) ^ 2 / (1 - 0) ^ 2) :=
  tail_exact ▸ tail_bound

/-! ## One group of all the variables -/

-- With $m = n \ge 1$ no independence is needed and the bound is that of one variable,
-- $\exp(-2t^2/(b - a)^2)$.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (hn : n ≠ 0) {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) {a b : ℝ}
    (hab : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (1 / n : ℝ) * ∑ i, X i ω - (1 / n : ℝ) * ∑ i, μ[X i]} ≤
      exp (-2 * t ^ 2 / (b - a) ^ 2) := by
  have h := (measureReal_avg_sub_ge_le_of_groups (m := n) hX hab (fun _ ↦ ()) (fun _ ↦ ?_)
    (fun S hS ↦ ?_) ht).1
  · rwa [div_self (by exact_mod_cast hn), mul_one] at h
  · simp
  · have : Subsingleton S := ⟨fun x y ↦ Subtype.ext (hS x.2 y.2 rfl)⟩
    exact iIndepFun.of_subsingleton

/-! ## Windows of length two -/

-- Independent fair coins $\xi_0, \xi_1, \dots$.
noncomputable def coinSeq : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ uniformOn Set.univ

-- $X_i = \xi_i \xi_{i+1}$ as a number $0$ or $1$; the bound is $\exp(-n t^2)$.
example (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    coinSeq.real {ω | t ≤ (1 / n : ℝ) * ∑ i : Fin n,
        (fun z : Fin 2 → Bool ↦ if z 0 && z 1 then (1 : ℝ) else 0) (fun k ↦ ω (i + k)) -
        (1 / n : ℝ) * ∑ i : Fin n, coinSeq[fun ω ↦
          (fun z : Fin 2 → Bool ↦ if z 0 && z 1 then (1 : ℝ) else 0) (fun k ↦ ω (i + k))]} ≤
      exp (-n * t ^ 2) := by
  unfold coinSeq
  have h := (measureReal_avg_sub_ge_le_of_windows (ξ := fun k (ω : ℕ → Bool) ↦ ω k) (n := n)
    (m := 2) (fun k ↦ measurable_pi_apply k)
    (iIndepFun_infinitePi (P := fun _ ↦ uniformOn (Set.univ : Set Bool)) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id)
    (f := fun _ z ↦ if z 0 && z 1 then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
    (a := 0) (b := 1) (fun i ↦ ae_of_all _ fun ω ↦ ?_) ht).1
  · refine h.trans_eq (congrArg exp ?_)
    push_cast
    ring
  · simp only
    split_ifs <;> norm_num

/-! ## A cycle of five variables: total weight $5/2$ -/

-- The families $\{j, j + 2\}$ with weight $1/2$ cover every vertex of the cycle with weight one.
theorem cycle_cover (i : Fin 5) :
    ∑ j with i ∈ ({j, j + 2} : Finset (Fin 5)), (1 / 2 : ℝ) = 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_five]
  fin_cases i <;> simp (config := { decide := true }) <;> norm_num

-- When $X_j$ and $X_{j+2}$ are independent for every $j$ (a hypothesis here), the first
-- theorem gives $W = 5/2$.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin 5 → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) {a b : Fin 5 → ℝ}
    (hab : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (hind : ∀ j : Fin 5, iIndepFun (fun i : ({j, j + 2} : Finset (Fin 5)) ↦ X i) μ) {t : ℝ}
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, (X i ω - μ[X i])} ≤
      exp (-2 * t ^ 2 / (5 / 2 * ∑ i, (b i - a i) ^ 2)) := by
  have h := (measureReal_sum_sub_ge_le_of_cover hX hab (fun j ↦ {j, j + 2})
    (w := fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) cycle_cover hind ht).1
  convert h using 4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ## Colourings -/

-- The graph without edges and one color: independent variables with ranges $[a_i, b_i]$ and
-- $W = 1$.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ) {a b : Fin n → ℝ}
    (hab : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, (X i ω - μ[X i])} ≤ exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  have h := (measureReal_sum_sub_ge_le_of_coloring hX hab (⊥ : SimpleGraph (Fin n))
    (SimpleGraph.Coloring.mk (fun _ ↦ ()) (by simp))
    (fun S _ ↦ h_indep.precomp Subtype.val_injective) ht).1
  simpa using h

-- The complete graph and one color per vertex: no independence at all, and $W = n$.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) {a b : Fin n → ℝ}
    (hab : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, (X i ω - μ[X i])} ≤
      exp (-2 * t ^ 2 / (n * ∑ i, (b i - a i) ^ 2)) := by
  have h := (measureReal_sum_sub_ge_le_of_coloring hX hab (⊤ : SimpleGraph (Fin n))
    (SimpleGraph.Coloring.mk id fun h ↦ h) (fun S hS ↦ ?_) ht).1
  · simpa using h
  · have : Subsingleton S := ⟨fun x y ↦ Subtype.ext (by
      by_contra hxy
      exact hS x.2 y.2 hxy hxy)⟩
    exact iIndepFun.of_subsingleton

/-! ## Degenerate cases -/

-- No variable: the one-sided bound of the third theorem is $1$.
example (m : ℕ) (a b t : ℝ) : exp (-2 * (((0 : ℕ) : ℝ) / m) * t ^ 2 / (b - a) ^ 2) = 1 := by
  simp

-- Constant variables ($a_i = b_i$): the one-sided bound of the first theorem is $1$.
example (W t : ℝ) : exp (-2 * t ^ 2 / (W * ∑ _i : Fin 3, ((1 : ℝ) - 1) ^ 2)) = 1 := by
  simp

end MathlibExtTest.Probability.Concentration.HoeffdingPartlyDependent
