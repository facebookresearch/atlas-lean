/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LevyEquivalence
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! # Independent, noncommuting permutation increments -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace MathlibExtTest.Probability.LevyEquivalence

private abbrev G := Equiv.Perm (Fin 3)
-- Unequal permutations are distance two if they agree at 1, and distance one otherwise.
-- Left composition preserves agreement at 1; right composition need not.
private instance : MetricSpace G where
  dist x y := if x = y then 0 else if x 1 = y 1 then 2 else 1
  dist_self x := by simp
  dist_comm x y := by simp only [eq_comm]
  dist_triangle x y z := by
    by_cases h : x = y
    · subst y; simp
    by_cases h' : y = z
    · subst z; simp
    simp only [ite_eq_right h, ite_eq_right h']; split_ifs <;> norm_num
  eq_of_dist_eq_zero := by intro x y h; split_ifs at h <;> simp_all
private instance : MeasurableSpace G := borel G
private instance : BorelSpace G := ⟨rfl⟩
private instance : ContinuousMul G := ⟨continuous_of_discreteTopology⟩
private lemma iso (x : G) : Isometry (x * ·) := Isometry.of_dist_eq fun a b ↦ by
  change (if x * a = x * b then (0 : ℝ) else if (x * a) 1 = (x * b) 1 then 2 else 1) = _
  simp only [mul_right_inj, Equiv.Perm.mul_apply, EmbeddingLike.apply_eq_iff_eq]; rfl
private abbrev a : G := Equiv.swap 0 1
private abbrev b : G := Equiv.swap 1 2
-- Right multiplication by (0 1) changes the distance between id and (0 2) from two to one.
example : dist (1 : G) (Equiv.swap 0 2) = 2 ∧ dist (1 * a) ((Equiv.swap 0 2) * a) = 1 := by
  change (if (1 : G) = Equiv.swap 0 2 then (0 : ℝ) else if _ then 2 else 1) = 2 ∧ _
  norm_num [dist, a, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
    show (1 : G) ≠ Equiv.swap 0 2 by decide]

private lemma ab_ne : a * b ≠ (1 : G) := by decide
private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev coin := bernoulliMeasure true false half
private noncomputable abbrev P := Measure.infinitePi (fun _ : ℕ ↦ coin)
private def step (i : ℕ) (flag : Bool) : G :=
  if i = 0 then a else if i = 1 then b
  else if i = 2 then (if flag then (a * b)⁻¹ else 1) else (if flag then a else b)
private abbrev X (i : ℕ) (ω : ℕ → Bool) := step i (ω i)
private abbrev T (n : ℕ) (ω : ℕ → Bool) := (List.ofFn fun i : Fin n ↦ X i.val ω).prod
private lemma meas (i : ℕ) : Measurable (X i) :=
  (measurable_of_countable (step i)).comp (measurable_pi_apply i)
private lemma indep : iIndepFun X P :=
  iIndepFun_infinitePi (fun i ↦ measurable_of_countable (step i))
private lemma mul_step (k : ℕ) (ω : ℕ → Bool) : T (k + 1) ω = T k ω * X k ω := by
  dsimp only [T]; rw [List.ofFn_succ']; simp [List.concat_eq_append]
private lemma at_two (ω : ℕ → Bool) : T 2 ω = a * b := by simp [T, List.ofFn_succ, X, step]
private lemma at_three (ω : ℕ → Bool) : T 3 ω = if ω 2 then 1 else a * b := by
  rw [mul_step 2, at_two]
  cases h : ω 2 <;> simp only [X, step, h, ite_true, ite_false, Bool.false_eq_true,
    show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, mul_one, mul_inv_cancel]
private lemma mass : P.real {ω : ℕ → Bool | ω 2 = false} = 1 / 2 := by
  have hl := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ coin) 2).hasLaw
  have he := hl.measureReal_eq (p := (· = false)) (measurableSet_singleton _)
  change P.real {ω : ℕ → Bool | ω 2 = false} = coin.real {false} at he
  rw [he, measureReal_def, bernoulliMeasure_apply_of_notMem_of_mem half
    (measurableSet_singleton _) (by simp) (by simp)]
  norm_num [half, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

-- The first two transpositions do not commute. The third factor either undoes their
-- ordered product or leaves it unchanged, so the maximal-inequality factor 1/2 is sharp.
example : a * b ≠ b * a ∧ P.real {ω | ∃ k ∈ Finset.Icc 2 3, 1 ≤ dist (T k ω) 1} * (1 / 2) =
    P.real {ω | 1 ≤ dist (T 3 ω) 1} := by
  refine ⟨by decide, le_antisymm ?_ ?_⟩
  · have hs (k) (hk : k ∈ Finset.Icc 2 3) : 1 / 2 ≤ P.real {ω | dist (T k ω) (T 3 ω) ≤ 0} := by
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.1 hk; interval_cases k
      · apply le_trans mass.ge; apply measureReal_mono (μ := P) _ (measure_ne_top _ _); intro ω hω
        change ω 2 = false at hω; simp [at_two, at_three, hω]
      · norm_num
    exact (ottaviani_skorohod_products X meas indep iso 2 3 1 1 0 (1 / 2) hs).2.trans_eq
      (by simp only [sub_zero])
  · have he : {ω | 1 ≤ dist (T 3 ω) 1} = {ω : ℕ → Bool | ω 2 = false} := by
      ext ω; rw [Set.mem_ofPred_eq, at_three]; cases h : ω 2 <;> simp [h, ab_ne, dist, show a 2 ≠ 1 by decide]
    have hm : {ω | ∃ k ∈ Finset.Icc 2 3, 1 ≤ dist (T k ω) 1} = Set.univ := by
      apply Set.eq_univ_of_forall; intro ω
      exact ⟨2, by decide, by simp [at_two, dist, ab_ne, show a 2 ≠ 1 by decide]⟩
    rw [he, mass, hm, probReal_univ, one_mul]

-- Every later increment moves the product distance one. Thus no random variable,
-- including a data-dependent one, is a limit in probability.
example : (∀ Y : (ℕ → Bool) → G, ¬TendstoInMeasure P T atTop Y) ∧
    P {ω | ∃ y : G, Tendsto (fun n ↦ T n ω) atTop (𝓝 y)} = 0 := by
  have hx (ω : ℕ → Bool) (k : ℕ) (hk : 3 ≤ k) : dist (T k ω) (T (k + 1) ω) = 1 := by
    rw [mul_step]; have h := (iso (T k ω)).dist_eq 1 (X k ω); rw [mul_one] at h
    rw [h]; have hne : (1 : G) ≠ X k ω := by
      change (1 : G) ≠ step k (ω k)
      cases h : ω k <;> simp [step, show k ≠ 0 by omega,
        show k ≠ 1 by omega, show k ≠ 2 by omega] <;> decide
    have hmove : X k ω 1 ≠ 1 := by
      change step k (ω k) 1 ≠ 1
      cases h : ω k <;> simp [step, a, b, show k ≠ 0 by omega, show k ≠ 1 by omega,
        show k ≠ 2 by omega]
    simp [dist, hne, Ne.symm hmove]
  have hf (ω : ℕ → Bool) {y : G} (h : Tendsto (fun n ↦ T n ω) atTop (𝓝 y)) : False := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h.cauchySeq 1 zero_lt_one
    have hh := hN (N + 3) (by omega) (N + 3 + 1) (by omega)
    rw [hx _ _ (by omega)] at hh; exact hh.false
  have hno (Y : (ℕ → Bool) → G) (h : TendstoInMeasure P T atTop Y) : False := by
    obtain ⟨ω, hω⟩ := ((levy_independent_product_equivalence X meas indep iso Y).1 h).exists
    exact hf ω hω
  refine ⟨hno, ?_⟩
  rcases levy_independent_product_dichotomy X meas indep iso with ⟨_, Y, _, hY, _⟩ | ⟨hzero, _⟩
  · exact (hno Y hY).elim
  · exact hzero

section Harmonic
private def sign (b : Bool) : ℝ := if b then 1 else - 1
private abbrev W (k : ℕ) (ω : ℕ → Bool) := sign (ω k) / ((k : ℝ) + 1)
private abbrev A (n : ℕ) (ω : ℕ → Bool) := ∑ i ∈ Finset.range n, W i ω
private lemma interval_sq {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    ∑ k ∈ Finset.Ico i j, (1 / ((k : ℝ) + 1)) ^ 2 ≤ 1 / (i : ℝ) := by
  calc _ ≤ ∑ k ∈ Finset.Ico i j, (1 / (k : ℝ) - 1 / (k + 1)) := by
         apply Finset.sum_le_sum; intro k hk
         have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hi.trans_le (Finset.mem_Ico.1 hk).1
         field_simp; nlinarith
       _ = 1 / (i : ℝ) - 1 / j := by
         have h := Finset.sum_Ico_sub (fun k : ℕ ↦ 1 / (k : ℝ)) hij
         rw [← neg_sub, ← h, ← Finset.sum_neg_distrib]
         apply Finset.sum_congr rfl; intro k _; push_cast; ring
       _ ≤ _ := sub_le_self _ (by positivity)

-- Independent fair signs divided by k+1: all paths have divergent absolute sum, but
-- late block variances vanish. The dichotomy yields a measurable limit on this same space.
example : ∃ Y : (ℕ → Bool) → ℝ, Measurable Y ∧ TendstoInMeasure P A atTop Y ∧
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (𝓝 (Y ω)) := by
  let V (k : ℕ) (ω : ℕ → Bool) := Multiplicative.ofAdd (W k ω)
  have hm (k : ℕ) : Measurable (W k) :=
    (measurable_of_countable (fun b ↦ sign b / ((k : ℝ) + 1))).comp (measurable_pi_apply k)
  have hind : iIndepFun W P := iIndepFun_infinitePi
    (X := fun (k : ℕ) b ↦ sign b / ((k : ℝ) + 1)) (fun _ ↦ measurable_of_countable _)
  have hprod (n : ℕ) (ω : ℕ → Bool) : (List.ofFn fun i : Fin n ↦ V i.val ω).prod =
      Multiplicative.ofAdd (A n ω) := by
    rw [List.prod_ofFn, ← ofAdd_sum, Fin.sum_univ_eq_sum_range (fun k ↦ W k ω)]
  have h₂ (k : ℕ) : MemLp (W k) 2 P := MemLp.of_bound (hm k).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      change |sign (ω k) / ((k : ℝ) + 1)| ≤ 1
      cases ω k <;> simp [sign, abs_div,
        abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)] <;>
        exact inv_le_one_of_one_le₀ (by linarith))
  have hmean (k : ℕ) : ∫ ω, W k ω ∂P = 0 := by
    have hl := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ coin) k).hasLaw.integral_comp
      (f := fun b ↦ sign b / ((k : ℝ) + 1)) (measurable_of_countable _).aestronglyMeasurable
    change (∫ ω, W k ω ∂P) = _ at hl; rw [hl, integral_bernoulliMeasure]
    simp [sign, smul_eq_mul]; ring
  have hvar (k : ℕ) : Var[W k; P] = (1 / ((k : ℝ) + 1)) ^ 2 := by
    rw [variance_eq_sub (h₂ k), hmean]
    have hpow : W k ^ 2 = fun _ ↦ (1 / ((k : ℝ) + 1)) ^ 2 := by
      funext ω; change (sign (ω k) / _) ^ 2 = _
      cases ω k <;> simp [sign, div_pow]
    rw [hpow]; simp
  have bound (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) (ε : ℝ) (hε : 0 < ε) :
      P.real {ω | ε ≤ dist (A i ω) (A j ω)} ≤ (1 / i) / ε ^ 2 := by
    let f (ω : ℕ → Bool) := ∑ k ∈ Finset.Ico i j, W k ω
    have hI := memLp_finsetSum (Finset.Ico i j) (fun k _ ↦ h₂ k)
    have h₀ : (∫ ω, f ω ∂P) = 0 := by
      dsimp only [f]; rw [integral_finsetSum _ fun k _ ↦ (h₂ k).integrable (by simp)]
      simp [hmean]
    have hv : variance f P ≤ 1 / i := by
      have he : f = ∑ k ∈ Finset.Ico i j, W k := by funext ω; simp [f, Finset.sum_apply]
      rw [he, IndepFun.variance_sum (fun k _ ↦ h₂ k) (fun _ _ _ _ h ↦ hind.indepFun h)]
      simpa only [hvar] using interval_sq hi hij
    have hb := meas_ge_le_variance_div_sq hI hε
    change P {ω | ε ≤ |f ω - (∫ ω', f ω' ∂P)|} ≤ ENNReal.ofReal (variance f P / ε ^ 2) at hb
    rw [h₀] at hb; have he (ω) : f ω = A j ω - A i ω := Finset.sum_Ico_eq_sub (fun k ↦ W k ω) hij
    simp only [sub_zero, he] at hb
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg ε))] at hreal
    change P.real {ω | ε ≤ |A j ω - A i ω|} ≤ _ at hreal
    simp_rw [Real.dist_eq, abs_sub_comm (A i _)]
    exact hreal.trans (div_le_div_of_nonneg_right hv (sq_nonneg _))
  have h := levy_independent_product_dichotomy V (fun n ↦ measurable_ofAdd.comp (hm n))
    (hind.comp (fun _ ↦ Multiplicative.ofAdd) (fun _ ↦ measurable_ofAdd)) isometry_mul_left
  rcases h with ⟨_, Y, hmY, hp, ha⟩ | ⟨_, ε, hε, η, hη, hbad⟩
  · simp only [hprod] at hp ha; exact ⟨fun ω ↦ (Y ω).toAdd, measurable_toAdd.comp hmY, hp, ha⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (η * ε ^ 2))
    obtain ⟨i, hi, j, hj, hlarge⟩ := hbad (N + 1); simp only [hprod] at hlarge
    change η ≤ P.real {ω | ε ≤ dist (A i ω) (A j ω)} at hlarge
    have small (k : ℕ) (hk : N + 1 ≤ k) : (1 / (k : ℝ)) / ε ^ 2 < η := by
      have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hh := (div_lt_iff₀ (mul_pos hη (sq_pos_of_pos hε))).1 hN
      rw [div_div, div_lt_iff₀ (mul_pos hk₀ (sq_pos_of_pos hε))]
      nlinarith [mul_le_mul_of_nonneg_right
        (show (N : ℝ) ≤ k by exact_mod_cast (show N ≤ k by omega))
        (mul_pos hη (sq_pos_of_pos hε)).le]
    rcases le_total i j with hij | hji
    · exact ((bound i j (by omega) hij ε hε).trans_lt (small i hi)).not_ge hlarge |>.elim
    · simp_rw [dist_comm (A i _)] at hlarge
      exact ((bound j i (by omega) hji ε hε).trans_lt (small j hj)).not_ge hlarge |>.elim
end Harmonic

end MathlibExtTest.Probability.LevyEquivalence
