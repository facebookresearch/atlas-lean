/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Causality.GeneralizedOaxacaBlinder
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Fin.VecNotation

import MathlibExt.Probability.Sampling.SimpleRandomSampling
import MathlibExt.Probability.Distributions.BinomialMoments
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Oaxaca–Blinder estimation under complete randomization

Calibration turns the imputation estimator into a contrast of population prediction means.
For a calibrated assignment of the prescribed size that leaves both arms nonempty, take the
estimate, subtract the average treatment effect and the centred reference residual contrast, and
multiply the result by `√N`. This equals, for the treated arm, the error process at the reference
prediction minus that at the fitted one, less the same difference for the control arm.
For the Gaussian limit, couple samples of different sizes by one permutation. Mixing over a
binomial sample size gives a product of characteristic functions; the finite-population
variance identity controls the cost of returning to the prescribed sample size.

## References

* [K. Guo and G. Basse, *The generalized Oaxaca–Blinder estimator*
  (§§3.1–3.2, Theorems 2–3 and Corollary 1)][guoBasse2023].
* [P. L. Cohen and C. B. Fogarty, *No-harm calibration for generalized Oaxaca–Blinder estimators*
  (§2, equation (1) and Assumptions 1–5)][cohenFogarty2024].
-/

namespace WantedExt.Biology.GeneralizedOaxacaBlinderWanted

@[expose] public section

open MathlibExt.Probability.Causality MathlibExt.Probability.Causality.GeneralizedOaxacaBlinder
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

local instance assignmentSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := ⊤

/-- **Prediction unbiasedness.** For both arms `z`,
`∑_{i ∈ arm S z} μ z (x i) = ∑_{i ∈ arm S z} y z i`: an arm-wise calibration identity, not an
expectation. -/
def predictionUnbiased {N k : ℕ} (y : Fin 2 → Fin N → ℝ)
    (x : Fin N → Fin k → ℝ) (μ : Fin 2 → (Fin k → ℝ) → ℝ)
    (S : Finset (Fin N)) : Prop :=
  ∀ z, (∑ i ∈ arm S z, μ z (x i)) = ∑ i ∈ arm S z, y z i

/-- **Vanishing in probability under complete randomization.** For every `ε > 0`, the
probability under complete randomization with `n₁ ≤ N` treated units that `|R_n| > ε` tends to `0`.
For `n₁ > N` there is no such randomization, and `randExp` has the value `0` there. -/
def vanishes (N n₁ : ℕ → ℕ) (R : (n : ℕ) → Finset (Fin (N n)) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun n => randExp (n₁ n) (fun S => if ε < |R n S| then (1 : ℝ) else 0))
    atTop (𝓝 0)

end

open MathlibExt.Probability.Causality MathlibExt.Probability.Causality.GeneralizedOaxacaBlinder
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology BigOperators

variable {N k : ℕ} {y : Fin 2 → Fin N → ℝ} {x : Fin N → Fin k → ℝ}
  {μ : Fin 2 → (Fin k → ℝ) → ℝ} {S : Finset (Fin N)}

private lemma ate_eq (f g : Fin N → ℝ) : ate f g = popMean g - popMean f := by
  simp [ate, popMean, sum_sub_distrib, sub_div]

-- Calibration lets us replace the observed entries in an imputed arm total.
private lemma standardized (hc : predictionUnbiased y x μ S) :
    generalizedOaxacaBlinder y x μ S = ate (fun i => μ 0 (x i)) (fun i => μ 1 (x i)) := by
  have h (z : Fin 2) : popMean (imputedOutcome y x μ S z) = popMean (fun i => μ z (x i)) := by
    unfold popMean
    congr 1
    let A := arm S z
    rw [← sum_add_sum_compl A, ← sum_add_sum_compl A (fun i => μ z (x i))]
    congr 1
    · exact (sum_congr rfl fun i hi => ite_eq_left (show i ∈ arm S z from hi)).trans (hc z).symm
    · exact sum_congr rfl fun i hi => ite_eq_right (show i ∉ arm S z from mem_compl.mp hi)
  rw [generalizedOaxacaBlinder, ate_eq, h, h, ate_eq]

private lemma popMean_const (hN : 0 < N) (c : ℝ) : popMean (fun _ : Fin N => c) = c := by
  simp [popMean, Nat.ne_of_gt hN]

private lemma constantFit (y : Fin 2 → Fin N → ℝ) (x : Fin N → Fin k → ℝ)
    (hS : S.Nonempty) (hC : Sᶜ.Nonempty) :
    generalizedOaxacaBlinder y x (fun z _ => sampleMean (y z) (arm S z)) S =
      diffInMeans (y 0) (y 1) S := by
  have hA (z : Fin 2) : (arm S z).Nonempty := by unfold arm; split <;> assumption
  have hN : 0 < N := (hS.choose).isLt |> Nat.zero_lt_of_lt
  rw [standardized, ate_eq, popMean_const hN, popMean_const hN]
  · simp [diffInMeans, arm]
  · intro z
    simp [sampleMean]
    field_simp [card_ne_zero.mpr (hA z)]

private lemma affineFit (α : Fin 2 → ℝ) (β : Fin 2 → Fin k → ℝ) (hN : 0 < N)
    (hc : predictionUnbiased y x (centeredAffine x α β) S) :
    generalizedOaxacaBlinder y x (centeredAffine x α β) S = α 1 - α 0 := by
  have h (z : Fin 2) : popMean (fun i => centeredAffine x α β z (x i)) = α z := by
    simp only [popMean, centeredAffine, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [sum_comm (f := fun i j => β z j * (x i j - (∑ i, x i j) / N))]
    have hcN (a : ℝ) : (N : ℝ) * (a / N) = a := by field_simp [hN.ne']
    simp [← mul_sum, sum_sub_distrib, hcN, hN.ne']
  rw [standardized hc, ate_eq, h, h]

-- On the support of complete randomization, the empirical process is a scaled mean difference.
private lemma process_eq {m : ℕ} (hs : S.card = m) (hm : 0 < m) (hmN : m < N)
    (z : Fin 2) (f : Fin N → ℝ) :
    errorProcess m S z f = Real.sqrt N * (sampleMean f (arm S z) - popMean f) := by
  have hN : 0 < N := hm.trans hmN
  have ha : allocation N m z = ((arm S z).card : ℝ) / N := by
    simp [allocation, arm, apply_ite Finset.card, card_compl, hs]
  have hc : 0 < (arm S z).card := by
    simp only [arm, apply_ite Finset.card, hs, card_compl, Fintype.card_fin]
    split <;> omega
  have hsum : (∑ i, f i * ((if i ∈ arm S z then 1 else 0) / allocation N m z - 1)) =
      (∑ i ∈ arm S z, f i) / allocation N m z - ∑ i, f i := by
    simp_rw [mul_sub, mul_one, ← mul_div_assoc, mul_ite, mul_one, mul_zero]
    rw [sum_sub_distrib, ← sum_div, sum_ite_mem, univ_inter]
  rw [errorProcess, hsum, ha, sampleMean, popMean, Fintype.card_fin]
  have ht : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  rw [div_eq_iff ht.ne', mul_right_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg N)]
  field_simp [hN.ne', hc.ne']

-- Subtract the reference residual contrast before taking the randomization limit.
private lemma expansion_eq {m : ℕ} (hs : S.card = m) (hm : 0 < m) (hmN : m < N)
    (hc : predictionUnbiased y x μ S) (d : Fin 2 → (Fin k → ℝ) → ℝ) :
    let r := fun z i => y z i - d z (x i)
    Real.sqrt N * (generalizedOaxacaBlinder y x μ S - ate (y 0) (y 1) -
      ((sampleMean (r 1) S - popMean (r 1)) - (sampleMean (r 0) Sᶜ - popMean (r 0)))) =
      (errorProcess m S 1 (fun i => d 1 (x i)) - errorProcess m S 1 (fun i => μ 1 (x i))) -
      (errorProcess m S 0 (fun i => d 0 (x i)) - errorProcess m S 0 (fun i => μ 0 (x i))) := by
  dsimp only
  have h (z : Fin 2) : sampleMean (fun i => μ z (x i)) (arm S z) =
      sampleMean (y z) (arm S z) := by simp only [sampleMean, hc z]
  simp_rw [process_eq hs hm hmN, h, standardized hc, ate_eq]
  simp [arm, sampleMean, popMean, sum_sub_distrib, sub_div]
  ring

private lemma rand_mono {m : ℕ} {f g : Finset (Fin N) → ℝ}
    (h : ∀ S, S.card = m → f S ≤ g S) : randExp m f ≤ randExp m g :=
  div_le_div_of_nonneg_right (sum_le_sum fun s hs => h s (mem_powersetCard_univ.mp hs))
    (Nat.cast_nonneg _)

private lemma rand_nonneg (m : ℕ) {f : Finset (Fin N) → ℝ} (h : ∀ S, 0 ≤ f S) :
    0 ≤ randExp m f := div_nonneg (sum_nonneg fun S _ => h S) (Nat.cast_nonneg _)

private lemma vanishes_of_two {N m : ℕ → ℕ} {A B C : (n : ℕ) → Finset (Fin (N n)) → ℝ}
    (ha : vanishes N m A) (hb : vanishes N m B)
    (hc : ∀ n S, S.card = m n → |C n S| ≤ |A n S| + |B n S|) : vanishes N m C := by
  intro ε hε
  have hh := (ha (ε / 2) (half_pos hε)).add (hb (ε / 2) (half_pos hε))
  rw [add_zero] at hh
  apply squeeze_zero (fun n => rand_nonneg _ fun S => by split <;> norm_num) _ hh
  intro n
  simp only [randExp, ← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro S hS
  have := hc n S (mem_powersetCard_univ.mp hS)
  split_ifs <;> linarith

private lemma popVar_le_twice {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℝ) :
    popVar f ≤ 2 * popMean (fun i => (f i) ^ 2) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : (N : ℝ) * popMean f = ∑ i, f i := by
    simp only [popMean, Fintype.card_fin]
    field_simp [show N ≠ 0 by omega]
  have hd : ∑ i, (f i - popMean f) ^ 2 ≤ ∑ i, f i ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_mul, ← mul_sum, ← hm]
    nlinarith [mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)) (sq_nonneg (popMean f))]
  simp only [popVar, popMean, Fintype.card_fin] at hd ⊢
  apply (div_le_div_of_nonneg_right hd (by linarith : 0 ≤ (N : ℝ) - 1)).trans
  have hs : 0 ≤ ∑ i, f i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [mul_nonneg hs (sub_nonneg.mpr hNr)]

private lemma centered_diff_vanishes {N m : ℕ → ℕ} (r : (n : ℕ) → Fin 2 → Fin (N n) → ℝ)
    {p : Fin 2 → ℝ} (hm : ∀ n, 0 < m n ∧ m n < N n) (hp : ∀ z, 0 < p z)
    (ha : ∀ z, Tendsto (fun n => allocation (N n) (m n) z) atTop (𝓝 (p z)))
    (hr : ∀ z, Tendsto (fun n => popMean (fun i => r n z i ^ 2) / N n) atTop (𝓝 0)) :
    vanishes N m (fun n S => diffInMeans (r n 0) (r n 1) S - ate (r n 0) (r n 1)) := by
  let M := fun n z => popMean (fun i => r n z i ^ 2)
  let bound := fun n z => 2 * (M n z / N n) / allocation (N n) (m n) z
  have hb (z) : Tendsto (fun n => bound n z) atTop (𝓝 0) := by
    simpa [Pi.div_def, bound, M] using ((hr z).const_mul 2).div (ha z) (hp z).ne'
  intro ε hε
  have hlim := ((hb 1).add (hb 0)).div_const (ε ^ 2)
  simp only [add_zero, zero_div] at hlim
  apply squeeze_zero (fun n => rand_nonneg _ fun S => by split <;> norm_num) _ hlim
  intro n
  obtain ⟨hm0, hmN⟩ := hm n
  have hN : 2 ≤ N n := by omega
  have hNr : (0 : ℝ) < N n := by exact_mod_cast (show 0 < N n by omega)
  have hmR : (m n : ℝ) < N n := by exact_mod_cast hmN
  let D := fun S => diffInMeans (r n 0) (r n 1) S - ate (r n 0) (r n 1)
  calc randExp (m n) (fun S => if ε < |D S| then 1 else 0) ≤
      randExp (m n) (fun S => D S ^ 2 / ε ^ 2) := by
        apply rand_mono
        intro S _
        split_ifs with h
        · rw [le_div_iff₀ (sq_pos_of_pos hε), one_mul]
          simpa using (sq_le_sq' (by linarith : -|D S| ≤ ε) h.le)
        · positivity
    _ = randExp (m n) (fun S => D S ^ 2) / ε ^ 2 := by simp [randExp, ← sum_div, div_right_comm]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simp only [D, randExp_sq_diffInMeans_sub_ate (r n 0) (r n 1) hm0 (by simpa using hmN),
        Fintype.card_fin]
      have hv : 0 ≤ popVar (fun i => r n 1 i - r n 0 i) := by
        simp only [popVar, Fintype.card_fin]
        exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
          (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ N n by omega)))
      have h1 := div_le_div_of_nonneg_right (popVar_le_twice hN (r n 1))
        (Nat.cast_nonneg (m n) : (0 : ℝ) ≤ m n)
      have h0 := div_le_div_of_nonneg_right (popVar_le_twice hN (r n 0)) (sub_nonneg.mpr hmR.le)
      have heq (a b c : ℝ) (hc : c ≠ 0) : 2 * (a / c) / (b / c) = 2 * a / b := by
        rw [div_div_eq_mul_div, mul_assoc, div_mul_cancel₀ _ hc]
      simp [bound, allocation, Nat.cast_sub hmN.le, heq, hNr.ne', M]
      linarith [div_nonneg hv hNr.le]

private lemma vanishes_of_bound {N m : ℕ → ℕ} {A B : (n : ℕ) → Finset (Fin (N n)) → ℝ}
    (ha : vanishes N m A) (h : ∀ n S, S.card = m n → |B n S| ≤ |A n S|) : vanishes N m B := by
  intro ε hε
  apply squeeze_zero (fun n => rand_nonneg _ fun S => by split <;> norm_num) _ (ha ε hε)
  exact fun n => rand_mono fun S hS => by have := h n S hS; split_ifs <;> linarith

private lemma expansion_consistency (N m : ℕ → ℕ) (k : ℕ)
    (x : (n : ℕ) → Fin (N n) → Fin k → ℝ) (y : (n : ℕ) → Fin 2 → Fin (N n) → ℝ)
    (μ : (n : ℕ) → Finset (Fin (N n)) → Fin 2 → (Fin k → ℝ) → ℝ)
    (d : ℕ → Fin 2 → (Fin k → ℝ) → ℝ) (p : Fin 2 → ℝ)
    (hm : ∀ n, 0 < m n ∧ m n < N n) (hp : ∀ z, 0 < p z)
    (ha : ∀ z, Tendsto (fun n => allocation (N n) (m n) z) atTop (𝓝 (p z)))
    (hc : ∀ n S, S.card = m n → predictionUnbiased (y n) (x n) (μ n S) S)
    (he : ∀ z, vanishes N m (fun n S => errorProcess (m n) S z (fun i => d n z (x n i)) -
        errorProcess (m n) S z (fun i => μ n S z (x n i)))) :
    let r := fun n z i => y n z i - d n z (x n i)
    let e := fun n S => generalizedOaxacaBlinder (y n) (x n) (μ n S) S - ate (y n 0) (y n 1)
    let l := fun n S => diffInMeans (r n 0) (r n 1) S - ate (r n 0) (r n 1)
    vanishes N m (fun n S => Real.sqrt (N n) * (e n S - l n S)) ∧
      ((∀ z, Tendsto (fun n => popMean (fun i => r n z i ^ 2) / N n) atTop (𝓝 0)) →
        vanishes N m e) := by
  intro r e l
  have hl (n S) : l n S = (sampleMean (r n 1) S - popMean (r n 1)) -
      (sampleMean (r n 0) Sᶜ - popMean (r n 0)) := by
    dsimp only [l]
    rw [diffInMeans, ate_eq]
    ring
  have hexp : vanishes N m (fun n S => Real.sqrt (N n) * (e n S - l n S)) := by
    apply vanishes_of_two (he 1) (he 0)
    intro n S hS
    rw [hl, show e n S = _ from rfl, expansion_eq hS (hm n).1 (hm n).2 (hc n S hS) (d n)]
    exact abs_sub _ _
  refine ⟨hexp, fun hr => ?_⟩
  have h₀ : vanishes N m (fun n S => e n S - l n S) := by
    apply vanishes_of_bound hexp
    intro n S _
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply le_mul_of_one_le_left (abs_nonneg _)
    exact (Real.one_le_sqrt.mpr (by exact_mod_cast (hm n).1.le.trans_lt (hm n).2 : (1 : ℝ) ≤ N n))
  apply vanishes_of_two h₀ (centered_diff_vanishes r hm hp ha hr)
  intro n S _
  change |e n S| ≤ |e n S - l n S| + |l n S|
  simpa using abs_add_le (e n S - l n S) (l n S)

private lemma map_to {N : ℕ} (A B : Finset (Fin N)) (h : A.card = B.card) :
    ∃ e : Equiv.Perm (Fin N), A.map e.toEmbedding = B := by
  classical
  let u : A ≃ B := Fintype.equivOfCardEq (by simpa using h)
  let v : ((A : Set (Fin N))ᶜ : Set (Fin N)) ≃ ((B : Set (Fin N))ᶜ : Set (Fin N)) :=
    Fintype.equivOfCardEq (by simp [← coe_compl, h])
  let e := (Equiv.Set.sumCompl (A : Set (Fin N))).symm.trans
    ((u.sumCongr v).trans (Equiv.Set.sumCompl (B : Set (Fin N))))
  refine ⟨e, eq_of_subset_of_card_le (fun b hb => ?_) (by simpa using h.ge)⟩
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
  change e a ∈ B
  dsimp only [e, Equiv.trans_apply]
  rw [Equiv.Set.sumCompl_symm_apply_of_mem (show a ∈ (A : Set (Fin N)) from ha)]
  exact (u ⟨a, ha⟩).property

-- A uniform permutation sends a fixed subset uniformly over the subsets of the same size.
private lemma perm_mean {N : ℕ} {K : Type*} [AddCommMonoid K] [Module ℚ≥0 K]
    (A : Finset (Fin N)) (f : Finset (Fin N) → K) :
    (𝔼 e : Equiv.Perm (Fin N), f (A.map e.toEmbedding)) =
      𝔼 T ∈ (univ : Finset (Fin N)).powersetCard A.card, f T := by
  let U := (univ : Finset (Fin N)).powersetCard A.card
  have hu : U.Nonempty := ⟨A, mem_powersetCard_univ.mpr rfl⟩
  have h (T) (hT : T ∈ U) : (𝔼 e : Equiv.Perm (Fin N), f (A.map e.toEmbedding)) =
      𝔼 e : Equiv.Perm (Fin N), f (T.map e.toEmbedding) := by
    obtain ⟨v, rfl⟩ := map_to T A (mem_powersetCard_univ.mp hT)
    apply Fintype.expect_equiv (Equiv.mulRight v)
    intro e
    rw [Finset.map_map]
    rfl
  rw [← expect_const hu (𝔼 e : Equiv.Perm (Fin N), f (A.map e.toEmbedding))]
  change _ = 𝔼 T ∈ U, f T
  calc
    _ = 𝔼 T ∈ U, 𝔼 e : Equiv.Perm (Fin N), f (T.map e.toEmbedding) := expect_congr rfl h
    _ = 𝔼 e : Equiv.Perm (Fin N), 𝔼 T ∈ U, f (T.map e.toEmbedding) := expect_comm ..
    _ = _ := by
      rw [← Fintype.expect_const (ι := Equiv.Perm (Fin N)) (𝔼 T ∈ U, f T)]
      apply expect_congr rfl
      intro e _
      exact expect_equiv e.finsetCongr (fun _ => by simp [U]) (fun _ _ => rfl)

private lemma perm_sq_total {N : ℕ} (a : Fin N → ℝ) (ha : ∑ i, a i = 0) (A : Finset (Fin N)) :
    (𝔼 e : Equiv.Perm (Fin N), (∑ i ∈ A, a (e i)) ^ 2) ≤ A.card * popVar a := by
  by_cases hA : A = ∅
  · simp [hA]
  have hk := card_pos.mpr (nonempty_iff_ne_empty.mpr hA)
  have hN := A.card_le_univ
  have h := MathlibExt.Probability.Sampling.randExp_sq_sampleMean_sub_popMean a hk hN
  have hm : popMean a = 0 := by simp [popMean, ha]
  have hv : 0 ≤ popVar a := by
    rw [popVar, hm]
    by_cases h : N = 0
    · subst N; simp
    · exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sub_nonneg.mpr (by simpa using
        (show 1 ≤ N from Nat.one_le_iff_ne_zero.mpr h)))
  let U := (univ : Finset (Fin N)).powersetCard A.card
  calc _ = 𝔼 S ∈ U, (∑ i ∈ S, a i) ^ 2 := by
          simpa only [sum_map, Function.Embedding.coeFn_mk, Equiv.coe_toEmbedding] using
            perm_mean A (fun S => (∑ i ∈ S, a i) ^ 2)
       _ = 𝔼 S ∈ U, (A.card : ℝ) ^ 2 * (sampleMean a S - popMean a) ^ 2 := by
          apply expect_congr rfl
          intro S hS
          rw [hm, sub_zero, sampleMean, mem_powersetCard_univ.mp hS]
          field_simp [hk.ne']
       _ = (A.card : ℝ) ^ 2 * ((1 - (A.card : ℝ) / N) * popVar a / A.card) := by
          simp only [Fintype.card_fin] at h
          rw [← mul_expect, ← h]
          simp only [U, randExp, expect_eq_sum_div_card, card_powersetCard, card_univ]
       _ ≤ _ := by
          rw [sq, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_of_le_one_left hv (sub_le_self _ (by positivity))

private noncomputable def wave (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

private lemma wave_sub_le (a b : ℝ) : ‖wave a - wave b‖ ≤ |a - b| := by
  have h : wave a = wave b * wave (a - b) := by
    simp only [wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, add_sub_cancel]
  rw [h, ← mul_sub_one, norm_mul, show ‖wave b‖ = 1 from Complex.norm_exp_I_mul_ofReal b, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma norm_mean_le {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ‖𝔼 i, f i‖ ≤ 𝔼 i, ‖f i‖ := by
  simp only [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le ..) (by positivity)

private noncomputable def sampleCF {N : ℕ} (a : Fin N → ℝ) (k : ℕ) : ℂ :=
  𝔼 S ∈ (univ : Finset (Fin N)).powersetCard k, wave (∑ i ∈ S, a i)

private lemma sampleCF_eq {N : ℕ} (a : Fin N → ℝ) (A : Finset (Fin N)) :
    sampleCF a A.card = 𝔼 e : Equiv.Perm (Fin N), wave (∑ i ∈ A, a (e i)) := by
  simpa [sampleCF] using (perm_mean A (fun S => wave (∑ i ∈ S, a i))).symm

private lemma sampleCF_nested {N : ℕ} (a : Fin N → ℝ) (ha : ∑ i, a i = 0)
    {j k : ℕ} (hjk : j ≤ k) (hkN : k ≤ N) :
    ‖sampleCF a k - sampleCF a j‖ ^ 2 ≤ ((k : ℝ) - j) * popVar a := by
  obtain ⟨B, _, hB⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (by simpa using hkN)
  obtain ⟨A, hAB, hA⟩ := exists_subset_card_eq (s := B) (hB.symm ▸ hjk)
  rw [← hB, ← hA, sampleCF_eq, sampleCF_eq, ← expect_sub_distrib]
  let total := fun (e : Equiv.Perm (Fin N)) => ∑ i ∈ B \ A, a (e i)
  have h : ‖𝔼 e : Equiv.Perm (Fin N), (wave (∑ i ∈ B, a (e i)) - wave (∑ i ∈ A, a (e i)))‖ ≤
      𝔼 e, |total e| := by
    apply (norm_mean_le _).trans
    apply expect_le_expect _
    intro e _
    apply (wave_sub_le _ _).trans_eq
    rw [← sum_sdiff hAB, add_sub_cancel_right]
  have h2 := expect_mul_sq_le_sq_mul_sq univ (fun e => |total e|) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sq_abs, Fintype.expect_const] at h2
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (h2.trans ?_)
  convert perm_sq_total a ha (B \ A) using 1
  rw [card_sdiff_of_subset hAB, Nat.cast_sub (card_le_card hAB)]

private lemma sampleCF_diff {N : ℕ} (a : Fin N → ℝ) (ha : ∑ i, a i = 0)
    {j k : ℕ} (hjN : j ≤ N) (hkN : k ≤ N) :
    ‖sampleCF a k - sampleCF a j‖ ^ 2 ≤ |(k : ℝ) - j| * popVar a := by
  rcases le_total j k with hjk | hkj
  · simpa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjk))] using sampleCF_nested a ha hjk hkN
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkj))]
    exact sampleCF_nested a ha hkj hjN

open scoped unitInterval

-- Jensen's inequality for the binomial average, from nonnegativity of variance.
private lemma bin_mean_sq (N : ℕ) (p : I) (f : ℕ → ℝ) :
    (∫ k, f k ∂Bin(N, p)) ^ 2 ≤ ∫ k, (f k) ^ 2 ∂Bin(N, p) := by
  have hL : MemLp f 2 Bin(N, p) := (memLp_two_iff_integrable_sq
    (integrable_binomial f).aestronglyMeasurable).mpr (integrable_binomial _)
  have h := variance_nonneg f (μ := Bin(N, p))
  rwa [variance_eq_sub hL, sub_nonneg] at h

private lemma bin_mean_abs (N m : ℕ) (p : I) (h : (p : ℝ) * N = m) :
    ∫ k : ℕ, |(k : ℝ) - m| ∂Bin(N, p) ≤ Real.sqrt N := by
  apply Real.le_sqrt_of_sq_le
  apply (bin_mean_sq N p _).trans
  simp_rw [sq_abs]
  have hv := variance_id_map_cast_binomial (n := N) (p := p)
  rw [variance_eq_integral aemeasurable_id] at hv
  simp only [id_eq] at hv
  rw [(integral_of_hasLaw_binomial HasLaw.id : ∫ x, x ∂Bin(ℝ, N, p) = (p : ℝ) * N), h] at hv
  rw [integral_binomial]
  rw [integral_map_cast_binomial] at hv
  rw [hv]
  calc (N : ℝ) * p * (1 - (p : ℝ)) ≤ N * p * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self _ p.2.1) (mul_nonneg (Nat.cast_nonneg _) p.2.1)
       _ ≤ N := by simpa using mul_le_of_le_one_right (Nat.cast_nonneg N) p.2.2

-- Couple any two sample sizes by taking nested subsets of one uniformly permuted population.
private lemma bin_mix_approximates {N m : ℕ} (a : Fin N → ℝ) (ha : ∑ i, a i = 0)
    (hm : m ≤ N) (p : I) (hp : (p : ℝ) * N = m) (hv : 0 ≤ popVar a) :
    ‖(∫ k, sampleCF a k ∂Bin(N, p)) - sampleCF a m‖ ^ 2 ≤ Real.sqrt N * popVar a := by
  let d := fun k => sampleCF a k - sampleCF a m
  have heq : (∫ k, sampleCF a k ∂Bin(N, p)) - sampleCF a m = ∫ k, d k ∂Bin(N, p) := by
    simp [d, integral_sub (integrable_binomial _) (integrable_const _)]
  rw [heq]
  calc _ ≤ (∫ k, ‖d k‖ ∂Bin(N, p)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
       _ ≤ ∫ k, ‖d k‖ ^ 2 ∂Bin(N, p) := bin_mean_sq ..
       _ ≤ ∫ k : ℕ, |(k : ℝ) - m| * popVar a ∂Bin(N, p) := by
          apply integral_mono_ae (integrable_binomial _) (integrable_binomial _)
          filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(N, p)))] with k hk
          exact sampleCF_diff a ha hm hk
       _ ≤ _ := by
          rw [integral_mul_const]
          exact mul_le_mul_of_nonneg_right (bin_mean_abs N m p hp) hv

private lemma wave_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    wave (∑ i ∈ s, a i) = ∏ i ∈ s, wave (a i) := by
  simp [wave, Complex.ofReal_sum, mul_sum, Complex.exp_sum]

private lemma bin_mix_product {N : ℕ} (a : Fin N → ℝ) (p : I) :
    (∫ k, sampleCF a k ∂Bin(N, p)) = ∏ i, ((p : ℂ) * wave (a i) + (1 - (p : ℂ))) := by
  rw [integral_binomial, Fintype.prod_add]
  rw [← powerset_univ, sum_powerset]
  simp only [card_univ, Fintype.card_fin, Nat.range_succ_eq_Iic]
  apply sum_congr rfl
  intro k hk
  have hkN : k ≤ N := mem_Iic.mp hk
  simp only [sampleCF, expect_eq_sum_div_card, card_powersetCard, card_univ, Fintype.card_fin,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_natCast]
  have hC : (N.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne'
  rw [mul_comm _ ((∑ S ∈ _, _) / _), div_mul_eq_mul_div, mul_assoc, mul_comm (N.choose k : ℂ),
    ← mul_assoc, mul_div_cancel_right₀ _ hC, sum_mul]
  apply sum_congr rfl
  intro S hS
  rw [prod_mul_distrib, prod_const, prod_const, card_compl, Fintype.card_fin, ← wave_sum,
    mem_powersetCard_univ.mp hS]
  ring

private noncomputable def bernCF (p x : ℝ) : ℂ :=
  (p : ℂ) * wave ((1 - p) * x) + ((1 - p : ℝ) : ℂ) * wave (-p * x)

private lemma norm_bernCF (p : I) (x : ℝ) : ‖bernCF p x‖ ≤ 1 := by
  apply (norm_add_le ..).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, wave, Complex.norm_exp_I_mul_ofReal,
    mul_one, abs_of_nonneg p.2.1, abs_of_nonneg (sub_nonneg.mpr p.2.2)]
  linarith

private lemma bin_mix_centered {N : ℕ} (a : Fin N → ℝ) (ha : ∑ i, a i = 0) (p : I) :
    (∫ k, sampleCF a k ∂Bin(N, p)) = ∏ i, bernCF p (a i) := by
  have hw (a b : ℝ) : wave (a + b) = wave a * wave b := by simp [wave, mul_add, Complex.exp_add]
  have h (x : ℝ) : bernCF p x = wave (-(p : ℝ) * x) * ((p : ℂ) * wave x + (1 - (p : ℂ))) := by
    rw [bernCF, show (1 - (p : ℝ)) * x = -(p : ℝ) * x + x by ring, hw, Complex.ofReal_sub,
      Complex.ofReal_one]; ring
  simp_rw [h]
  rw [prod_mul_distrib, ← wave_sum, ← mul_sum, ha, mul_zero, show wave 0 = 1 by simp [wave],
    one_mul, bin_mix_product]

private lemma wave_taylor {x : ℝ} (hx : |x| ≤ 1) :
    ‖wave x - (1 + Complex.I * (x : ℂ) - (x : ℂ) ^ 2 / 2)‖ ≤ |x| ^ 3 := by
  have h := Complex.exp_bound (x := Complex.I * (x : ℂ)) (n := 3) (by simpa using hx) (by decide)
  norm_num [sum_range_succ, mul_pow, Complex.I_sq, Nat.factorial, wave] at h ⊢
  convert h.trans (show |x| ^ 3 * (2 / 9 : ℝ) ≤ |x| ^ 3 by
    nlinarith [pow_nonneg (abs_nonneg x) 3]) using 1
  congr 1
  ring

private lemma bernCF_taylor (p : I) {x : ℝ} (hx : |x| ≤ 1) :
    ‖bernCF p x - Complex.exp (-(p : ℝ) * (1 - p) * x ^ 2 / 2 : ℝ)‖ ≤ 2 * |x| ^ 3 := by
  let q : ℝ := 1 - p
  let b : ℝ := -(p : ℝ) * q * x ^ 2 / 2
  have hq : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hq' : q ≤ 1 := sub_le_self _ p.2.1
  have hu : |q * x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_of_le_one_left (abs_nonneg _) hq'
  have hv : |-(p : ℝ) * x| ≤ |x| := by
    rw [abs_mul, abs_neg, abs_of_nonneg p.2.1]
    exact mul_le_of_le_one_left (abs_nonneg _) p.2.2
  let R := fun u : ℝ => wave u - (1 + Complex.I * (u : ℂ) - (u : ℂ) ^ 2 / 2)
  have hid : bernCF p x - (1 + (b : ℂ)) = (p : ℂ) * R (q * x) + (q : ℂ) * R (-(p : ℝ) * x) := by
    simp only [bernCF, R, b, q]; push_cast; ring
  have h₁ : ‖bernCF p x - (1 + (b : ℂ))‖ ≤ |x| ^ 3 := by
    rw [hid]
    apply (norm_add_le ..).trans
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.2.1, abs_of_nonneg hq]
    have h₁ := (wave_taylor (hu.trans hx)).trans (pow_le_pow_left₀ (abs_nonneg _) hu 3)
    have h₂ := (wave_taylor (hv.trans hx)).trans (pow_le_pow_left₀ (abs_nonneg _) hv 3)
    calc _ ≤ (p : ℝ) * |x| ^ 3 + q * |x| ^ 3 := add_le_add (mul_le_mul_of_nonneg_left h₁ p.2.1)
            (mul_le_mul_of_nonneg_left h₂ hq)
         _ = _ := by dsimp [q]; ring
  have hab : |b| ≤ |x| ^ 2 := by
    simp only [b, abs_div, abs_mul, abs_neg, abs_of_nonneg p.2.1, abs_of_nonneg hq, abs_pow,
      Nat.abs_ofNat]
    have hpq := (mul_le_of_le_one_left hq p.2.2).trans hq'
    nlinarith only [mul_le_mul_of_nonneg_right hpq (sq_nonneg |x|), sq_nonneg |x|]
  have hx2 : |x| ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have he := Complex.norm_exp_sub_one_sub_id_le (x := (b : ℂ)) (by simpa using hab.trans hx2)
  have h₂ : ‖(1 + (b : ℂ)) - Complex.exp (b : ℂ)‖ ≤ |x| ^ 3 := by
    rw [norm_sub_rev, ← sub_sub]
    apply he.trans
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |b| ^ 2 ≤ (|x| ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
         _ = |x| ^ 3 * |x| := by ring
         _ ≤ _ := mul_le_of_le_one_right (by positivity) hx
  exact (norm_sub_le_norm_sub_add_norm_sub _ (1 + (b : ℂ)) _).trans (by linarith only [h₁, h₂])

private lemma prod_error {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [prod_insert hj, sum_insert hj]
    let u := ∏ i ∈ s, f i
    let v := ∏ i ∈ s, g i
    have hv : ‖v‖ ≤ 1 := by
      rw [show v = _ from rfl, norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hg i)
    calc ‖f j * u - g j * v‖ = ‖(f j - g j) * v + f j * (u - v)‖ := by congr 1; ring
         _ ≤ _ := (norm_add_le ..).trans (by
           rw [norm_mul, norm_mul]
           exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hv)
             ((mul_le_of_le_one_left (norm_nonneg _) (hf j)).trans ih))

private lemma bin_mix_gauss {N : ℕ} (p : I) (a : Fin N → ℝ) (ha : ∑ i, a i = 0)
    (hb : ∀ i, |a i| ≤ 1) :
    ‖(∫ k, sampleCF a k ∂Bin(N, p)) -
      Complex.exp ((-(p : ℝ) * (1 - p) * (∑ i, a i ^ 2) / 2 : ℝ) : ℂ)‖ ≤
      2 * Real.sqrt ((∑ i, a i ^ 2) * ∑ i, a i ^ 4) := by
  let b := fun i => -(p : ℝ) * (1 - p) * a i ^ 2 / 2
  have hsum : -(p : ℝ) * (1 - p) * (∑ i, a i ^ 2) / 2 = ∑ i, b i := by
    simp only [b, mul_sum, sum_div]
  rw [bin_mix_centered a ha, hsum, Complex.ofReal_sum, Complex.exp_sum]
  apply (prod_error _ _ _ (fun i => norm_bernCF p _) (fun i => ?_)).trans
  · calc _ ≤ ∑ i, 2 * |a i| ^ 3 := sum_le_sum fun i _ => bernCF_taylor p (hb i)
         _ = 2 * ∑ i, |a i| * a i ^ 2 := by
           rw [mul_sum]
           exact sum_congr rfl fun i _ => by rw [pow_succ, sq_abs, mul_comm (a i ^ 2)]
         _ ≤ _ := by
           gcongr
           apply Real.le_sqrt_of_sq_le
           have h₄ (u : ℝ) : (u ^ 2) ^ 2 = u ^ 4 := by ring
           calc _ ≤ (∑ i, a i ^ 2) * ∑ i, (a i ^ 2) ^ 2 := by
                     simpa only [sq_abs] using
                       sum_mul_sq_le_sq_mul_sq univ (fun i => |a i|) (fun i => a i ^ 2)
                _ = _ := by simp only [h₄]
  · rw [Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
    dsimp [b]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.2.1) (sub_nonneg.mpr p.2.2))
      (sq_nonneg _)) (by norm_num)

-- Binomial mixing approximates fixed-size sampling when no unit dominates the row.
private lemma sampleCF_limit {N m : ℕ → ℕ} (a : (n : ℕ) → Fin (N n) → ℝ)
    (hN : ∀ n, 2 ≤ N n) (hsize : ∀ n, m n ≤ N n) (hg : Tendsto N atTop atTop)
    (p : ℕ → I) (hp : ∀ n, (p n : ℝ) * N n = m n) (hcenter : ∀ n, ∑ i, a n i = 0)
    {s v : ℝ} (h₂ : Tendsto (fun n => ∑ i, a n i ^ 2) atTop (𝓝 s))
    (h₄ : Tendsto (fun n => ∑ i, a n i ^ 4) atTop (𝓝 0))
    (hv : Tendsto (fun n => (p n : ℝ) * (1 - p n) * (∑ i, a n i ^ 2)) atTop (𝓝 v)) :
    Tendsto (fun n => sampleCF (a n) (m n)) atTop (𝓝 (Complex.exp ((-v / 2 : ℝ) : ℂ))) := by
  let z := fun n => Complex.exp ((-((p n : ℝ) * (1 - p n) * (∑ i, a n i ^ 2)) / 2 : ℝ) : ℂ)
  let b := fun n => ∫ k, sampleCF (a n) k ∂Bin(N n, p n)
  have hz : Tendsto z atTop (𝓝 (Complex.exp ((-v / 2 : ℝ) : ℂ))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp <|
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hv.neg.div_const 2)
  have hsmall : ∀ᶠ n in atTop, ∀ i, |a n i| ≤ 1 := by
    filter_upwards [h₄.eventually_lt_const zero_lt_one] with n hn i
    have hi := single_le_sum (f := fun i => a n i ^ 4) (fun i _ => by positivity) (mem_univ i)
    have hx : |a n i| ^ 4 < 1 := by
      rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ a n i ^ 4)]
      exact hi.trans_lt hn
    exact le_of_not_gt fun h => hx.not_ge (by simpa using pow_le_pow_left₀ zero_le_one h.le 4)
  have hb : Tendsto (fun n => b n - z n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (by simpa using (((h₂.mul h₄).sqrt).const_mul 2))
    filter_upwards [hsmall] with n hn
    simpa only [b, z, neg_mul] using bin_mix_gauss (p n) (a n) (hcenter n) hn
  have hg' : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hg
  have hrate := (h₂.const_mul 2).div_atTop (Real.tendsto_sqrt_atTop.comp hg')
  have hd : Tendsto (fun n => sampleCF (a n) (m n) - b n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa only [Real.sqrt_zero] using hrate.sqrt)
    intro n
    apply Real.le_sqrt_of_sq_le
    rw [norm_sub_rev]
    have hNr : (2 : ℝ) ≤ N n := by exact_mod_cast hN n
    have hvn : popVar (a n) = (∑ i, a n i ^ 2) / ((N n : ℝ) - 1) := by
      simp [popVar, popMean, hcenter]
    have hv0 : 0 ≤ popVar (a n) := by
      rw [hvn]
      exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
    apply (bin_mix_approximates _ (hcenter n) (hsize n) (p n) (hp n) hv0).trans
    dsimp only [Function.comp_apply]
    rw [hvn, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
    let A := ∑ i, a n i ^ 2
    have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
    change Real.sqrt (N n) * A * Real.sqrt (N n) ≤ 2 * A * ((N n : ℝ) - 1)
    rw [mul_right_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hNr) hA]
  simpa only [sub_add_cancel, sub_add_sub_cancel, zero_add] using (hd.add hb).add hz

attribute [local instance] assignmentSpace

private def smallFourth {N : ℕ → ℕ} (u : (n : ℕ) → Fin (N n) → ℝ) : Prop :=
  Tendsto (fun n => ∑ i, u n i ^ 4) atTop (𝓝 0)

private lemma four_add (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have hid : 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
      (a - b) ^ 2 * (2 * a ^ 2 + 2 * b ^ 2 + 5 * (a + b) ^ 2) := by ring
  exact sub_nonneg.mp (hid ▸ (by positivity))

private lemma smallFourth_add {N : ℕ → ℕ} {f g : (n : ℕ) → Fin (N n) → ℝ}
    (hf : smallFourth f) (hg : smallFourth g) : smallFourth (fun n i => f n i + g n i) := by
  unfold smallFourth at *
  apply squeeze_zero (fun _ => sum_nonneg fun _ _ => by positivity) _
    (by simpa only [add_zero, mul_zero] using (hf.add hg).const_mul 8)
  intro n
  simpa only [mul_sum, ← sum_add_distrib] using (sum_le_sum (s := (univ : Finset (Fin (N n))))
    (fun i _ => four_add (f n i) (g n i)))

private lemma smallFourth_mul {N : ℕ → ℕ} {f : (n : ℕ) → Fin (N n) → ℝ} {c : ℕ → ℝ} {b : ℝ}
    (hc : Tendsto c atTop (𝓝 b)) (hf : smallFourth f) : smallFourth (fun n i => c n * f n i) := by
  unfold smallFourth at *
  simpa only [mul_pow, ← mul_sum, mul_zero] using (hc.pow 4).mul hf

private lemma smallFourth_sum {N : ℕ → ℕ} {ι : Type*} (s : Finset ι)
    (f : (n : ℕ) → ι → Fin (N n) → ℝ) (hf : ∀ j, smallFourth (fun n i => f n j i)) :
    smallFourth (fun n i => ∑ j ∈ s, f n j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [smallFourth]
  | insert j s hj ih => simpa only [sum_insert hj] using smallFourth_add (hf j) ih

private lemma smallFourth_normalize {N : ℕ → ℕ} (f : (n : ℕ) → Fin (N n) → ℝ)
    (hg : Tendsto N atTop atTop) (C : ℝ)
    (hC : ∀ n, popMean (fun i => f n i ^ 4) ≤ C) :
    smallFourth (fun n i => f n i / Real.sqrt (N n)) := by
  have hg' : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hg
  apply squeeze_zero (fun n => sum_nonneg fun _ _ => by positivity) _
    (tendsto_const_nhds.div_atTop hg' (a := C))
  intro n
  have h (t : ℝ) : t ^ 4 = (t ^ 2) ^ 2 := by ring
  have hsq : (Real.sqrt (N n)) ^ 4 = (N n : ℝ) ^ 2 := by rw [h, Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa only [div_pow, hsq, ← sum_div, popMean, Fintype.card_fin, div_div, sq] using
    (div_le_div_of_nonneg_right (hC n) (Nat.cast_nonneg (N n) : 0 ≤ (N n : ℝ)))

private noncomputable def coord {N : ℕ} (f : Fin N → ℝ) (i : Fin N) : ℝ :=
  (f i - popMean f) / Real.sqrt N

private lemma sum_center {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) : ∑ i, coord f i = 0 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [coord, ← sum_div, sum_sub_distrib, popMean, mul_div_cancel₀ _ hn]

private lemma dot_center {N : ℕ} (f g : Fin N → ℝ) :
    (∑ i, coord f i * coord g i) = popMean (fun i => (f i - popMean f) * (g i - popMean g)) := by
  simp only [coord, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), ← sum_div,
    popMean, Fintype.card_fin]

private lemma smallFourth_center {N : ℕ → ℕ} (f : (n : ℕ) → Fin (N n) → ℝ)
    (hN : ∀ n, 0 < N n) (hg : Tendsto N atTop atTop) (C b : ℝ)
    (hC : ∀ n, popMean (fun i => f n i ^ 4) ≤ C)
    (hb : Tendsto (fun n => popMean (f n)) atTop (𝓝 b)) : smallFourth (fun n => coord (f n)) := by
  have h₀ := smallFourth_normalize f hg C hC
  have h₁ := smallFourth_normalize (N := N) (fun _ _ => (1 : ℝ)) hg 1 (fun n => by
    simp only [one_pow, popMean_const (hN n), le_rfl])
  have h₂ := smallFourth_mul hb.neg h₁
  change smallFourth (fun n i => (f n i - popMean (f n)) / Real.sqrt (N n))
  simp only [sub_div]
  simpa only [neg_mul, mul_one_div, neg_div, sub_eq_add_neg] using smallFourth_add h₀ h₂

private lemma sum_sq_lin {N : ℕ} (c : Fin 4 → ℝ) (u : Fin 4 → Fin N → ℝ) :
    (∑ i, (∑ j, c j * u j i) ^ 2) = ∑ j, ∑ l, (c j * c l) * ∑ i, u j i * u l i := by
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring

private lemma design_char {N m : ℕ} (Y : Finset (Fin N) → ℝ) (t : ℝ) :
    charFun ((assignmentLaw N m).map Y) t =
      𝔼 S ∈ (univ : Finset (Fin N)).powersetCard m, wave (t * Y S) := by
  classical
  have : DiscreteMeasurableSpace (Finset (Fin N)) := ⟨fun _ => trivial⟩
  rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
    assignmentLaw, Measure.uniformOfFinset, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_sum,
      Finset.expect_eq_sum_div_card]
    rw [div_eq_inv_mul]
    congr 1
    exact sum_congr rfl fun S _ => by simp [wave, mul_comm Complex.I, mul_assoc]
  · intro S hS
    have h : m ≤ N := by simpa [← mem_powersetCard_univ.mp hS] using S.card_le_univ
    exact (integrable_dirac (by simp)).smul_measure (by simp [(Nat.choose_pos h).ne'])

private lemma design_char_congr {N m : ℕ → ℕ} {X Y : (n : ℕ) → Finset (Fin (N n)) → ℝ}
    (hm : ∀ n, m n ≤ N n) (h : vanishes N m (fun n S => X n S - Y n S)) (t : ℝ) :
    Tendsto (fun n => charFun ((assignmentLaw (N n) (m n)).map (X n)) t -
      charFun ((assignmentLaw (N n) (m n)).map (Y n)) t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (2 * (1 + |t|))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have htδ : |t| * δ ≤ ε / 2 := by
    dsimp [δ]; rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  filter_upwards [(h δ hδ).eventually_lt_const (show 0 < ε / 4 by positivity)] with n hn
  let U := (univ : Finset (Fin (N n))).powersetCard (m n)
  have hu : U.Nonempty := powersetCard_nonempty.mpr (by simpa using hm n)
  let bad := fun S => if δ < |X n S - Y n S| then (1 : ℝ) else 0
  have hb : (𝔼 S ∈ U, bad S) < ε / 4 := by
    simpa [U, Finset.expect_eq_sum_div_card, randExp, bad] using hn
  simp only [dist_zero_right, design_char, ← expect_sub_distrib]
  calc _ ≤ 𝔼 S ∈ U, ‖wave (t * X n S) - wave (t * Y n S)‖ := by
          simp only [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
          exact div_le_div_of_nonneg_right (norm_sum_le ..) (Nat.cast_nonneg _)
       _ ≤ 𝔼 S ∈ U, (ε / 2 + 2 * bad S) := by
          apply expect_le_expect _
          intro S _
          by_cases hs : δ < |X n S - Y n S|
          · have h₂ := norm_sub_le (wave (t * X n S)) (wave (t * Y n S))
            simp only [wave, Complex.norm_exp_I_mul_ofReal] at h₂
            simp only [bad, ite_eq_left hs, mul_one, wave]
            linarith only [h₂, hε]
          · simp only [bad, ite_eq_right hs, mul_zero, add_zero]
            apply (wave_sub_le _ _).trans
            rw [← mul_sub, abs_mul]
            exact (mul_le_mul_of_nonneg_left (le_of_not_gt hs) (abs_nonneg t)).trans htδ
       _ < _ := by rw [expect_add_distrib, expect_const hu, ← mul_expect]; linarith

private noncomputable def coef (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![(p 0)⁻¹, (p 1)⁻¹, -(p 0)⁻¹, -(p 1)⁻¹]

private noncomputable def varianceForm (c : Fin 4 → ℝ) (cov : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ j, ∑ l, c j * c l * cov j l

private lemma linear_gaussian_cf {N m : ℕ → ℕ} (v : (n : ℕ) → Fin 4 → Fin (N n) → ℝ)
    (c : ℕ → Fin 4 → ℝ) (b : Fin 4 → ℝ) (P : ℕ → I) (q : ℝ)
    (hN : ∀ n, 2 ≤ N n) (hm : ∀ n, m n ≤ N n) (hg : Tendsto N atTop atTop)
    (hP : ∀ n, (P n : ℝ) * N n = m n) (hl : Tendsto (fun n => (P n : ℝ)) atTop (𝓝 q))
    (hc : ∀ j, Tendsto (fun n => c n j) atTop (𝓝 (b j)))
    (M : Fin 4 → ℝ) (cov : Fin 4 → Fin 4 → ℝ)
    (hM : ∀ j, Tendsto (fun n => popMean (v n j)) atTop (𝓝 (M j)))
    (hcov : ∀ j l, Tendsto (fun n => popMean (fun i =>
      (v n j i - popMean (v n j)) * (v n l i - popMean (v n l)))) atTop (𝓝 (cov j l)))
    (h₄ : ∃ C, ∀ n j, popMean (fun i => v n j i ^ 4) ≤ C) :
    0 ≤ q * (1 - q) * varianceForm b cov ∧ ∀ t : ℝ,
      Tendsto (fun n => sampleCF (fun i => t * ∑ j, c n j * coord (v n j) i) (m n))
        atTop (𝓝 (Complex.exp ((-(t ^ 2 * (q * (1 - q) * varianceForm b cov)) / 2 : ℝ) : ℂ))) := by
  let a := fun n i => ∑ j, c n j * coord (v n j) i
  have hcen (n) : ∑ i, a n i = 0 := by
    have hn : 0 < N n := by have := hN n; omega
    dsimp only [a]
    rw [sum_comm]
    simp only [← mul_sum, sum_center hn, mul_zero, sum_const_zero]
  have h₂ : Tendsto (fun n => ∑ i, a n i ^ 2) atTop (𝓝 (varianceForm b cov)) := by
    simp only [a, sum_sq_lin, dot_center, varianceForm]
    exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun l _ =>
      ((hc j).mul (hc l)).mul (hcov j l)
  obtain ⟨C, hC⟩ := h₄
  have hs : smallFourth a := smallFourth_sum univ _ fun j => smallFourth_mul (hc j)
    (smallFourth_center (fun n => v n j) (fun n => (by have := hN n; omega)) hg C (M j)
      (fun n => hC n j) (hM j))
  have hvar := (hl.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hl)).mul h₂
  refine ⟨ge_of_tendsto hvar (Eventually.of_forall fun n => mul_nonneg
    (mul_nonneg (P n).2.1 (sub_nonneg.mpr (P n).2.2)) (sum_nonneg fun i _ => sq_nonneg _)), ?_⟩
  intro t
  have h₂' : Tendsto (fun n => ∑ i, (t * a n i) ^ 2) atTop (𝓝 (t ^ 2 * varianceForm b cov)) := by
    simpa only [mul_pow, ← mul_sum] using h₂.const_mul (t ^ 2)
  apply sampleCF_limit _ hN hm hg P hP (fun n => by rw [← mul_sum, hcen, mul_zero]) h₂'
    (smallFourth_mul (c := fun _ => t) tendsto_const_nhds hs)
  convert (hl.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hl)).mul h₂' using 2
  ring

private lemma sum_coord_arm {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (A : Finset (Fin N))
    (hA : A.Nonempty) :
    (∑ i ∈ A, coord f i) / (A.card / (N : ℝ)) = Real.sqrt N * (sampleMean f A - popMean f) := by
  have hR : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr hA)
  have hT : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  rw [div_div_eq_mul_div]
  simp only [coord, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, sampleMean]
  field_simp [hR, hT]
  linear_combination ((∑ i ∈ A, f i) - A.card * popMean f) * (Real.sq_sqrt (Nat.cast_nonneg N)).symm

private lemma coord_sub {N : ℕ} (f g : Fin N → ℝ) (i : Fin N) :
    coord (fun j => f j - g j) i = coord f i - coord g i := by
  simp only [coord, popMean, sum_sub_distrib, sub_div]; ring

-- The reference contrast is a single total on the treated sample, since every row is centered.
private lemma scaled_linear {N m : ℕ} (v : Fin 4 → Fin N → ℝ) (S : Finset (Fin N))
    (hS : S.card = m) (hm : 0 < m) (hN : m < N) :
    let r₀ := fun i => v 0 i - v 2 i
    let r₁ := fun i => v 1 i - v 3 i
    Real.sqrt N * ((sampleMean r₁ S - popMean r₁) - (sampleMean r₀ Sᶜ - popMean r₀)) =
      ∑ i ∈ S, ∑ j, coef (allocation N m) j * coord (v j) i := by
  intro r₀ r₁
  have hn := hm.trans hN
  have hc : Sᶜ.card = N - m := by rw [card_compl, Fintype.card_fin, hS]
  have htot := sum_add_sum_compl S (coord r₀)
  rw [sum_center hn] at htot
  have hcomp : ∑ i ∈ Sᶜ, coord r₀ i = -(∑ i ∈ S, coord r₀ i) := by linarith
  rw [mul_sub, ← sum_coord_arm hn r₁ S (card_pos.mp (hS ▸ hm)),
    ← sum_coord_arm hn r₀ Sᶜ (card_pos.mp (by rw [hc]; omega)), hcomp, hc, hS]
  simp only [r₀, r₁, coord_sub, Fin.sum_univ_four,
    show coef (allocation N m) 0 = (allocation N m 0)⁻¹ from rfl,
    show coef (allocation N m) 1 = (allocation N m 1)⁻¹ from rfl,
    show coef (allocation N m) 2 = -(allocation N m 0)⁻¹ from rfl,
    show coef (allocation N m) 3 = -(allocation N m 1)⁻¹ from rfl, allocation]
  norm_num only [Fin.reduceEq, ↓reduceIte]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

private lemma coeff_limit {p : Fin 2 → ℝ} {P : ℕ → Fin 2 → ℝ}
    (hp : ∀ j, 0 < p j) (h : ∀ j, Tendsto (fun n => P n j) atTop (𝓝 (p j))) :
    ∀ j, Tendsto (fun n => coef (P n) j) atTop (𝓝 (coef p j)) := by
  have hi (z) := (h z).inv₀ (hp z).ne'
  intro j
  fin_cases j <;> first | exact hi _ | exact (hi _).neg

private lemma variance_eq {p : Fin 2 → ℝ} (h0 : 0 < p 0) (h1 : 0 < p 1)
    (hs : p 0 = 1 - p 1) (C : Fin 4 → Fin 4 → ℝ) (hC : ∀ i j, C i j = C j i) :
    let V₀ := C 0 0 - C 0 2 - C 2 0 + C 2 2
    let V₁ := C 1 1 - C 1 3 - C 3 1 + C 3 3
    let C₀₁ := C 0 1 - C 0 3 - C 2 1 + C 2 3
    p 1 * (1 - p 1) * varianceForm (coef p) C = V₁ / p 1 + V₀ / p 0 - (V₁ + V₀ - 2 * C₀₁) := by
  dsimp only
  simp only [varianceForm, Fin.sum_univ_four, show coef p 0 = (p 0)⁻¹ from rfl,
    show coef p 1 = (p 1)⁻¹ from rfl,
    show coef p 2 = -(p 0)⁻¹ from rfl,
    show coef p 3 = -(p 1)⁻¹ from rfl]
  rw [hC 1 0, hC 3 0, hC 1 2, hC 3 2, ← hs]
  field_simp [h0.ne', h1.ne']
  rw [hs]
  ring

-- The grouped hypotheses inside the statement are kept word for word from the wanted statement; the
-- linter reports their names as unused.
set_option linter.unusedVariables false in
/-- **Model standardization and residual expansion of the generalized Oaxaca–Blinder
estimator.** Generalized Oaxaca–Blinder imputation, model standardization under prediction
unbiasedness, and its residual expansion under complete randomization. Fitted prediction
functions may depend on the assignment; reference prediction functions are deterministic.
When both arms are nonempty, constant arm means recover the difference in means. When `N > 0`,
mean-centered affine fits satisfying prediction unbiasedness recover the intercept contrast,
including Lin's separate-arm OLS fits with intercepts (the intercept normal equations give the
stated calibration).

With nonvanishing allocation, stability, calibration and a vanishing error process, the
scaled estimation error has the centered arm-residual expansion stated below. For
consistency, the residual mean-square condition `MSE_N(μ̇_z) / N → 0` is made explicit,
as in the consistency condition of Guo and Basse, Theorem 2; it is automatic under the
bounded fourth moments in the Gaussian refinement. Limiting means and covariances refer
to `(y(0), y(1), μ̇₀(x), μ̇₁(x))`; covariances use divisor `N`, which has the same limit
as divisor `N - 1`. The limiting variance is
`V₁ / p₁ + V₀ / p₀ - (V₁ + V₀ - 2 C₀₁)` for the reference residuals. A zero variance
allows a degenerate Gaussian; a positive variance gives a law with null singletons.

Sources: K. Guo and G. Basse, "The generalized Oaxaca–Blinder estimator", Journal of the
American Statistical Association (2023), https://doi.org/10.1080/01621459.2021.1941053;
P. L. Cohen and C. B. Fogarty, "No-harm calibration for generalized Oaxaca–Blinder
estimators", Biometrika (2024), https://doi.org/10.1093/biomet/asad036, equation (1)
and Assumptions 1–5. -/
public theorem generalized_oaxaca_blinder
    (N n₁ : ℕ → ℕ) (k : ℕ)
    (x : (n : ℕ) → Fin (N n) → Fin k → ℝ)
    (y : (n : ℕ) → Fin 2 → Fin (N n) → ℝ)
    (μhat : (n : ℕ) → Finset (Fin (N n)) → Fin 2 → (Fin k → ℝ) → ℝ)
    (μdot : ℕ → Fin 2 → (Fin k → ℝ) → ℝ) (p : Fin 2 → ℝ) :
    (∀ n S, predictionUnbiased (y n) (x n) (μhat n S) S →
      generalizedOaxacaBlinder (y n) (x n) (μhat n S) S =
        ate (fun i => μhat n S 0 (x n i)) (fun i => μhat n S 1 (x n i))) ∧
    (∀ n (S : Finset (Fin (N n))), S.Nonempty → Sᶜ.Nonempty →
      generalizedOaxacaBlinder (y n) (x n)
        (fun z _ => sampleMean (y n z) (arm S z)) S =
          diffInMeans (y n 0) (y n 1) S) ∧
    (∀ n S (α : Fin 2 → ℝ) (β : Fin 2 → Fin k → ℝ), 0 < N n →
      predictionUnbiased (y n) (x n) (centeredAffine (x n) α β) S →
      generalizedOaxacaBlinder (y n) (x n) (centeredAffine (x n) α β) S = α 1 - α 0) ∧
    (∀ (hSize : ∀ n, 0 < n₁ n ∧ n₁ n < N n)
      (hGrowth : Tendsto N atTop atTop)
      (hAllocation : ∀ z, 0 < p z ∧ p z < 1)
      (hAllocationLimit : ∀ z,
        Tendsto (fun n => allocation (N n) (n₁ n) z) atTop (𝓝 (p z)))
      (hCalibration : ∀ n S, S.card = n₁ n →
        predictionUnbiased (y n) (x n) (μhat n S) S)
      (hStability : ∀ z, vanishes N n₁ (fun n S => Real.sqrt
        (popMean (fun i => (μdot n z (x n i) - μhat n S z (x n i)) ^ 2))))
      (hErrorProcess : ∀ z, vanishes N n₁ (fun n S =>
        errorProcess (n₁ n) S z (fun i => μdot n z (x n i)) -
        errorProcess (n₁ n) S z (fun i => μhat n S z (x n i)))),
      let residual : (n : ℕ) → Fin 2 → Fin (N n) → ℝ :=
        fun n z i => y n z i - μdot n z (x n i)
      let estimationError := fun n S =>
        generalizedOaxacaBlinder (y n) (x n) (μhat n S) S - ate (y n 0) (y n 1)
      let linearTerm := fun n S =>
        (sampleMean (residual n 1) S - popMean (residual n 1)) -
        (sampleMean (residual n 0) Sᶜ - popMean (residual n 0))
      let v : (n : ℕ) → Fin 4 → Fin (N n) → ℝ := fun n a i =>
        ![y n 0 i, y n 1 i, μdot n 0 (x n i), μdot n 1 (x n i)] a
      vanishes N n₁ (fun n S => Real.sqrt (N n) *
        (estimationError n S - linearTerm n S)) ∧
      ((∀ z, Tendsto (fun n => popMean (fun i => (residual n z i) ^ 2) / N n)
          atTop (𝓝 0)) → vanishes N n₁ estimationError) ∧
      (∀ (m : Fin 4 → ℝ) (cov : Fin 4 → Fin 4 → ℝ)
        (hMeans : ∀ a, Tendsto (fun n => popMean (v n a)) atTop (𝓝 (m a)))
        (hCovariances : ∀ a b, Tendsto (fun n => popMean (fun i =>
          (v n a i - popMean (v n a)) * (v n b i - popMean (v n b))))
            atTop (𝓝 (cov a b)))
        (hFourthMoments : ∃ C : ℝ, ∀ n a, popMean (fun i => (v n a i) ^ 4) ≤ C),
        let V₀ := cov 0 0 - cov 0 2 - cov 2 0 + cov 2 2
        let V₁ := cov 1 1 - cov 1 3 - cov 3 1 + cov 3 3
        let C₀₁ := cov 0 1 - cov 0 3 - cov 2 1 + cov 2 3
        let sigmaSq := V₁ / p 1 + V₀ / p 0 - (V₁ + V₀ - 2 * C₀₁)
        letI : ∀ n, IsProbabilityMeasure (assignmentLaw (N n) (n₁ n)) :=
          fun n => assignmentLaw_probability (N n) (n₁ n) (hSize n).2.le
        0 ≤ sigmaSq ∧
        TendstoInDistribution (fun n S => Real.sqrt (N n) * estimationError n S)
          atTop id (fun n => assignmentLaw (N n) (n₁ n))
          (gaussianReal 0 sigmaSq.toNNReal) ∧
        (0 < sigmaSq → NullSingletonClass (gaussianReal 0 sigmaSq.toNNReal)))) := by
  refine ⟨fun _ _ h => standardized h, fun n _ => constantFit (y n) (x n),
    fun _ _ α β => affineFit α β, ?_⟩
  intro hSize hGrowth hAllocation hAllocationLimit hCalibration _ hErrorProcess
    residual estimationError linearTerm v
  have hN (n) : 2 ≤ N n := by have := hSize n; omega
  have hpos (n) : 0 < N n := (hSize n).1.trans (hSize n).2
  have hl (n S) : linearTerm n S = diffInMeans (residual n 0) (residual n 1) S -
      ate (residual n 0) (residual n 1) := by
    dsimp only [linearTerm, diffInMeans]; rw [ate_eq]; ring
  have hE := expansion_consistency N n₁ k x y μhat μdot p hSize (fun z => (hAllocation z).1)
    hAllocationLimit hCalibration hErrorProcess
  have hR : vanishes N n₁
      (fun n S => Real.sqrt (N n) * (estimationError n S - linearTerm n S)) := by
    simpa only [hl] using hE.1
  refine ⟨hR, hE.2, ?_⟩
  intro M cov hMeans hCovariances hFourthMoments V₀ V₁ C₀₁ sigmaSq
  have : ∀ n, IsProbabilityMeasure (assignmentLaw (N n) (n₁ n)) :=
    fun n => assignmentLaw_probability _ _ (hSize n).2.le
  let P : ℕ → I := fun n => ⟨allocation (N n) (n₁ n) 1, by
    simp only [allocation, ite_true]
    refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (hpos n))).mpr ?_⟩
    exact_mod_cast (hSize n).2.le⟩
  have hProd (n) : (P n : ℝ) * N n = n₁ n := by
    simp [P, allocation, (hpos n).ne']
  have hFrac (n) : allocation (N n) (n₁ n) 0 = 1 - allocation (N n) (n₁ n) 1 := by
    simp [allocation, Nat.cast_sub (hSize n).2.le, sub_div, (hpos n).ne']
  have hpSum : p 0 = 1 - p 1 := by
    exact tendsto_nhds_unique (hAllocationLimit 0)
      ((tendsto_const_nhds.sub (hAllocationLimit 1)).congr
      (fun n => (hFrac n).symm))
  have hSym (j l) : cov j l = cov l j := tendsto_nhds_unique (hCovariances j l)
    ((hCovariances l j).congr fun _ => by simp only [mul_comm])
  have heq : p 1 * (1 - p 1) * varianceForm (coef p) cov = sigmaSq :=
    variance_eq (hAllocation 0).1 (hAllocation 1).1 hpSum cov hSym
  have hG := linear_gaussian_cf v (fun n => coef (allocation (N n) (n₁ n))) (coef p) P (p 1) hN
    (fun n => (hSize n).2.le) hGrowth hProd (hAllocationLimit 1)
    (coeff_limit (fun z => (hAllocation z).1) hAllocationLimit) M cov hMeans hCovariances
    hFourthMoments
  rw [heq] at hG
  obtain ⟨hs, hG⟩ := hG
  refine ⟨hs, ?_, fun h => nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr h).ne'⟩
  have : ∀ n, DiscreteMeasurableSpace (Finset (Fin (N n))) := fun _ => ⟨fun _ => trivial⟩
  apply TendstoInDistribution.of_tendsto_charFun
    (fun _ => Measurable.of_discrete.aemeasurable) aemeasurable_id
  intro t
  let L := fun n S => Real.sqrt (N n) * linearTerm n S
  let E := fun n S => Real.sqrt (N n) * estimationError n S
  have hD := design_char_congr (X := E) (Y := L) (fun n => (hSize n).2.le)
    (by simpa only [E, L, ← mul_sub] using hR) t
  have hw (n) : charFun ((assignmentLaw (N n) (n₁ n)).map (L n)) t =
      sampleCF (fun i => t * ∑ j, coef (allocation (N n) (n₁ n)) j * coord (v n j) i) (n₁ n) := by
    rw [design_char, sampleCF]; apply expect_congr rfl
    intro S hS
    have hlin := scaled_linear (v n) S (mem_powersetCard_univ.mp hS) (hSize n).1 (hSize n).2
    change wave (t * L n S) = _
    rw [show L n S = _ from hlin, mul_sum]
  have hh := hD.add ((hG t).congr fun n => (hw n).symm)
  simp only [E, sub_add_cancel, zero_add] at hh
  rw [Measure.map_id, charFun_gaussianReal]
  have hchar : (↑t : ℂ) * ↑(0 : ℝ) * Complex.I - ↑sigmaSq.toNNReal * (t : ℂ) ^ 2 / 2 =
      ((-(t ^ 2 * sigmaSq) / 2 : ℝ) : ℂ) := by
    simp [Real.coe_toNNReal _ hs, mul_comm, neg_div]
  rw [hchar]
  exact hh

end WantedExt.Biology.GeneralizedOaxacaBlinderWanted
