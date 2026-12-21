/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.SuccessiveRejects
public import CSLibExt.MachineLearning.Bandit.SequentialHalving.Policy
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Error bounds for fixed-budget sequential halving

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th ICML, PMLR 28(3) (2013), pp. 1238–1246 (article); §2 (setting and $H_2$,
pp. 1239–1240); §4, Theorem 4.1 (p. 1242), Algorithm 2 (p. 1243) and Lemmas 4.2–4.3 (p. 1243),
[publisher's PDF](http://proceedings.mlr.press/v28/karnin13.pdf).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Cslib.MachineLearning.Bandit.SequentialHalving

variable {K : ℕ} {ν : StochasticBandit K}

/-- **Comparison of two fresh arm averages.** In a stochastic bandit with rewards in $[0,1]$,
let distinct arms $a,i$ have means with difference $d=\mu_a-\mu_i\ge0$. For each arm, average
$s\ge1$ consecutive entries of its own reward stack starting at the same fixed offset $b\ge0$.
Under the joint law of independent arm stacks, each i.i.d. with its arm's law, the probability
that the average for $a$ is at most the average for $i$ is at most $\exp(-s d^2)$. Ties count
against $a$; the comparison does not condition on which arms survive a phase.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th ICML, PMLR 28(3) (2013), pp. 1238–1246 (article); §2 (bounded rewards,
pp. 1239–1240); §4, Lemma 4.2 (p. 1243),
[publisher's PDF](http://proceedings.mlr.press/v28/karnin13.pdf). The source states a strict
phase comparison with exponent $-s d^2/2$, not the non-strict bound above. -/
theorem measureReal_batchComparison_le
    (hν : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc 0 1) {a i : Fin K} (hi : i ≠ a)
    (hd : ν.mean i ≤ ν.mean a) (b s : ℕ) (hs : 0 < s) :
    (UCB.stackLaw ν).real {X | UCB.empMean (fun u ↦ X (b + u) a) s ≤
      UCB.empMean (fun u ↦ X (b + u) i) s} ≤ Real.exp (-(s : ℝ) * (ν.mean a - ν.mean i) ^ 2) := by
  let Z := fun (m : ℕ) (X : ℕ → Fin K → ℝ) ↦ (X m i - ν.mean i) - (X m a - ν.mean a)
  have hg (j : Fin K) : HasSubgaussianMGF (fun y ↦ y - ν.mean j) (1/4) (ν.law j) := by
    convert hasSubgaussianMGF_of_mem_Icc (μ := ν.law j) (X := id)
      measurable_id.aemeasurable (hν j) using 1 <;> norm_num [StochasticBandit.mean]
  have hZ (m : ℕ) : HasSubgaussianMGF (Z m) (1/2) (UCB.stackLaw ν) := by
    have h := (iIndepFun_stack ν).indepFun (show (m, i) ≠ (m, a) by simp [hi])
    convert (UCB.hasSubgaussianMGF_entry_sub hg m i).sub_of_indepFun
      (UCB.hasSubgaussianMGF_entry_sub hg m a)
      (h.comp (measurable_id.sub_const _) (measurable_id.sub_const _)) using 1
    norm_num
  have hI : iIndepFun Z (UCB.stackLaw ν) := iIndepFun_infinitePi
    (X := fun (_ : ℕ) (v : Fin K → ℝ) ↦ (v i - ν.mean i) - (v a - ν.mean a)) (by fun_prop)
  have hJ : iIndepFun (fun m ↦ Z (b + m)) (UCB.stackLaw ν) :=
    iIndepFun.precomp (g := fun m ↦ b + m) (fun _ _ h ↦ Nat.add_left_cancel h) hI
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  have H := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hJ
    (n := s) (fun m _ ↦ hZ (b + m)) (ε := (s : ℝ) * (ν.mean a - ν.mean i))
    (mul_nonneg hp.le (sub_nonneg.mpr hd))
  apply (measureReal_mono (s₂ := {X | (s : ℝ) * (ν.mean a - ν.mean i) ≤
    ∑ m ∈ range s, Z (b + m) X}) ?_).trans (H.trans_eq ?_)
  · intro X hx
    change (∑ m ∈ range s, X (b + m) a) / s ≤ (∑ m ∈ range s, X (b + m) i) / s at hx
    have h := (div_le_div_iff_of_pos_right hp).mp hx
    change _ ≤ ∑ m ∈ range s, ((X (b + m) i - ν.mean i) - (X (b + m) a - ν.mean a))
    rw [sum_sub_distrib, UCB.sum_range_sub, UCB.sum_range_sub]
    linarith
  · congr 1
    push_cast
    field_simp

private lemma geom_tail (a : ℝ) (l N : ℕ) :
    a * (∑ j ∈ range N, Real.exp (-a * ((l + j : ℕ) + 1 : ℝ))) ≤ Real.exp (-a * l) := by
  have tel (n : ℕ) : a * (∑ j ∈ range n, Real.exp (-a * ((l + j : ℕ) + 1 : ℝ))) +
      Real.exp (-a * (l + n : ℕ)) ≤ Real.exp (-a * l) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add]
      have eq : Real.exp (-a * (l + n : ℕ)) =
          Real.exp a * Real.exp (-a * ((l + n : ℕ) + 1 : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [eq] at ih
      push_cast at *
      rw [← add_assoc (l : ℝ) n 1]
      nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp a)
        (Real.exp_pos (-a * ((l : ℝ) + n + 1))).le]
  linarith [tel N, Real.exp_pos (-a * (l + N : ℕ))]

/- If at least $q$ exceptional ranks among $1,\ldots,K-1$ occur and their marginal event
probabilities at zero-based rank $i$ are bounded by $\exp(-a(i+1))$, the probability of this
many exceptions is at most $\exp(-a q/2)$ whenever $a q/2\ge1$.
No mutual independence of the exceptional-rank events is assumed. -/
private theorem measureReal_many_ranked_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (E : ℕ → Set Ω) (hm : ∀ j, MeasurableSet (E j))
    (a : ℝ) (ha : 0 < a) (q K : ℕ) (hq : 1 ≤ a * (q : ℝ) / 2)
    (hp : ∀ j, 0 < j → P.real (E j) ≤ Real.exp (-a * ((j : ℝ) + 1)))
    (A : Set Ω) (hA : ∀ x ∈ A, ∃ S : Finset ℕ, q ≤ S.card ∧
      ∀ j ∈ S, 0 < j ∧ j < K ∧ x ∈ E j) : P.real A ≤ Real.exp (-(a * q / 2)) := by
  classical
  let l := q / 2 + 1
  let w (j : ℕ) := (E (l + j)).indicator (fun _ ↦ (1 : ℝ))
  let W := fun x ↦ ∑ j ∈ range K, w j x
  have hint (j : ℕ) : Integrable (w j) P := (integrable_const 1).indicator (hm _)
  have hn (j : ℕ) (x : Ω) : 0 ≤ w j x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hW : Integrable W P := integrable_finsetSum _ (fun j _ ↦ hint j)
  have hWn (x : Ω) : 0 ≤ W x := sum_nonneg fun j _ ↦ hn j x
  have hinc : A ⊆ {x | (q : ℝ) / 2 ≤ W x} := by
    intro x hx
    obtain ⟨S, hc, hS⟩ := hA x hx
    let near := S.filter fun j ↦ j < l
    let far := S.filter fun j ↦ l ≤ j
    have hc1 : near.card ≤ q / 2 := by
      have h := card_le_card_of_injOn (s := near) (t := range (q/2)) (fun j ↦ j-1)
        (by intro j hj; obtain ⟨hj,hj'⟩ := mem_filter.mp hj
            have := (hS j hj).1
            exact mem_range.mpr (by change j - 1 < q / 2; dsimp [l] at hj'; omega))
        (by intro i hi j hj hij
            have := (hS i (mem_filter.mp hi).1).1; have := (hS j (mem_filter.mp hj).1).1
            change i - 1 = j - 1 at hij; omega)
      simpa using h
    have hc2 : near.card + far.card = S.card := by
      simpa [near, far, not_lt] using card_filter_add_card_filter_not (s := S) (fun j ↦ j < l)
    let T := (range K).filter fun j ↦ x ∈ E (l + j)
    have hfar : far.card ≤ T.card := card_le_card_of_injOn (fun j ↦ j-l)
      (by intro j hj; obtain ⟨hs, hj'⟩ := mem_filter.mp hj
          obtain ⟨_, hk, he⟩ := hS j hs
          refine mem_filter.mpr ⟨mem_range.mpr (by change j - l < K; omega), ?_⟩
          simpa [Nat.add_sub_cancel' hj'] using he)
      (by intro i hi j hj hij
          have h1 : l ≤ i := (mem_filter.mp hi).2; have h2 : l ≤ j := (mem_filter.mp hj).2
          change i - l = j - l at hij; omega)
    have hw : W x = (T.card : ℝ) := by
      simp only [W, w, Set.indicator_apply, T, card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
    change (q : ℝ) / 2 ≤ W x
    rw [hw, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show q ≤ T.card * 2 by omega)
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ hWn) hW ((q : ℝ)/2)
  have hInt : ∫ x, W x ∂P = ∑ j ∈ range K, P.real (E (l + j)) := by
    change (∫ x, ∑ j ∈ range K, w j x ∂P) = _
    rw [integral_finsetSum _ (fun j _ ↦ hint j)]
    congr 1; ext j; simp [w, hm]
  have hb := geom_tail a l K
  have heach := sum_le_sum (s := range K) (fun j _ ↦ hp (l + j) (by dsimp [l]; omega))
  have hh : (q : ℝ) / 2 ≤ (l : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show q ≤ l * 2 by dsimp [l]; omega)
  have htail := Real.exp_le_exp.mpr (show -a * (l : ℝ) ≤ -(a * q / 2) by nlinarith)
  have hP := measureReal_mono (μ := P) hinc (measure_ne_top _ _)
  rw [hInt] at hmark
  have h' := mul_le_mul_of_nonneg_left (hmark.trans heach) ha.le
  have h'' := mul_le_mul_of_nonneg_right hq (measureReal_nonneg (μ := P)
    (s := {x | (q : ℝ) / 2 ≤ W x}))
  push_cast at hb h'
  nlinarith

private theorem one_le_logb_arms (hk : 2 ≤ K) : 1 ≤ Real.logb 2 K := by
  simpa [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] using Real.logb_le_logb_of_le
    (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ K by exact_mod_cast hk)

private theorem twice_clog_le_three_logb (hk : 2 ≤ K) :
    2 * (Nat.clog 2 K : ℝ) ≤ 3 * Real.logb 2 K := by
  let R := Nat.clog 2 K
  have hpow : 2 ^ (2 * R) ≤ K ^ 3 := by
    have hpred : 2 ^ (R-1) < K := Nat.pow_pred_clog_lt_self 2 (by omega)
    by_cases h : 3 ≤ R
    · calc
        2 ^ (2*R) ≤ 2 ^ ((R-1)*3) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ (R-1)) ^ 3 := pow_mul _ _ _
        _ ≤ K ^ 3 := Nat.pow_le_pow_left hpred.le _
    · by_cases h2 : R = 2
      · have h3 : 3 ≤ K := by
          have h' := hpred
          rw [h2] at h'
          norm_num at h'
          omega
        simpa only [h2] using (show 2 ^ (2 * 2) ≤ K ^ 3 from
          (show 2 ^ (2 * 2) ≤ 3 ^ 3 by decide).trans (Nat.pow_le_pow_left h3 _))
      · calc
          2 ^ (2*R) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
          _ ≤ K ^ 3 := Nat.pow_le_pow_left hk _
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show (0:ℝ) < 2 ^ (2*R) by positivity) (show (2:ℝ) ^ (2*R) ≤ (K:ℝ)^3 by exact_mod_cast hpow)
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), R] using h

private lemma mean_bounds (hν : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc 0 1) (i : Fin K) :
    0 ≤ ν.mean i ∧ ν.mean i ≤ 1 := by
  have hi : Integrable (fun y : ℝ ↦ y) (ν.law i) := Integrable.of_bound
    measurable_id.aestronglyMeasurable 1 ((hν i).mono fun y hy ↦ by simpa [abs_of_nonneg hy.1]
      using hy.2)
  refine ⟨integral_nonneg_of_ae ((hν i).mono fun y hy ↦ hy.1), ?_⟩
  simpa [StochasticBandit.mean] using integral_mono_ae hi (integrable_const (1 : ℝ))
    ((hν i).mono fun y hy ↦ hy.2)

private theorem arms_le_gapComplexity [NeZero K] (hk : 2 ≤ K)
    (hν : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc 0 1)
    (o : Equiv.Perm (Fin K)) (hbest : ∀ i ≠ o 0, ν.mean i < ν.mean (o 0)) :
    (K : ℝ) ≤ SuccessiveRejects.gapComplexity ν o := by
  let j : Fin K := ⟨K - 1, by omega⟩
  have hj : j ≠ 0 := by intro h; have := congrArg Fin.val h; change K-1 = 0 at this; omega
  have hn : (j.val : ℝ) + 1 = K := by exact_mod_cast (show j.val + 1 = K by dsimp [j]; omega)
  let D := ν.mean (o 0) - ν.mean (o j)
  have hD : 0 < D := sub_pos.mpr (hbest _ (o.injective.ne hj))
  have hD1 : D ≤ 1 := by dsimp [D]; linarith [(mean_bounds hν (o 0)).2, (mean_bounds hν (o j)).1]
  apply le_trans _ (le_sup' (fun i : Fin K ↦ (i.val+1 : ℝ) / (ν.mean (o 0) - ν.mean (o i))^2)
    (mem_univ j))
  rw [hn, le_div_iff₀ (sq_pos_of_pos hD)]
  have hs : D ^ 2 ≤ 1 := by nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hD1)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg K : (0 : ℝ) ≤ K) hs

private theorem scale_bound {T m q : ℕ} (hk : 2 ≤ K) (hm : 0 < m) (hmK : m ≤ K)
    (hmq : m ≤ 2 * q) {H : ℝ} (hKH : (K : ℝ) ≤ H)
    (hx : 1 ≤ (T : ℝ) / (8 * H * Real.logb 2 K)) :
    (T : ℝ) / (8 * H * Real.logb 2 K) ≤ ((T / (m * Nat.clog 2 K) : ℕ) : ℝ) / H * q / 2 := by
  let R := Nat.clog 2 K
  let L := Real.logb 2 K
  let s := T / (m*R)
  let x := (T : ℝ) / (8 * H * L)
  have hR : 0 < R := Nat.clog_pos (by decide) (by omega)
  have hL : 0 < L := zero_lt_one.trans_le (one_le_logb_arms hk)
  have hH : 0 < H := (show (0:ℝ) < K by exact_mod_cast (show 0 < K by omega)).trans_le hKH
  have hmH : (m:ℝ) ≤ H := (Nat.cast_le.mpr hmK).trans hKH
  have hX : x * (8 * H * L) = T := div_mul_cancel₀ _ (by positivity)
  have hrem := Nat.mod_lt T (Nat.mul_pos hm hR)
  have hdiv := Nat.mod_add_div T (m*R)
  have ht : T ≤ (s+1) * m * R := by dsimp [s]; nlinarith
  have ht' : (T:ℝ) ≤ ((s:ℝ)+1) * (m:ℝ) * (R:ℝ) := by exact_mod_cast ht
  have hround : 2 * (R:ℝ) ≤ 3 * L := twice_clog_le_three_logb hk
  have hcancel : (16 * H * x) * L ≤ (3 * ((s:ℝ)+1) * (m:ℝ)) * L := by
    nlinarith [mul_le_mul_of_nonneg_left hround (show 0 ≤ ((s:ℝ)+1)*(m:ℝ) by positivity)]
  have h1 := (mul_le_mul_iff_left₀ hL).mp hcancel
  have h2 : 4 * H * x ≤ (s:ℝ)*m := by
    have hx' : 1 ≤ x := hx
    nlinarith [mul_nonneg hH.le (sub_nonneg.mpr hx')]
  have h3 := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ 2*(q:ℝ) by exact_mod_cast hmq)
    (Nat.cast_nonneg s : (0:ℝ) ≤ s)
  change x ≤ (s:ℝ)/H*q/2
  rw [div_mul_eq_mul_div, div_div, le_div_iff₀ (by positivity)]
  linarith

/- A necessary witness for an erroneous halving phase is the simultaneous overtake of its best
arm by at least $\lceil m/2\rceil$ distinct suboptimal arms in a fresh block. Here the comparison
uses the entire array of independent potential rewards, without conditioning on prior selections.
-/
private theorem measureReal_phase_le [NeZero K] {T m q : ℕ} (hk : 2 ≤ K) (hm : 0 < m) (hmK : m ≤ K)
    (hmq : m ≤ 2 * q) (hν : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc 0 1)
    (o : Equiv.Perm (Fin K)) (hbest : ∀ i ≠ o 0, ν.mean i < ν.mean (o 0))
    (b : ℕ) (A : Set (ℕ → Fin K → ℝ))
    (hw : ∀ X ∈ A, ∃ S : Finset (Fin K), q ≤ S.card ∧ ∀ i ∈ S, i ≠ o 0 ∧
      UCB.empMean (fun u ↦ X (b + u) (o 0)) (T / (m * Nat.clog 2 K)) ≤
        UCB.empMean (fun u ↦ X (b + u) i) (T / (m * Nat.clog 2 K)))
    (hx : 1 ≤ (T : ℝ) / (8 * SuccessiveRejects.gapComplexity ν o * Real.logb 2 K)) :
    (UCB.stackLaw ν).real A ≤ Real.exp (-((T : ℝ) /
      (8 * SuccessiveRejects.gapComplexity ν o * Real.logb 2 K))) := by
  classical
  let H := SuccessiveRejects.gapComplexity ν o
  let s := T / (m*Nat.clog 2 K)
  let x := (T:ℝ) / (8*H*Real.logb 2 K)
  let a := (s:ℝ)/H
  have hKH := arms_le_gapComplexity hk hν o hbest
  have hH : 0 < H := (show (0:ℝ) < K by exact_mod_cast (show 0 < K by omega)).trans_le hKH
  have hscale : x ≤ a*q/2 := scale_bound hk hm hmK hmq hKH hx
  have hq : 1 ≤ a * q / 2 := hx.trans hscale
  have hs : 0 < s := Nat.pos_of_ne_zero fun he ↦ by norm_num [a, he] at hq
  have ha : 0 < a := div_pos (by exact_mod_cast hs) hH
  let E (j : ℕ) : Set (ℕ → Fin K → ℝ) := if hj : j < K then {X |
    UCB.empMean (fun u ↦ X (b + u) (o 0)) s ≤ UCB.empMean (fun u ↦ X (b + u) (o ⟨j,hj⟩)) s} else ∅
  have meas (i : Fin K) : Measurable (fun X : ℕ → Fin K → ℝ ↦
      UCB.empMean (fun u ↦ X (b + u) i) s) := (Finset.measurable_sum _ fun j _ ↦
        (measurable_pi_apply i).comp (measurable_pi_apply (b+j))).div_const _
  have me (j : ℕ) : MeasurableSet (E j) := by
    by_cases h : j < K
    · simpa [E,h] using measurableSet_le (meas (o 0)) (meas (o ⟨j,h⟩))
    · simp [E,h]
  have pb (j : ℕ) (hj : 0 < j) : (UCB.stackLaw ν).real (E j) ≤ Real.exp (-a * (j+1)) := by
    by_cases h : j < K
    · let i : Fin K := ⟨j,h⟩
      have hi : i ≠ 0 := by intro he; have := congrArg Fin.val he; change j=0 at this; omega
      have hD := sub_pos.mpr (hbest _ (o.injective.ne hi))
      have hc : (i.val+1 : ℝ) / (ν.mean (o 0) - ν.mean (o i))^2 ≤ H := le_sup'
        (fun z : Fin K ↦ (z.val+1 : ℝ)/(ν.mean (o 0)-ν.mean (o z))^2) (mem_univ i)
      have hr := (div_le_iff₀ (sq_pos_of_pos hD)).mp hc
      have hmul := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg s : (0:ℝ) ≤ s)
      have he := measureReal_batchComparison_le hν (o.injective.ne hi)
        (hbest _ (o.injective.ne hi)).le b s hs
      rw [show E j = _ from dite_eq_left h]
      refine he.trans (Real.exp_le_exp.mpr ?_)
      dsimp only [a,i] at *
      rw [← neg_div, div_mul_eq_mul_div, le_div_iff₀ hH]
      nlinarith
    · simp [E,h,(Real.exp_pos _).le]
  refine (measureReal_many_ranked_le E me a ha q K hq pb A ?_).trans (Real.exp_le_exp.mpr ?_)
  · intro X hX
    obtain ⟨S, hcard, hS⟩ := hw X hX
    let f (i : Fin K) := (o.symm i).val
    have hf : Function.Injective f := fun i j e ↦ o.symm.injective (Fin.ext e)
    refine ⟨S.image f, by simpa [card_image_of_injective _ hf] using hcard, ?_⟩
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨hne, he⟩ := hS i hi
    have h0 : 0 < f i := Nat.pos_of_ne_zero fun hz ↦ by
      have e : o.symm i = 0 := Fin.ext hz
      exact hne (o.symm_apply_eq.mp e)
    exact ⟨h0, (o.symm i).isLt, by simpa [f, E, (o.symm i).isLt] using he⟩
  · linarith

/- **Accumulated error from halving rounds.** Let $L=\log_2 K$ with $K\ge2$. If each of the
$\lceil L\rceil$ possible first-error events has probability at most $\exp(-x)$ whenever $x\ge1$,
the probability of any such error is at most $3L\exp(-x)$. For $x<1$ the assertion uses only
that the ambient measure is a probability measure.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th ICML, PMLR 28(3) (2013), pp. 1238–1246 (article), §4, Theorem 4.1,
[publisher's PDF](http://proceedings.mlr.press/v28/karnin13.pdf).
The source assumes a power-of-two arm count in its proof. -/
private theorem measureReal_firstError_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K : ℕ} (hK : 2 ≤ K) (x : ℝ) (E : ℕ → Set Ω) (A : Set Ω)
    (hA : A ⊆ ⋃ r ∈ range (Nat.clog 2 K), E r)
    (he : 1 ≤ x → ∀ r < Nat.clog 2 K, P.real (E r) ≤ Real.exp (-x)) :
    P.real A ≤ 3 * Real.logb 2 K * Real.exp (-x) := by
  have hL := one_le_logb_arms hK
  by_cases hx : 1 ≤ x
  · calc
      P.real A ≤ P.real (⋃ r ∈ range (Nat.clog 2 K), E r) :=
        measureReal_mono hA (measure_ne_top _ _)
      _ ≤ ∑ r ∈ range (Nat.clog 2 K), P.real (E r) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _r ∈ range (Nat.clog 2 K), Real.exp (-x) :=
        sum_le_sum fun r hr ↦ he hx r (mem_range.mp hr)
      _ = (Nat.clog 2 K : ℝ) * Real.exp (-x) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [twice_clog_le_three_logb hK,
        (Nat.cast_nonneg (Nat.clog 2 K) : (0:ℝ) ≤ Nat.clog 2 K)]) (Real.exp_pos _).le
  · apply (show P.real A ≤ 1 by simp).trans
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos x), one_mul]
    exact (Real.exp_le_exp.mpr (le_of_not_ge hx)).trans (by linarith [Real.exp_one_lt_three])

private theorem survivorCount_le_arms (k r : ℕ) : survivorCount k r ≤ k := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => change (survivorCount k r + 1) / 2 ≤ k; omega

/-- **Risk of the final survivor on reward stacks.** Fix $K\ge2$ arms and an integer budget
$T\ge0$. Each arm's stack contains i.i.d. draws from its law on $[0,1]$, independently across
arms. Run sequential halving for $R=\lceil\log_2 K\rceil$ phases. With $m$ survivors, score each
by the average of its next $\lfloor T/(mR)\rfloor$ unused stack entries, or zero for an empty
batch. Keep the $\lceil m/2\rceil$ highest-scoring arms, favoring smaller physical indices in ties.
Let $a_1,\ldots,a_K$ enumerate the arms with the unique best arm first. For means $\mu_{a_j}$,
write $\Delta_j=\mu_{a_1}-\mu_{a_j}$ and $H=\max_{2\le j\le K} j/\Delta_j^2$. Under the joint
reward-stack law, the probability that the final survivor differs from $a_1$ is at most

$$3\log_2 K\,\exp\!\left(-T/(8H\log_2 K)\right).$$

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th ICML, PMLR 28(3) (2013), pp. 1238–1246 (article); §2 (setting and $H_2$,
pp. 1239–1240); §4, Algorithm 2 (p. 1243)
and Theorem 4.1 (p. 1242), [publisher's PDF](http://proceedings.mlr.press/v28/karnin13.pdf).
For decreasing means $H$ is the paper's $H_2$. The source assumes a power-of-two arm count in its
proof and does not prescribe a tie rule. -/
theorem measureReal_stackRecommendation_ne_le [NeZero K] (hk : 2 ≤ K)
    (hν : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc 0 1) (T : ℕ) (o : Equiv.Perm (Fin K))
    (hbest : ∀ i ≠ o 0, ν.mean i < ν.mean (o 0)) :
    (UCB.stackLaw ν).real {X | stackRecommendation T X ≠ o 0} ≤ 3 * Real.logb 2 K *
      Real.exp (-((T : ℝ) / (8 * SuccessiveRejects.gapComplexity ν o * Real.logb 2 K))) := by
  let m := survivorCount K
  let E := fun r ↦ {X | o 0 ∈ survivorSet K T X r ∧ o 0 ∉ survivorSet K T X (r + 1)}
  refine measureReal_firstError_le (UCB.stackLaw ν) hk _ E _ ?_ ?_
  · intro X hX
    have hn : stackRecommendation T X ≠ o 0 := hX
    obtain ⟨r, hr, hin, hout⟩ := exists_phase_of_stackRecommendation_ne hn
    exact Set.mem_iUnion₂.mpr ⟨r, mem_range.mpr hr, hin, hout⟩
  · intro hx r _
    refine measureReal_phase_le (T := T) (m := m r) (q := (m r + 1) / 2) hk
      (survivorCount_pos (by omega : 1 ≤ K) r) (survivorCount_le_arms K r) (by omega) hν
      o hbest (stackOffset K T r) (E r) ?_ hx
    intro X hX
    obtain ⟨W, hcard, hcomp⟩ := exclusion_witness T r X (o 0) hX.1 hX.2
    refine ⟨W, hcard, fun j hj ↦ ?_⟩
    obtain ⟨hne, hscore⟩ := hcomp j hj
    exact ⟨hne, by simpa only [phaseScore, phaseLength, numPhases, UCB.empMean, m] using hscore⟩

/-- **Probability of deploying the wrong arm after sequential halving.** Consider a stochastic
bandit with $K\ge2$ arms, independent draws in $[0,1]$, and integer pull budget $T\ge0$.
In each of $R=\lceil\log_2 K\rceil$ phases with $m$ active arms, pull each active arm
$\lfloor T/(mR)\rfloor$ times, scoring each arm by its own fresh phase mean (zero on an empty
batch). Retain the $\lceil m/2\rceil$ greatest scores, breaking ties toward smaller physical arm
indices. Enumerate the arms as $a_1,\ldots,a_K$ with the unique
best arm first. For gaps $\Delta_j=\mu_{a_1}-\mu_{a_j}$ and $H=\max_{2\le j\le K}j/\Delta_j^2$,
the final survivor $J$, computed from the observed arm–reward history, satisfies

$$\Pr(J\ne a_1)\le3\log_2 K\,\exp\!\left(-T/(8H\log_2 K)\right).$$

The probability is under the canonical law of the sequential-halving policy run for $T$ rounds.
If the schedule uses fewer than $T$ pulls, only the scheduled exploration rounds determine $J$.
When the means are ordered decreasingly, $H$ is the ordered-gap complexity $H_2$.

Source: Z. Karnin, T. Koren and O. Somekh, *Almost Optimal Exploration in Multi-Armed Bandits*,
Proceedings of the 30th ICML, PMLR 28(3) (2013), pp. 1238–1246 (article); §2 (setting and $H_2$,
pp. 1239–1240); §4, Algorithm 2 (p. 1243)
and Theorem 4.1 (p. 1242), [publisher's PDF](http://proceedings.mlr.press/v28/karnin13.pdf). The
source simplifies its proof by assuming a power-of-two arm count; this statement includes arbitrary
arm counts and floored per-arm allocations. The source does not prescribe a tie rule. -/
theorem measureReal_histRecommendation_ne_le [NeZero K] (hk : 2 ≤ K)
    (hν : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc 0 1) (T : ℕ) (o : Equiv.Perm (Fin K))
    (hbest : ∀ i ≠ o 0, ν.mean i < ν.mean (o 0)) :
    (canonicalLaw ν (policy T) T).real {h | histRecommendation T h ≠ o 0} ≤
      3 * Real.logb 2 K *
        Real.exp (-((T : ℝ) / (8 * SuccessiveRejects.gapComplexity ν o * Real.logb 2 K))) := by
  let B : Set (Fin K) := {i | i ≠ o 0}
  have hB : MeasurableSet B := (measurableSet_singleton (o 0)).compl
  have he := congrArg (fun P : Measure (Fin K) ↦ P.real B)
    (map_histRecommendation_canonicalLaw ν T (n := T) (budgetUsed_le K T))
  change ((canonicalLaw ν (policy T) T).map (histRecommendation T)).real B =
    ((UCB.stackLaw ν).map (stackRecommendation T)).real B at he
  rw [map_measureReal_apply (measurable_histRecommendation T T) hB,
    map_measureReal_apply (measurable_stackRecommendation T) hB] at he
  change (canonicalLaw ν (policy T) T).real {h | histRecommendation T h ≠ o 0} =
    (UCB.stackLaw ν).real {X | stackRecommendation T X ≠ o 0} at he
  exact he.trans_le (measureReal_stackRecommendation_ne_le hk hν T o hbest)

end Cslib.MachineLearning.Bandit.SequentialHalving
