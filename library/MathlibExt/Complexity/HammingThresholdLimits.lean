/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.Probability.LocalDeMoivreLaplace
public import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Filter Finset Set MeasureTheory ProbabilityTheory BooleanCube Asymptotics
open scoped Topology BigOperators ENNReal
noncomputable section

private abbrev ν := bernoulliMeasure true false (⟨1/2,by norm_num,by norm_num⟩ : Set.Icc (0:ℝ) 1)
private abbrev μ (n : ℕ) := Measure.pi (fun _ : Fin n => ν)
private def Z (n : ℕ) (x : BoolCube n) := (sqrt n)⁻¹*∑ i,cubeVal (x i)
private def thresh (t : ℝ) (n : ℕ) (x : BoolCube n) : ℝ := if t<Z n x then 1 else 0
private lemma massLimit (t : ℝ) :
    Tendsto (fun n => 𝔼 x,thresh t n x) atTop (𝓝 ((gaussianReal 0 1).real (Ioi t))) := by
  classical
  let P (n : ℕ) : ProbabilityMeasure ℝ := ⟨(μ n).map (Z n),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩
  have m : Measurable cubeVal := measurable_of_finite _
  have lim : Tendsto P atTop (𝓝 G) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2; intro v
    have h := tendsto_charFun_inv_sqrt_mul_pow (P := ν) m.aemeasurable
      (by norm_num [ν,integral_bernoulliMeasure])
      (by norm_num [ν,integral_bernoulliMeasure,Pi.pow_apply]) v
    change Tendsto (fun n => charFun ((μ n).map (Z n)) v) _ (𝓝 (charFun (gaussianReal 0 1) v))
    have eq (n : ℕ) : charFun ((μ n).map (Z n)) v=(charFun (ν.map cubeVal) ((sqrt n)⁻¹*v))^n := by
      have ev (i : Fin n) : (μ n).map (fun ω => cubeVal (ω i))=ν.map cubeVal := by
        have eq := (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
        calc
          _ = (Measure.map (Function.eval i) (μ n)).map cubeVal :=
            (Measure.map_map m (by fun_prop)).symm
          _ = _ := by rw [eq]
      change charFun ((μ n).map (fun x => (sqrt n)⁻¹*∑ i,cubeVal (x i))) v=_
      have ind := iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => cubeVal)
        (fun _ => m.aemeasurable)
      rw [charFun_map_mul_comp (measurable_of_finite _).aemeasurable,
        ind.charFun_map_fun_sum_eq_prod (fun _ => (measurable_of_finite _).aemeasurable)]
      simp [ev]
    simp_rw [eq]; simpa [charFun_gaussianReal,neg_div] using h
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto lim (E := Ioi t)
    (by simp [G])
  have realH := (NNReal.continuous_coe.tendsto _).comp H
  apply realH.congr'; filter_upwards [] with n
  change ((μ n).map (Z n)).real (Ioi t) = 𝔼 x,thresh t n x
  rw [measureReal_def,Measure.map_apply (measurable_of_finite _) measurableSet_Ioi]
  let A := (Z n) ⁻¹' Ioi t
  change (μ n).real A=_; rw [← integral_indicator_one (Set.toFinite A).measurableSet,
    integral_fintype (Integrable.of_finite),Fintype.expect_eq_sum_div_card,sum_div,card_boolCube]
  apply sum_congr rfl; intro x _
  have w b : ν ({b} : Set Bool)=((2:ℝ≥0∞)⁻¹) := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
    change ν.real {b}=_; cases b <;>
      norm_num [ν,bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  simp only [measureReal_def,Measure.pi_singleton,w,prod_const,card_univ,Fintype.card_fin];
  by_cases hx : t<Z n x <;> simp [A,thresh,hx,Set.indicator,div_eq_inv_mul,smul_eq_mul]
private def count {n : ℕ} (x : BoolCube n) := (univ.filter fun i => x i).card
private lemma slice n k : (∑ x : BoolCube n, if count x=k then (1:ℝ) else 0)=n.choose k := by
  classical
  let e : Finset (Fin n) ≃ BoolCube n :=
    {toFun := fun s i => decide (i∈s),invFun := fun x => univ.filter fun i => x i,
     left_inv := by intro s; ext; simp,right_inv := by intro x; funext i; simp}
  rw [← e.sum_comp]; have C s : count (e s)=s.card := by simp [count,e]
  simp_rw [C]; rw [sum_boole]; norm_cast
  have eq : (univ.filter fun s : Finset (Fin n) => s.card=k)=univ.powersetCard k := by ext; simp
  simp [eq]
private lemma tally {n : ℕ} (x : BoolCube n) : (∑ i,cubeVal (x i))=2*(count x:ℝ)-n := by
  have h i : cubeVal (x i)=2*(if x i then (1:ℝ) else 0)-1 := by cases x i <;> norm_num
  simp_rw [h]; rw [sum_sub_distrib, ← mul_sum]; simp [count]
private lemma singleton {n : ℕ} (t : ℝ)
    (pos : 0 ≤ ((n + 1 : ℕ) : ℝ) / 2 + t * sqrt ((n + 1 : ℕ) : ℝ) / 2) (i : Fin (n + 1)) :
    boolFourierCoeff (n+1) (thresh t (n+1)) {i} = (n.choose (localDMLIndex t (n+1)):ℝ)/2^(n+1) := by
  classical
  let k := localDMLIndex t (n+1)
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1) => Bool) i
  rw [boolFourierCoeff,card_boolCube, ← e.sum_comp,Fintype.sum_prod_type]; push_cast; congr 1
  rw [Fintype.sum_bool, ← sum_add_distrib, ← slice n k]; apply sum_congr rfl; intro y _
  have eq b : (∑ j,cubeVal (e (b,y) j))=cubeVal b+(2*(count y:ℝ)-n) := by
    rw [i.sum_univ_succAbove, ← tally]; simp [e,Fin.insertNthEquiv_apply]
  have e0 b : e (b,y) i=b := by simp [e,Fin.insertNthEquiv_apply]
  let h := ((n+1:ℕ):ℝ)/2+t*sqrt ((n+1:ℕ):ℝ)/2
  have low : (k:ℝ)≤h := Nat.floor_le pos
  have high : h<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have sq : 0<sqrt ((n+1:ℕ):ℝ) := by positivity
  simp only [thresh,Z,cubeChi_singleton,e0,eq,cubeVal_true,cubeVal_false,mul_one,mul_neg_one]
  simp only [← div_eq_inv_mul,lt_div_iff₀ sq]; dsimp only [h] at low high
  rcases lt_trichotomy (count y) k with l|l|l
  · have a : (count y:ℝ)+1≤k := by exact_mod_cast l
    split_ifs <;> push_cast at * <;> norm_num at * <;> first | omega | linarith
  · rw [l]; split_ifs <;> push_cast at * <;> norm_num at * <;> linarith
  · have a : (k:ℝ)+1≤count y := by exact_mod_cast l
    split_ifs <;> push_cast at * <;> norm_num at * <;> first | omega | linarith

/-- **Volume and singleton mass of a Hamming threshold converge to Gaussian quantities.**
For a fixed real $t$, a zero-one test on $n$ independent fair signs accepts exactly when
their sum divided by $\sqrt n$ exceeds $t$. Its mean tends to the standard normal upper-tail
probability at $t$. The sum of squares of its singleton Fourier coefficients tends to the
square of the standard normal density at $t$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 5.25, p. 125. The book states the upper-tail and first-level
limits for the strict threshold. The binomial slice and its finite-size normalization used to
prove the second limit are identified here. -/
theorem hamming_threshold_limits (t : ℝ) :
    let f := fun n (x : BoolCube n) => if t < (sqrt n)⁻¹*(∑ i, cubeVal (x i)) then (1 : ℝ) else 0
    Tendsto (fun n => 𝔼 x, f n x) atTop (𝓝 ((gaussianReal 0 1).real (Ioi t))) ∧
      Tendsto (fun n => ∑ i : Fin n, (boolFourierCoeff n (f n) {i})^2) atTop
        (𝓝 ((gaussianPDFReal 0 1 t)^2)) := by
  intro f; refine ⟨massLimit t,?_⟩
  let k := localDMLIndex t
  have lim := binomProbHalf_isEquivalent_fixedGaussian (m := id) (j := k) tendsto_id
    (localDMLIndex_standardized_tendsto t)
  have ratio := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 0] with n hn; dsimp; positivity)).mp lim
  have L : Tendsto (fun n : ℕ => sqrt (n:ℝ)*binomProbHalf n (k n)) atTop
      (𝓝 (sqrt (2/π)*exp (-t^2/2))) := by
    have H := ratio.mul_const (sqrt (2/π)*exp (-t^2/2)); rw [one_mul] at H
    apply H.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
    have N : 0<(n:ℝ) := by exact_mod_cast hn
    dsimp only [id_eq,Pi.div_apply]
    rw [show 2/(π*n)=(2/π)/(n:ℝ) by field_simp,sqrt_div (by positivity)]
    field_simp
  have T := L.mul ((localDMLIndex_ratio_half t).const_sub 1)
  have T2 := T.pow 2
  have phi : (sqrt (2/π)*exp (-t^2/2)*(1-(1/2:ℝ)))^2=(gaussianPDFReal 0 1 t)^2 := by
    simp [gaussianPDFReal_def,mul_pow]; field_simp
    nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [phi] at T2; apply T2.congr'
  filter_upwards [eventually_gt_atTop 0,
    (localDMLIndex_tendsto_atTop t).eventually (eventually_gt_atTop 0),
    (n_sub_localDMLIndex_tendsto_atTop t).eventually (eventually_gt_atTop 0)] with n hn hk hu
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; let j := k (m+1)
  have small : j≤m+1 := by change localDMLIndex t m.succ≤m.succ; omega
  have pos := (Nat.pos_of_floor_pos hk).le
  have eq (i : Fin (m+1)) : boolFourierCoeff (m+1) (f (m+1)) {i}=(m.choose j:ℝ)/2^(m+1) :=
    singleton t pos i
  have countEq : (m.choose j:ℝ)*(m+1)=(m+1).choose j*((m:ℝ)+1-j) := by
    have z := Nat.choose_mul_succ_eq m j
    simpa [Nat.cast_sub small] using congrArg (Nat.cast (R := ℝ)) z
  simp_rw [eq]; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (sqrt ((m+1:ℕ):ℝ)*binomProbHalf (m+1) j*(1-(j:ℝ)/(m+1:ℕ)))^2=_
  simp only [binomProbHalf,mul_pow,Nat.cast_succ]
  field_simp
  rw [sq_sqrt (show (0:ℝ)≤m+1 by positivity)]
  linear_combination ((m:ℝ)+1)*congrArg (fun z : ℝ => z^2) countEq.symm


end
end MathlibExt.Complexity
