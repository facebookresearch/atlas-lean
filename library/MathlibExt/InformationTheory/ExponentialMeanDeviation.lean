/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GammaSum
public import Mathlib.Probability.Distributions.Exponential
import MathlibExt.Probability.Distributions.PoissonGamma
import MathlibExt.NumberTheory.BinomialProductAsymptoticsTendstoProdMultinomialDiv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real Finset Filter Set MetaMathlibExt
open scoped Topology

/-- **The upper large-deviation exponent of an exponential sample mean is explicit.**
For independent unit-rate exponential observations and a fixed threshold $g\ge1$, the
probability that the first $n>0$ observations have average at least $g$ is
$e^{-ng}\sum_{j=0}^{n-1}(ng)^j/j!$. Its negative natural logarithm divided by $n$ converges
to $g-1-\log g$. This includes the mean threshold, where the exponential rate is zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.21(a–d), (III.6)–(III.7), p. 334, asks to prove
the exponential-sample large-deviation formula despite the restricted moment domain. The
finite Poisson sum and the explicit upper-tail rate for $g\ge1$ are proved here via the
Erlang law and factorial estimates.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exponential_mean_deviation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (ind : iIndepFun X P)
    (law : ∀ i, HasLaw (X i) (expMeasure 1) P) (g : ℝ) (hg : 1 ≤ g) :
    let tail := fun (n : ℕ) => P.real {ω | (n:ℝ)*g ≤ ∑ i ∈ range n,X i ω}
    (∀ n : ℕ, 0<n → tail n = ∑ j ∈ range n, exp (-(n:ℝ)*g)*((n:ℝ)*g)^j / j.factorial) ∧
      Tendsto (fun n : ℕ => -log (tail n)/(n:ℝ)) atTop (𝓝 (g-1-log g)) := by
  intro tail
  have gp : 0 < g := by linarith
  have sumlaw (k : ℕ) : HasLaw (∑ i ∈ range (k+1), X i) (gammaMeasure ((k:ℝ)+1) 1) P := by
    induction k with
    | zero => simpa [expMeasure] using law 0
    | succ k ih =>
      rw [sum_range_succ];push_cast
      exact IndepFun.hasLaw_add_gammaMeasure (by positivity) zero_lt_one zero_lt_one ih (law _)
        (ind.indepFun_sum_range_succ₀ (fun i => (law i).aemeasurable) (k+1))
  have formula (n : ℕ) (hn : 0<n) :
      tail n = ∑ j ∈ range n,exp (-(n:ℝ)*g)*((n:ℝ)*g)^j/j.factorial := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let a := (k:ℝ)+1
    let x := a*g
    have h := (sumlaw k).measureReal_eq (p := fun y => x≤y) measurableSet_Ici
    have he : tail (k+1) = (gammaMeasure a 1).real (Set.Ici x) := by
      have eval (ω : Ω) : (∑ i ∈ range (k+1),X i) ω=∑ i ∈ range (k+1),X i ω :=
        Finset.sum_apply _ _ _
      change P.real {ω | (((k+1:ℕ):ℝ)*g) ≤ ∑ i ∈ range (k+1), X i ω} = _
      simpa only [eval,Nat.cast_add,Nat.cast_one,a,x,Set.Ici] using h
    have ac : gammaMeasure a 1 ≪ volume := withDensity_absolutelyContinuous _ _
    have aevol : Set.Ici x =ᵐ[volume] Set.Ioi x := Ioi_ae_eq_Ici.symm
    have aeG : Set.Ici x =ᵐ[gammaMeasure a 1] Set.Ioi x := ac.ae_le aevol
    have eq : (gammaMeasure a 1).real (Ici x)=(gammaMeasure a 1).real (Ioi x) :=
      congrArg ENNReal.toReal (measure_congr aeG)
    rw [he,eq,gammaMeasure_real_Ioi_poissonCDF k zero_lt_one
      (mul_nonneg (by dsimp [a];positivity) gp.le)]
    simp only [poissonCDF,one_mul,Nat.cast_succ,a,neg_mul]
  refine ⟨formula,?_⟩
  let term := fun (n j : ℕ) => exp (-(n:ℝ)*g)*((n:ℝ)*g)^j/j.factorial
  have tpos n j (hn : 0<n) : 0<term n j := by dsimp [term];positivity
  have step n j : term n (j+1)*((j:ℝ)+1)=term n j*((n:ℝ)*g) := by
    dsimp only [term];rw [pow_succ,Nat.factorial_succ];push_cast;field_simp
  have bracket n (hn : 0<n) : term n n/g ≤ tail n ∧ tail n ≤ n*term n n := by
    have nr : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    have mono (k : ℕ) (hk : k≤n) : term n k ≤ term n n := by
      have m : ∀ j, j+1≤n → term n j≤term n (j+1) := by
        intro j hj;apply (le_of_mul_le_mul_right _ (by positivity : 0<(j:ℝ)+1))
        rw [step];apply mul_le_mul_of_nonneg_left _ (tpos _ _ hn).le
        calc _ ≤ (n:ℝ) := by exact_mod_cast hj
             _ ≤ _ := le_mul_of_one_le_right nr.le hg
      exact (monotoneOn_of_le_succ (s := Set.Iic n) Set.ordConnected_Iic
        (fun j _ _ hj => m j hj)) hk (le_refl n) hk
    have pred : n-1+1=n := by omega
    have last := step n (n-1);rw [pred,Nat.cast_sub hn,Nat.cast_one,sub_add_cancel] at last
    have eq : term n n/g=term n (n-1) := by
      apply (div_eq_iff gp.ne').mpr
      nlinarith [mul_left_cancel₀ nr.ne'
        (show (n:ℝ)*term n n=(n:ℝ)*(term n (n-1)*g) by linarith only [last])]
    rw [formula n hn];change _ ≤ ∑ j ∈ range n,term n j ∧ _
    refine ⟨eq.trans_le (single_le_sum (f := term n) (fun j _ => (tpos n j hn).le)
      (mem_range.mpr (by omega : n-1<n))),?_⟩
    change (∑ j ∈ range n,term n j) ≤ n*term n n
    simpa [nsmul_eq_mul] using sum_le_sum (s := range n) fun j hj => mono j (mem_range.mp hj).le
  let a := g-1-log g
  let err := fun n : ℕ => log (2*π*n)/2+stirlingRemainder n
  have val n (hn : 0<n) : -log (term n n)=(n:ℝ)*a+err n := by
    have nr : (0:ℝ)<n := Nat.cast_pos.mpr hn
    dsimp only [term]
    rw [log_div (by positivity) (by positivity),log_mul (exp_ne_zero _) (by positivity),log_pow,
      log_mul nr.ne' gp.ne',log_exp,log_factorial_stirlingRemainder n hn];dsimp [a,err];ring
  have lg : Tendsto (fun n : ℕ => log n/(n:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have er : Tendsto (fun n => err n/(n:ℝ)) atTop (𝓝 0) := by
    have rem : Tendsto (fun n : ℕ => stirlingRemainder n/(n:ℝ)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0:ℝ)) tendsto_const_nhds
        (tendsto_const_div_atTop_nhds_zero_nat 1)
      · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
        exact div_nonneg ((by positivity : 0≤1/(12*(n:ℝ)+1)).trans
          (stirlingRemainder_bounds n hn).1) (Nat.cast_nonneg _)
      · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact (stirlingRemainder_bounds n hn).2.trans ((div_le_one (by positivity)).mpr
          (by linarith [show (1:ℝ)≤n by exact_mod_cast hn]))
    have c := tendsto_const_div_atTop_nhds_zero_nat (log (2*π))
    have h := (((c.add lg).div_const 2).add rem);simp only [add_zero,zero_div] at h
    apply h.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    dsimp [err];rw [log_mul (by positivity) (Nat.cast_pos.mpr hn).ne'];ring
  have lower := ((tendsto_const_nhds (x := a)).add er).sub lg
  have upper := ((tendsto_const_nhds (x := a)).add er).add
    (tendsto_const_div_atTop_nhds_zero_nat (log g))
  simp only [add_zero,sub_zero] at lower upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  all_goals filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  all_goals have nr : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  all_goals obtain ⟨l,u⟩ := bracket n hn
  · have z := log_le_log ((div_pos (tpos _ _ hn) gp).trans_le l) u
    rw [log_mul nr.ne' (tpos _ _ hn).ne'] at z
    field_simp [nr.ne'];linarith [val n hn]
  · have z := log_le_log (div_pos (tpos _ _ hn) gp) l
    rw [log_div (tpos _ _ hn).ne' gp.ne'] at z
    field_simp [nr.ne'];linarith [val n hn]

end InformationTheory
