/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace InformationTheory

open MeasureTheory Real Finset Set
open scoped unitInterval ENNReal

/-- **Exact squared risk of the maximum for a uniform endpoint.**
Let $\theta>0$ and $N=n+1$. Model $N$ observations of the uniform law on $[0,\theta]$ as
$\theta U_1,\dots,\theta U_N$, where $U_1,\dots,U_N$ are independent and uniform on $[0,1]$,
and estimate the unknown endpoint $\theta$ by the largest observation $\theta\max_i U_i$.
For every $t$ with $0\le t\le1$, the probability that this maximum is at most $\theta t$ is
$t^N$, and its expected squared error $E(\theta-\theta\max_i U_i)^2$ is exactly
$2\theta^2/((N+1)(N+2))$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §31.1, Example 31.2, p. 596, for the model, the maximum estimator and its
$1/N^2$ rate; the distribution function and the exact risk are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_endpoint_maximum (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    let N := n+1
    let μ := Measure.pi (fun _ : Fin (n+1) => (volume : Measure I))
    let m := fun x : Fin (n+1) → I => (Finset.univ.sup' Finset.univ_nonempty x : I)
    (∀ t : I, μ.real {x | θ*(m x:ℝ) ≤ θ*(t:ℝ)} = (t:ℝ)^N) ∧
      (∫ x, (θ-θ*(m x:ℝ))^2 ∂μ) = 2*θ^2/((N+1:ℝ)*(N+2)) := by
  intro N μ m
  have cdf (t : I) : μ.real {x | m x ≤ t} = (t:ℝ)^N := by
    have eq : {x : Fin (n+1) → I | m x ≤ t} = Set.univ.pi (fun _ => Set.Iic t) := by
      ext x; simp [m,Finset.sup'_le_iff]; rfl
    rw [eq,measureReal_def,Measure.pi_pi]
    simp [unitInterval.volume_Iic,N,ENNReal.toReal_pow,ENNReal.toReal_ofReal t.2.1]
  have mm : Measurable (fun x => (m x:ℝ)) := by dsimp [m]; fun_prop
  let M := fun x => (m x:ℝ)
  have mi k : Integrable (fun x => (M x)^k) μ :=
    Integrable.of_bound (by fun_prop (disch := exact mm)) 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (m x).2.1 _)]
      exact pow_le_one₀ (m x).2.1 (m x).2.2)
  have moment (k : ℕ) (hk : 0<k) : (∫ x, (M x)^k ∂μ) = (N:ℝ)/(N+k) := by
    have nn : 0 ≤ᵐ[μ] fun x => (M x)^k := ae_of_all _ fun x => pow_nonneg (m x).2.1 _
    have ub : (fun x => (M x)^k) ≤ᵐ[μ] (fun _ => (1:ℝ)) :=
      ae_of_all _ fun x => pow_le_one₀ (m x).2.1 (m x).2.2
    rw [(mi k).integral_eq_integral_Ioc_meas_le nn ub]
    have tail t (ht : t ∈ Set.Ioc (0:ℝ) 1) : μ.real {x | t ≤ (M x)^k} = 1-t^((N:ℝ)/k) := by
      let u := t^(1/(k:ℝ)); have u0 : 0<u := rpow_pos_of_pos ht.1 _
      have u1 : u≤1 := rpow_le_one ht.1.le ht.2 (by positivity)
      have uk : u^k=t := by dsimp [u]; rw [← rpow_natCast,← rpow_mul ht.1.le]; simp [hk.ne']
      have ltprob : μ.real {x | M x < u} = u^N := by
        have eq : {x | M x < u} =
            Set.univ.pi (fun _ : Fin (n+1) => Set.Iio (⟨u,u0.le,u1⟩ : I)) := by
          ext x; change Finset.univ.sup' Finset.univ_nonempty x < (⟨u,u0.le,u1⟩ : I) ↔ _
          simp [Finset.sup'_lt_iff]
        rw [eq,measureReal_def,Measure.pi_pi]
        simp [unitInterval.volume_Iio,N,ENNReal.toReal_pow,ENNReal.toReal_ofReal u0.le]
      have seteq : {x | t ≤ (M x)^k} = {x | M x<u}ᶜ := by
        ext x; simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,not_lt]; rw [← uk]
        exact pow_le_pow_iff_left₀ u0.le (m x).2.1 hk.ne'
      rw [seteq,probReal_compl_eq_one_sub (measurableSet_lt mm measurable_const),ltprob]; congr 1
      dsimp [u]; rw [← rpow_natCast,← rpow_mul ht.1.le]; congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioc tail,← intervalIntegral.integral_of_le zero_le_one]
    have h : 0 ≤ (N:ℝ)/k := by positivity
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_rpow_const h).intervalIntegrable _ _),integral_rpow (Or.inl (by linarith)),
      intervalIntegral.integral_const]
    have Np : 0<(N:ℝ) := by dsimp [N]; positivity
    norm_num [zero_rpow (by linarith : (N:ℝ)/k+1≠0)]; field_simp; ring
  refine ⟨fun t => by simp only [mul_le_mul_iff_right₀ hθ]; exact cdf t,?_⟩
  have eq x : (θ-θ*(m x:ℝ))^2 = θ^2*(M x)^2-2*θ^2*(M x)^1+θ^2 := by dsimp [M]; ring
  simp_rw [eq]
  have si : Integrable (fun x => θ^2*M x^2-2*θ^2*M x^1) μ :=
    ((mi 2).const_mul _).sub ((mi 1).const_mul _)
  rw [integral_add si (integrable_const _),integral_sub ((mi 2).const_mul _) ((mi 1).const_mul _),
    integral_const_mul,integral_const_mul,moment 1 (by decide),moment 2 (by decide),integral_const]
  simp only [probReal_univ,smul_eq_mul,one_mul,Nat.cast_one,Nat.cast_ofNat]
  have Np : 0<(N:ℝ) := by dsimp [N]; positivity
  field_simp; ring

end InformationTheory
