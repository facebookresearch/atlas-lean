/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory ProbabilityTheory Real Set

/-- **Successive Gaussian resamplings multiply their correlations.**
Fix a vector $x$ in real Euclidean space and correlations $r,s\in[-1,1]$. Each step at
parameter $t$ scales the current vector by $t$ and adds an independent standard Gaussian
vector scaled by $\sqrt{1-t^2}$. Two steps at $r,s$ have the same law as one at $rs$.
Consequently the iterated average of any real measurable test integrable under the final
law equals its one-step average. This includes degenerate transitions at the endpoints.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.4, p. 370, which asks for the Gaussian noise semigroup
identity on the closed correlation interval. Equality of transition laws at each input and the
integrable-test version are proved here. -/
theorem gaussian_test_composition {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (r s : Set.Icc (-1 : ℝ) 1) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let step := fun (t : ℝ) (v z : EuclideanSpace ℝ (Fin n)) => t • v + sqrt (1-t^2) • z
    let double := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      step s (step r x p.1) p.2
    (μ.prod μ).map double = μ.map (step (r*s) x) ∧
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Measurable f → Integrable f (μ.map (step (r*s) x)) →
        (∫ z, ∫ w, f (step s (step r x z) w) ∂μ ∂μ) = ∫ z, f (step (r*s) x z) ∂μ := by
  intro μ step double
  let V := EuclideanSpace ℝ (Fin n)
  let a := (s:ℝ)*sqrt (1-(r:ℝ)^2); let b := sqrt (1-(s:ℝ)^2)
  let c := sqrt (1-((r:ℝ)*s)^2); let center := ((r:ℝ)*s) • x
  have sq (t : Set.Icc (-1:ℝ) 1) : (t:ℝ)^2≤1 := by
    have H := mul_nonneg (show 0≤1+(t:ℝ) by linarith [t.property.1]) (sub_nonneg.mpr t.property.2)
    nlinarith only [H]
  have rsq := sq r; have ssq := sq s
  have ab : a^2+b^2=c^2 := by
    dsimp only [a,b,c]; rw [mul_pow,sq_sqrt (sub_nonneg.mpr rsq),sq_sqrt (sub_nonneg.mpr ssq),
      sq_sqrt (by rw [mul_pow]
                  nlinarith only [mul_le_mul rsq ssq (sq_nonneg _) zero_le_one])]; ring
  let comb (p : V × V) := a • p.1+b • p.2
  have mc : Measurable comb := by fun_prop
  have coef : (μ.prod μ).map comb=μ.map (c • ·) := by
    apply Measure.ext_of_charFun; funext v
    have ind := indepFun_prod (μ := μ) (ν := μ) (X := fun z : V => a • z)
      (Y := fun z : V => b • z) (by fun_prop) (by fun_prop)
    rw [show comb=(fun p : V × V => a • p.1+b • p.2) from rfl,
      ind.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop)]
    change charFun ((μ.prod μ).map (fun z : V × V => a • z.1)) v *
      charFun ((μ.prod μ).map (fun z : V × V => b • z.2)) v = charFun (μ.map (c • ·)) v
    rw [charFun_map_smul_comp (f := Prod.fst) measurable_fst.aemeasurable,
      charFun_map_smul_comp (f := Prod.snd) measurable_snd.aemeasurable,
      (measurePreserving_fst (μ := μ) (ν := μ)).map_eq,
      (measurePreserving_snd (μ := μ) (ν := μ)).map_eq,charFun_map_smul]
    have chi (t : V) : charFun μ t=Complex.exp (-(‖t‖:ℂ)^2/2) :=
      charFun_stdGaussian (E := EuclideanSpace ℝ (Fin n)) t
    rw [chi,chi,chi, ← Complex.exp_add]; congr 1; norm_cast
    simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    nlinarith only [congrArg (· * ‖v‖^2) ab]
  have eq : double=(fun v : V => center+v) ∘ comb := by
    funext p; dsimp [double,step,center,comb,a,b]; module
  have md : Measurable double := by rw [eq]; exact (measurable_const.add measurable_id).comp mc
  have ms : Measurable (step (r*s) x) := by dsimp only [step]; fun_prop
  have law : (μ.prod μ).map double=μ.map (step (r*s) x) := by
    have add : Measurable (fun t : V => center+t) := by fun_prop
    rw [eq, ← Measure.map_map add mc,coef,Measure.map_map add (by fun_prop)]; rfl
  refine ⟨law,?_⟩; intro f F integr
  have H : Integrable (f ∘ double) (μ.prod μ) := (integrable_map_measure F.aestronglyMeasurable
    md.aemeasurable).mp (by rw [law]; exact integr)
  calc
    _ = ∫ p,f (double p) ∂(μ.prod μ) := (integral_prod (f ∘ double) H).symm
    _ = ∫ v,f v ∂((μ.prod μ).map double) :=
      (integral_map md.aemeasurable F.aestronglyMeasurable).symm
    _ = _ := by rw [law,integral_map ms.aemeasurable F.aestronglyMeasurable]

end MathlibExt.Complexity
