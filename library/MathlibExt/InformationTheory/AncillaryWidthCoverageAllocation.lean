/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open MeasureTheory Set

/-- **Spending coverage on narrow uniform-location brackets minimizes expected length.**
Two independent readings uniform on an interval of known unit length leave a feasible location
bracket of width $w=1-|X_1-X_2|$. Take as inputs the width density $2w$ on the unit interval
and the conditional uniform distribution of the location's relative position in an equivariant
bracket given its width. A policy covering fraction $f$ of a bracket therefore costs length
$wf$. Fix $0<c<1$ and consider coverage fractions continuous on each side of $c$, allowing
different one-sided values there. For marginal coverage $c^2$, keeping
all brackets of width below $c$ and none above costs $2c^3/3$, less than the $2c^2/3$ paid
by imposing that same coverage at every width. The excess decomposes into two mismatch costs
and a term for any coverage delivered above the target.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (independent unit uniforms).
Proved here: the length-minimizing marginal coverage allocation and its exact excess cost.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ancillary_width_coverage_allocation (c : ℝ) (hc : c ∈ Ioo 0 1) :
    let E := fun (f g : ℝ → ℝ) => (∫ w in (0:ℝ)..c,2*w*f w)+(∫ w in c..1,2*w*g w)
    let L := fun (f g : ℝ → ℝ) => E (fun w => w*f w) (fun w => w*g w)
    E (fun _ => 1) (fun _ => 0)=c^2 ∧ L (fun _ => 1) (fun _ => 0)=2*c^3/3 ∧
      E (fun _ => c^2) (fun _ => c^2)=c^2 ∧ L (fun _ => c^2) (fun _ => c^2)=2*c^2/3 ∧
      2*c^3/3<2*c^2/3 ∧ ∀ f g : ℝ → ℝ,Continuous f → Continuous g →
        (∀ w∈Icc 0 c,f w≤1) → (∀ w∈Icc c 1,0≤g w) →
        L f g-2*c^3/3=c*(E f g-c^2)+(∫ w in (0:ℝ)..c,2*w*(c-w)*(1-f w))+
          (∫ w in c..1,2*w*(w-c)*g w) ∧ (c^2≤E f g → 2*c^3/3≤L f g) := by
  intro E L
  have mom (j : ℕ) (a b x : ℝ) : (∫ w in a..b,x*w^j)=x*((b^(j+1)-a^(j+1))/(j+1)) := by
    rw [intervalIntegral.integral_const_mul,integral_pow]
  have cov a b : E (fun _ => a) (fun _ => b)=a*c^2+b*(1-c^2) := by
    have row x : (fun w : ℝ => 2*w*x)=(fun w => (2*x)*w^1) := by funext w; ring
    dsimp only [E]; rw [row a,row b,mom,mom]; norm_num; ring
  have len a b : L (fun _ => a) (fun _ => b)=2*(a*c^3+b*(1-c^3))/3 := by
    have row x : (fun w : ℝ => 2*w*(w*x))=(fun w => (2*x)*w^2) := by funext w; ring
    dsimp only [L,E]; rw [row a,row b,mom,mom]; norm_num; ring
  refine ⟨by rw [cov]; ring,by rw [len]; ring,by rw [cov]; ring,by rw [len]; ring,?_,?_⟩
  · nlinarith only [mul_pos (sq_pos_of_pos hc.1) (sub_pos.mpr hc.2)]
  · intro f g cf cg low high
    let A := ∫ w in (0:ℝ)..c,2*w*(c-w)*(1-f w); let B := ∫ w in c..1,2*w*(w-c)*g w
    have iA : A=(∫ w in (0:ℝ)..c,2*w*(w*f w))-c*(∫ w in (0:ℝ)..c,2*w*f w)+
        (2*c)*(∫ w in (0:ℝ)..c,w^1)-2*(∫ w in (0:ℝ)..c,w^2) := by
      dsimp only [A]; simp_rw [show ∀ w : ℝ,2*w*(c-w)*(1-f w)=
        (2*w*(w*f w)-c*(2*w*f w))+(2*c)*w^1-2*w^2 by intro w; ring]
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_add
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
      rw [intervalIntegral.integral_const_mul c,intervalIntegral.integral_const_mul (2*c),
        intervalIntegral.integral_const_mul 2]
    have iB : B=(∫ w in c..1,2*w*(w*g w))-c*(∫ w in c..1,2*w*g w) := by
      dsimp only [B]; simp_rw [show ∀ w : ℝ,2*w*(w-c)*g w=2*w*(w*g w)-c*(2*w*g w) by intro w; ring]
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul c]
    have eq : L f g-2*c^3/3=c*(E f g-c^2)+A+B := by
      dsimp only [L,E]; rw [iA,iB]; simp_rw [integral_pow]; norm_num; ring
    have an : 0≤A := intervalIntegral.integral_nonneg hc.1.le fun w hw =>
      mul_nonneg (mul_nonneg (by linarith only [hw.1]) (sub_nonneg.mpr hw.2))
        (sub_nonneg.mpr (low w hw))
    have bn : 0≤B := intervalIntegral.integral_nonneg hc.2.le fun w hw =>
      mul_nonneg (mul_nonneg (by linarith only [hc.1,hw.1]) (sub_nonneg.mpr hw.1)) (high w hw)
    refine ⟨eq,?_⟩; intro met; linarith only [eq,an,bn,mul_nonneg hc.1.le (sub_nonneg.mpr met)]

end InformationTheory
