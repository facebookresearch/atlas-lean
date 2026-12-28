/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

private def sampleAvg (p d : ℝ) (j : ℕ) (F : ℝ → ℝ) : ℝ → ℝ :=
  Nat.rec F (fun _ G x => p*G (x+d)+(1-p)*G x) j

private lemma bin_quad (p d A B C x : ℝ) (j : ℕ) :
    sampleAvg p d j (fun y => A*y^2+B*y+C) x =
      A*((x+j*p*d)^2+j*p*(1-p)*d^2)+B*(x+j*p*d)+C := by
  induction j generalizing x with
  | zero => dsimp [sampleAvg]; ring
  | succ j ih => change p*sampleAvg _ _ j _ (x+d)+(1-p)*sampleAvg _ _ j _ x = _
                 rw [ih,ih]; push_cast; ring

/-- **An unbiased optimism correction for in-sample multinomial Brier loss.**
From $n\ge2$ independent labels, forecast each coordinate by an affine function
$a_i f_i+b_i$ of its empirical frequency. The expected excess of fresh-label Brier loss
over training loss is $2\sum_i a_i p_i(1-p_i)/n$. Its unbiased estimate from the same
sample is $2\sum_i a_i f_i(1-f_i)/(n-1)$. The formula permits different slopes and
intercepts by coordinate; it does not require independence of the empirical frequencies.
The Brier loss here is the sum of the binary coordinate losses.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 571, footnote 2 (multinomial squared error).
Proved here: the fresh-versus-training risk gap and its unbiased estimator.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem multinomial_risk_optimism {I : Type*} [Fintype I] (p a b : I → ℝ) (k : ℕ) :
    let n := ((k+2:ℕ):ℝ)
    let E := fun i (F : ℝ → ℝ) => Nat.rec F (fun _ G x => p i*G (x+1/n)+(1-p i)*G x) (k+2) 0
    let score := fun r t : ℝ => t*(1-r)^2+(1-t)*r^2
    let fresh := ∑ i,E i fun f => score (a i*f+b i) (p i)
    let train := ∑ i,E i fun f => score (a i*f+b i) f
    let correction := ∑ i,E i fun f => 2*a i*f*(1-f)/(n-1)
    fresh-train = ∑ i,2*a i*p i*(1-p i)/n ∧ train+correction=fresh := by
  intro n E score fresh train correction
  have pn : 0 < n := by dsimp [n]; positivity
  have pm : 0 < n-1 := by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have poly (i : I) (A B C : ℝ) : E i (fun f => A*f^2+B*f+C) =
      A*((p i)^2+p i*(1-p i)/n)+B*p i+C := by
    change sampleAvg (p i) (1/n) (k+2) _ 0 = _; rw [bin_quad]
    change A*((0+n*p i*(1/n))^2+n*p i*(1-p i)*(1/n)^2)+B*(0+n*p i*(1/n))+C = _
    field_simp; ring
  have gap i : E i (fun f => score (a i*f+b i) (p i)) - E i (fun f => score (a i*f+b i) f) =
      2*a i*p i*(1-p i)/n := by
    have f : (fun x => score (a i*x+b i) (p i)) = fun x =>
        (a i)^2*x^2+(2*a i*(b i-p i))*x+((b i)^2+p i-2*b i*p i) := by
      funext x; dsimp [score]; ring
    have t : (fun x => score (a i*x+b i) x) = fun x =>
        ((a i)^2-2*a i)*x^2+(2*a i*b i+1-2*b i)*x+(b i)^2 := by funext x; dsimp [score]; ring
    rw [f,t,poly,poly]; ring
  have corr i : E i (fun f => 2*a i*f*(1-f)/(n-1))=2*a i*p i*(1-p i)/n := by
    have e : (fun f : ℝ => 2*a i*f*(1-f)/(n-1)) = fun f =>
        (-2*a i/(n-1))*f^2+(2*a i/(n-1))*f+0 := by funext f; ring
    rw [e,poly]; field_simp [pm.ne',pn.ne']; ring
  have g : fresh-train=∑ i,2*a i*p i*(1-p i)/n := by
    dsimp only [fresh,train]; rw [←sum_sub_distrib]; exact sum_congr rfl fun i _ => gap i
  have c : correction=∑ i,2*a i*p i*(1-p i)/n := sum_congr rfl fun i _ => corr i
  exact ⟨g,by linarith only [g,c]⟩

end InformationTheory
