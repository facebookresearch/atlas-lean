/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Filter
open scoped Topology

/-- **First variation of a mixture f-divergence.** For finite probability masses $p,q$, let
$s$ be the total $p$-mass on letters absent from $q$. Mix $p$ into $q$ with weight $t$. For
an $f$-divergence, use a generator with $f(1)=0$, derivative $d$ at one and finite recession
slope $r=\lim_{u\to\infty} f(u)/u$. Thus an atom of mass $a$ outside the reference support
contributes $ar$. The divergence divided by $t$ tends to $s(r-d)$ as $t$ decreases to zero;
in the normalization $d=0$ this is $sr$. In fact only the local derivative and the assigned
finite singular coefficient enter this calculation; convexity is not needed for the identity.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.10, Theorem 7.19 and its proof, p. 138, for the normalized generator.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mixture_fdiv_first_variation {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1)
    (f : ℝ → ℝ) {d : ℝ} (hd : HasDerivAt f d 1) (hf : f 1 = 0) (r : ℝ) :
    let s := ∑ x, if 0 < q x then 0 else p x
    let D := fun t : ℝ => ∑ x, if q x = 0 then t*p x*r else
      q x*f ((t*p x+(1-t)*q x)/q x)
    0 ≤ s ∧ s ≤ 1 ∧ Tendsto (fun t => D t/t) (𝓝[>] 0) (𝓝 (s*(r-d))) := by
  classical
  intro s D
  have ds x : HasDerivAt (fun t : ℝ => if q x = 0 then t*p x*r else
      q x*f ((t*p x+(1-t)*q x)/q x)) (if q x=0 then p x*r else (p x-q x)*d) 0 := by
    by_cases h : q x = 0
    · simpa [h] using (((hasDerivAt_id (0:ℝ)).mul_const (p x)).mul_const r)
    · simp only [h,ite_false]; let g := fun t : ℝ => (t*p x+(1-t)*q x)/q x
      have hg := (((hasDerivAt_id (0:ℝ)).mul_const (p x)).add
        (((hasDerivAt_id (0:ℝ)).const_sub 1).mul_const (q x))).div_const (q x)
      have e : g 0 = 1 := by simp [g,h]
      have H := ((e ▸ hd : HasDerivAt f d (g 0)).comp 0 hg).const_mul (q x)
      change HasDerivAt (fun y => q x * f (g y)) _ 0 at H ⊢
      convert H using 1; field_simp; ring
  have sum := HasDerivAt.fun_sum (u := univ) (fun x _ => ds x)
  have rew x : (if q x=0 then p x*r else (p x-q x)*d) =
      (p x-q x)*d + (if q x=0 then p x else 0)*(r-d) := by split <;> simp_all; ring
  simp_rw [rew] at sum; rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,pn,qn] at sum
  have ss (x) : (if 0 < q x then 0 else p x) = (if q x = 0 then p x else 0) := by
    rcases (hq x).eq_or_lt with e | e
    · rw [← e]; simp
    · simp [e,e.ne']
  have hD : HasDerivAt D (s*(r-d)) 0 := by simpa [D,s,ss] using sum
  have D0 : D 0 = 0 := by
    dsimp only [D]; apply sum_eq_zero; intro x _; by_cases h : q x = 0 <;> simp [h,hf]
  have sl : s ≤ ∑ x, p x := sum_le_sum fun x _ => by split <;> simp [hp]
  exact ⟨sum_nonneg fun x _ => by split <;> simp [hp],sl.trans_eq pn,by
    simpa [D0,div_eq_inv_mul] using hD.tendsto_slope_zero_right⟩

end InformationTheory
