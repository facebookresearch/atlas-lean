/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Real Finset

/-- **Neighboring Poisson count masses determine posterior mean, risk and slope.**
Choose $i$ from a nonempty finite support with positive weights $p_i$, normalized by their
sum, and given $i$ draw a count $K$ from the Poisson law with mean $r_i>0$. Let $H_k$ be the
unnormalized mass $\sum_i p_ie^{-r_i}r_i^k/k!$ of count $k$; ratios of these masses equal
ratios of marginal probabilities. Given $K=k$, the posterior mean of the rate is
$(k+1)H_{k+1}/H_k$. The posterior variance is that mean times
the increase in posterior mean from $k$ to $k+1$. Thus the mean is strictly increasing
at every count unless the latent rates are all identical. The conditional squared risk
of any other decision equals this variance plus its squared displacement from the mean.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177 (Poisson observations of a latent rate).
Proved here: the finite-prior mean increment, conditional risk and strictness criterion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem poisson_neighbor_denoising {I : Type*} [Fintype I] [Nonempty I] (p r : I → ℝ)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i) :
    let w := fun (k : ℕ) i => p i*exp (-r i)*(r i)^k/(k.factorial:ℝ)
    let H := fun k => ∑ i,w k i
    let m := fun k : ℕ => ((k+1:ℕ):ℝ)*H (k+1)/H k
    let R := fun k (d : ℝ) => (∑ i,w k i*(r i-d)^2)/H k
    ∀ k : ℕ, (∑ i,w k i*r i)/H k=m k ∧
      (∀ d,R k d=m k*(m (k+1)-m k)+(d-m k)^2) ∧
      m k≤m (k+1) ∧ (m k=m (k+1) ↔ ∀ i j,r i=r j) := by
  intro w H m R k
  have wp j i : 0<w j i :=
    div_pos (mul_pos (mul_pos (hp i) (exp_pos _)) (pow_pos (hr i) _)) (by positivity)
  have pos j : 0<H j := sum_pos (fun i _ => wp j i) univ_nonempty
  have mp j : 0<m j := div_pos (mul_pos (by positivity) (pos _)) (pos _)
  have step j i : w j i*r i=(j+1:ℕ)*w (j+1) i := by
    dsimp only [w]; rw [Nat.factorial_succ,pow_succ]; push_cast; field_simp
  have first j : (∑ i,w j i*r i)=H j*m j := by
    simp_rw [step,←mul_sum]; change _=H j*(((j+1:ℕ):ℝ)*H (j+1)/H j); field_simp [(pos j).ne']; rfl
  have second : (∑ i,w k i*(r i)^2)=H k*m k*m (k+1) := by
    simp_rw [sq,←mul_assoc,step k,mul_assoc,←mul_sum]; rw [first]; dsimp only [m]
    field_simp [(pos k).ne',(pos (k+1)).ne']
  have risk d : R k d=m k*(m (k+1)-m k)+(d-m k)^2 := by
    dsimp only [R]; apply (div_eq_iff (pos k).ne').mpr
    have pt i : w k i*(r i-d)^2=w k i*(r i)^2-(2*d)*(w k i*r i)+d^2*w k i := by ring
    simp_rw [pt,sum_add_distrib,sum_sub_distrib,←mul_sum,second,first]; change _+d^2*H k=_; ring
  have nn i : 0≤w k i*(r i-m k)^2 := mul_nonneg (wp _ _).le (sq_nonneg _)
  have cert := risk (m k); rw [sub_self,zero_pow (by decide : 2≠0),add_zero] at cert
  have rel : 0≤m (k+1)-m k := nonneg_of_mul_nonneg_right
    (cert ▸ div_nonneg (sum_nonneg fun i _ => nn i) (pos k).le) (mp k)
  refine ⟨(div_eq_iff (pos _).ne').mpr (by rw [first]; ring),risk,sub_nonneg.mp rel,?_⟩
  constructor
  · intro eq; rw [←eq,sub_self,mul_zero] at cert
    have z := (div_eq_zero_iff.mp cert).resolve_right (pos k).ne'
    have all i : r i=m k := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp z i (mem_univ _))).resolve_left
        (wp _ _).ne'))
    exact fun i j => (all i).trans (all j).symm
  · intro eq; let j : I := Classical.choice inferInstance
    have flat n : m n=r j := by have h := first n; simp_rw [eq _ j,←sum_mul] at h
                                apply mul_left_cancel₀ (pos n).ne'; exact h.symm
    rw [flat,flat]

end InformationTheory
