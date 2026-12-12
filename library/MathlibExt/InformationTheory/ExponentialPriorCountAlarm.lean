/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **When should a Poisson alarm require one more count to estimate an exponential intensity?**
The intensity has a unit exponential prior. At exposure $t>0$ the predictive count is
geometric with ratio $z=t/(1+t)$ and the posterior mean after $j$ counts is $(1-z)(j+1)$.
Report just whether the count reaches a positive integer $k$. The explained variance of the
intensity is $k^2z^k(1-z)^2/(1-z^k)$. Raising the threshold to $k+1$ is at least as good
exactly when $(2k+1)\sum_{j=1}^k z^j\ge k^2$. This inequality starts holding at a unique
interior value of $z$; demanding two counts instead of one first pays at $z=1/3$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177, asks about a Poisson observation at an exponential
intensity. Proved here: the binary-alarm means, explained variance and threshold transitions.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exponential_prior_count_alarm (k : ℕ) (hk : 0 < k) :
    let P := fun (z : ℝ) => ∑ j∈range k,z^(j+1)
    let H := fun (z : ℝ) (m : ℕ) => (m:ℝ)^2*z^m*(1-z)^2/(1-z^m)
    let R := (k:ℝ)^2/(2*k+1)
    (∃! u : ℝ,u∈Ioo (0:ℝ) 1 ∧ P u=R) ∧ ∀ z∈Ioo (0:ℝ) 1,
      let t := z^k; let lo := (∑ j∈range k,(1-z)^2*((j:ℝ)+1)*z^j)/(1-t)
      let hi := (1-(1-t)*lo)/t
      (∑ j∈range k,(1-z)*z^j)=1-t ∧ hi=1+k*(1-z) ∧
        (1-t)*(lo-1)^2+t*(hi-1)^2=H z k ∧ (H z k≤H z (k+1) ↔ R≤P z) := by
  intro P H R
  have kr : 0<(k:ℝ) := by exact_mod_cast hk
  have mono : StrictMonoOn P (Icc (0:ℝ) 1) := by
    intro x hx y hy xy; apply sum_lt_sum
    · intro j _; exact pow_le_pow_left₀ hx.1 xy.le _
    · exact ⟨0,mem_range.mpr hk,by simpa using xy⟩
  have cont : Continuous P := by dsimp only [P]; fun_prop
  have start : P 0=0 := by simp [P]
  have stop : P 1=k := by simp [P]
  have low : 0<R := div_pos (sq_pos_of_pos kr) (by positivity)
  have high : R<k := (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [kr,sq_pos_of_pos kr])
  have iv := intermediate_value_Icc (a:=0) (b:=(1:ℝ)) zero_le_one cont.continuousOn
  obtain ⟨u,hu,eq⟩ := iv (show R∈Icc (P 0) (P 1) by rw [start,stop]; exact ⟨low.le,high.le⟩)
  have ui : u∈Ioo (0:ℝ) 1 := by
    constructor
    · exact lt_of_le_of_ne hu.1 (fun e => by rw [←e,start] at eq; exact low.ne eq)
    · exact lt_of_le_of_ne hu.2 (fun e => by rw [e,stop] at eq; exact high.ne' eq)
  refine ⟨⟨u,⟨ui,eq⟩,fun y hy => mono.injOn
    (show y∈Icc (0:ℝ) 1 from ⟨hy.1.1.le,hy.1.2.le⟩) hu (hy.2.trans eq.symm)⟩,?_⟩
  intro z hz t lo hi
  have zp := hz.1; have zu := hz.2; have tp : 0<t := pow_pos zp k
  have tu : t<1 := pow_lt_one₀ zp.le zu (by omega)
  have nz := sub_pos.mpr tu; have den := sub_pos.mpr zu
  have mass (n : ℕ) : (∑ j∈range n,(1-z)*z^j)=1-z^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  have mom (n : ℕ) : (∑ j∈range n,(1-z)^2*((j:ℝ)+1)*z^j)=1-z^n*(1+n*(1-z)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; push_cast; ring
  have l : lo=(1-t*(1+k*(1-z)))/(1-t) := by dsimp only [lo]; rw [mom]
  have h : hi=1+k*(1-z) := by dsimp only [hi]; rw [l]; field_simp; ring
  have gain : (1-t)*(lo-1)^2+t*(hi-1)^2=H z k := by
    rw [l,h]; change _=(k:ℝ)^2*t*(1-z)^2/(1-t); field_simp; ring
  refine ⟨mass k,h,gain,?_⟩
  have fact : P z*(1-z)=z*(1-t) := by
    dsimp only [P]; rw [sum_mul,←mass k,mul_sum]; apply sum_congr rfl
    intro j _; rw [pow_succ]; ring
  have more : 0<1-t*z := sub_pos.mpr ((mul_lt_of_lt_one_right tp zu).trans tu)
  have q : (H z k≤H z (k+1)) ↔ (k:ℝ)^2*(1-t*z)≤((k:ℝ)+1)^2*z*(1-t) := by
    dsimp only [H]; rw [pow_succ z k]; push_cast
    change (k:ℝ)^2*t*(1-z)^2/(1-t)≤((k:ℝ)+1)^2*(t*z)*(1-z)^2/(1-t*z) ↔ _
    rw [div_le_div_iff₀ nz more]; have p : 0<t*(1-z)^2 := mul_pos tp (sq_pos_of_pos den)
    constructor
    · intro h; apply (mul_le_mul_iff_right₀ p).mp; linarith only [h]
    · intro h; nlinarith only [mul_le_mul_of_nonneg_left h p.le]
  rw [q]; dsimp only [R]; rw [div_le_iff₀ (by positivity)]
  have clear : (1-t*z)=(1-z)*(1+P z) := by linarith only [fact]
  rw [clear]; constructor <;> intro z₀
  · apply (mul_le_mul_iff_left₀ den).mp
    nlinarith only [z₀,congrArg (fun q : ℝ => ((k:ℝ)+1)^2*q) fact]
  · nlinarith only [mul_le_mul_of_nonneg_left z₀ den.le,congrArg (fun q : ℝ => ((k:ℝ)+1)^2*q) fact]

end InformationTheory
