/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set Finset MeasureTheory

/-- **Skipping alternate probes permits nonuniform but perfectly balanced Markov bridge designs.**
Positive gaps $d_i$ follow a successor permutation on a finite nonempty index set. Only the
endpoints of each consecutive pair of gaps are used for interpolation. For a symmetric binary
Markov signal with correlation $e^{-u/2}$ at lag $u$, take its mean-square bridge error at
position $v$ in a span $u$ to be $(e^v-1)(e^{u-v}-1)/(e^u-1)$. Integrate along each span
and average over starting indices. At fixed mean gap this error is at least that of the
uniform design. Equality holds precisely when every gap and its successor sum to twice the
mean gap. On an even cycle the minimizing gaps can therefore alternate between two values.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.32, p. 181, poses observations of a symmetric two-state chain.
Proved here: the optimal two-gap designs for the stated interpolation error.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem alternating_bridge_gap_design {I : Type*} [Fintype I] [Nonempty I]
    (σ : Equiv.Perm I) (d : I → ℝ) (dp : ∀ i, 0 < d i) :
    let J := fun u : ℝ => ∫ v in (0:ℝ)..u,(exp v-1)*(exp (u-v)-1)/(exp u-1)
    let w := (Fintype.card I:ℝ)⁻¹; let m := w*∑ i,d i
    let R := w*∑ i,J (d i+d (σ i))
    J (2*m)≤R ∧ (R=J (2*m) ↔ ∀ i,d (σ i)=2*m-d i) := by
  classical
  intro J w m R
  let F := fun x : ℝ => x+2*x/(exp x-1)-2
  have dz x (h : 0<x) : 0<exp x-1 := sub_pos.mpr (one_lt_exp_iff.mpr h)
  have area u (up : 0<u) : J u=F u := by
    let A := fun x : ℝ => (x*(exp u+1)+exp (u-x)-exp x)/(exp u-1)
    have der x : HasDerivAt A ((exp x-1)*(exp (u-x)-1)/(exp u-1)) x := by
      have v := (((hasDerivAt_id x).mul_const (exp u+1)).add
        (((hasDerivAt_id x).const_sub u).exp)).sub (hasDerivAt_exp x)
      apply (v.div_const (exp u-1)).congr_deriv
      have mul : exp x*exp (u-x)=exp u := by rw [←exp_add]; congr 1; ring
      simp only [id_eq]; apply congrArg (fun z : ℝ => z/(exp u-1)); linear_combination -mul
    dsimp only [J]; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
      (by exact (show Continuous (fun x : ℝ => (exp x-1)*(exp (u-x)-1)/(exp u-1)) by
        fun_prop).intervalIntegrable _ _)]
    dsimp only [A,F]; rw [sub_self,exp_zero,sub_zero,zero_mul,zero_add]
    field_simp [(dz u up).ne']; ring
  let G := fun x : ℝ => (x-2)*exp x+x+2
  have inside x (hx : 0<x) : 0<G x := by
    let U := fun y : ℝ => (y-1)*exp y+1
    have UD y : HasDerivAt U (y*exp y) y := by
      apply ((((hasDerivAt_id y).sub_const 1).mul (hasDerivAt_exp y)).add_const 1).congr_deriv
      simp only [id_eq]; ring
    have um : StrictMonoOn U (Ici (0:ℝ)) := strictMonoOn_of_deriv_pos (convex_Ici _)
      (by dsimp [U]; fun_prop)
      (by intro y hy; rw [(UD y).deriv]; rw [interior_Ici] at hy; exact mul_pos hy (exp_pos y))
    have GD y : HasDerivAt G (U y) y := by
      apply (((((hasDerivAt_id y).sub_const 2).mul (hasDerivAt_exp y)).add
        (hasDerivAt_id y)).add_const 2).congr_deriv
      dsimp only [U,id_eq]; ring
    have gm : StrictMonoOn G (Ici (0:ℝ)) := strictMonoOn_of_deriv_pos (convex_Ici _)
      (by dsimp [G]; fun_prop)
      (by intro y hy; rw [(GD y).deriv]; rw [interior_Ici] at hy
          have t := um (show 0∈Ici (0:ℝ) by simp) (show y∈Ici (0:ℝ) from le_of_lt hy) hy
          simpa [U] using t)
    have t := gm (show 0∈Ici (0:ℝ) by simp) hx.le hx; simpa [G] using t
  let N := fun x : ℝ => exp x-1-x*exp x
  let D := fun x : ℝ => 1+2*N x/(exp x-1)^2
  have fd x (xp : 0<x) : HasDerivAt F (D x) x := by
    have z := (dz x xp).ne'; apply (((hasDerivAt_id x).add
      (((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_exp x).sub_const 1) z)).sub_const
        2).congr_deriv
    dsimp only [D,N,id_eq]; field_simp
  have dd x (xp : 0<x) : HasDerivAt D (2*exp x*G x/(exp x-1)^3) x := by
    have z := (dz x xp).ne'; have nd := ((hasDerivAt_exp x).sub_const 1).sub
      ((hasDerivAt_id x).mul (hasDerivAt_exp x))
    apply (((nd.const_mul 2).div (((hasDerivAt_exp x).sub_const 1).pow 2)
      (pow_ne_zero _ z)).const_add 1).congr_deriv
    dsimp [G,id]; field_simp; ring
  have strict : StrictConvexOn ℝ (Ioi 0) F := strictConvexOn_of_deriv2_pos (convex_Ioi _)
    (fun x hx => (fd x hx).continuousAt.continuousWithinAt) (by
      intro x hx; rw [interior_Ioi] at hx
      have ev : deriv F =ᶠ[nhds x] D := Filter.eventually_of_mem
        (isOpen_Ioi.mem_nhds hx) fun y hy => (fd y hy).deriv
      change 0<deriv (deriv F) x; rw [ev.deriv_eq,(dd x hx).deriv]
      exact div_pos (mul_pos (mul_pos (by norm_num) (exp_pos x)) (inside x hx))
        (pow_pos (dz x hx) _))
  let p := fun i => d i+d (σ i)
  have pp i : 0<p i := add_pos (dp _) (dp _)
  have nc : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have wp : 0<w := inv_pos.mpr nc
  have wt : (∑ _ : I,w)=1 := by simp [w,nc.ne']
  have avg : (∑ i,w • p i)=2*m := by
    dsimp only [p,m]; simp only [smul_eq_mul,←mul_sum,sum_add_distrib,Equiv.sum_comp]; ring
  have mp : 0<m := mul_pos wp (sum_pos (fun i _ => dp i) univ_nonempty)
  have rwR : R=∑ i,w • F (p i) := by
    dsimp only [R]; rw [mul_sum]; apply sum_congr rfl; intro i _; rw [area _ (pp i),smul_eq_mul]
  rw [rwR,area _ (by positivity),←avg]
  have h := strict.convexOn.map_sum_le (fun i _ => wp.le) wt (fun i _ => pp i)
  refine ⟨h,?_⟩; rw [eq_comm,strict.map_sum_eq_iff (fun i _ => wp) wt (fun i _ => pp i),avg]
  simp only [Finset.mem_univ,true_implies]; constructor <;> intro v i <;> specialize v i <;>
    dsimp only [p] at * <;> linarith only [v]

end InformationTheory
