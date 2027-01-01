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
open Real MeasureTheory Set

/-- **A fallible binary latch divides its optimal switching tails by square-root reliabilities.**
At independent uniform targets in $[0,1]$, a binary command requests a downward switch in
the bottom tail of width $u$ and an upward switch in the top tail of width $v$, with
disjoint tail interiors. Conditional on the past, the request direction and the exact current
target, requested up and down switches succeed with probabilities $a,b\in(0,1]$, respectively.
Score the updated state. Charge $0\le k<1$ per completed switch in addition to squared tracking
error. Relative to a constant command the largest stationary saving is
$ab(1-k)^2/(\sqrt a+\sqrt b)^2$. It is attained exactly at $u+v=1-k$ and
$\sqrt b\,u=\sqrt a\,v$. Thus the charge determines the unused central width, while the
asymmetric reliabilities determine the split of the two active tails.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.32, p. 181, poses an observation problem for a two-state chain.
Proved here: the switch-price and reliability rule for the uniform tracking model.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fallible_latch_hysteresis_split (a b k : ℝ) (ap : 0 < a) (bp : 0 < b)
    (ki : k ∈ Ico (0 : ℝ) 1) :
    let A := sqrt a; let B := sqrt b; let m := 1-k
    let gain := fun u v : ℝ => ((b*u)*a*((∫ x in (1-v)..1,2*x-1)-k*v)+
      (a*v)*b*((∫ x in (0:ℝ)..u,1-2*x)-k*u))/(a*v+b*u)
    let R := a*b*m^2/(A+B)^2
    (∃ u≥0,∃ v≥0,u+v≤1 ∧ gain u v=R) ∧ ∀ u≥0,∀ v≥0,u+v≤1 →
      gain u v≤R ∧ (gain u v=R ↔ u+v=m ∧ B*u=A*v) := by
  intro A B m gain R
  have aa : 0<A := sqrt_pos.mpr ap; have bb : 0<B := sqrt_pos.mpr bp
  have a2 : A^2=a := sq_sqrt ap.le; have b2 : B^2=b := sq_sqrt bp.le
  have mm : 0<m := sub_pos.mpr ki.2; have mu : m≤1 := by dsimp only [m]; linarith only [ki.1]
  have rp : 0<R := by dsimp only [R]; positivity
  have int l h : (∫ x in l..h,2*x-1)=(h-l)*(h+l-1) := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun x : ℝ => 2*x)).intervalIntegrable _ _)
      intervalIntegrable_const,
      intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]; simp; ring
  have form u v : gain u v=a*b*u*v*(2*m-u-v)/(a*v+b*u) := by
    dsimp only [gain]; simp_rw [show ∀ x : ℝ,1-2*x= -(2*x-1) by intro x; ring]
    rw [intervalIntegral.integral_neg,int,int]; dsimp only [m]; ring
  have best u v (un : 0≤u) (vn : 0≤v) : gain u v≤R ∧ (gain u v=R ↔ u+v=m ∧ B*u=A*v) := by
    by_cases n : a*v+b*u=0
    · have uz : u=0 := by
        by_contra ne; have up := lt_of_le_of_ne un (Ne.symm ne)
        linarith only [n,mul_nonneg ap.le vn,mul_pos bp up]
      have vz : v=0 := by rw [uz,mul_zero,add_zero,mul_eq_zero] at n; exact n.resolve_left ap.ne'
      rw [uz,vz,form]; simp only [mul_zero,zero_mul,add_zero,zero_div,sub_zero]
      exact ⟨rp.le,iff_of_false rp.ne (fun z => mm.ne z.1)⟩
    have den := lt_of_le_of_ne (add_nonneg (mul_nonneg ap.le vn) (mul_nonneg bp.le un)) (Ne.symm n)
    have s : 0<u+v := by
      by_contra! h; have uz : u=0 := by linarith only [un,vn,h]
      have vz : v=0 := by linarith only [un,vn,h]
      rw [uz,vz] at n; simp at n
    have cert : (R-gain u v)*((A+B)^2*(a*v+b*u)*(u+v))=
        a*b*((B*u-A*v)^2*m^2+(A+B)^2*u*v*(u+v-m)^2) := by
      rw [form]; dsimp only [R]; field_simp; rw [←a2,←b2]; ring
    have p := mul_pos (mul_pos (sq_pos_of_pos (add_pos aa bb)) den) s
    have l := mul_nonneg (sq_nonneg (B*u-A*v)) (sq_nonneg m)
    have q := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (A+B)) un) vn) (sq_nonneg (u+v-m))
    have bound := nonneg_of_mul_nonneg_left
      (cert ▸ mul_nonneg (mul_pos ap bp).le (add_nonneg l q)) p
    refine ⟨sub_nonneg.mp bound,?_⟩
    constructor
    · intro eq; rw [eq,sub_self,zero_mul] at cert
      have z := (mul_eq_zero.mp cert.symm).resolve_left (mul_pos ap bp).ne'
      have first : (B*u-A*v)^2*m^2=0 := by linarith only [l,q,z]
      have zz := (mul_eq_zero.mp first).resolve_right (sq_pos_of_pos mm).ne'
      have same := sub_eq_zero.mp (sq_eq_zero_iff.mp zz)
      have uv : 0<u := by
        by_contra! e; have uz := le_antisymm e un; rw [uz,mul_zero] at same
        nlinarith only [same,mul_pos aa (show 0<v by linarith only [s,uz])]
      have vp := (mul_pos_iff_of_pos_left aa).mp (same ▸ mul_pos bb uv)
      have pos := mul_pos (mul_pos (sq_pos_of_pos (add_pos aa bb)) uv) vp
      have last : (A+B)^2*u*v*(u+v-m)^2=0 := by linarith only [l,q,z]
      have sum := (mul_eq_zero.mp last).resolve_left pos.ne'
      exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp sum),same⟩
    · rintro ⟨z,e⟩; rw [z,e,sub_self,sub_self] at cert
      simp only [zero_pow (by decide : 2≠0),zero_mul,mul_zero,add_zero] at cert
      apply Eq.symm; apply sub_eq_zero.mp; rcases mul_eq_zero.mp cert with c|c
      · exact c
      · exfalso; exact (mul_pos (mul_pos (sq_pos_of_pos (add_pos aa bb)) den) mm).ne' c
  let u := m*A/(A+B); let v := m*B/(A+B)
  have un : 0≤u := by dsimp only [u]; positivity
  have vn : 0≤v := by dsimp only [v]; positivity
  have s : u+v=m := by dsimp only [u,v]; field_simp
  have e : B*u=A*v := by dsimp only [u,v]; ring
  exact ⟨⟨u,un,v,vn,s ▸ mu,(best u v un vn).2.mpr ⟨s,e⟩⟩,fun u un v vn _ => best u v un vn⟩

end InformationTheory
