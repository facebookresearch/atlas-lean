/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace InformationTheory
open Set Finset

/-- **A robust interior probe for a kink must use both the center and the two outer knots.**
Subtract a linear interpolation between zero and one from an interior sample of a continuous
piecewise affine signal. Its only slope change is at the center or at $(1-t)/2$ or $(1+t)/2$, where
$0<t<1$. Normalize squared kink response by the squared response of a probe at the true knot. A
design draws a radius parameter $u$ from a finite lottery with nonnegative weights summing to
one on $[0,t]$ and probes either $(1-u)/2$ or $(1+u)/2$ with equal chance. Its expected
normalized score at an outer knot is $(1+E[u^2])/(1+t)^2$; at the center it is $E[(1-u)^2]$.
Maximize the smaller score. With $s=(2+t)/(2+4t-t^3)$, exactly the designs placing all positive
weight on zero and $t$ and mean $ts$ attain the optimal guarantee $(1+t^2s)/(1+t)^2$. Thus the
total outer weight is $s$, strictly between zero and one; adding intermediate radii cannot
improve or tie it.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 537, uses piecewise linear paths to cover a function class.
Proved here: the sharp robust probe lottery for three possible kink positions.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_knot_probe_lottery (t : ℝ) (inside : t ∈ Ioo (0 : ℝ) 1) :
    let s:=(2+t)/(2+4*t-t^3); let V:=(1+t^2*s)/(1+t)^2
    let ok:=fun (n : ℕ) (w u : Fin n → ℝ) => (∑ i,w i)=1 ∧ ∀ i,0≤w i ∧ u i∈Icc 0 t
    let score:=fun (n : ℕ) (w u : Fin n → ℝ) =>
      min ((1+∑ i,w i*(u i)^2)/(1+t)^2) (∑ i,w i*(1-u i)^2)
    s∈Ioo (0:ℝ) 1 ∧ IsGreatest {z | ∃ n w u,ok n w u ∧ score n w u=z} V ∧
      ∀ n w u,ok n w u → (score n w u=V ↔ (∑ i,w i*u i)=t*s ∧ ∀ i,0<w i → u i=0 ∨ u i=t) := by
  intro s V ok score; obtain ⟨tp,tu⟩:=inside
  have cube : t^3<t := by
    nlinarith only [mul_pos tp (mul_pos (sub_pos.mpr tu) (show 0<1+t by linarith))]
  have dp : 0<2+4*t-t^3 := by linarith
  have si : s∈Ioo (0:ℝ) 1 := ⟨div_pos (by linarith) dp,(div_lt_one dp).mpr (by linarith)⟩
  have eq : s*(2+4*t-t^3)=2+t := div_mul_cancel₀ _ dp.ne'
  have vd : V*(1+t)^2=1+t^2*s := div_mul_cancel₀ _ (by positivity)
  have vc : V=1-2*t*s+t^2*s := by
    apply mul_right_cancel₀ (by positivity : 0<(1+t)^2).ne'; linear_combination vd+t*eq
  have solve n w u (h : ok n w u) : score n w u≤V ∧
      (score n w u=V ↔ (∑ i,w i*u i)=t*s ∧ ∀ i,0<w i → u i=0 ∨ u i=t) := by
    let M:=∑ i,w i*u i; let Q:=∑ i,w i*(u i)^2
    have residue : (∑ i,w i*(u i*(t-u i)))=t*M-Q := by
      dsimp only [M,Q]; rw [mul_sum,←sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
    have nn i : 0≤w i*(u i*(t-u i)) := mul_nonneg (h.2 i).1
      (mul_nonneg (h.2 i).2.1 (sub_nonneg.mpr (h.2 i).2.2))
    have rq : Q≤t*M := sub_nonneg.mp (residue ▸ sum_nonneg (fun i _=>nn i))
    have form : score n w u=min ((1+Q)/(1+t)^2) (1-2*M+Q) := by
      dsimp only [score,M,Q]; congr 1
      simp_rw [show ∀ x z : ℝ,z*(1-x)^2=z-2*(z*x)+z*x^2 by intros; ring]
      rw [sum_add_distrib,sum_sub_distrib,←mul_sum,h.1]
    have necessary (z : V≤score n w u) : Q=t^2*s ∧ M=t*s := by
      rw [form,le_min_iff] at z; have l:=(le_div_iff₀ (by positivity)).mp z.1; rw [vd] at l
      have a:=z.2; rw [vc] at a
      have me : M=t*s := by
        apply le_antisymm
        · by_contra! bad; nlinarith only [a,rq,mul_pos (show 0<2-t by linarith) (sub_pos.mpr bad)]
        · by_contra! bad; nlinarith only [l,rq,mul_pos tp (sub_pos.mpr bad)]
      exact ⟨by nlinarith only [l,rq,congrArg (t*·) me],me⟩
    have origin (e : Q=t^2*s) (m : M=t*s) : score n w u=V := by
      rw [form,e,m]; have f : 1-2*(t*s)+t^2*s=V := by linarith only [vc]
      change min V _=V; rw [f,min_self]
    constructor
    · by_contra! bad; obtain ⟨e,m⟩:=necessary bad.le; exact bad.ne (origin e m).symm
    · constructor
      · intro win; obtain ⟨e,m⟩:=necessary win.ge; refine ⟨m,?_⟩; intro i wi
        have zero : ∑ i,w i*(u i*(t-u i))=0 := by rw [residue,e,m]; ring
        have h0:=(sum_eq_zero_iff_of_nonneg (fun j _=>nn j)).mp zero i (mem_univ i)
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left wi.ne')).imp id
          (fun z=>(sub_eq_zero.mp z).symm)
      · rintro ⟨m,supp⟩; apply origin _ m
        have zero : ∑ i,w i*(u i*(t-u i))=0 := sum_eq_zero fun i _=>by
          by_cases z : w i=0; · simp [z]
          rcases supp i (lt_of_le_of_ne (h.2 i).1 (Ne.symm z)) with l|r <;> simp [*]
        change M=t*s at m; rw [residue,m] at zero; nlinarith only [zero]
  refine ⟨si,⟨?_,?_⟩,fun n w u h=>(solve n w u h).2⟩
  · let w:Fin 2 → ℝ:=![1-s,s]; let u:Fin 2 → ℝ:=![0,t]
    have h : ok 2 w u := ⟨by simp [Fin.sum_univ_two,w],
      fun i=>by fin_cases i <;> simp [w,u,Set.mem_Icc] <;> grind⟩
    exact ⟨2,w,u,h,(solve _ _ _ h).2.mpr ⟨by simp [Fin.sum_univ_two,w,u,mul_comm],
      by intro i _; fin_cases i <;> simp [u]⟩⟩
  · rintro z ⟨n,w,u,h,rfl⟩; exact (solve _ _ _ h).1

end InformationTheory
