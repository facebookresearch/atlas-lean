/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.ToReal
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Proper sign reversal for two real quadratic norm forms -/

namespace MetaMathlibExt
open Ideal
private lemma noNeg (x y : ℤ) : x^2-3*y^2≠ -1 := by
  intro h; have E := congrArg (fun n : ℤ ↦ (n:ZMod 3)) h; push_cast at E
  have T : (3:ZMod 3)=0 := by decide
  rw [T,zero_mul,sub_zero] at E; exact (show ∀ a : ZMod 3, a^2≠ -1 by decide) _ E
private lemma signThree (z : Zsqrtd 3)
    (H : span {z} = span {(⟨0, 1⟩ : Zsqrtd 3)}) : z.norm= -3 := by
  let s : Zsqrtd 3 := ⟨0,1⟩
  have M : z∈span {s} := H ▸ subset_span (Set.mem_singleton _)
  have N : s∈span {z} := H ▸ subset_span (Set.mem_singleton _)
  obtain ⟨u,U⟩ := mem_span_singleton.mp M; obtain ⟨v,V⟩ := mem_span_singleton.mp N
  have un := congrArg Zsqrtd.norm U; have vn := congrArg Zsqrtd.norm V
  rw [Zsqrtd.norm_mul,show s.norm= -3 by decide] at un
  rw [Zsqrtd.norm_mul,show s.norm= -3 by decide,un] at vn
  have prod : u.norm*v.norm=1 := by nlinarith only [vn]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one prod with eq|eq
  · rw [un,eq]; decide
  · exfalso; apply noNeg u.re u.im; simpa only [Zsqrtd.norm_def,pow_two,mul_assoc] using eq

/-- **The binary norm form at two admits a proper sign reversal; the one at three does not.**
For $F_d(x,y)=x^2-dy^2$, the determinant-one substitution $(x,y)\mapsto(x-2y,x-y)$ carries $F_2$ to
$-F_2$, while no integral linear substitution $(x,y)\mapsto(ax+by,cx+dy)$, invertible or not,
carries $F_3$ to $-F_3$. In $\mathbb Z[\sqrt 2]$ we have $(\sqrt 2)=(2+\sqrt 2)$, and $2+\sqrt 2$ is
positive in both real embeddings. In $\mathbb Z[\sqrt 3]$ every generator of $(\sqrt 3)$ has
norm $-3$ and is not positive in both real embeddings.

Source: K. Conrad, [*History of class field theory*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/cfthistory.pdf),
Examples 3.1–3.2, p. 5. The proper equivalence and the explicit matrix are derived here. -/
public theorem proper_sign_reversal_of_the_binary_norm_forms_at_two_and_three :
    let F (d x y : ℤ) := x^2-d*y^2
    let tot (d : ℤ) (z : Zsqrtd d) :=
      0 < (z.re:ℝ)+z.im*Real.sqrt d ∧ 0 < (z.re:ℝ)-z.im*Real.sqrt d
    Matrix.det (!![1,-2;1,-1] : Matrix (Fin 2) (Fin 2) ℤ)=1 ∧
    (∀ x y, F 2 (x-2*y) (x-y)= -F 2 x y) ∧
    (¬∃ a b c d : ℤ, ∀ x y, F 3 (a*x+b*y) (c*x+d*y)= -F 3 x y) ∧
    span {(⟨0,1⟩:Zsqrtd 2)}=span {(⟨2,1⟩:Zsqrtd 2)} ∧ tot 2 ⟨2,1⟩ ∧
    ∀ z : Zsqrtd 3, span {z}=span {(⟨0,1⟩:Zsqrtd 3)} → z.norm= -3 ∧ ¬tot 3 z := by
  refine ⟨by decide +kernel,fun x y ↦ by dsimp; ring,?_,?_,?_,?_⟩
  · rintro ⟨a,b,c,d,E⟩; apply noNeg a c; simpa using E 1 0
  · apply le_antisymm <;> apply (span_singleton_le_iff_mem _).mpr <;> apply mem_span_singleton.mpr
    · exact ⟨⟨-1,1⟩,by decide⟩
    · exact ⟨⟨1,1⟩,by decide⟩
  · dsimp only; push_cast
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2); constructor <;> nlinarith [Real.sqrt_nonneg 2]
  · intro z H; have N := signThree z H; refine ⟨N,?_⟩; rintro ⟨A,B⟩
    have P := mul_pos A B; change 0 < ((z.re:ℝ)+z.im*Real.sqrt 3)*((z.re:ℝ)-z.im*Real.sqrt 3) at P
    have prod : ((z.re:ℝ)+z.im*Real.sqrt 3)*((z.re:ℝ)-z.im*Real.sqrt 3)=(z.norm:ℝ) := by
      rw [Zsqrtd.norm_def]; push_cast
      linear_combination -(z.im:ℝ)^2*(Real.sq_sqrt (by norm_num : (0:ℝ)≤3))
    rw [prod,N] at P; norm_num at P

end MetaMathlibExt
