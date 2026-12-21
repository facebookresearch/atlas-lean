/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # The defect of Artin's cubic-unit estimate on a family of power orders -/

namespace MetaMathlibExt
open Filter Polynomial
open scoped Topology
private abbrev a (n : ℕ) : ℝ := (n:ℝ)+1
private def cubic (n : ℕ) : Cubic ℤ := ⟨1,0,n+1,-1⟩
private noncomputable abbrev p (n : ℕ) : ℤ[X] := X^3+C ((n:ℤ)+1)*X-1
private lemma rootEx (n : ℕ) : ∃ x : ℝ, 0<x ∧ x<1 ∧ x^3+a n*x=1 := by
  let g (x : ℝ) := x^3+a n*x
  have K := intermediate_value_Icc (f:=g) zero_le_one (by fun_prop)
    (show (1:ℝ)∈Set.Icc (g 0) (g 1) by
      constructor <;> dsimp [g,a] <;> nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  obtain ⟨x,X,E⟩ := K; change x^3+a n*x=1 at E
  refine ⟨x,lt_of_le_of_ne X.1 (fun h ↦ ?_),lt_of_le_of_ne X.2 (fun h ↦ ?_),E⟩
  · rw [← h] at E; norm_num at E
  · rw [h] at E; dsimp [a] at E; linarith [Nat.cast_nonneg (α:=ℝ) n]
private noncomputable def root (n : ℕ) := (rootEx n).choose
private lemma spec (n : ℕ) : 0<root n ∧ root n<1 ∧ (root n)^3+a n*root n=1 := (rootEx n).choose_spec
private noncomputable abbrev u (n : ℕ) := (root n)⁻¹
private noncomputable abbrev defect (n : ℕ) := |((cubic n).discr:ℝ)|-4*(u n)^3
private lemma disc (n : ℕ) : |((cubic n).discr:ℝ)|=4*(a n)^3+27 := by
  dsimp [cubic,Cubic.discr,a]; push_cast
  rw [abs_of_neg (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])]; ring
private lemma inverse (n : ℕ) : u n=a n+(root n)^2 := by
  have H := (spec n).2.2; change (root n)^3+a n*(root n)=1 at H
  change (root n)⁻¹=_; field_simp [(spec n).1.ne']; nlinarith only [H]
private lemma exactDefect (n : ℕ) : defect n=15+12*(root n)^3-4*(root n)^6 := by
  have H := (spec n).2.2; change (root n)^3+a n*root n=1 at H
  dsimp only [defect]; rw [disc,inverse]; linear_combination
    (-12*(a n*root n+1))*H
private lemma decrease : StrictAnti root := by
  intro i j I; by_contra! E; have X := (spec i).2.2; have Y := (spec j).2.2
  change (root i)^3+a i*root i=1 at X; change (root j)^3+a j*root j=1 at Y
  have P : a i<a j := by dsimp [a]; exact_mod_cast Nat.add_lt_add_right I 1
  have A := mul_lt_mul_of_pos_right P (show 0<root i from (spec i).1)
  have B := mul_le_mul_of_nonneg_left E (show 0≤a j by dsimp [a]; positivity)
  nlinarith only [X,Y,A,B,pow_le_pow_left₀ (show 0≤root i from (spec i).1.le) E 3]
private lemma tends : Tendsto root atTop (𝓝 0) := by
  have lim : Tendsto a atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun n ↦ (spec n).1.le) _
    (tendsto_inv_atTop_zero.comp lim)
  refine Eventually.of_forall fun n ↦ ?_; change root n≤(a n)⁻¹
  have H := (spec n).2.2; change (root n)^3+a n*root n=1 at H
  rw [← one_div]; apply (le_div_iff₀ (by dsimp [a]; positivity)).mpr
  nlinarith [pow_pos (show 0<root n from (spec n).1) 3]
private lemma sharp (A B C : ℝ) (H : ∀ n, |((cubic n).discr : ℝ)| < A * u n ^ B + C) :
    3≤B ∧ (B=3 → 4≤A) := by
  have lim : Tendsto u atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tends,Eventually.of_forall fun n ↦ (spec n).1⟩)
  have gap (n : ℕ) : 4*(u n)^3 < |((cubic n).discr:ℝ)| := by
    have E := exactDefect n; dsimp only [defect] at E; have X := (spec n).1; have Y := (spec n).2.1
    change 0<root n at X; change root n<1 at Y
    have S : (root n)^3≤1 := pow_le_one₀ X.le Y.le
    nlinarith [mul_nonneg (pow_nonneg X.le 3) (sub_nonneg.mpr S)]
  have bound (n : ℕ) : 4≤A*u n^(B-3)+C/(u n)^3 := by
    have pos : 0<u n := inv_pos.mpr (spec n).1
    rw [Real.rpow_sub pos]
    have e : (u n)^(3:ℝ)=(u n)^3 := Real.rpow_natCast ..
    rw [e,← mul_div_assoc,← add_div]; apply (le_div_iff₀ (pow_pos pos 3)).mpr
    exact ((gap n).trans (H n)).le
  have cz : Tendsto (fun n ↦ C/(u n)^3) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : 3≠0)).comp lim)
  constructor
  · by_contra! h; have small := (tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp lim
    have z : Tendsto (fun n ↦ A*u n^(B-3)+C/(u n)^3) atTop (𝓝 (A*0+0)) := by
      convert (small.const_mul A).add cz using 1; simp [sub_eq_add_neg,add_comm]
    have impossible := le_of_tendsto_of_tendsto' tendsto_const_nhds z bound; linarith
  · rintro rfl; have h : ∀ n, 4≤A+C/(u n)^3 := by simpa using bound
    have endp := le_of_tendsto_of_tendsto' tendsto_const_nhds (cz.const_add A) h; linarith

/-- **The cubic discriminant defect decreases strictly to fifteen.**
For $n=0,1,2,\ldots$ and $a=n+1$, let $x$ be the positive root of $X^3+aX-1$ and $u=1/x$ the
corresponding unit in the real embedding of the power order. Let $D=4a^3+27$, the absolute
discriminant of $X^3+aX-1$ (that of the power order, not necessarily of the full ring of
integers). Then $D-4u^3=15+12x^3-4x^6$, which decreases strictly to $15$. If fixed real numbers
$A,B,C$ satisfy $D<Au^B+C$ for every $n$, then $B\ge3$, and if $B=3$ then $A\ge4$.

Source: K. Conrad, [*Dirichlet's unit theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/unittheorem.pdf),
Example 4.12 and Remark 4.13, p. 12. The exact defect and strict decrease are derived. -/
public theorem the_exact_asymptotic_defect_in_artins_bound_for_a_family_of_cubic_order_units :
    ∃ x : ℕ → ℝ, let a (n : ℕ) := (n:ℝ)+1; let u (n : ℕ) := (x n)⁻¹
      let D (n : ℕ) := |((⟨1,0,(n:ℤ)+1,-1⟩ : Cubic ℤ).discr:ℝ)|
      let δ (n : ℕ) := D n-4*(u n)^3
      (∀ n, 0<x n ∧ x n<1 ∧ (x n)^3+a n*x n=1 ∧ u n=a n+(x n)^2 ∧
        let f : ℤ[X] := X^3+C ((n:ℤ)+1)*X-1; let t := AdjoinRoot.root f
        ∃ (w : (AdjoinRoot f)ˣ) (σ : AdjoinRoot f →+* ℝ),
          (w⁻¹).val=t ∧ σ t=x n ∧ σ w.val=u n) ∧
      (∀ n, δ n=15+12*(x n)^3-4*(x n)^6) ∧ StrictAnti δ ∧ Tendsto δ atTop (𝓝 15) ∧
      ∀ A B C : ℝ, (∀ n, D n<A*(u n)^B+C) → 3≤B ∧ (B=3 → 4≤A) := by
  refine ⟨root,fun n ↦ ?_,exactDefect,?_,?_,sharp⟩
  · have h := spec n; refine ⟨h.1,h.2.1,h.2.2,inverse n,?_⟩
    let t := AdjoinRoot.root (p n); let j : AdjoinRoot (p n) := (n:ℤ)+1
    have H : t^3+j*t-1=0 := by
      simpa [p,t,j] using AdjoinRoot.mk_self (f:=p n)
    let w := Units.mkOfMulEqOne (j+t^2) t (by linear_combination H)
    let σ : AdjoinRoot (p n) →+* ℝ := AdjoinRoot.lift (Int.castRingHom _) (root n) (by
      have E := h.2.2; change (root n)^3+a n*root n=1 at E
      simpa [p,sub_eq_zero,a] using E)
    refine ⟨w,σ,rfl,AdjoinRoot.lift_root ..,?_⟩; change σ (j+t^2)=_
    dsimp only [j]; rw [map_add,map_add,map_intCast,map_one,map_pow,
      show σ t=root n from AdjoinRoot.lift_root ..]; exact (inverse n).symm
  · intro i j I; change defect j<defect i; rw [exactDefect,exactDefect]
    have X := (spec i).1; have Y := (spec i).2.1; change 0<root i at X; change root i<1 at Y
    have J := (spec j).1; change 0<root j at J; have T := decrease I
    have L := pow_lt_pow_left₀ T J.le (by decide : 3≠0)
    have U : (root i)^3≤1 := pow_le_one₀ X.le Y.le
    nlinarith only [mul_pos (sub_pos.mpr L) (by linarith : 0<3-(root i)^3-(root j)^3)]
  · change Tendsto defect atTop (𝓝 15)
    simp_rw [funext exactDefect]
    convert (tendsto_const_nhds.add ((tends.pow 3).const_mul 12)).sub ((tends.pow 6).const_mul 4)
      using 1; norm_num

end MetaMathlibExt
