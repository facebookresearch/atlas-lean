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

/-- **Three triple-overlap audits suffice to rule out a reciprocal odds rival, but two do not.**
A common contamination reports every bit positive with probability $0<d<1$. Otherwise the bits
are independent, with odds depending on one of three types. An audit reports the probability
of three positives conditional on at least one positive. Compare an odds vector $p$ with
the reflected vector $d/p$. Audit one of each type first. Whatever one further triple of
types is prescribed, distinct positive rivals can still pass both audits. In contrast, adding
the triples of types $(0,0,1)$ and $(0,1,1)$ separates every nontrivial reflection. Repeated
types denote fresh draws, not copies of the same bit.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, poses a channel problem with repeated Bernoulli draws.
Proved here: the exact extra-audit count for reciprocal alternatives under a common positive gate.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem triple_overlap_reflection_audit (d : ℝ) (di : d ∈ Set.Ioo (0 : ℝ) 1) :
    let J := fun x y z : ℝ => let a := x+y+z; let b := x*y+y*z+z*x
      1-(1-d)*((a+b)/(d+a+b+x*y*z))
    let B := fun (p : Fin 3 → ℝ) (i j k : Fin 3) => J (p i) (p j) (p k)=
      J (d/p i) (d/p j) (d/p k)
    (∀ i j k,∃ p : Fin 3 → ℝ,(∀ l,0<p l) ∧ (∃ l,p l≠d/p l) ∧ B p 0 1 2 ∧ B p i j k) ∧
      ∀ p : Fin 3 → ℝ,(∀ i,0<p i) → (B p 0 1 2 ∧ B p 0 0 1 ∧ B p 0 1 1 ↔ ∀ i,p i=d/p i) := by
  intro J B; let f := fun x : ℝ => x-d/x
  have rule (p : Fin 3 → ℝ) (pos : ∀ i,0<p i) i j k : B p i j k ↔ f (p i)+f (p j)+f (p k)=0 := by
    let x := p i; let y := p j; let z := p k; have xp := pos i; have yp := pos j; have zp := pos k
    change 0<x at xp; change 0<y at yp; change 0<z at zp
    let A := x+y+z; let D := x*y+y*z+z*x; let C := x*y*z
    have dp := di.1; have lp : 0<d+A+D+C := by dsimp only [A,D,C]; positivity
    have rp : 0<C+D+d*A+d^2 := by dsimp only [A,D,C]; positivity
    have rr : J (d/x) (d/y) (d/z)=1-(1-d)*((D+d*A)/(C+D+d*A+d^2)) := by
      dsimp only [J,D,A,C]; congr 2; field_simp; ring
    change J x y z=J (d/x) (d/y) (d/z) ↔ _; rw [rr]
    change 1-(1-d)*((A+D)/(d+A+D+C))=1-(1-d)*((D+d*A)/(C+D+d*A+d^2)) ↔ _
    rw [sub_right_inj,mul_right_inj' (sub_ne_zero.mpr di.2.ne'),div_eq_div_iff lp.ne' rp.ne']
    have eq : (A+D)*(C+D+d*A+d^2)-(D+d*A)*(d+A+D+C)=(1-d)*(A*C-d*D) := by ring
    rw [←sub_eq_zero,eq,mul_eq_zero,or_iff_right (sub_ne_zero.mpr di.2.ne')]
    change A*C-d*D=0 ↔ f x+f y+f z=0
    dsimp only [A,C,D,f]; field_simp; constructor <;> intro e <;> linear_combination e
  have realize (w : ℝ) : ∃ x>0,f x=w := by
    let s := Real.sqrt (w^2+4*d)
    have h : s^2=w^2+4*d := Real.sq_sqrt (by nlinarith only [sq_nonneg w,di.1])
    have absw : |w|<s :=
      (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [sq_abs,h]; linarith only [di.1])
    let x := (w+s)/2; have xp : 0<x := by dsimp only [x]; linarith only [(abs_lt.mp absw).1]
    refine ⟨x,xp,?_⟩; dsimp only [f]; field_simp [xp.ne']; dsimp only [x]; linear_combination h/4
  constructor
  · intro i j k
    have find : ∃ g : Fin 3 → ℝ,g 0+g 1+g 2=0 ∧ g i+g j+g k=0 ∧ (g 0≠0 ∨ g 1≠0) := by
      let n := fun l : Fin 3 => (if i=l then (1:ℝ) else 0)+(if j=l then 1 else 0)+
        (if k=l then 1 else 0)
      have tally (g : Fin 3 → ℝ) : g i+g j+g k=n 0*g 0+n 1*g 1+n 2*g 2 := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [n] <;> ring
      by_cases eq : n 0=n 1
      · let g : Fin 3 → ℝ := ![1,-1,0]
        refine ⟨g,by norm_num [g],?_,Or.inl (by norm_num [g])⟩
        rw [tally,eq]; simp [g]
      · let g : Fin 3 → ℝ := ![n 1-n 2,n 2-n 0,n 0-n 1]
        refine ⟨g,by dsimp [g]; ring,?_,?_⟩
        · rw [tally]; dsimp [g]; ring
        · by_contra! z; dsimp [g] at z; apply eq; linarith only [z.1,z.2]
    obtain ⟨g,one,two,non⟩ := find; choose p pos val using fun l => realize (g l)
    refine ⟨p,pos,?_,(rule p pos ..).mpr (by simpa only [val] using one),
      (rule p pos ..).mpr (by simpa only [val] using two)⟩
    rcases non with h|h
    · exact ⟨0,fun e => h ((val 0).symm.trans (sub_eq_zero.mpr e))⟩
    · exact ⟨1,fun e => h ((val 1).symm.trans (sub_eq_zero.mpr e))⟩
  · intro p pos; simp only [rule p pos]; constructor
    · rintro ⟨a,b,c⟩ i; apply sub_eq_zero.mp; change f (p i)=0
      fin_cases i
      · change f (p 0)=0; linarith only [a,b,c]
      · change f (p 1)=0; linarith only [a,b,c]
      · change f (p 2)=0; linarith only [a,b,c]
    · intro h; have z i : f (p i)=0 := sub_eq_zero.mpr (h i); simp only [z,add_zero,and_self]

end InformationTheory
