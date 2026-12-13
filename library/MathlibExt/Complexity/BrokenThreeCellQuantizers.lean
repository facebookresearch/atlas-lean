/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **A symmetric five-site law can force both optimal three-cell quantizers off symmetry.**
For $d>0$ and weighted squared-error loss, use the sites $-(1+d),-1,0,1,1+d$ with
positive masses proportional to $a,b,c,b,a$. Put two cuts in the four gaps in
lexicographic order, giving six partitions numbered zero through five. Write
$A=abd^2/(a+b)$ and $B=bc/(b+c)$. After optimizing the three reconstruction values,
partitions one and four (mirror images) are the only best choices in the open middle
regime $B<A<2b-B$.
Below it the two tails are paired; above it each tail is isolated. The inclusive
comparisons specify all ties without assuming a symmetric reconstruction.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.14, p. 37, asks for variances of finite scores. The
symmetry-breaking phase for optimal three-cell quantization is proved here. -/
theorem broken_three_cell_quantizers (a b c d : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (pd : 0 < d) :
    let X : Fin 5 → ℝ := ![-(1+d),-1,0,1,1+d]; let W : Fin 5 → ℝ := ![a,b,c,b,a]
    let G : Fin 6 → Fin 5 → Fin 3 := ![![0,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],
      ![0,0,1,2,2],![0,0,1,1,2],![0,0,0,1,2]]
    let L := fun k (f : Fin 3 → ℝ) => ∑ i,W i*(X i-f (G k i))^2
    let A := a*b*d^2/(a+b); let B := b*c/(b+c)
    let M := min (2*A) (min (A+B) (2*b))
    (∀ k f,M≤L k f) ∧ ∀ k,(∃ f,L k f=M) ↔
      (k=3 ∧ A≤B) ∨ ((k=1 ∨ k=4) ∧ B≤A ∧ A≤2*b-B) ∨ (k=2 ∧ 2*b-B≤A) := by
  intro X W G L A B M
  let h := (a*(1+d)+b)/(a+b); let v := b/(b+c); let u := (a*(1+d)+b)/(a+b+c)
  let f : Fin 6 → Fin 3 → ℝ := ![![-(1+d),-1,u],![-(1+d),-v,h],![-(1+d),0,1+d],
    ![-h,0,h],![-h,v,1+d],![-u,1,1+d]]
  let T := (a*b*d^2+b*c+a*c*(1+d)^2)/(a+b+c)
  let V : Fin 6 → ℝ := ![T,A+B,2*b,2*A,A+B,T]
  have ab := (add_pos pa pb).ne'; have bc := (add_pos pb pc).ne'
  have abc := (add_pos (add_pos pa pb) pc).ne'
  have decomposition k (y : Fin 3 → ℝ) :
      L k y=V k+∑ i,W i*(y (G k i)-f k (G k i))^2 := by
    fin_cases k <;> simp [L,V,X,W,G,f,Fin.sum_univ_succ,h,v,u,A,B,T] <;>
      field_simp [ab,bc,abc] <;> ring
  have wins k : L k (f k)=V k := by simp [decomposition]
  have bound k y : V k≤L k y := by
    rw [decomposition]; apply le_add_of_nonneg_right; apply sum_nonneg; intro i _
    apply mul_nonneg _ (sq_nonneg _); fin_cases i <;> simp [W,pa.le,pb.le,pc.le]
  have small : B<b := (div_lt_iff₀ (add_pos pb pc)).mpr (by nlinarith only [sq_pos_of_pos pb])
  have top : A+B<T := by
    dsimp only [A,B,T]; rw [div_add_div _ _ ab bc,div_lt_div_iff₀ (by positivity) (by positivity)]
    have eq : (a*b*d^2+b*c+a*c*(1+d)^2)*((a+b)*(b+c))-
        (a*b*d^2*(b+c)+b*c*(a+b))*(a+b+c)=
      a*c*(a*b*d^2+a*c*d^2+2*a*b*d+2*a*c*d+2*b^2*d+2*b*c*d+b*c+a*c) := by ring
    nlinarith only [eq,mul_pos (mul_pos pa pc) (show
      0<a*b*d^2+a*c*d^2+2*a*b*d+2*a*c*d+2*b^2*d+2*b*c*d+b*c+a*c by positivity)]
  have low (k : Fin 6) : M≤V k := by fin_cases k <;> dsimp [V] <;> dsimp only [M] <;> grind
  refine ⟨fun k y => (low k).trans (bound k y),?_⟩; intro k
  have iff : (∃ y,L k y=M) ↔ V k=M := by
    constructor
    · rintro ⟨y,hy⟩; exact le_antisymm ((bound k y).trans_eq hy) (low k)
    · intro e; exact ⟨f k,(wins k).trans e⟩
  rw [iff]; fin_cases k <;> simp [V,M] <;> grind

end MathlibExt.Probability
