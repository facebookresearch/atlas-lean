/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset
open scoped BigOperators

/-- **A star of two-bin merge losses has a second mass fit except at one balance.**
Let $x>0$ be the anchor mass and $y_i>0$ the masses of a finite nonempty set of leaves,
summing to $1-x$. For distinct means, the extra weighted squared loss on pooling the anchor
and leaf $i$, divided by their squared mean difference, is $h_i=x y_i/(x+y_i)$. Only these
star readings are supplied. Among mass vectors with every entry strictly positive, there is
exactly one other fit unless $x^2=\sum_i y_i^2$, when the original is unique.
Each admissible anchor forces all leaf masses; the two possible anchors are the
original and the unique root of the strictly decreasing secular sum below.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.24, p. 214, uses conditional variance on product spaces.
The multiplicity of positive mass fits from a star of weighted squared-error merge costs is
proved here. -/
theorem harmonic_star_merge_inverse {I : Type*} [Fintype I] [Nonempty I] (x : ℝ) (y : I → ℝ)
    (px : 0 < x) (py : ∀ i, 0 < y i) (total : x + ∑ i, y i = 1) :
    let cost := fun a b : ℝ => a*b/(a+b)
    let h := fun i => cost x (y i); let b := univ.sup' univ_nonempty h
    let w := fun i => h i*y i/x; let S := fun t : ℝ => ∑ i,w i/(t-h i)
    let leaf := fun t i => t*h i/(t-h i)
    let fit := fun t (z : I → ℝ) => 0<t ∧ (∀ i,0<z i) ∧ t+(∑ i,z i)=1 ∧ ∀ i,cost t (z i)=h i
    ∃ r>b, S r=1 ∧ (∀ t>b,S t=1 ↔ t=r) ∧ (r=x ↔ x^2=∑ i,(y i)^2) ∧
      ∀ t z,fit t z ↔ (t=x ∧ z=y) ∨ (t=r ∧ z=leaf r) := by
  classical
  intro cost h b w S leaf fit
  have pc i : 0<h i := div_pos (mul_pos px (py i)) (add_pos px (py i))
  have below a u (pa : 0<a) (pu : 0<u) : cost a u<a := by
    apply (div_lt_iff₀ (add_pos pa pu)).mpr; nlinarith only [sq_pos_of_pos pa]
  have le i : h i≤b := le_sup' h (mem_univ i)
  obtain ⟨j,_,ej⟩ := exists_mem_eq_sup' univ_nonempty h
  change b=h j at ej
  have bx : b<x := ej ▸ below x (y j) px (py j)
  have bp : 0<b := (pc j).trans_le (le j)
  have pw i : 0<w i := div_pos (mul_pos (pc i) (py i)) px
  have wx i : w i=(h i)^2/(x-h i) := by
    apply (eq_div_iff (sub_pos.mpr ((le i).trans_lt bx)).ne').mpr
    have v : h i*(x+y i)=x*y i := div_mul_cancel₀ _ (add_pos px (py i)).ne'
    dsimp only [w]; field_simp [px.ne']; linear_combination -h i*v
  have mono : StrictAntiOn S (Ioi b) := by
    intro l hl u _ lt; apply sum_lt_sum_of_nonempty univ_nonempty; intro i _
    exact div_lt_div_of_pos_left (pw i) (sub_pos.mpr ((le i).trans_lt hl)) (sub_lt_sub_right lt _)
  let l := b+w j/2; let R := b+2*(∑ i,w i)+1
  have bl : b<l := by dsimp only [l]; linarith only [pw j]
  have sw : w j≤∑ i,w i := single_le_sum (fun i _ => (pw i).le) (mem_univ j)
  have lr : l<R := by dsimp only [l,R]; linarith only [pw j,sw]
  have br := bl.trans lr
  have high : 1≤S l := by
    have e : w j/(l-h j)=2 := by dsimp only [l]; rw [ej]; field_simp [(pw j).ne']; ring
    have z := single_le_sum (f := fun i => w i/(l-h i)) (fun i _ =>
      (div_pos (pw i) (sub_pos.mpr ((le i).trans_lt bl))).le) (mem_univ j)
    change _≤S l at z; linarith only [z,e]
  have low : S R≤1 := calc
    _ ≤ ∑ i,w i/(R-b) := sum_le_sum (fun i _ => div_le_div_of_nonneg_left (pw i).le
      (sub_pos.mpr br) (sub_le_sub_left (le i) _))
    _ ≤ 1 := by rw [←sum_div,div_le_one (sub_pos.mpr br)]; dsimp only [R]; linarith only [pw j,sw]
  have cont : ContinuousOn S (Set.Icc l R) := by
    dsimp only [S]
    fun_prop (disch := intro t ht; exact (sub_pos.mpr ((le _).trans_lt (bl.trans_le ht.1))).ne')
  obtain ⟨r,hr,v⟩ := intermediate_value_Icc' lr.le cont ⟨low,high⟩; have good := bl.trans_le hr.1
  have uniq t (ht : b<t) : S t=1 ↔ t=r :=
    ⟨fun z => mono.injOn ht good (z.trans v.symm),fun e => e ▸ v⟩
  have atX : S x=(∑ i,(y i)^2)/x^2 := by
    dsimp only [S]; rw [sum_div]; apply sum_congr rfl; intro i _
    dsimp only [w,h,cost]; field_simp [px.ne',(add_pos px (py i)).ne']; ring
  have lx i : leaf x i=y i := by
    apply (div_eq_iff (sub_pos.mpr ((le i).trans_lt bx)).ne').mpr
    have z : h i*(x+y i)=x*y i := div_mul_cancel₀ _ (add_pos px (py i)).ne'
    linarith only [z]
  have shift t (ht : b<t) : t+(∑ i,leaf t i)-1=(t-x)*(1-S t) := by
    have f i : leaf t i-y i= -(t-x)*(w i/(t-h i)) := by
      rw [←lx i,wx]; dsimp only [leaf]; field_simp [(sub_pos.mpr ((le i).trans_lt ht)).ne',
        (sub_pos.mpr ((le i).trans_lt bx)).ne']; ring
    have z := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => f i)
    rw [sum_sub_distrib,←mul_sum] at z; dsimp only [S]; linear_combination z+total
  refine ⟨r,good,v,uniq,?_,?_⟩
  · rw [eq_comm,←uniq x bx,atX,div_eq_iff (pow_ne_zero 2 px.ne'),one_mul,eq_comm]
  · intro t z; constructor
    · rintro ⟨pt,pz,sum,hz⟩; have ht : b<t := by rw [ej,←hz]; exact below _ _ pt (pz j)
      have zz i : z i=leaf t i := by
        have a := (div_eq_iff (add_pos pt (pz i)).ne').mp (hz i); dsimp only [leaf]
        apply (eq_div_iff (sub_pos.mpr ((le i).trans_lt ht)).ne').mpr; linear_combination a
      simp_rw [zz] at sum; have eq := shift t ht; rw [sum,sub_self] at eq
      rcases mul_eq_zero.mp eq.symm with e|e
      · have tx := sub_eq_zero.mp e; exact Or.inl ⟨tx,funext fun i => by rw [zz,tx,lx]⟩
      · have tr := (uniq t ht).mp (by linarith only [e]); exact Or.inr ⟨tr,tr ▸ funext zz⟩
    · rintro (⟨tx,zy⟩|⟨tr,zr⟩)
      · rw [tx,zy]; exact ⟨px,py,total,fun _ => rfl⟩
      rw [tr,zr]; have pt := bp.trans good
      have pz i : 0<leaf r i := div_pos (mul_pos pt (pc i)) (sub_pos.mpr ((le i).trans_lt good))
      have e := shift r good; rw [v] at e
      refine ⟨pt,pz,by linarith only [e],fun i => ?_⟩
      apply (div_eq_iff (add_pos pt (pz i)).ne').mpr; dsimp only [leaf]
      field_simp [(sub_pos.mpr ((le i).trans_lt good)).ne']; ring

end MathlibExt.Probability
