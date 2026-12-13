/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Multiset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **One aggregate triple-collision increment separates alternating six-name fusion plans.**
Six labels have positive masses $a,b,c,d,e,f$ in cyclic order. Each alternating triple
has distinct masses, and $a\ne d$. Compare
fusing the three disjoint pairs $ab,cd,ef$ with fusing $bc,de,fa$. The pair-coincidence
increments for the three individual fusions are reported without their names. These two
unordered lists coincide exactly when $d=ra,f=rc,b=re$ for a common positive factor $r$.
When this happens the increase in triple coincidences from performing all three fusions
nevertheless distinguishes the two plans. More precisely, after removing the common
arity factor three, the difference is $r(1-r)(c-a)(e-c)(e-a)$. Masses need not sum to
one; scaling the whole roster preserves the statements. The regression counts two- and
three-draw collisions directly for two different matchings of a six-label ticket law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite draws. The
classification of alternating fusion plans and the triple-collision separation are derived here. -/
theorem alternating_fusion_triple_gap (a b c d e f : ℝ)
    (p : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f)
    (sep : a ≠ c ∧ c ≠ e ∧ a ≠ e ∧ b ≠ d ∧ d ≠ f ∧ b ≠ f ∧ a ≠ d) :
    let two := fun (x y z : ℝ) => ({x,y,z} : Multiset ℝ)
    let three := fun x y : ℝ => x*y*(x+y)
    let read := two (a*b) (c*d) (e*f)=two (b*c) (d*e) (f*a)
    let delta := three a b+three c d+three e f-(three b c+three d e+three f a)
    (read ↔ ∃ r>0,d=r*a ∧ f=r*c ∧ b=r*e) ∧
      (∀ r : ℝ,d=r*a → f=r*c → b=r*e → delta=r*(1-r)*(c-a)*(e-c)*(e-a)) ∧
      (read → delta≠0) := by
  intro two three read delta
  obtain ⟨pa,pb,pc,pd,pe,pf⟩ := p
  obtain ⟨ac,ce,ae,bd,df,bf,ad⟩ := sep
  have rule : read ↔ ∃ r>0,d=r*a ∧ f=r*c ∧ b=r*e := by
    constructor
    · intro h
      have hit x (hx : x ∈ two (a*b) (c*d) (e*f)) : x=b*c ∨ x=d*e ∨ x=f*a := by
        rw [h] at hx; simpa [two] using hx
      have ab := hit (a*b) (by simp [two]); have cd := hit (c*d) (by simp [two])
      have ab1 : a*b≠b*c := by
        intro z; exact ac (mul_right_cancel₀ pb.ne' (by linarith only [z,mul_comm b c]))
      have ab2 : a*b≠f*a := by
        intro z; exact bf (mul_left_cancel₀ pa.ne' (by linarith only [z,mul_comm a f]))
      have cd1 : c*d≠b*c := by
        intro z; exact bd.symm (mul_left_cancel₀ pc.ne' (by linarith only [z,mul_comm b c]))
      have cd2 : c*d≠d*e := by
        intro z; exact ce (mul_right_cancel₀ pd.ne' (by linarith only [z,mul_comm d e]))
      have x := (ab.resolve_left ab1).resolve_right ab2
      have y := (cd.resolve_left cd1).resolve_left cd2
      refine ⟨d/a,div_pos pd pa,(div_mul_cancel₀ _ pa.ne').symm,?_,?_⟩
      · field_simp [pa.ne']; linear_combination -y
      · field_simp [pa.ne']; linear_combination x
    · rintro ⟨r,_,rfl,rfl,rfl⟩; dsimp only [read,two]
      have x : a*(r*e)=r*a*e := by ring
      have y : c*(r*a)=r*c*a := by ring
      have z : e*(r*c)=r*e*c := by ring
      rw [x,y,z]; change _ ::ₘ _ ::ₘ _ ::ₘ 0 = _ ::ₘ _ ::ₘ _ ::ₘ 0
      simp only [Multiset.cons_swap]
  have diff r (h : d=r*a) (j : f=r*c) (k : b=r*e) :
      delta=r*(1-r)*(c-a)*(e-c)*(e-a) := by dsimp only [delta,three]; rw [h,j,k]; ring
  refine ⟨rule,diff,?_⟩; intro h; obtain ⟨r,pr,x,y,z⟩ := rule.mp h
  rw [diff r x y z]; have ne : r≠1 := by rintro rfl; rw [one_mul] at x; exact ad x.symm
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero pr.ne' (sub_ne_zero.mpr ne.symm))
    (sub_ne_zero.mpr ac.symm)) (sub_ne_zero.mpr ce.symm)) (sub_ne_zero.mpr ae.symm)

end MathlibExt.Probability
