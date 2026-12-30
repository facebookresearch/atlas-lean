/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

private theorem orientEnds (a e A E : ℝ) (ae : a < e) (AE : A < E)
    (sum : a + e = A + E) (prod : a * e = A * E) : a=A ∧ e=E := by
  have z : (a-A)*(a-E)=0 := by linear_combination a*sum-prod
  rcases mul_eq_zero.mp z with l|l
  · exact ⟨sub_eq_zero.mp l,by linarith only [l,sum]⟩
  · exfalso; linarith only [l,sum,ae,AE]

/-- **Two interior-witness bins leave just one resonance in a five-site distance histogram.**
Draw independently from five consecutive, equally spaced sites with positive masses totaling
one. The endpoint masses differ; orient the row with its lighter endpoint first. Measure the
absolute gap of a pair. For gaps three and four also record the joint frequency that an
independent third draw lies strictly between the pair. Among positive normalized oriented
rows these data identify the entire row except for one possible alternative. With masses
$(a,b,c,d,e)$, the alternative requires $a+e=1/4$ and $ad+eb=1/16$. It keeps the endpoints,
complements each of $b,d$ about the total $1/2$ (replacing each by one half minus itself),
and takes the remaining mass at the center. A candidate is a fit only if it is positive;
at a fixed point this gives no second fit. The registers use one orientation of each drawn
pair; counting both multiplies their frequencies by two.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite product sampling. The five-site
witness-bin inverse is derived here. -/
theorem long_gap_witness_resonance (a b c d e A B C D E : ℝ)
    (p : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ a + b + c + d + e = 1)
    (P : 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ 0 < E ∧ A + B + C + D + E = 1)
    (ae : a < e) (AE : A < E) :
    let reg := fun a b c d e : ℝ => (a*b+b*c+c*d+d*e,a*c+b*d+c*e,a*d+b*e,a*e,
      a*d*(b+c)+b*e*(c+d),a*e*(b+c+d))
    reg a b c d e=reg A B C D E ↔ a=A ∧ e=E ∧ ((b=B ∧ c=C ∧ d=D) ∨
      (a+e=1/4 ∧ a*d+e*b=1/16 ∧ B=1/2-b ∧ D=1/2-d ∧ C=b+d-(a+e))) := by
  intro reg; obtain ⟨pa,_,_,_,pe,sum⟩ := p; obtain ⟨_,_,_,_,_,SUM⟩ := P
  constructor
  · intro same; dsimp only [reg] at same
    simp only [Prod.mk.injEq] at same
    obtain ⟨g1,g2,g3,g4,w3,w4⟩ := same
    have mid : b+c+d=B+C+D := mul_left_cancel₀ (mul_ne_zero pa.ne' pe.ne') (by rwa [←g4] at w4)
    obtain ⟨rfl,rfl⟩ := orientEnds _ _ _ _ ae AE (by linarith only [sum,SUM,mid]) g4
    refine ⟨rfl,rfl,?_⟩
    have odd : (b+d-(B+D))*(b+d+(B+D)-1)=0 := by
      linear_combination (b+d)*sum-(B+D)*SUM-g1-g3
    rcases mul_eq_zero.mp odd with equal|flip
    · left; have z : (e-a)*(b-B)=0 := by linear_combination g3-a*equal
      have l := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ae.ne')
      exact ⟨sub_eq_zero.mp l,by linarith only [sum,SUM,equal],by linarith only [l,equal]⟩
    · by_cases l : b=B
      · left; rw [l] at g3; have j : a*(d-D)=0 := by linear_combination g3
        have w := (mul_eq_zero.mp j).resolve_left pa.ne'
        exact ⟨l,by linarith only [sum,SUM,w,l],sub_eq_zero.mp w⟩
      right
      have sq : a*d^2+e*b^2=a*D^2+e*B^2 := by
        linear_combination (a*d+b*e)*sum-(a*D+B*e)*SUM-(a+e-1)*g3-w3
      have factor : e*(b-B)*(b+B-d-D)=0 := by linear_combination sq-(d+D)*g3
      have sym := (mul_eq_zero.mp factor).resolve_left (mul_ne_zero pe.ne' (sub_ne_zero.mpr l))
      have v : B=1/2-b := by linarith only [sym,flip]
      have u : D=1/2-d := by linarith only [sym,flip]
      have ne : 1-2*(b+d)≠0 := by
        intro zero; have eq : b+d-(B+D)=0 := by linarith only [zero,flip]
        have z : (e-a)*(b-B)=0 := by linear_combination g3-a*eq
        exact l (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ae.ne')))
      have c' : C=b+d-(a+e) := by linarith only [SUM,v,u]
      have c0 : c=1-(a+e)-(b+d) := by linarith only [sum]
      rw [v,u,c',c0] at g2; rw [v,u] at g3
      have z : (1-2*(b+d))*(a+e-1/4)=0 := by linear_combination g2
      have s := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ne)
      exact ⟨s,by nlinarith only [g3,s],v,u,c'⟩
  · rintro ⟨rfl,rfl,either⟩; rcases either with ⟨rfl,rfl,rfl⟩|⟨s,x,v,u,c'⟩
    · rfl
    · rw [v,u,c']; dsimp only [reg]; simp only [Prod.mk.injEq]
      have c0 : c=1-(a+e)-(b+d) := by linarith only [sum]
      rw [c0]; refine ⟨?_,?_,?_,True.intro,?_,?_⟩
      · linear_combination -2*x+(1/2)*s
      · linear_combination (1-2*(b+d))*s
      · linear_combination 2*x-s/2
      · linear_combination (1-2*(a+e))*x+(a+e-1/2)*s/2
      · ring

end MathlibExt.Probability
