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

/-- **A wrapped pair-sum histogram on four residues has at most two positive half-turn orbits.**
Let $e,o$ be the total mass on the even and odd labels and let $u,v$ be their two
oriented mass differences. Observing the sum modulo four of an iid pair fixes
$(u,v)$ up to joint sign and fixes the two parity masses up to exchange. A common
sign change is a half-turn. Exchanging just the parity totals gives a second
positive orbit exactly if $|u|<o$ and $|v|<e$, for positive inputs with $e\ne o$
and both differences nonzero. Equal and unequal labels follow the same wrap rule.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.26, p. 30, interprets convolution as addition of
independent cube samples. The classification of positive cyclic four-residue square roots is
proved here. -/
theorem four_residue_convolution_aliases (a b c d : ℝ) (pa : 0 < a) (pb : 0 < b)
    (pc : 0 < c) (pd : 0 < d) (diffE : a ≠ c) (diffO : b ≠ d) (sum : a + b + c + d = 1)
    (uneven : a + c ≠ b + d) :
    let H := fun a b c d : ℝ => (a^2+2*b*d+c^2,2*(a*b+c*d),b^2+2*a*c+d^2,2*(a*d+b*c))
    let e := a+c; let o := b+d; let u := a-c; let v := b-d
    let F := fun (E O U V : ℝ) => ((E+U)/2,(O+V)/2,(E-U)/2,(O-V)/2)
    (∀ A B C D : ℝ,A+B+C+D=1 → (H A B C D=H a b c d ↔
      (A,B,C,D)=F e o u v ∨ (A,B,C,D)=F e o (-u) (-v) ∨
      (A,B,C,D)=F o e u v ∨ (A,B,C,D)=F o e (-u) (-v))) ∧
      (∃ A B C D : ℝ,0<A ∧ 0<B ∧ 0<C ∧ 0<D ∧ A≠a ∧ B≠b ∧ C≠c ∧ D≠d ∧
        A+C=e ∧ H A B C D=H a b c d) ∧
      ((∃ A B C D : ℝ,0<A ∧ 0<B ∧ 0<C ∧ 0<D ∧ A+B+C+D=1 ∧
        A+C≠e ∧ H A B C D=H a b c d) ↔ |u|<o ∧ |v|<e) := by
  intro H e o u v F
  have eq (H₁ H₂ U V : ℝ) (r : H₁^2-H₂^2=U^2-V^2) (p : H₁*H₂=U*V) :
      (H₁=U ∧ H₂=V) ∨ (H₁= -U ∧ H₂= -V) := by
    have s : (H₁^2+H₂^2)^2=(U^2+V^2)^2 := by
      linear_combination (H₁^2-H₂^2+U^2-V^2)*r+4*(H₁*H₂+U*V)*p
    have ss : H₁^2+H₂^2=U^2+V^2 := by
      nlinarith only [s,sq_nonneg H₁,sq_nonneg H₂,sq_nonneg U,sq_nonneg V]
    have x : (H₁-U)*(H₁+U)=0 := by linear_combination (ss+r)/2
    have y : (H₂-V)*(H₂+V)=0 := by linear_combination (ss-r)/2
    rcases mul_eq_zero.mp x with h|h <;> rcases mul_eq_zero.mp y with k|k
    · exact Or.inl ⟨by linarith,by linarith⟩
    · have z : U*V=0 := by linear_combination (H₂*h+U*k-p)/2
      rcases mul_eq_zero.mp z with l|l <;>
        first | left; constructor <;> linarith | right; constructor <;> linarith
    · have z : U*V=0 := by linear_combination (H₂*h-U*k-p)/2
      rcases mul_eq_zero.mp z with l|l <;>
        first | left; constructor <;> linarith | right; constructor <;> linarith
    · exact Or.inr ⟨by linarith,by linarith⟩
  have inv A B C D (s : A+B+C+D=1) : H A B C D=H a b c d ↔
      (A,B,C,D)=F e o u v ∨ (A,B,C,D)=F e o (-u) (-v) ∨
      (A,B,C,D)=F o e u v ∨ (A,B,C,D)=F o e (-u) (-v) := by
    constructor
    · intro z; dsimp only [H] at z; simp only [Prod.mk.injEq] at z
      obtain ⟨h,i,j,k⟩ := z
      have par : (A+C-e)*(A+C-o)=0 := by
        dsimp only [e,o]
        linear_combination -(i+k)/2+(A+C)*(s-sum)
      have uv := eq (A-C) (B-D) u v (by dsimp [u,v]; linear_combination h-j)
        (by dsimp [u,v]; linear_combination (i-k)/2)
      dsimp only [F,e,o,u,v] at *
      rcases mul_eq_zero.mp par with l|l <;> rcases uv with ⟨w,x⟩|⟨w,x⟩
      · left; simp only [Prod.mk.injEq]
        exact ⟨by linarith only [l,w,x,sum,s],by linarith only [l,w,x,sum,s],
          by linarith only [l,w,x,sum,s],by linarith only [l,w,x,sum,s]⟩
      · right; left; simp only [Prod.mk.injEq]
        exact ⟨by linarith only [l,w,x,sum,s],by linarith only [l,w,x,sum,s],
          by linarith only [l,w,x,sum,s],by linarith only [l,w,x,sum,s]⟩
      · right; right; left; simp only [Prod.mk.injEq]
        exact ⟨by linarith only [l,w,x,sum,s],by linarith only [l,w,x,sum,s],
          by linarith only [l,w,x,sum,s],by linarith only [l,w,x,sum,s]⟩
      · right; right; right; simp only [Prod.mk.injEq]
        exact ⟨by linarith only [l,w,x,sum,s],by linarith only [l,w,x,sum,s],
          by linarith only [l,w,x,sum,s],by linarith only [l,w,x,sum,s]⟩
    · intro z; dsimp only [F,e,o,u,v] at z; rcases z with h|h|h|h <;>
        simp only [Prod.mk.injEq] at h ⊢ <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;>
        dsimp [H] <;> simp only [Prod.mk.injEq] <;> exact ⟨by ring,by ring,by ring,by ring⟩
  refine ⟨inv,?_,⟨?_,?_⟩⟩
  · refine ⟨c,d,a,b,pc,pd,pa,pb,diffE.symm,diffO.symm,diffE,diffO,add_comm ..,?_⟩
    dsimp only [H]; simp only [Prod.mk.injEq]; exact ⟨by ring,by ring,by ring,by ring⟩
  · rintro ⟨A,B,C,D,pa,pb,pc,pd,s,n,z⟩
    rcases (inv A B C D s).mp z with h|h|h|h <;> dsimp only [F] at h <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    · exact False.elim (n (by ring))
    · exact False.elim (n (by ring))
    all_goals constructor <;> rw [abs_lt] <;> constructor <;> linarith
  · rintro ⟨pu,pv⟩; rw [abs_lt] at pu pv
    have z : o+e=1 := by dsimp [o,e]; linarith only [sum]
    have s : (o+u)/2+(e+v)/2+(o-u)/2+(e-v)/2=1 := by linarith only [z]
    refine ⟨(o+u)/2,(e+v)/2,(o-u)/2,(e-v)/2,by linarith only [pu.1],by linarith only [pv.1],
      by linarith only [pu.2],by linarith only [pv.2],s,?_,
      (inv _ _ _ _ s).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    intro q; apply uneven; change e=o; linarith only [q]

end MathlibExt.Probability
