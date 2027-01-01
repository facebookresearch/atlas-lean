/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **A chord test gives every triangular law at a specified height and two quantiles.**
Write $W$ for twice the reciprocal of the peak density. Take left and right tail levels
$a^2,b^2$ with $a>0$ and $b>0$. Suppose the mode lies between the two reported
quantiles $x<y$, allowing equality with either quantile, and consider only asymmetric
tents. If $u,v$ are the square-root proportions of support width on either side of the
mode, the gap gives their projection on $(a,b)$. The two signed candidates below,
subject to the straddling inequalities, give all fits, including their locations.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, uses a uniform draw on the unit interval. The
quantile-window inverse for a continuous triangular law is proved here. -/
theorem triangular_quantile_chord (W x y a b : ℝ) (wide : 0 < W)
    (pa : 0 < a) (pb : 0 < b) :
    let h := a^2+b^2; let k := 1-(y-x)/W; let d := sqrt (h-k^2)
    let pair := fun z : ℝ => ((a*k-b*z)/h,(b*k+a*z)/h)
    let ok := fun u v : ℝ => a≤u ∧ b≤v ∧ u≠v
    let fits := fun l u v : ℝ => ok u v ∧ u^2+v^2=1 ∧
      x=l+W*a*u ∧ y=l+W-W*b*v
    let feasible := fun z => ok (pair z).1 (pair z).2
    ((∃ l u v,fits l u v) ↔ 0<k ∧ k^2≤h ∧ (feasible d ∨ feasible (-d))) ∧
      ∀ l u v,fits l u v ↔ 0<k ∧ k^2≤h ∧ ok u v ∧ l=x-W*a*u ∧
        ((u,v)=pair d ∨ (u,v)=pair (-d)) := by
  intro h k d pair ok fits feasible; have ph : 0<h := add_pos (sq_pos_of_pos pa) (sq_pos_of_pos pb)
  have eqk : (1-k)*W=y-x := by dsimp only [k]; ring_nf; field_simp
  have inv u v z (e : a*u+b*v=k) (f : a*v-b*u=z) : (u,v)=pair z := by
    dsimp [pair]; apply Prod.ext <;> dsimp <;> apply (eq_div_iff ph.ne').mpr <;> dsimp only [h]
    · linear_combination a*e-b*f
    · linear_combination b*e+a*f
  have back u v z (e : (u,v)=pair z) (sq : z^2=h-k^2) :
      u^2+v^2=1 ∧ a*u+b*v=k := by
    obtain ⟨p,q⟩ := (show u=(a*k-b*z)/h ∧ v=(b*k+a*z)/h by simpa [pair] using e)
    rw [p,q]; constructor
    · field_simp [ph.ne']; dsimp only [h] at sq ⊢; linear_combination (a^2+b^2)*sq
    · field_simp [ph.ne']; dsimp only [h]; ring
  have iffFit l u v : fits l u v ↔ 0<k ∧ k^2≤h ∧ ok u v ∧ l=x-W*a*u ∧
      ((u,v)=pair d ∨ (u,v)=pair (-d)) := by
    constructor
    · rintro ⟨o,unit,ex,ey⟩
      have e : a*u+b*v=k := by apply mul_left_cancel₀ wide.ne'; linear_combination ey-ex+eqk
      have square : (a*v-b*u)^2=h-k^2 := by dsimp only [h]; linear_combination (a^2+b^2)*unit-
          (a*u+b*v+k)*e
      have bound : k^2≤h := by linarith only [square,sq_nonneg (a*v-b*u)]
      have sq : d^2=h-k^2 := sq_sqrt (sub_nonneg.mpr bound)
      have roots : (a*v-b*u-d)*(a*v-b*u+d)=0 := by linear_combination square-sq
      refine ⟨e ▸ add_pos (mul_pos pa (pa.trans_le o.1)) (mul_pos pb (pb.trans_le o.2.1)),bound,
        o,by linarith only [ex],?_⟩
      rcases mul_eq_zero.mp roots with l|r
      · exact Or.inl (inv _ _ _ e (by linarith only [l]))
      · exact Or.inr (inv _ _ _ e (by linarith only [r]))
    · rintro ⟨_,bound,o,l0,roots⟩; have sq : d^2=h-k^2 := sq_sqrt (sub_nonneg.mpr bound)
      have V : u^2+v^2=1 ∧ a*u+b*v=k := by
        rcases roots with l|r
        · exact back _ _ _ l sq
        · exact back _ _ _ r (by rw [neg_sq,sq])
      refine ⟨o,V.1,by linarith only [l0],?_⟩; linear_combination -l0-eqk+W*V.2
  refine ⟨⟨?_,?_⟩,iffFit⟩
  · rintro ⟨l,u,v,e⟩; obtain ⟨p,q,o,_,l|r⟩ := (iffFit _ _ _).mp e
    · exact ⟨p,q,Or.inl (l ▸ o : ok (pair d).1 (pair d).2)⟩
    · exact ⟨p,q,Or.inr (r ▸ o : ok (pair (-d)).1 (pair (-d)).2)⟩
  · rintro ⟨p,q,L|R⟩
    · let u := (pair d).1; let v := (pair d).2
      exact ⟨x-W*a*u,u,v,(iffFit _ _ _).mpr ⟨p,q,L,rfl,Or.inl rfl⟩⟩
    · let u := (pair (-d)).1; let v := (pair (-d)).2
      exact ⟨x-W*a*u,u,v,(iffFit _ _ _).mpr ⟨p,q,R,rfl,Or.inr rfl⟩⟩

end MathlibExt.Probability
