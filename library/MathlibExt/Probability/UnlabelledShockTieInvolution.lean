/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Tie-only races in a common shock environment

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan repeats independent randomized decisions. Here repeated ticks also have
a common shock; winner identities and stopping times are suppressed.
-/

@[expose] public section
namespace MathlibExt.Probability.UnlabelledShockTieInvolution

/-- **Odds of a tie rather than a sole firing at the first occupied tick.**
The common shock has odds $s$ per tick. Otherwise two clocks fire independently
with individual odds $x,y$. A shock fires both; empty ticks restart with the
same law. On positive strengths the sum $x+y$ is nonzero. Neither the winning
clock nor the number of empty ticks enters this statistic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan uses independent repetitions of trials. The extra simultaneous shock
and the tie-only report are specific to this race. -/
noncomputable def odds (s x y : ℝ) := s+((1+s)*x*y+s)/(x+y)

private theorem tetrad (s a b c d : ℝ) (p : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) :
    let e := odds s a b; let f := odds s c d; let g := odds s a c; let h := odds s b d
    e*f*(g+h)-(e+f)*(g*h)+s*(2*(g*h-e*f)-(e+f)+(g+h))=0 := by
  dsimp [odds]; field_simp [(add_pos p.1 p.2.1).ne',(add_pos p.2.2.1 p.2.2.2).ne',
    (add_pos p.1 p.2.2.1).ne',(add_pos p.2.1 p.2.2.2).ne']; ring

/-- **Tie odds fix the shock but can invert all individual strengths simultaneously.**
In both fits the common shock odds and every individual strength are positive.
Let $t$ be the positive solution of $(1+s)t^2=s$ for the reference shock. Take
four different labels, with the first three strengths unequal to $t$. Form the
four displayed tie odds from two matchings of these labels. Suppose their
observable contrast $2(gh-ef)-(e+f)+(g+h)$ is nonzero. Agreement on all
distinct pairs then fixes the shock. Either every strength agrees or the
products of corresponding strengths all equal $t^2$. Both possibilities
suffice. A concrete positive, informative four-label table admits the second.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan uses fresh randomness in repeated trials. Calibrating a shared shock
from tie odds alone is an added observation problem. -/
theorem recover {I : Type*} (o : Fin 4 ↪ I) (x X : I → ℝ) (s S t : ℝ)
    (live : ∀ i, 0 < x i ∧ 0 < X i) (ps : 0 < s ∧ 0 < S) (pt : 0 < t)
    (root : (1 + s) * t ^ 2 = s) (info : ∀ j : Fin 3, x (o j.castSucc) ≠ t) :
    let w := fun i j ↦ odds s (x (o i)) (x (o j))
    let check := 2*(w 0 2*w 1 3-w 0 1*w 2 3)-(w 0 1+w 2 3)+(w 0 2+w 1 3)
    (check ≠ 0 → ((∀ i j,i≠j → odds s (x i) (x j)=odds S (X i) (X j)) ↔
      s=S ∧ (x=X ∨ ∀ i,x i*X i=t^2))) ∧
    (let v : Fin 4 → ℝ := ![1,2,3,4]; let W := fun i j ↦ odds (1/3) (v i) (v j)
     2*(W 0 2*W 1 3-W 0 1*W 2 3)-(W 0 1+W 2 3)+(W 0 2+W 1 3)≠0 ∧
       ∀ i j,W i j=odds (1/3) (1/(4*v i)) (1/(4*v j))) := by
  intro w check
  let z := fun a : ℝ ↦ (a-t)/(a+t)
  have comp (a b A B : ℝ) (p : 0<a ∧ 0<b ∧ 0<A ∧ 0<B) :
      odds s a b=odds s A B ↔ z a*z b=z A*z B := by
    have gap : 1+s≠0 := (show 0<1+s by linarith [ps.1]).ne'
    have cross : odds s a b=odds s A B ↔
        (a*b+t^2)*(A+B)=(A*B+t^2)*(a+b) := by
      unfold odds; rw [add_right_inj,div_eq_div_iff (add_pos p.1 p.2.1).ne'
        (add_pos p.2.2.1 p.2.2.2).ne']; constructor <;> intro e
      · apply mul_left_cancel₀ gap; linear_combination e+((A+B)-(a+b))*root
      · linear_combination (1+s)*e-((A+B)-(a+b))*root
    rw [cross]; dsimp [z]; field_simp [(add_pos p.1 pt).ne',(add_pos p.2.1 pt).ne',
      (add_pos p.2.2.1 pt).ne',(add_pos p.2.2.2 pt).ne']; constructor <;> intro e
    · linear_combination 2*t*e
    · apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) pt).ne'; linear_combination e
  constructor
  · intro nz; constructor
    · intro obs
      have A := tetrad s _ _ _ _ ⟨(live (o 0)).1,(live (o 1)).1,(live (o 2)).1,(live (o 3)).1⟩
      have B := tetrad S _ _ _ _ ⟨(live (o 0)).2,(live (o 1)).2,(live (o 2)).2,(live (o 3)).2⟩
      dsimp only at A B
      have eq (i j : Fin 4) (h : i≠j) := obs (o i) (o j) (o.injective.ne h)
      rw [←eq 0 1 (by decide),←eq 2 3 (by decide),←eq 0 2 (by decide),←eq 1 3 (by decide)] at B
      have scale : s=S := by
        apply mul_right_cancel₀ nz
        dsimp only [check,w]
        linear_combination A-B
      subst S
      have prod i j (h : i≠j) := (comp _ _ _ _ ⟨(live i).1,(live j).1,(live i).2,(live
          j).2⟩).mp (obs i j h)
      have non (i : Fin 3) : z (x (o i.castSucc))≠0 := div_ne_zero (sub_ne_zero.mpr (info i))
          (add_pos (live _).1 pt).ne'
      have n0 : z (x (o 0)) ≠ 0 := non 0
      have n1 : z (x (o 1)) ≠ 0 := non 1
      have n2 : z (x (o 2)) ≠ 0 := non 2
      have l := prod (o 0) (o 1) (o.injective.ne (by decide))
      have m := prod (o 0) (o 2) (o.injective.ne (by decide))
      have n := prod (o 1) (o 2) (o.injective.ne (by decide))
      have sq : z (x (o 0))^2=z (X (o 0))^2 := by
        apply mul_right_cancel₀ (mul_ne_zero n1 n2)
        linear_combination z (x (o 0))*z (x (o 2))*l + z (X (o 0))*z (X (o 1))*m-z (X (o 0))^2*n
      refine ⟨rfl,?_⟩; rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with plus|minus
      · left; funext i; have e : z (x i)=z (X i) := by
          by_cases hi : i=o 0
          · simpa [hi] using plus
          · have h := prod (o 0) i (Ne.symm hi); rw [←plus] at h; exact mul_left_cancel₀ n0 h
        dsimp [z] at e; field_simp [(add_pos (live i).1 pt).ne',(add_pos (live i).2 pt).ne'] at e
        apply mul_right_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) pt).ne'; linear_combination e
      · right; intro i; have e : z (x i)= -z (X i) := by
          by_cases hi : i=o 0
          · simpa [hi] using minus
          · have h := prod (o 0) i (Ne.symm hi)
            rw [show z (X (o 0))= -z (x (o 0)) by linarith only [minus]] at h
            apply mul_left_cancel₀ n0; linear_combination h
        dsimp [z] at e; field_simp [(add_pos (live i).1 pt).ne',(add_pos (live i).2 pt).ne'] at e
        linear_combination e/2
    · rintro ⟨rfl,same|inv⟩ i j _
      · rw [same]
      · apply (comp _ _ _ _ ⟨(live i).1,(live j).1,(live i).2,(live j).2⟩).mpr
        have e k : z (x k)= -z (X k) := by
          dsimp [z]
          field_simp [(add_pos (live k).1 pt).ne',(add_pos (live k).2 pt).ne']
          linear_combination 2*(inv k)
        rw [e i,e j]; ring
  · intro v W; constructor
    · norm_num [W,v,odds]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [W,v,odds]

end MathlibExt.Probability.UnlabelledShockTieInvolution
