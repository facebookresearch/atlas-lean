/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Three distorted failure ratios leave a downward-closed, bounded set of success quotas.**
Independently of iid Bernoulli trials with success probability $0<p<1$, choose a positive
integer quota $k$ or $k+1$, each with positive probability. Count failures until the chosen
number of successes has been reached.
Given zero failures, write $k/(k+w)$ for the conditional chance of the higher quota, with
$w>0$. Read $(j+1)$ times the adjacent failure-bin ratio at $j=0,1,2$ through a common
unknown positive gain and real floor. The failure probability is absorbed into the gain.
Define $C$ as the ratio of the first increment to the second, minus one. Every smaller
positive lower quota can reproduce all three readings. Conversely every fitting quota $K$
satisfies $C(3K^2+7K+2)<2$, so the admissible integer quotas are an initial segment.
At a fixed lower quota $k$, two positive mixture parameters $w,W$ give the same shape
exactly if they coincide or $wW(3k+4+w+W)=k(k+1)(k+2)$. The algebra allows real quotas.
The regression counts failure words for two different integer quota pairs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate draws.
The three-ratio quota segment and partner criterion are derived here. -/
theorem three_ratio_quota_initial_segment (k w : ℝ) (pk : 0 < k) (pw : 0 < w) :
    let D := fun (k w : ℝ) => k*(k+1)*(k+2)+(3*k^2+7*k+2)*w+(3*k+4)*w^2+w^3
    let C := fun k w => 2*w/D k w
    let read := fun k w : ℝ => fun j : ℕ => (k+j)*(k+w+j+1)/(k+w+j)
    let fit := fun K W : ℝ => ∃ s>0,∃ b : ℝ,∀ j : Fin 3,read k w j.val=b+s*read K W j.val
    (∀ K>0,∀ W>0,fit K W ↔ C K W=C k w) ∧
      (∀ K>0,K<k → ∃ W>0,fit K W) ∧
      (∀ K>0,∀ W>0,fit K W → C k w*(3*K^2+7*K+2)<2) ∧
      (∀ W>0,fit k W ↔ W=w ∨ w*W*(3*k+4+w+W)=k*(k+1)*(k+2)) := by
  intro D C read fit
  have den a v (pa : 0<a) (pv : 0≤v) : 0<D a v := by dsimp only [D]; positivity
  let step := fun k w : ℝ => fun j : ℕ => read k w (j+1)-read k w j
  have val a v j (pa : 0<a) (pv : 0<v) :
      step a v j=1+v/((a+v+j)*(a+v+j+1)) := by
    dsimp only [step,read]; push_cast; rw [←add_assoc (a+v) (j:ℝ) 1]
    field_simp [(show 0<a+v+j by positivity).ne',(show 0<a+v+j+1 by positivity).ne']; ring
  have live a v j (pa : 0<a) (pv : 0<v) : 0<step a v j := by rw [val _ _ _ pa pv]; positivity
  have curvature a v (pa : 0<a) (pv : 0<v) : step a v 0/step a v 1-1=C a v := by
    have z0 := val a v 0 pa pv; have z1 := val a v 1 pa pv
    have d0 := den a v pa pv.le; have d1 := live a v 1 pa pv
    apply (sub_eq_iff_eq_add).mpr; apply (div_eq_iff d1.ne').mpr
    dsimp only [C]; rw [z0,z1]; norm_num only [Nat.cast_zero,Nat.cast_one,add_zero]
    field_simp [d0.ne',(show 0<a+v by positivity).ne',(show 0<a+v+1 by positivity).ne',
      (show 0<a+v+1+1 by positivity).ne']; dsimp only [D]; ring
  have rule K W (pK : 0<K) (pW : 0<W) : fit K W ↔ C K W=C k w := by
    rw [←curvature _ _ pk pw,←curvature _ _ pK pW,sub_left_inj]
    rw [div_eq_div_iff (live _ _ _ pK pW).ne' (live _ _ _ pk pw).ne']
    constructor
    · rintro ⟨s,_,b,h⟩; have a := h 0; have c := h 1; have d := h 2
      change read k w 0=b+s*read K W 0 at a; change read k w 1=b+s*read K W 1 at c
      change read k w 2=b+s*read K W 2 at d; dsimp only [step]; linear_combination
        (read K W 1-read K W 0)*(d-c)-(read K W 2-read K W 1)*(c-a)
    · intro eq; let s := step k w 1/step K W 1
      have s1 : s*step K W 1=step k w 1 := div_mul_cancel₀ _ (live _ _ _ pK pW).ne'
      have s0 : s*step K W 0=step k w 0 := by
        apply mul_right_cancel₀ (live K W 1 pK pW).ne'; linear_combination eq+(step K W 0)*s1
      refine ⟨s,div_pos (live _ _ _ pk pw) (live _ _ _ pK pW),read k w 0-s*read K W 0,?_⟩
      intro j; fin_cases j
      · change read k w 0=_; ring
      · change read k w 1=_+s*read K W 1; dsimp only [step] at s0; linear_combination -s0
      · change read k w 2=_+s*read K W 2; dsimp only [step] at s0 s1; linear_combination -s0-s1
  refine ⟨fun K pK W pW => rule K W pK pW,?_,?_,?_⟩
  · intro K pK less
    have inc : D K w<D k w := by dsimp only [D]; gcongr
    have high : C k w<C K w := div_lt_div_of_pos_left (by positivity) (den _ _ pK pw.le) inc
    have start : C K 0=0 := by simp [C]
    have good : 0<C k w := div_pos (by positivity) (den _ _ pk pw.le)
    have cont : ContinuousOn (C K) (Set.Icc 0 w) := by
      apply ContinuousOn.div (by fun_prop) (by dsimp only [D]; fun_prop)
      exact fun v hv => (den K v pK hv.1).ne'
    have inside : C k w∈Set.Icc (C K 0) (C K w) := by rw [start]; exact ⟨good.le,high.le⟩
    obtain ⟨v,hv,e⟩ := intermediate_value_Icc pw.le cont inside
    have pos : 0<v := lt_of_le_of_ne hv.1 (by rintro rfl; rw [start] at e; exact good.ne e)
    exact ⟨v,pos,(rule _ _ pK pos).mpr e⟩
  · intro K pK W pW fit; rw [←(rule _ _ pK pW).mp fit]; dsimp only [C]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (den _ _ pK pW.le)]; dsimp only [D]
    nlinarith only [mul_pos (mul_pos pK (by positivity : 0<K+1)) (by positivity : 0<K+2),
      mul_pos (by positivity : 0<3*K+4) (sq_pos_of_pos pW),pow_pos pW 3]
  · intro W pW; rw [rule _ _ pk pW]; dsimp only [C]
    rw [div_eq_div_iff (den _ _ pk pW.le).ne' (den _ _ pk pw.le).ne']
    have fact : 2*W*D k w-2*w*D k W=2*(W-w)*(k*(k+1)*(k+2)-w*W*(3*k+4+w+W)) := by
      dsimp only [D]; ring
    constructor
    · intro e; rw [e,sub_self,eq_comm,mul_eq_zero] at fact
      rcases fact with l|r
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left (by norm_num)))
      · exact Or.inr (sub_eq_zero.mp r).symm
    · rintro (rfl|e); · rfl
      rw [e,sub_self,mul_zero] at fact; exact sub_eq_zero.mp fact

end MathlibExt.Probability
