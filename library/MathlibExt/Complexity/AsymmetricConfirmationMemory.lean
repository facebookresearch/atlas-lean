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

/-- **Confirmation histories in opposite enrollment cohorts distinguish two carryover rates.**
Draw a fixed latent success chance $0<p<1$ from a finite law. The unconditional enrollment
success chance is $0<m<1$. Positive and negative first bits form separately normalized cohorts.
Given $p$ and the first-bit cohort, use independent refresh coins across dates, with refresh
probabilities $0<a,b\le1$ in the respective cohorts. On refresh use a fresh Bernoulli($p$)
draw; these draws are iid and independent of the coins. Otherwise repeat the last outcome.
Convert the first three continuation moments in each cohort to moments of its one-step escape
chance. Under the common law tilted by $p(1-p)$ let $0<t<1$ be the mean of the
latent propensity and let $s>0$ be its variance. These readings identify $m,a,b,t,s$ and the
positive population mean $d$ of $p(1-p)$. No known enrollment counts or matched directional
rates are needed. The algebraic result holds for any positive $d,s$ with those ranges; with
one fixed propensity the same histories at all depths need not identify the rates: for any
two interior propensities $p,q$, use any $0<c<\min(p,q,1-p,1-q)$ for both escape chances.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, gives the finite product law for independent
sampling. The separately normalized directional memory calibration is proved here. -/
theorem asymmetric_confirmation_memory :
    let ok := fun m d t s a b : ℝ => m∈Ioo (0:ℝ) 1 ∧ 0<d ∧ t∈Ioo (0:ℝ) 1 ∧ 0<s ∧
      a∈Ioc (0:ℝ) 1 ∧ b∈Ioc (0:ℝ) 1
    let row := fun (m d t s a : ℝ) =>
      let u := a*d/m; (u,u*a*t,u*a^2*(t^2+s))
    let R := fun m d t s a b => (row m d (1-t) s a,row (1-m) d t s b)
    (∀ m d t s a b M D T S A B,ok m d t s a b → ok M D T S A B →
      (R m d t s a b=R M D T S A B ↔ m=M ∧ d=D ∧ t=T ∧ s=S ∧ a=A ∧ b=B)) ∧
      (∀ p∈Ioo (0:ℝ) 1,∀ q∈Ioo (0:ℝ) 1,∀ c∈Ioo (0:ℝ) (min (min p q) (min (1-p) (1-q))),
        let F := fun (p a b : ℝ) (n : ℕ) => ((1-a*(1-p))^n,(1-b*p)^n)
        c/(1-p)∈Ioo (0:ℝ) 1 ∧ c/p∈Ioo (0:ℝ) 1 ∧ c/(1-q)∈Ioo (0:ℝ) 1 ∧ c/q∈Ioo (0:ℝ) 1 ∧
          ∀ n,F p (c/(1-p)) (c/p) n=F q (c/(1-q)) (c/q) n) := by
  intro ok row R; constructor
  · intro m d t s a b M D T S A B h H; constructor
    · intro eq; obtain ⟨hm,pd,ht,ps,ha,hb⟩ := h; obtain ⟨hM,pD,hT,pS,hA,hB⟩ := H
      have side (m d t s a M D T S A : ℝ) (pm : 0<m) (pd : 0<d) (pa : 0<a)
          (e : row m d t s a=row M D T S A) : a*d/m=A*D/M ∧ a*t=A*T ∧ a^2*s=A^2*S := by
        simp only [row,Prod.mk.injEq] at e; obtain ⟨u,v,w⟩ := e; rw [←u] at v w
        have pp := div_pos (mul_pos pa pd) pm
        have et := mul_left_cancel₀ pp.ne' (show a*d/m*(a*t)=a*d/m*(A*T) by linear_combination v)
        have ev := mul_left_cancel₀ pp.ne'
          (show a*d/m*(a^2*(t^2+s))=a*d/m*(A^2*(T^2+S)) by linear_combination w)
        exact ⟨u,et,by linear_combination ev-(a*t+A*T)*et⟩
      have u := side _ _ _ _ _ _ _ _ _ _ hm.1 pd ha.1 (congrArg Prod.fst eq)
      have v := side _ _ _ _ _ _ _ _ _ _ (sub_pos.mpr hm.2) pd hb.1 (congrArg Prod.snd eq)
      change a*d/m=A*D/M ∧ a*(1-t)=A*(1-T) ∧ a^2*s=A^2*S at u
      change b*d/(1-m)=B*D/(1-M) ∧ b*t=B*T ∧ b^2*s=B^2*S at v
      have square : (a*B)^2=(A*b)^2 := by
        apply mul_right_cancel₀ ps.ne'; linear_combination B^2*u.2.2-A^2*v.2.2
      have rel := (sq_eq_sq₀ (mul_pos ha.1 hB.1).le (mul_pos hA.1 hb.1).le).mp square
      have aa := mul_right_cancel₀ hB.1.ne'
        (show a*B=A*B by linear_combination B*u.2.1+A*v.2.1+t*rel)
      subst A; have bb := mul_left_cancel₀ ha.1.ne' rel; subst B
      have tt := mul_left_cancel₀ hb.1.ne' v.2.1
      have ss := mul_left_cancel₀ (sq_pos_of_pos ha.1).ne' u.2.2
      have pos := (div_eq_div_iff hm.1.ne' hM.1.ne').mp u.1
      have neg := (div_eq_div_iff (sub_pos.mpr hm.2).ne' (sub_pos.mpr hM.2).ne').mp v.1
      have h1 := mul_left_cancel₀ ha.1.ne' (show a*(d*M)=a*(D*m) by linear_combination pos)
      have h2 := mul_left_cancel₀ hb.1.ne' (show b*(d*(1-M))=b*(D*(1-m)) by linear_combination neg)
      have dd : d=D := by linear_combination h1+h2
      rw [←dd] at h1; exact ⟨(mul_left_cancel₀ pd.ne' h1).symm,dd,tt,ss,rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; rfl
  · intro p hp q hq c hc F
    have bound x (px : 0<x) (cx : c<x) : c/x∈Ioo (0:ℝ) 1 := ⟨div_pos hc.1 px,(div_lt_one px).mpr cx⟩
    have lo := hc.2.trans_le (min_le_left ..); have hi := hc.2.trans_le (min_le_right ..)
    refine ⟨bound _ (sub_pos.mpr hp.2) (hi.trans_le (min_le_left ..)),bound _ hp.1 (lo.trans_le
      (min_le_left ..)),
      bound _ (sub_pos.mpr hq.2) (hi.trans_le (min_le_right ..)),bound _ hq.1 (lo.trans_le
        (min_le_right ..)),?_⟩
    intro n; dsimp only [F]
    rw [div_mul_cancel₀ _ (sub_pos.mpr hp.2).ne',div_mul_cancel₀ _ hp.1.ne',
      div_mul_cancel₀ _ (sub_pos.mpr hq.2).ne',div_mul_cancel₀ _ hq.1.ne']

end MathlibExt.Probability
