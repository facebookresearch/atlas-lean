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
open Set

/-- **A one-parameter correction gives the unique minimax unbiased statistic of two noisy reads.**
A count of two independent readings has Bernoulli rate $p$ or $q$ according to the
hidden bit. Assume $0<p<q<1$ and $p(1-p)>q(1-q)$. All unbiased count statistics are
parameterized by their second difference $c$. Write $F,G$ for their two state risks
below. The minimax $c$ is the lower-rate arm's own minimizer $h$ if $G(h)\le F(h)$;
otherwise it is the unique intersection in $(0,h)$. Negative correction and adjustment
beyond $h$ cannot improve the optimum.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.35, p. 63, addresses noise on individual bits. The
two-reading minimax correction under asymmetric label noise is proved here. -/
theorem two_read_unbiased_minimax (p q : ℝ) (pp : 0 < p) (pq : p < q) (q1 : q < 1)
    (hard : q * (1 - q) < p * (1 - p)) :
    let A := p*(1-p); let B := q*(1-q); let d := q-p
    let E := fun t (f : Fin 3 → ℝ) => (1-t)^2*f 0+2*t*(1-t)*f 1+t^2*f 2
    let f := fun (c : ℝ) (i : Fin 3) => ((i.val:ℝ)/2-p)/d+
      c*((if i=2 then 1 else 0)-(p+q)*(i.val:ℝ)/2+p*q)
    let F := fun c => A*(1/(2*d^2)-c+(A+d^2/2)*c^2)
    let G := fun c => B*(1/(2*d^2)+c+(B+d^2/2)*c^2)
    let h := 1/(2*A+d^2)
    (∀ g : Fin 3 → ℝ,E p g=0 ∧ E q g=1 ↔ ∃! c,g=f c) ∧
      (∀ c,E p (fun i => (f c i)^2)=F c ∧ E q (fun i => (f c i-1)^2)=G c) ∧
      ∃ c∈Ioc (0:ℝ) h,(G h≤F h → c=h) ∧ (F h<G h → c<h ∧ F c=G c) ∧
        ∀ z : ℝ,max (F c) (G c)≤max (F z) (G z) ∧ (max (F z) (G z)=max (F c) (G c) ↔ z=c) := by
  intro A B d E f F G h
  have pd : 0<d := sub_pos.mpr pq
  have ap : 0<A := mul_pos pp (sub_pos.mpr (pq.trans q1))
  have bp : 0<B := mul_pos (pp.trans pq) (sub_pos.mpr q1)
  have reads c : E p (f c)=0 ∧ E q (f c)=1 := by
    dsimp [E,f,d]; norm_num; constructor <;> field_simp [sub_ne_zero.mpr pq.ne'] <;> ring
  have df c : f c 2-2*f c 1+f c 0=c := by dsimp [f]; norm_num; ring
  constructor
  · intro g; constructor
    · rintro ⟨x,y⟩; let c := g 2-2*g 1+g 0; let v := fun i => g i-f c i
      have e : v 2-2*v 1+v 0=0 := by dsimp only [v,c]; linear_combination -df c
      have r t : E t v=E t g-E t (f c) := by dsimp only [E,v]; ring
      have l := r p; have m := r q; rw [x,(reads c).1,sub_self] at l
      rw [y,(reads c).2,sub_self] at m
      dsimp only [E] at l m; have n : (q-p)*(2*v 1-2*v 0)=0 := by linear_combination m-l-(q^2-p^2)*e
      have s := (mul_eq_zero.mp n).resolve_left pd.ne'
      have zero : v 0=0 := by linear_combination l-p*s-p^2*e
      have eq : g=f c := by
        funext i; apply sub_eq_zero.mp; change v i=0
        fin_cases i
        · exact zero
        · change v 1=0; linarith only [s,zero]
        · change v 2=0; linarith only [e,s,zero]
      refine ⟨c,eq,fun t z => ?_⟩; change g=f t at z; change t=g 2-2*g 1+g 0; rw [z,df]
    · rintro ⟨c,rfl,_⟩; exact reads c
  refine ⟨?_,?_⟩
  · intro c; dsimp [E,f,F,G,A,B,d]; norm_num
    constructor <;> field_simp [sub_ne_zero.mpr pq.ne'] <;> ring
  have k : h*(2*A+d^2)=1 := div_mul_cancel₀ _ (by positivity)
  have ph : 0<h := one_div_pos.mpr (by positivity)
  have fall : StrictAntiOn F (Iic h) := by
    intro x hx y hy lt; dsimp only [F]; apply mul_lt_mul_of_pos_left _ ap
    have sum : x+y<2*h := by change y≤h at hy; linarith only [lt,hy]
    have g := mul_pos (show 0<2*A+d^2 by positivity) (sub_pos.mpr sum)
    have z : 0<1-(A+d^2/2)*(x+y) := by linarith only [g,k]
    nlinarith only [mul_pos (sub_pos.mpr lt) z]
  have rise : StrictMonoOn G (Ici 0) := by
    intro x hx y _ lt; dsimp only [G]; apply mul_lt_mul_of_pos_left _ bp
    have px : 0≤x := hx; have py := px.trans_lt lt; have z : 0<1+(B+d^2/2)*(x+y) := by positivity
    nlinarith only [mul_pos (sub_pos.mpr lt) z]
  have minF z (ne : z≠h) : F h<F z := by
    have diff : F z-F h=A*(A+d^2/2)*(z-h)^2 := by
      dsimp only [F]; linear_combination A*(z-h)*k
    exact sub_pos.mp (diff ▸ mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)))
  by_cases reg : G h≤F h
  · refine ⟨h,⟨ph,le_rfl⟩,fun _ => rfl,fun z => False.elim (z.not_ge reg),fun z => ?_⟩
    by_cases eq : z=h; · subst z; exact ⟨le_rfl,iff_of_true rfl rfl⟩
    rw [max_eq_left reg]; have l := (minF z eq).trans_le (le_max_left _ (G z))
    exact ⟨l.le,iff_of_false l.ne' eq⟩
  · let D := fun t => G t-F t
    have neg : D 0<0 := by
      dsimp [D,F,G]; simp only [zero_pow (by decide : 2≠0),mul_zero,sub_zero,add_zero]
      exact sub_neg.mpr (mul_lt_mul_of_pos_right hard (by positivity))
    have pos : 0<D h := sub_pos.mpr (lt_of_not_ge reg)
    have co : Continuous D := by dsimp only [D,F,G]; fun_prop
    obtain ⟨c,hc,w⟩ := intermediate_value_Icc ph.le co.continuousOn ⟨neg.le,pos.le⟩
    have c0 : 0<c := lt_of_le_of_ne hc.1 (by rintro rfl; linarith only [w,neg])
    have cl : c<h := lt_of_le_of_ne hc.2 (by rintro rfl; linarith only [w,pos])
    have meet : F c=G c := (sub_eq_zero.mp w).symm
    refine ⟨c,⟨c0,hc.2⟩,fun z => False.elim (reg z),fun _ => ⟨cl,meet⟩,fun z => ?_⟩
    by_cases e : z=c; · subst z; exact ⟨le_rfl,iff_of_true rfl rfl⟩
    have l : max (F c) (G c)<max (F z) (G z) := by
      rcases lt_or_gt_of_ne e with l|l
      · rw [←meet,max_self]; exact (fall (l.le.trans hc.2) hc.2 l).trans_le (le_max_left ..)
      · rw [meet,max_self]; exact (rise c0.le (c0.trans l).le l).trans_le (le_max_right ..)
    exact ⟨l.le,iff_of_false l.ne' e⟩

end MathlibExt.Probability
