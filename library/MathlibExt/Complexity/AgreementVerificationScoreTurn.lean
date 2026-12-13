/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Agreement-triggered squared losses switch from hard majority to an interior report.**
The truth bit has chance $0<p<1$ of being positive. A real report $0\le x\le1$ independently
generates a binary prediction with positive chance $x$. Agreement is always verified;
each disagreement cell is verified with the same conditional probability $0<a≤1$.
Charge squared error of the probability report only on verified cases, with zero on skipped
cases. At floors through $1/3$ exactly the hard majority reports are optimal, except that
at $a=1/3,p=1/2$ every report is optimal.
Above that floor the unique optimum is interior. Its displacement from one half is the truthful
displacement times $1+6(1-a)x(1-x)/(3a-1)$. This multiplier varies with the report $x$
when $1/3<a<1$ and is identically one when $a=1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies independent sampling on a finite
positive alphabet. The selectively verified scoring decision is proved here. -/
theorem agreement_verification_score_turn (a p : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    let L := fun q x : ℝ => q*(a+(1-a)*x)*(1-x)^2+(1-q)*(1-(1-a)*x)*x^2
    let best := fun x => x∈Icc (0:ℝ) 1 ∧ ∀ y∈Icc (0:ℝ) 1,L p x≤L p y
    (a≤1/3 → ∀ x∈Icc (0:ℝ) 1,best x ↔
      (x=0 ∧ p≤1/2) ∨ (x=1 ∧ 1/2≤p) ∨ (a=1/3 ∧ p=1/2)) ∧
        (1/3<a → ∃ x∈Ioo (0:ℝ) 1,(∀ y,best y ↔ y=x) ∧
          (x-1/2)*(3*a-1)=(p-1/2)*(3*a-1+6*(1-a)*x*(1-x))) := by
  intro L best
  have flip q x : L q x=L (1-q) (1-x) := by dsimp only [L]; ring
  have hard (low : a≤1/3) q x (pq : 0<q) (qb : q≤1/2) (hx : x∈Icc (0:ℝ) 1) :
      L q 0≤L q x ∧ (L q x=L q 0 ↔ x=0 ∨ (q=1/2 ∧ (x=1 ∨ a=1/3))) := by
    have rem : 0<1-(1-a)*x := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hx.2),ha.1]
    have e : L q x-L q 0=(1-2*q)*(1-(1-a)*x)*x^2+q*(1-3*a)*x*(1-x) := by dsimp only [L]; ring
    have n1 : 0≤1-2*q := by linarith only [qb]
    have n2 : 0≤1-3*a := by linarith only [low]
    have nx := sub_nonneg.mpr hx.2
    have h1 := mul_nonneg (mul_nonneg n1 rem.le) (sq_nonneg x)
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg pq.le n2) hx.1) nx
    refine ⟨by linarith only [e,h1,h2],?_⟩; constructor
    · intro eq; by_cases z : x=0; · exact Or.inl z
      have xp := lt_of_le_of_ne hx.1 (Ne.symm z)
      have one : 1-2*q=0 := by
        by_contra! ne
        have t := mul_pos (mul_pos (lt_of_le_of_ne n1 (Ne.symm ne)) rem) (sq_pos_of_pos xp)
        linarith only [t,e,h2,eq]
      right; refine ⟨by linarith only [one],?_⟩
      by_cases endp : x=1; · exact Or.inl endp
      right; by_contra! ne; have pa : 0<1-3*a := by linarith only [lt_of_le_of_ne low ne]
      have t := mul_pos (mul_pos (mul_pos pq pa) xp) (sub_pos.mpr (lt_of_le_of_ne hx.2 endp))
      linarith only [t,e,h1,eq]
    · rintro (rfl|⟨rfl,rfl|rfl⟩) <;> dsimp only [L] <;> ring
  constructor
  · intro low x hx
    by_cases side : p≤1/2
    · have ok y := hard low p y hp.1 side
      have test : best x ↔ L p x=L p 0 := ⟨fun h => le_antisymm (h.2 0 (by constructor <;>
        norm_num))
        (ok x hx).1,fun h => ⟨hx,fun y hy => h.le.trans (ok y hy).1⟩⟩
      rw [test,(ok x hx).2]; constructor
      · rintro (e|⟨e,f|f⟩)
        · exact Or.inl ⟨e,side⟩
        · exact Or.inr (Or.inl ⟨f,e.ge⟩)
        · exact Or.inr (Or.inr ⟨f,e⟩)
      · rintro (⟨e,_⟩|⟨e,t⟩|⟨e,t⟩)
        · exact Or.inl e
        · exact Or.inr ⟨le_antisymm side t,Or.inl e⟩
        · exact Or.inr ⟨t,Or.inr e⟩
    · have gt := lt_of_not_ge side; have pq := sub_pos.mpr hp.2
      have box y (hy : y∈Icc (0:ℝ) 1) : 1-y∈Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hy.2,by linarith only
        [hy.1]⟩
      have ok y (hy : y∈Icc (0:ℝ) 1) := hard low (1-p) (1-y) pq (by linarith only [gt]) (box _ hy)
      have ord y (hy : y∈Icc (0:ℝ) 1) : L p 1≤L p y := by
        rw [flip p 1,flip p y,sub_self]; exact (ok _ hy).1
      have test : best x ↔ L p x=L p 1 := ⟨fun h => le_antisymm (h.2 1 (by constructor <;>
        norm_num))
        (ord _ hx),fun h => ⟨hx,fun y hy => h.le.trans (ord _ hy)⟩⟩
      rw [test,flip p x,flip p 1,sub_self,(ok x hx).2]; constructor
      · rintro (e|⟨e,_⟩)
        · exact Or.inr (Or.inl ⟨by linarith only [e],gt.le⟩)
        · exfalso; linarith only [e,gt]
      · rintro (⟨_,e⟩|⟨e,_⟩|⟨_,e⟩)
        · exact (side e).elim
        · exact Or.inl (by rw [e,sub_self])
        · exfalso; linarith only [e,gt]
  · intro high; let c := 3*(1-a); let h := fun x : ℝ => x*(2-c*x)
    let d := fun x : ℝ => h x+h (1-x); let f := fun x : ℝ => h x/d x
    have c0 : 0≤c := mul_nonneg (by norm_num) (sub_nonneg.mpr ha.2)
    have gap : 0<2-c := by dsimp only [c]; linarith only [high]
    have id x : d x=2-c+2*c*x*(1-x) := by dsimp only [d,h]; ring
    have pos x (hx : x∈Icc (0:ℝ) 1) : 0<d x := by
      rw [id]
      exact add_pos_of_pos_of_nonneg gap (mul_nonneg (mul_nonneg (by positivity) hx.1)
        (sub_nonneg.mpr hx.2))
    have mono : StrictMonoOn f (Icc (0:ℝ) 1) := by
      intro x hx y hy xy; apply (div_lt_div_iff₀ (pos _ hx) (pos _ hy)).mpr
      have co : 0<2-c+c*(x*y+(1-x)*(1-y)) := add_pos_of_pos_of_nonneg gap
        (mul_nonneg c0 (add_nonneg (mul_nonneg hx.1 hy.1) (mul_nonneg (sub_nonneg.mpr hx.2)
          (sub_nonneg.mpr hy.2))))
      dsimp only [d,h]; nlinarith only [mul_pos (mul_pos (sub_pos.mpr xy) gap) co]
    have cont : ContinuousOn f (Icc (0:ℝ) 1) := by
      dsimp only [f]; exact (by dsimp only [h]; fun_prop : ContinuousOn h _).div
        (by dsimp only [d,h]; fun_prop) (fun x hx => (pos x hx).ne')
    have z0 : f 0=0 := by simp [f,h]
    have z1 : f 1=1 := by simp [f,d,h,gap.ne']
    obtain ⟨x,hx,ex⟩ := intermediate_value_Icc zero_le_one cont
      (show p∈Icc (f 0) (f 1) by rw [z0,z1]; exact ⟨hp.1.le,hp.2.le⟩)
    have xi : x∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (fun e => hp.1.ne (z0.symm.trans (e ▸ ex))),
      lt_of_le_of_ne hx.2 (fun e => hp.2.ne ((e ▸ ex).symm.trans z1))⟩
    have der t : HasDerivAt (L p) (h t-p*d t) t := by
      let x := fun u : ℝ => u
      have dx : HasDerivAt x 1 t := hasDerivAt_id t
      have one := (hasDerivAt_const t (1:ℝ)).sub dx
      have k := (hasDerivAt_const t (1-a)).mul dx
      convert (((hasDerivAt_const t p).mul ((hasDerivAt_const t a).add k)).mul (one.pow 2)).add
        (((hasDerivAt_const t (1-p)).mul ((hasDerivAt_const t (1:ℝ)).sub k)).mul (dx.pow 2)) using 1
      dsimp [x,h,d,c]; ring
    have lc : Continuous (L p) := by dsimp only [L]; fun_prop
    have down : StrictAntiOn (L p) (Icc 0 x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ..) lc.continuousOn; rw [interior_Icc]; intro t ht
      rw [(der t).deriv]; have box : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le.trans hx.2⟩
      have v := (div_lt_iff₀ (pos t box)).mp ((mono box hx ht.2).trans_eq ex); linarith only [v]
    have up : StrictMonoOn (L p) (Icc x 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) lc.continuousOn; rw [interior_Icc]; intro t ht
      rw [(der t).deriv]; have box : t∈Icc (0:ℝ) 1 := ⟨hx.1.trans ht.1.le,ht.2.le⟩
      have v := (lt_div_iff₀ (pos t box)).mp (ex ▸ mono hx box ht.1); linarith only [v]
    have strict y (hy : y∈Icc (0:ℝ) 1) (ne : y≠x) : L p x<L p y := by
      rcases lt_or_gt_of_ne ne with l|l
      · exact down ⟨hy.1,l.le⟩ ⟨hx.1,le_rfl⟩ l
      · exact up ⟨le_rfl,hx.2⟩ ⟨l.le,hy.2⟩ l
    refine ⟨x,xi,?_,?_⟩
    · intro y; constructor
      · intro z; by_contra! ne; exact (strict y z.1 ne).not_ge (z.2 x hx)
      · intro same; subst y; refine ⟨hx,fun y hy => ?_⟩; by_cases e : y=x; · exact e ▸ le_rfl
        exact (strict y hy e).le
    · have eq := (div_eq_iff (pos _ hx).ne').mp ex; rw [id] at eq
      dsimp only [h,c] at eq; linear_combination eq

end MathlibExt.Probability
