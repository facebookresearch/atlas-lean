/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Integer reserves hide a change from two bidders to four on an entire family of auctions.**
Independent, identically distributed bids take the three prices $0,1,2$. The winner pays the
larger of the reserve and the second bid; a bid qualifies when it is at least the reserve, so
the item sells at equality, and no qualifying bid yields no revenue. Write $a,c$ for a bidder's
chances of bidding zero and of bidding at most one. For $n$ bidders put
$J_n(u)=n(1-u)u^{n-1}$, the chance that exactly one bid exceeds a threshold at which the
single-bid cumulative probability is $u$. The mean revenue at reserve $r$ is taken to be
$V_n(a,c;r)=(1-a^n-J_n(a))+(1-c^n-J_n(c))+rJ_n(a)$ for $0\le r\le1$ and
$V_n(a,c;r)=2(1-c^n-J_n(c))+rJ_n(c)$ for $1<r\le2$. Fix the four-bidder zero chance $b$ with
$0<b<\tfrac12$.

There are $a$ and $s$ with $0<a<b^2$, $\tfrac12<s<1$, $b<s$ and $a<s^2$ such that the
two-bidder catalogue with chances $(a, s^2)$ and the four-bidder catalogue with chances
$(b, s)$ have equal mean revenue at reserves $0, 1, 2$. Among all $A, C, S$ with $0<A<C\le1$ and
$b<S<1$, the revenues for $(A, C)$ with two bidders and $(b, S)$ with four bidders agree at
those three reserves only when $(A, C, S) = (a, s^2, s)$. The two catalogues also have equal
revenue at every reserve in $[0, 1]$, while at every reserve $r$ with $1<r<2$ the four-bidder
revenue exceeds the two-bidder revenue by exactly $2(2-r)\,s^2(1-s)^2 > 0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent bidder draws. The
population aliases on the reserve grid and their separation between prices are proved here. -/
theorem three_price_reserve_population_alias (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) (1 / 2)) :
    let J := fun (n : ℕ) (u : ℝ) => (n:ℝ)*(1-u)*u^(n-1)
    let V := fun (n : ℕ) (a c r : ℝ) => if r≤1 then
      1-a^n-J n a+1-c^n-J n c+r*J n a else 2*(1-c^n-J n c)+r*J n c
    let matchGrid := fun a c s => ∀ k : Fin 3,V 2 a c k.val=V 4 b s k.val
    ∃ a∈Ioo (0:ℝ) (b^2),∃ s∈Ioo (1/2:ℝ) 1,b<s ∧ a<s^2 ∧ matchGrid a (s^2) s ∧
      (∀ A C S : ℝ,0<A → A<C → b<S → S<1 → (matchGrid A C S ↔ A=a ∧ C=s^2 ∧ S=s)) ∧
      (∀ r∈Icc (0:ℝ) 1,V 2 a (s^2) r=V 4 b s r) ∧ ∀ r∈Ioo (1:ℝ) 2,
        0<V 4 b s r-V 2 a (s^2) r ∧ V 4 b s r-V 2 a (s^2) r=(2-r)*2*(s*(1-s))^2 := by
  intro J V matchGrid; have p := hb.1; have h := hb.2
  let f := fun x : ℝ => x*(1-x); let K := 2*b^3*(1-b)
  have b1 : b<1 := by linarith
  have bs : b^2<b := by nlinarith only [mul_pos p (sub_pos.mpr b1)]
  have bz := sq_pos_of_pos p
  have kp : 0<K := by
    dsimp [K]; exact mul_pos (mul_pos (by norm_num) (pow_pos p _)) (sub_pos.mpr b1)
  have kb : K<f (b^2) := by
    dsimp only [f,K]; nlinarith only [mul_pos bz (sq_pos_of_pos (sub_pos.mpr b1))]
  have fc : Continuous f := by dsimp only [f]; fun_prop
  obtain ⟨a,box,fa⟩ := intermediate_value_Icc bz.le fc.continuousOn
    (show K∈Icc (f 0) (f (b^2)) from ⟨by simpa [f] using kp.le,kb.le⟩)
  have az : 0<a := lt_of_le_of_ne box.1 (by rintro rfl; simp [f] at fa; linarith)
  have ab : a<b^2 := lt_of_le_of_ne box.2 (by rintro rfl; linarith)
  let D := b^4-a^2
  have dp : 0<D := by dsimp [D]; nlinarith only [mul_pos (sub_pos.mpr ab) (add_pos bz az)]
  have db : D<2*(f b)^2 := by
    have bound : b^2<2*(1-b)^2 := by nlinarith only [sq_nonneg b,h]
    dsimp only [D,f]; nlinarith only [sq_nonneg a,mul_pos bz (sub_pos.mpr bound)]
  have fb : f b<1/4 := by dsimp only [f]; nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)]
  have posf : 0<f b := mul_pos p (sub_pos.mpr b1)
  let L := fun t => 2*(f t)^2
  have half : D<L (1/2) := by
    have pr := mul_pos (sub_pos.mpr fb) (show 0<1/4+f b by linarith)
    dsimp only [L]; change D<2*((1/2:ℝ)*(1-1/2))^2; nlinarith only [db,pr]
  have lc : Continuous L := by dsimp only [L,f]; fun_prop
  obtain ⟨s,S,eq⟩ := intermediate_value_Icc' (by norm_num : (1/2:ℝ)≤1) lc.continuousOn
    (show D∈Icc (L 1) (L (1/2)) from ⟨by simpa [L,f] using dp.le,half.le⟩)
  have sl : 1/2<s := lt_of_le_of_ne S.1 (by rintro rfl; linarith)
  have su : s<1 := lt_of_le_of_ne S.2 (by rintro rfl; simp [L,f] at eq; linarith)
  have sa := h.trans sl; have posS := p.trans sa
  have ac : a<s^2 := ab.trans (pow_lt_pow_left₀ sa p.le (by decide))
  have laws (A C S : ℝ) (posC : 0<C) : matchGrid A C S ↔
      C=S^2 ∧ f A=K ∧ b^4-A^2=L S := by
    constructor
    · intro fit; have t := fit 2; have u := fit 1; have v := fit 0
      norm_num [V,J] at t u v
      have sc : C=S^2 := (sq_eq_sq₀ posC.le (sq_nonneg S)).mp (by nlinarith only [t])
      rw [sc] at u v; refine ⟨sc,?_,?_⟩
      · dsimp only [f,K]; linarith only [u,v]
      · dsimp only [f,L]; linarith only [u]
    · rintro ⟨rfl,Aeq,Seq⟩ k; fin_cases k <;> norm_num [V,J] <;>
        dsimp only [f,K,L] at Aeq Seq <;> linarith only [Aeq,Seq]
  have fit := (laws a _ s (sq_pos_of_pos posS)).mpr ⟨rfl,fa,eq.symm⟩
  refine ⟨a,⟨az,ab⟩,s,⟨sl,su⟩,sa,ac,fit,?_,?_,?_⟩
  · intro A C T pA AC bT Tu; constructor
    · intro grid; obtain ⟨c,ka,d⟩ := (laws A C T (pA.trans AC)).mp grid
      have pt := p.trans bT; have ft := mul_pos pt (sub_pos.mpr Tu)
      have a2 : A<b^2 := by
        by_contra! ge; dsimp only [L,f] at d
        nlinarith only [d,mul_nonneg (sub_nonneg.mpr ge) (add_pos pA bz).le,sq_pos_of_pos ft]
      have same : A=a := by
        have e : (A-a)*(1-A-a)=0 := by dsimp only [f] at ka fa; linarith only [ka,fa]
        have plus : 0<1-A-a := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right plus.ne')
      rw [same] at d; have es : f T=f s := (sq_eq_sq₀ ft.le (mul_pos posS (sub_pos.mpr su)).le).mp
        (by dsimp only [L,D] at eq d; linarith only [eq,d])
      have branches : (T-s)*(1-T-s)=0 := by dsimp only [f] at es; linarith only [es]
      have ts : T=s := by
        rcases mul_eq_zero.mp branches with z|z
        · linarith only [z]
        · have low : f b<f T := by
            dsimp only [f]; nlinarith only [mul_pos (sub_pos.mpr bT) (show 0<1-b-T by linarith)]
          have ft' : 0<f T := ft
          have larger := mul_pos (sub_pos.mpr low) (add_pos ft' posf)
          dsimp only [D] at db; dsimp only [L] at d; nlinarith only [db,d,larger]
      exact ⟨same,ts ▸ c,ts⟩
    · rintro ⟨rfl,rfl,rfl⟩; exact fit
  · intro r box; simp only [V,box.2,ite_true]; norm_num [J]; dsimp only [f,K,L,D] at fa eq
    linear_combination (2*r-2)*fa-eq
  · intro r box; simp only [V,box.1.not_ge,ite_false]; norm_num [J]
    have exactGap : 0<(2-r)*2*(s*(1-s))^2 :=
      mul_pos (mul_pos (sub_pos.mpr box.2) (by norm_num))
        (sq_pos_of_pos (mul_pos posS (sub_pos.mpr su)))
    constructor
    · linarith only [exactGap]
    · ring

end MathlibExt.Probability
