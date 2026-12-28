/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

private theorem spreadCell (x t : ℝ) (hx : x < 1) (ht : t < 1) :
    x/(1-x) - t/(1-t) - (x-t)/(1-t)^2 = (x-t)^2/((1-x)*(1-t)^2) := by
  field_simp [(sub_pos.mpr hx).ne',(sub_pos.mpr ht).ne']; ring

/-- **Splitting the same rare mass can put the two leading discoveries in either order.**
Sample names independently and report the second distinct name to appear. Two leading
names have probabilities $a$ and $b$, and other names have probabilities $p_1,\dots,p_k$.
Write $s(a,b,p)=\frac{ba}{1-b}+a\sum_i\frac{p_i}{1-p_i}$. Whenever $0\le b<1$ and
$0\le p_i<1$ for every $i$,
$$s(a,b,p)=\sum_{n\ge0}\Bigl(b^{n+1}a+\sum_i p_i^{n+1}a\Bigr).$$
The $n$-th term is the chance that the first $n+1$ draws all show one other name and the
next draw shows the leader of probability $a$. These runs are disjoint, and together they
are the outcomes in which that leader is the second distinct name, so $s(a,b,p)$ is its
chance of being reported. Now let $a>b>0$, and let the remaining mass $c=1-a-b$ be
positive and no larger than $b$. Split this remaining mass among $k\ge2$ other names.
Over all such splits the advantage of the first leader over the second is smallest
uniquely at equal rare masses. Moreover, for every prescribed integer $m\ge3$ one can
choose a single pair of leading probabilities and one fixed remaining mass so that, for
equal splits into $k\ge2$ rare names, the leaders tie exactly at $k=m$. The larger leader
is more likely to appear second for $k<m$ and less likely for $k>m$. Here an advantage is
the difference of the two unconditioned chances, not their ratio.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite observations. The
series for the chance of being reported second, the extremal rare allocation and the selectable
tie size are proved here. -/
theorem second_discovery_fragmentation :
    let score := fun (a b : ℝ) {k : ℕ} (p : Fin k → ℝ) => b*a/(1-b)+(∑ i,p i/(1-p i))*a
    let gap := fun (a b : ℝ) {k : ℕ} (p : Fin k → ℝ) => score a b p-score b a p
    (∀ (a b : ℝ) {k : ℕ} (p : Fin k → ℝ),0≤b → b<1 → (∀ i,0≤p i) → (∀ i,p i<1) →
      score a b p=∑' n : ℕ,(b^(n+1)*a+∑ i,p i^(n+1)*a)) ∧
    (∀ (a b c : ℝ) (k : ℕ),0<c → c≤b → b<a → a+b+c=1 → 2≤k →
      ∀ p : Fin k → ℝ,(∀ i,0≤p i) → (∑ i,p i)=c →
      (gap a b (fun _ : Fin k => c/k))≤gap a b p ∧
      (gap a b p=gap a b (fun _ : Fin k => c/k) ↔ ∀ i,p i=c/k)) ∧
      ∀ m : ℕ,3≤m → ∃ a b c : ℝ,0<c ∧ c=b ∧ b<a ∧ a+b+c=1 ∧ ∀ k : ℕ,2≤k →
        let g := gap a b (fun _ : Fin k => c/k)
        (g=0 ↔ k=m) ∧ (0<g ↔ k<m) ∧ (g<0 ↔ m<k) := by
  intro score gap
  let H := fun x : ℝ => x/(1-x)
  have factor (a b : ℝ) (ha : a<1) (hb : b<1) {k : ℕ} (p : Fin k → ℝ) :
      gap a b p=(a-b)*((∑ i,H (p i))-a*b/((1-a)*(1-b))) := by
    dsimp only [gap,score,H]; field_simp [(sub_pos.mpr ha).ne',(sub_pos.mpr hb).ne']; ring
  have run (x a : ℝ) (x0 : 0≤x) (x1 : x<1) : HasSum (fun n : ℕ => x^(n+1)*a) (x*a/(1-x)) := by
    have g := (hasSum_geometric_of_lt_one x0 x1).mul_left (x*a)
    rw [← div_eq_mul_inv] at g
    convert g using 1; funext n; ring
  refine ⟨?_,?_⟩
  · intro a b k p b0 b1 p0 p1
    have all := (run b a b0 b1).add (hasSum_sum (s:=univ) fun i _ => run (p i) a (p0 i) (p1 i))
    rw [show (∑' n : ℕ,(b^(n+1)*a+∑ i,p i^(n+1)*a))=_ from all.tsum_eq]
    dsimp only [score]; rw [sum_mul]; congr 1
    refine sum_congr rfl fun i _ => ?_; ring
  constructor
  · intro a b c k pc cb ba mass many p nn unit
    have ha : a<1 := by linarith
    have hb : b<1 := ba.trans ha
    have kk : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
    let t := c/k
    have ct : t≤c := by
      apply (div_le_iff₀ kk).mpr
      nlinarith only [pc,show (1:ℝ)≤k by exact_mod_cast (by omega : 1≤k)]
    have ht : t<1 := ct.trans_lt (cb.trans_lt hb)
    have small i : p i<1 := by
      have l := single_le_sum (s:=univ) (fun j _ => nn j) (mem_univ i); rw [unit] at l
      linarith
    let z := fun i => (p i-t)^2/((1-p i)*(1-t)^2)
    have pos i : 0≤z i :=
      div_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr (small i).le) (sq_nonneg _))
    have delta : (∑ i,H (p i))-(∑ _ : Fin k,H t)=∑ i,z i := by
      have loc i : H (p i)-H t=(p i-t)/(1-t)^2+z i := by
        dsimp only [H,z]; linarith only [spreadCell (p i) t (small i) ht]
      rw [←sum_sub_distrib]; simp_rw [loc]; rw [sum_add_distrib,←sum_div,sum_sub_distrib,unit]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp only [t]
      field_simp [kk.ne']; ring
    have diff : gap a b p-gap a b (fun _ : Fin k => t)=(a-b)*(∑ i,z i) := by
      rw [factor a b ha hb,factor a b ha hb]; linear_combination (a-b)*delta
    have non := sum_nonneg (s:=univ) (fun i _ => pos i)
    refine ⟨by linarith only [diff,mul_nonneg (sub_nonneg.mpr ba.le) non],?_⟩
    constructor
    · intro e; change gap a b p=gap a b (fun _ : Fin k => t) at e
      rw [e,sub_self] at diff
      have zs := (mul_eq_zero.mp diff.symm).resolve_left (sub_pos.mpr ba).ne'
      intro i
      have eq := (sum_eq_zero_iff_of_nonneg (s:=Finset.univ) (fun j _ => pos j)).mp zs i
        (mem_univ i)
      have dp : 0<(1-p i)*(1-t)^2 :=
        mul_pos (sub_pos.mpr (small i)) (sq_pos_of_pos (sub_pos.mpr ht))
      have sq := (div_eq_zero_iff.mp eq).resolve_right dp.ne'
      by_contra ne; exact (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)).ne' sq
    · intro e; rw [show p=(fun _ => t) by funext i; exact e i]
  · intro m hm; let M : ℝ := m
    let F := fun x : ℝ => 2*(M+1)*x^2-(4*M+1)*x+M
    have mm : (3:ℝ)≤M := by dsimp only [M]; exact_mod_cast hm
    have left : 0<F (1/4) := by dsimp only [F]; linarith
    have right : F (1/3)<0 := by dsimp only [F]; linarith
    obtain ⟨c,box,zero⟩ := intermediate_value_Icc' (by norm_num : (1/4:ℝ)≤1/3)
      (by dsimp only [F]; fun_prop) (show (0:ℝ)∈Icc (F (1/3)) (F (1/4)) from ⟨right.le,left.le⟩)
    have low : 1/4<c := lt_of_le_of_ne box.1 (by intro h; rw [←h] at zero; linarith)
    have high : c<1/3 := lt_of_le_of_ne box.2 (by intro h; rw [h] at zero; linarith)
    let a := 1-2*c
    have pc : 0<c := by linarith
    have ba : c<a := by dsimp only [a]; linarith
    have ac : a<1 := by dsimp only [a]; linarith
    have uc : c<1 := by linarith
    let R := fun x : ℝ => c*x/(x-c)
    have kp (k : ℕ) (hk : 2≤k) : c<(k:ℝ) := by
      have kk : (2:ℝ)≤k := by exact_mod_cast hk
      linarith
    have Rs (n : ℕ) (hn : 2≤n) : (∑ _i : Fin n,H (c/n))=R n := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,H,R]
      have dn := sub_pos.mpr (kp n hn); have pn : 0<(n:ℝ) := pc.trans (kp n hn)
      field_simp [dn.ne',pn.ne']
    have eq : R M=a*c/((1-a)*(1-c)) := by
      have D : 0<M-c := by linarith
      dsimp only [F] at zero; dsimp only [R]
      rw [div_eq_div_iff D.ne' (mul_ne_zero (sub_pos.mpr ac).ne' (sub_pos.mpr uc).ne')]
      dsimp only [a]
      linear_combination -c*zero
    have anti (x y : ℝ) (px : c<x) (py : c<y) : R x<R y ↔ y < x := by
      dsimp only [R]; rw [div_lt_div_iff₀ (sub_pos.mpr px) (sub_pos.mpr py)]
      constructor <;> intro h
      · by_contra! bad; nlinarith only [h,mul_nonneg (sq_nonneg c) (sub_nonneg.mpr bad)]
      · nlinarith only [mul_pos (sq_pos_of_pos pc) (sub_pos.mpr h)]
    refine ⟨a,c,c,pc,rfl,ba,by dsimp [a]; ring,?_⟩
    intro k hk g; have pos : 0<a-c := sub_pos.mpr ba
    have gm : g=(a-c)*(R k-R M) := by dsimp only [g]; rw [factor _ _ ac uc,Rs k hk,eq]
    have pM := kp m (by omega); have pk := kp k hk
    have above : 0<g ↔ k < m := by
      rw [gm,mul_pos_iff_of_pos_left pos,sub_pos,anti _ _ pM pk]; exact_mod_cast Iff.rfl
    have below : g<0 ↔ m < k := by
      rw [gm,show (0:ℝ)=(a-c)*0 by ring,mul_lt_mul_iff_right₀ pos,sub_neg,anti _ _ pk pM]
      exact_mod_cast Iff.rfl
    refine ⟨?_,above,below⟩; constructor
    · intro h; exact le_antisymm (le_of_not_gt fun l => (below.mpr l).ne h)
        (le_of_not_gt fun l => (above.mpr l).ne' h)
    · rintro rfl; rw [gm]; dsimp only [M]; ring

end MathlibExt.Probability
