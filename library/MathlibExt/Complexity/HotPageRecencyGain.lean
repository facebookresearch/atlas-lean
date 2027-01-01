/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Recency gain with one hot page and two cold pages

Motivation (not formalized here): in stationarity, a two-slot cache serves independent requests
for three pages: one hot page with probability $1/2 \le c < 1$ and two cold pages with total
probability $t = 1 - c$. Their two probabilities have product $x$, which ranges over
$[0, t^2/4]$, with $x = t^2/4$ exactly for equal cold probabilities. Under uniform random
eviction the stationary weights of the resident pairs are proportional to the products of
their probabilities; under recency eviction the resident pages are the two latest distinct
requests. A hand computation gives the per-request miss savings of recency over uniform
eviction as $cF(x)$, with $F$ as in `hot_page_recency_gain`. The theorem below only states
the analytic maximization of $cF$.
-/

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **The best cold-rate product for the recency-gain function.**
Let $1/2 \le c < 1$, $t = 1 - c$ and $B = t^2/4$. For $x \in [0, B]$ put
$F(x) = 3x/(ct+x) - 2x/t - 2(1+c)x/(c+x)$ and $E(x) = 3ct/(ct+x)^2 - 2/t - 2c(1+c)/(c+x)^2$,
and for real $a$ put $\mathrm{test}(a) = 24a(1+a)^3 - (1+3a)^2\left((1+a)^3 + 16a(1-a)\right)$.
Call $x \in [0, B]$ a strict maximizer when $cF(y) < cF(x)$ for every $y \in [0, B]$ with
$y \ne x$. Then $B$ is a strict maximizer if and only if $\mathrm{test}(c) \ge 0$. If
$\mathrm{test}(c) < 0$, some $x$ with $0 < x < B$ and $E(x) = 0$ is a strict maximizer.
Finally, $\mathrm{test}(1/2) < 0 < \mathrm{test}(2/3)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent page requests. The
maximization of $cF$ on $[0, B]$ is proved here; the cache model is not formalized. -/
theorem hot_page_recency_gain (c : ℝ) (hc : c ∈ Ico (1 / 2 : ℝ) 1) :
    let t := 1-c; let B := t^2/4
    let F := fun x : ℝ => 3*x/(c*t+x)-2*x/t-2*(1+c)*x/(c+x)
    let E := fun x : ℝ => 3*c*t/(c*t+x)^2-2/t-2*c*(1+c)/(c+x)^2
    let test := fun a : ℝ => 24*a*(1+a)^3-(1+3*a)^2*((1+a)^3+16*a*(1-a))
    let best := fun x => x∈Icc 0 B ∧ ∀ y∈Icc 0 B,y≠x → c*F y<c*F x
    (best B ↔ 0≤test c) ∧ (test c<0 → ∃ x∈Ioo 0 B,E x=0 ∧ best x) ∧
      test (1/2)<0 ∧ 0<test (2/3) := by
  intro t B F E test best
  have low := hc.1; have high := hc.2; have pc : 0<c := by linarith
  have pt : 0<t := sub_pos.mpr high; have cc : t≤c := by dsimp only [t]; linarith
  have small : t≤1/2 := by dsimp only [t]; linarith
  have bp : 0<B := div_pos (sq_pos_of_pos pt) (by norm_num)
  have left x (hx : 0≤x) : 0<c*t+x := add_pos_of_pos_of_nonneg (mul_pos pc pt) hx
  have right x (hx : 0≤x) : 0<c+x := add_pos_of_pos_of_nonneg pc hx
  have ratio x (hx : x∈Icc 0 B) : c*t+x≤(5/4)*t*(c+x) := by
    have cap := hx.2; dsimp only [B] at cap
    nlinarith only [cap,mul_nonneg pt.le (sub_nonneg.mpr cc),mul_nonneg pt.le hx.1]
  have cap x (hx : x∈Icc 0 B) : c*t+x≤(5/8)*(c+x) := by
    nlinarith only [ratio x hx,mul_nonneg (sub_nonneg.mpr small) (right _ hx.1).le]
  have strict x y (hx : x∈Icc 0 B) (hy : y∈Icc 0 B) (ne : y≠x) : F y<F x+(y-x)*E x := by
    have p1 := left _ hx.1; have p2 := left _ hy.1
    have q1 := right _ hx.1; have q2 := right _ hy.1
    let U := (c*t+x)^2*(c*t+y); let V := (c+x)^2*(c+y)
    have pu : 0<U := mul_pos (sq_pos_of_pos p1) p2
    have pv : 0<V := mul_pos (sq_pos_of_pos q1) q2
    have bound : U≤((5/8)*(c+x))^2*((5/4)*t*(c+y)) := by
      exact mul_le_mul (pow_le_pow_left₀ p1.le (cap x hx) 2) (ratio y hy) p2.le (sq_nonneg _)
    have cut : 2*(1+c)*U<3*t*V := by
      have tV := mul_pos pt pv; dsimp only [V] at tV ⊢
      nlinarith only [bound,tV,mul_nonneg (sub_nonneg.mpr high.le) pu.le]
    have pp : 0<3*t/U-2*(1+c)/V := sub_pos.mpr ((div_lt_div_iff₀ pv pu).mpr cut)
    have id : F x+(y-x)*E x-F y=(y-x)^2*c*(3*t/U-2*(1+c)/V) := by
      dsimp only [F,E,U,V]; field_simp [p1.ne',p2.ne',q1.ne',q2.ne',pt.ne']; ring
    exact sub_pos.mp (id ▸ mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) pc) pp)
  have l0 := left 0 le_rfl; have r0 := right 0 le_rfl
  have start : 0<E 0 := by
    have id : E 0*(c*t)=1-2*c+2*c^2 := by
      dsimp only [E,t]; field_simp [pc.ne',sub_ne_zero.mpr high.ne']; ring
    have positive : 0<1-2*c+2*c^2 := by nlinarith only [sq_nonneg (c-1/2)]
    exact pos_of_mul_pos_left (id.symm ▸ positive) (mul_pos pc pt).le
  have bb : B∈Icc 0 B := ⟨bp.le,le_rfl⟩
  have atB : E B*(t*(1+3*c)^2*(1+c)^3)=2*test c := by
    have p1 := left _ bp.le; have p2 := right _ bp.le
    dsimp only [E,test]; field_simp [p1.ne',p2.ne',pt.ne']; dsimp only [B,t]; ring
  have posD : 0<t*(1+3*c)^2*(1+c)^3 := by positivity
  have phase : 0≤E B ↔ 0≤test c := by
    rw [←mul_nonneg_iff_of_pos_right posD,atB]; constructor <;> intro h <;> linarith only [h]
  have interior (h : test c<0) : ∃ x∈Ioo 0 B,E x=0 ∧ best x := by
    have endp : E B<0 := lt_of_not_ge (fun z => h.not_ge (phase.mp z))
    have cont : ContinuousOn E (Icc 0 B) := by
      intro x box; have a := sq_pos_of_pos (left x box.1); have b := sq_pos_of_pos (right x box.1)
      dsimp only [E]; fun_prop (disch := first | exact a.ne' | exact b.ne' | exact pt.ne')
    obtain ⟨x,xbox,root⟩ := intermediate_value_Icc' bp.le cont
      (show (0:ℝ)∈Icc (E B) (E 0) from ⟨endp.le,start.le⟩)
    have lo : 0<x := lt_of_le_of_ne xbox.1 (by rintro rfl; linarith only [start,root])
    have hi : x<B := lt_of_le_of_ne xbox.2 (by rintro rfl; linarith only [endp,root])
    refine ⟨x,⟨lo,hi⟩,root,xbox,?_⟩; intro y hy ne
    have h := strict x y xbox hy ne; rw [root,mul_zero,add_zero] at h
    exact mul_lt_mul_of_pos_left h pc
  refine ⟨⟨?_,?_⟩,interior,by norm_num [test],by norm_num [test]⟩
  · intro top; by_contra! bad; obtain ⟨x,hx,_,win⟩ := interior bad
    exact (win.2 B bb hx.2.ne').not_gt (top.2 x win.1 hx.2.ne)
  · intro h; refine ⟨bb,?_⟩; intro y hy ne; apply mul_lt_mul_of_pos_left _ pc
    have v := strict B y bb hy ne
    have neg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (phase.mpr h)
    linarith only [v,neg]

end MathlibExt.Probability
