/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private theorem complementPowers {p q : ℝ} {n m : ℕ} (pn : 0 < n) (pm : 0 < m)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (lo : p ^ n = q ^ m) (hi : (1 - p) ^ n = (1 - q) ^ m) : n=m ∧ p=q := by
  have impossible (p q : ℝ) (n m : ℕ) (nm : n<m) (hn : 0<n) (p0 : p ∈ Ioo (0 : ℝ) 1)
      (q0 : q ∈ Ioo (0 : ℝ) 1) (l : p^n=q^m) (h : (1-p)^n=(1-q)^m) : False := by
    have small (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : x^m<x^n :=
      pow_lt_pow_right_of_lt_one₀ hx.1 hx.2 nm
    have a := (small q q0); have b := small (1-q) ⟨sub_pos.mpr q0.2,by linarith only [q0.1]⟩
    by_cases le : q≤p
    · exact (not_lt_of_ge (pow_le_pow_left₀ q0.1.le le n)) (l ▸ a)
    · have le' : 1-q≤1-p := by linarith only [lt_of_not_ge le]
      have v := pow_le_pow_left₀ (sub_nonneg.mpr q0.2.le) le' n; linarith only [v,b,h]
  rcases lt_trichotomy n m with x|eq|x
  · exact (impossible _ _ _ _ x pn hp hq lo hi).elim
  · subst m; exact ⟨rfl,((pow_left_strictMonoOn₀ pn.ne').injOn hp.1.le hq.1.le lo)⟩
  · exact (impossible _ _ _ _ x pm hq hp lo.symm hi.symm).elim

/-- **Two persistence lags and complementary cutoffs calibrate a hidden extreme selector.**
A panel contains an unknown integer number of iid readings, at least two. At a cutoff each
reading falls below with unknown probability strictly between zero and one. An instrument
reports either the panel maximum or minimum, using a stationary hidden direction whose
maximum probability is strictly between zero and one. At every transition toss a fresh
independent keep coin with probability $r$ in $(0,1]$; otherwise redraw the direction
independently from its stationary law. Given the whole
direction chain, sample panels independently, using iid Bernoulli cutoff indicators with
the same probability $p$ in either state. The second arm uses $1-p$ instead of $p$ with
the same panel size and selector parameters. Observe the population below-cutoff frequency on each
arm and the population covariances of below-cutoff indicators one and two panels apart on the first
arm. These four numbers fix
panel size, individual success probability, direction bias and persistence. The regression
exhibits two interior models with different panel sizes still agreeing through the first lag.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent product sampling. The
complementary-arm and persistence calibration is derived here. -/
theorem complementary_extreme_selector_lags (n m : ℕ) (p q t T r R : ℝ) (ns : 2 ≤ n) (ms : 2 ≤ m)
    (pp : p ∈ Ioo (0 : ℝ) 1) (pq : q ∈ Ioo (0 : ℝ) 1)
    (pt : t ∈ Ioo (0 : ℝ) 1) (pT : T ∈ Ioo (0 : ℝ) 1)
    (pr : r ∈ Ioc (0 : ℝ) 1) (pR : R ∈ Ioc (0 : ℝ) 1) :
    let read := fun (k : ℕ) (u b s : ℝ) => let l := u^k; let h := 1-(1-u)^k
      let var := b*(1-b)*(h-l)^2
      (b*l+(1-b)*h,b*(1-h)+(1-b)*(1-l),s*var,s^2*var)
    read n p t r=read m q T R ↔ n=m ∧ p=q ∧ t=T ∧ r=R := by
  intro read; constructor
  · intro eq; dsimp only [read] at eq; simp only [Prod.mk.injEq] at eq
    obtain ⟨first,comp,one,two⟩ := eq
    let l := p^n; let h := 1-(1-p)^n; let L := q^m; let H := 1-(1-q)^m
    let v := t*(1-t)*(h-l)^2; let V := T*(1-T)*(H-L)^2
    change t*l+(1-t)*h=T*L+(1-T)*H at first
    change t*(1-h)+(1-t)*(1-l)=T*(1-H)+(1-T)*(1-L) at comp
    change r*v=R*V at one; change r^2*v=R^2*V at two
    have gap k (nn : 2≤k) x (px : x ∈ Ioo (0 : ℝ) 1) : x^k<1-(1-x)^k := by
      have single (a : ℝ) (pa : a ∈ Ioo (0 : ℝ) 1) : a^k<a := by
        simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ pa.1 pa.2 (show 1<k by omega)
      have a := single x px; have b := single (1-x) ⟨sub_pos.mpr px.2,by linarith only [px.1]⟩
      linarith only [a,b]
    have g : l<h := gap _ ns p pp; have G : L<H := gap _ ms q pq
    have pv : 0<v := mul_pos (mul_pos pt.1 (sub_pos.mpr pt.2)) (sq_pos_of_pos (sub_pos.mpr g))
    have rr : r=R := by
      apply mul_right_cancel₀ (mul_pos pr.1 pv).ne'; linear_combination two-R*one
    subst R; have vv := mul_left_cancel₀ pr.1.ne' one
    let mu := t*l+(1-t)*h; let nu := t*h+(1-t)*l
    have nu' : nu=T*H+(1-T)*L := by dsimp only [nu]; linear_combination -comp
    have lengths : (h-l)^2=(H-L)^2 := by
      calc
        _=(mu-nu)^2+4*v := by dsimp only [mu,nu,v]; ring
        _=(T*L+(1-T)*H-(T*H+(1-T)*L))^2+4*V := by rw [show mu=_ from first,nu',vv]
        _=_ := by dsimp only [V]; ring
    have lengths' : h-l=H-L := (pow_left_strictMonoOn₀ (by decide : 2≠0)).injOn
      (sub_nonneg.mpr g.le) (sub_nonneg.mpr G.le) lengths
    have el : l=L := by linear_combination (first-comp-lengths')/2
    have eh : h=H := by linarith only [el,lengths']
    obtain ⟨sz,rate⟩ := complementPowers (by omega : 0<n) (by omega : 0<m) pp pq el
      (show (1-p)^n=(1-q)^m by change 1-_=1-_ at eh; linarith only [eh])
    rw [←el,←eh] at first; have bias : t=T := by
      apply mul_right_cancel₀ (sub_pos.mpr g).ne'; linear_combination -first
    exact ⟨sz,rate,bias,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability
