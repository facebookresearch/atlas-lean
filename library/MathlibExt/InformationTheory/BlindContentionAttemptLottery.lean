/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **A blind contention slot needs both a sure attempt and a diluted attempt.**
Either one sender or $N=n+3$ senders have packets, with $n$ any natural number. Before learning
which case holds, draw an attempt probability from a finite public lottery. Given that draw,
senders attempt independently; exactly one attempt delivers a packet. Score each load by its
success probability relative to tuning for that load alone. At the crowded load the benchmark
attempt rate is $q=1/N$. Put $t=1/(N-1)$, $D=q(1-q)^{N-1}$, $K=t(1-t)^{N-2}/D$ and
$v=K/(1+K)$. The greatest guaranteed relative score is $v$. Every winning lottery uses only
$t$ and one, with total mean $v$, and both rates are necessary. In particular the diluted
rate is not the crowded-load benchmark. All lottery masses in the characterization are positive.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, uses independent bits at a prescribed bias.
Proved here: the sharp two-load competitive score and the required public randomization.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem blind_contention_attempt_lottery (n : ℕ) :
    let q:=1/((n:ℝ)+3); let t:=1/((n:ℝ)+2)
    let D:=q*(1-q)^(n+2); let K:=t*(1-t)^(n+1)/D; let v:=K/(1+K)
    let G:=fun p : ℝ=>p*(1-p)^(n+2)/D
    t<v ∧ v<1 ∧ (∃ s∈Ioo (0:ℝ) 1,s*t+(1-s)=v ∧ s*G t+(1-s)*G 1=v) ∧
      ∀ {I : Type*} [Fintype I] (w p : I → ℝ), (∀ i,0<w i ∧ p i∈Icc 0 1) →
      (∑ i,w i)=1 → let a:=∑ i,w i*p i; let b:=∑ i,w i*G (p i)
      min a b≤v ∧ (min a b=v ↔ a=v ∧ ∀ i,p i=t ∨ p i=1) := by
  intro q t D K v G
  have N : (0:ℝ)≤n := Nat.cast_nonneg n
  have tp : 0<t := by dsimp [t]; positivity
  have qp : 0<q := by dsimp [q]; positivity
  have tu : t≤1/2 := by dsimp [t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have qu : q<1 := by dsimp [q]; rw [div_lt_one (by positivity)]; linarith
  have du : 0<D := mul_pos qp (pow_pos (sub_pos.mpr qu) _)
  have ku : 0<K := div_pos (mul_pos tp (pow_pos (by linarith) _)) du
  have opt (j : ℕ) (s : ℝ) (hs : s=1/((j:ℝ)+2)) :
      ∀ p∈Icc (0:ℝ) 1, p*(1-p)^(j+1)≤s*(1-s)^(j+1) ∧
        (p*(1-p)^(j+1)=s*(1-s)^(j+1) ↔ p=s) := by
    let h:=fun x : ℝ=>x*(1-x)^(j+1)
    have pj : 0<(j:ℝ)+2 := by positivity
    have ps : 0<s := hs ▸ div_pos one_pos pj
    have us : s<1 := by rw [hs,div_lt_one pj]; linarith [Nat.cast_nonneg (α:=ℝ) j]
    have cap : s*((j:ℝ)+2)=1 := hs ▸ div_mul_cancel₀ _ pj.ne'
    have slope x : deriv h x=(1-x)^j*(1-x*((j:ℝ)+2)) := by
      have z:= (hasDerivAt_id x).mul (((hasDerivAt_id x).const_sub 1).pow (j+1))
      change deriv (id * (fun x : ℝ=>1-id x)^(j+1)) x=_
      rw [z.deriv]
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Pi.pow_apply,id_eq,pow_succ]; ring
    have con : Continuous h := by dsimp [h]; fun_prop
    have up : StrictMonoOn h (Icc 0 s) := strictMonoOn_of_deriv_pos (convex_Icc ..)
      con.continuousOn (by intro x hx; rw [interior_Icc] at hx; rw [slope]; apply mul_pos
                           · exact pow_pos (by linarith [hx.2]) _
                           · nlinarith only [cap,mul_pos (sub_pos.mpr hx.2) pj])
    have dn : StrictAntiOn h (Icc s 1) := strictAntiOn_of_deriv_neg (convex_Icc ..)
      con.continuousOn (by intro x hx; rw [interior_Icc] at hx; rw [slope]
                           apply mul_neg_of_pos_of_neg
                           · exact pow_pos (sub_pos.mpr hx.2) _
                           · nlinarith only [cap,mul_pos (sub_pos.mpr hx.1) pj])
    intro p hp; change h p≤h s ∧ (h p=h s ↔ p=s)
    rcases lt_trichotomy p s with l|e|l
    · have z:=up ⟨hp.1,l.le⟩ ⟨ps.le,le_rfl⟩ l; exact ⟨z.le,iff_of_false z.ne l.ne⟩
    · simp [e]
    · have z:=dn ⟨le_rfl,us.le⟩ ⟨l.le,hp.2⟩ l; exact ⟨z.le,iff_of_false z.ne l.ne'⟩
  have hbound:=opt n t rfl
  have Kbig : 1<K := by
    have cmp:=(hbound q ⟨qp.le,qu.le⟩).1; apply (lt_div_iff₀ du).mpr
    have hq : 0<q*(1-q)^(n+1) := mul_pos qp (pow_pos (sub_pos.mpr qu) _)
    dsimp only [D]; rw [pow_succ (1-q) (n+1)]; nlinarith only [cmp,mul_pos hq qp]
  have hden : 0<1+K := by linarith
  have tv : t<v := lt_of_le_of_lt tu (by dsimp only [v]; rw [lt_div_iff₀ hden]; linarith)
  have vu : v<1 := by dsimp only [v]; rw [div_lt_one hden]; linarith
  have ve : K*(1-v)=v := by dsimp only [v]; field_simp; ring
  have touch p (hp : p∈Icc (0:ℝ) 1) : G p≤K*(1-p) ∧ (G p=K*(1-p) ↔ p=t ∨ p=1) := by
    have h:=(hbound _ hp); dsimp only [G,K]; rw [div_mul_eq_mul_div]
    rw [div_le_div_iff_of_pos_right du,div_left_inj₀ du.ne',pow_succ (1-p) (n+1),←mul_assoc]
    refine ⟨mul_le_mul_of_nonneg_right h.1 (sub_nonneg.mpr hp.2),?_⟩
    rcases eq_or_lt_of_le hp.2 with e|l
    · simp [e]
    · rw [mul_left_inj' (sub_pos.mpr l).ne',h.2]; simp [l.ne]
  have tg:=((touch t ⟨tp.le,by linarith⟩).2.mpr (Or.inl rfl))
  have g1:=((touch 1 ⟨by norm_num,le_rfl⟩).2.mpr (Or.inr rfl))
  let s:=(1-v)/(1-t); have den : 0<1-t := by linarith
  have se : s*(1-t)=1-v := div_mul_cancel₀ _ den.ne'
  refine ⟨tv,vu,⟨s,⟨div_pos (sub_pos.mpr vu) den,(div_lt_one den).mpr (by linarith)⟩,
    by linarith,by rw [tg,g1]; linear_combination K*se+ve⟩,?_⟩
  intro I _ w p legal mass a b
  let gap:=fun i=>w i*(K*(1-p i)-G (p i))
  have pos i : 0≤gap i := mul_nonneg (legal i).1.le (sub_nonneg.mpr (touch _ (legal i).2).1)
  have total : ∑ i,gap i=K*(1-a)-b := by
    have form i : gap i=K*(w i-w i*p i)-w i*G (p i) := by dsimp [gap]; ring
    simp_rw [form]; rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,mass]
  have nn : 0 ≤ ∑ i,gap i := Finset.sum_nonneg fun i _=>pos i
  have cap : b≤K*(1-a) := by linarith only [nn,total]
  have pin : (∑ i,gap i)=0 ↔ ∀ i,p i=t ∨ p i=1 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _=>pos i)]; simp only [Finset.mem_univ,true_implies]
    apply forall_congr'; intro i; dsimp only [gap]; rw [mul_eq_zero]; simp only [(legal i).1.ne',
      false_or,sub_eq_zero,eq_comm (a:=K*(1-p i)),(touch _ (legal i).2).2]
  have guaranteed : min a b≤v := by
    apply min_le_iff.mpr; by_cases h : a≤v
    · exact Or.inl h
    · right; nlinarith only [cap,ve,mul_pos ku (sub_pos.mpr (lt_of_not_ge h))]
  refine ⟨guaranteed,?_⟩
  constructor
  · intro e; have both:=le_min_iff.mp e.ge
    have le : a≤v := by by_contra! bad; nlinarith only [cap,ve,both.2,mul_pos ku (sub_pos.mpr bad)]
    have av:=le_antisymm le both.1; rw [av,ve] at total cap
    exact ⟨av,pin.mp (by linarith [both.2])⟩
  · rintro ⟨av,pw⟩; have e:=pin.mpr pw; rw [av,ve] at total; rw [av,show b=v by linarith,min_self]

end InformationTheory
