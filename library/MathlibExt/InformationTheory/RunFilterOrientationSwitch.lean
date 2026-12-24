/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **A single signed reading calibrates a hidden alternating sampler only if chosen adaptively.**
A sampler alternates independent binary draws from two sources with ordered success chances
$p>q$, both strictly between zero and one. Which source starts is hidden, with probability
$w$ strictly between zero and one for the first source. Set $d=p-q$, $h=p+q-1$, $k=2w-1$.
Observe only the probabilities of strict alternation over two, three and four draws. These
three numbers determine $d$, $h^2$ and $hk$, and no more. One extra sign mean suffices if
chosen from those readings: sample a uniformly selected position of the first two unless
$h^2=0$, in which case sample the first position. No fixed random choice of the two positions
works on every model. Even at $d=1/2$, every fixed choice has two distinct indistinguishable
models, although each model has strictly interior probabilities.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, considers independent binary observations.
Proved here: the limit of an untagged alternation audit and its one-reading adaptive repair.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem run_filter_orientation_switch :
    let ok:=fun d h k : ℝ=>0<d ∧ |h|<1-d ∧ |k|<1
    let read:=fun d h k : ℝ=>let p:=(1+h+d)/2; let q:=(1+h-d)/2; let w:=(1+k)/2
      let X:=p*(1-q); let Y:=q*(1-p)
      (X+Y,w*(p*X+(1-p)*Y)+(1-w)*(q*Y+(1-q)*X),X^2+Y^2)
    let square:=fun z : ℝ × ℝ × ℝ=>1-2*z.1+2*z.2.2-z.1^2
    let sign:=fun d h k c : ℝ=>h+c*k*d
    let chosen:=fun d h k=>sign d h k (if square (read d h k)=0 then 1 else 0)
    (∀ d h k D H K,ok d h k → ok D H K →
      (read d h k=read D H K ↔ d=D ∧ h^2=H^2 ∧ h*k=H*K) ∧
      (read d h k=read D H K ∧ chosen d h k=chosen D H K ↔ d=D ∧ h=H ∧ k=K)) ∧
      ∀ c∈Icc (-1:ℝ) 1,∃ h k H K : ℝ,ok (1/2) h k ∧ ok (1/2) H K ∧ k≠K ∧
        read (1/2) h k=read (1/2) H K ∧ sign (1/2) h k c=sign (1/2) H K c := by
  intro ok read square sign chosen
  have decode d h k : square (read d h k)=h^2 := by dsimp [square,read]; ring
  let pair:=fun d h : ℝ=>(1+d^2-h^2)/2
  have simple d h k : read d h k=(pair d h,(pair d h+d^2+d*(h*k))/2,
      ((pair d h)^2+d^2)/2) := by dsimp [read,pair]; congr 1 <;> ring_nf
  have inv d h k D H K (pd : 0<d) (pD : 0<D) : read d h k=read D H K ↔
      d=D ∧ h^2=H^2 ∧ h*k=H*K := by
    constructor
    · intro eq; have sh:=congrArg square eq; rw [decode,decode] at sh
      rw [simple,simple] at eq; obtain ⟨p,e⟩:=Prod.mk.inj eq; obtain ⟨a,b⟩:=Prod.mk.inj e
      rw [←p] at a b
      have sq : d^2=D^2 := by linarith only [b]
      have dd : d=D := by apply mul_right_cancel₀ (show d+D≠0 by linarith); linear_combination sq
      rw [←dd] at a; refine ⟨dd,sh,?_⟩; apply mul_left_cancel₀ pd.ne'; linarith only [a]
    · rintro ⟨rfl,sq,prod⟩; rw [simple,simple]; dsimp only [pair]; rw [sq,prod]
  constructor
  · intro d h k D H K a b; refine ⟨inv _ _ _ _ _ _ a.1 b.1,?_⟩; constructor
    · rintro ⟨e,sg⟩; obtain ⟨dd,sh,prod⟩:=(inv _ _ _ _ _ _ a.1 b.1).mp e
      simp only [chosen,decode,←dd,←sh] at sg
      by_cases hz : h=0
      · have Hz : H=0 := by nlinarith only [sh,hz,sq_nonneg H]
        rw [hz,Hz] at sg; simp [sign] at sg
        exact ⟨dd,hz.trans Hz.symm,sg.resolve_right a.1.ne'⟩
      · rw [ite_eq_right (pow_ne_zero 2 hz)] at sg
        simp only [sign,zero_mul,add_zero] at sg
        rw [←sg] at prod; exact ⟨dd,sg,mul_left_cancel₀ hz prod⟩
    · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · intro c hc; refine ⟨-c/4,1/2,c/4,-1/2,?_,?_,by norm_num,?_,?_⟩
    · refine ⟨by norm_num,abs_lt.mpr ⟨by linarith [hc.2],by linarith [hc.1]⟩,by norm_num⟩
    · refine ⟨by norm_num,abs_lt.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩,by norm_num⟩
    · apply (inv _ _ _ _ _ _ (by norm_num) (by norm_num)).mpr; exact ⟨rfl,by ring,by ring⟩
    · dsimp only [sign]; ring

end InformationTheory
