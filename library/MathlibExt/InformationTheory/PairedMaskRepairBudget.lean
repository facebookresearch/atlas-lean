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

/-- **Repeating one repair packet can hide twice the frequency of a single erasure.**
Two missing-data models govern a pair of packets. In the first, neither is missing with
probability zero and each one-missing pattern has probability $1/5$. In the second those
probabilities are $r/5$ and $2/5$, respectively, with $0<r<1$. The rest of the mass in each
case loses both packets. A decoder counts only complete pairs. It can repeat a copy of the
first packet or repeat the parity packet; their success probabilities, strictly between zero
and one, are constant per model and trials are independent. For every $r$, unique choices
of the four success probabilities make the two models agree on all four completion rates
for one and two copies and for one and two parities. Sending a copy and then a parity, with
no feedback, gives a strictly larger completion rate in the first model. Rates below are
multiplied by five. In the mixed schedule two delivered independent equations also recover
a doubly missing pair.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 460, considers coding over independent erasures.
Proved here: the ambiguity of repeated repairs and its resolution by a mixed repair schedule.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem paired_mask_repair_budget (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    let f:=fun d : ℝ=>Real.sqrt (2*d*(1+d))-d
    let g:=fun d : ℝ=>(f d-d)/2
    let same:=fun c u a b : ℝ=>(c+u*a,c+u*(2*a-a^2),c+2*u*b,c+2*u*(2*b-b^2))
    let mixed:=fun c u a b : ℝ=>c+u*(a+b-a*b)+u*b+(5-c-2*u)*a*b
    (f r∈Ioo (0:ℝ) 1 ∧ g r∈Ioo (0:ℝ) 1 ∧ f (r/2)∈Ioo (0:ℝ) 1 ∧ g (r/2)∈Ioo (0:ℝ) 1) ∧
      ∀ a∈Ioo (0:ℝ) 1,∀ b∈Ioo (0:ℝ) 1,∀ A∈Ioo (0:ℝ) 1,∀ B∈Ioo (0:ℝ) 1,
        (same 0 1 a b=same r 2 A B ↔ a=f r ∧ A=g r ∧ b=f (r/2) ∧ B=g (r/2)) ∧
        (same 0 1 a b=same r 2 A B → mixed r 2 A B<mixed 0 1 a b) := by
  intro f g same mixed; obtain ⟨rp,ru⟩:=hr
  have facts d (pos : 0<d) (cap : d<1) : f d∈Ioo (0:ℝ) 1 ∧ g d∈Ioo (0:ℝ) 1 ∧
      f d-2*g d=d ∧ (f d)^2-2*(g d)^2=d := by
    let t:=Real.sqrt (2*d*(1+d)); have ts : t^2=2*d*(1+d) := Real.sq_sqrt (by positivity)
    have tp : 0≤t := Real.sqrt_nonneg _
    have lo : 2*d<t := by
      by_contra! bad
      nlinarith only [ts,mul_nonneg (sub_nonneg.mpr bad) (show 0≤2*d+t by linarith),
        mul_pos pos (sub_pos.mpr cap)]
    have hi : t<1+d := by
      by_contra! bad
      nlinarith only [ts,mul_nonneg (sub_nonneg.mpr bad) (show 0≤t+(1+d) by linarith),
        mul_pos (sub_pos.mpr cap) (show 0<1+d by linarith)]
    change (t-d∈Ioo (0:ℝ) 1) ∧ ((t-d-d)/2∈Ioo (0:ℝ) 1) ∧ _
    refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by dsimp [g]; ring,?_⟩
    change (t-d)^2-2*((t-d-d)/2)^2=d; nlinarith only [ts]
  have small : r/2∈Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have h:=facts r rp ru; have j:=facts (r/2) small.1 small.2
  have inv d x y (hd : d∈Ioo (0:ℝ) 1) (px : 0<x) (l : x-2*y=d) (q : x^2-2*y^2=d) :
      x=f d ∧ y=g d := by
    have t:=facts d hd.1 hd.2; have u : y=(x-d)/2 := by linarith
    have v : g d=(f d-d)/2 := by dsimp [g]
    rw [u] at q; have z:=t.2.2.2; rw [v] at z
    have e : (x-f d)*(x+f d+2*d)=0 := by linear_combination 2*(q-z)
    have xx:= (mul_eq_zero.mp e).resolve_right (by linarith [t.1.1,hd.1])
    exact ⟨sub_eq_zero.mp xx,by linarith⟩
  refine ⟨⟨h.1,h.2.1,j.1,j.2.1⟩,?_⟩; intro a ha b hb A hA B hB
  have fits : same 0 1 a b=same r 2 A B ↔ a=f r ∧ A=g r ∧ b=f (r/2) ∧ B=g (r/2) := by
    constructor
    · intro e; dsimp only [same] at e; obtain ⟨x,e⟩:=Prod.mk.inj e
      obtain ⟨xx,e⟩:=Prod.mk.inj e; obtain ⟨y,yy⟩:=Prod.mk.inj e
      obtain ⟨l,m⟩:=inv r a A ⟨rp,ru⟩ ha.1 (by linarith only [x]) (by nlinarith only [x,xx])
      obtain ⟨u,v⟩:=inv (r/2) b B small hb.1 (by linarith only [y]) (by nlinarith only [y,yy])
      exact ⟨l,m,u,v⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; dsimp only [same]; congr 1
      · linarith only [h.2.2.1]
      · congr 1
        · nlinarith only [h.2.2.1,h.2.2.2]
        · congr 1 <;> nlinarith only [j.2.2.1,j.2.2.2]
  refine ⟨fits,?_⟩; intro hit; obtain ⟨l,m,u,v⟩:=fits.mp hit
  have e : a=r+2*A := by linarith only [h.2.2.1,l,m]
  have o : b=r/2+2*B := by linarith only [j.2.2.1,u,v]
  dsimp only [mixed]; rw [e,o]
  nlinarith only [rp,mul_pos hA.1 hB.1,mul_pos rp hA.1,mul_pos rp hB.1,
    mul_pos rp (mul_pos hA.1 hB.1),sq_pos_of_pos rp]

end InformationTheory
