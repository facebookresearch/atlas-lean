/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Recovering trial rates when success totals and scan order are missing -/

@[expose] public section
namespace RunnerScan
open Finset

/-- **A prefix of a conditional first-hit histogram accumulates successful mass only.**
Keys are indexed temporarily in scan order. Multiplication by the unreported
chance of any hit restores the unconditional mass of the prefix.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies independent trials.
The conditional prefix convention is local. Defined here. -/
def mass (F : Nat → ℚ) (k : Nat) := ∑ j ∈ range k,F j

/-- **The label ratio of a contaminated runner-up report accumulates earlier success odds.**
Use a fixed order of at least two independent Bernoulli trials with interior rates and a
first-reader
contamination fraction $0\le a<1$. The first reader is conditioned on at least one hit.
The other histogram mixes this law with the second-hit law conditioned on at least two.
Its ratio to the first law starts at the first-reader contamination and rises by a common
positive scale times each successive site's odds.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies independent random
choices. The ratio fit is local. Defined here. -/
def fit (n : Nat) (F R p : Nat → ℚ) (h a c : ℚ) :=
  0<h ∧ 0<c ∧ R 0=a ∧ (∀ i<n,0<p i ∧ p i<1 ∧ 0<1-h*mass F i ∧
    p i*(1-h*mass F i)=h*F i) ∧
    ∀ i,i+1<n → R (i+1)-R i=c*p i/(1-p i)

/-- **The ratio equations follow from the zero-hit and one-hit prefix updates.**
At a new site a first nomination requires no previous hits, and a second
nomination requires exactly one. Normalize the former by its hit mass and the
latter by a separate positive mass, then contaminate the second histogram with
a fraction $0\le a<1$ of the first. The resulting observations satisfy the passage from
raw prefix probabilities to the calibrated ratio model.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies independent trials.
The conditional scan identity is local. Proved here. -/
theorem fromTrials (n : Nat) (p e o : Nat → ℚ) (h a b : ℚ) (hp : 0 < h) (bp : 0 < b)
    (mix : a < 1) (init : e 0 = 1 ∧ o 0 = 0) (rates : ∀ i < n, 0 < p i ∧ p i < 1)
    (update : ∀ i < n, e (i + 1) = e i * (1 - p i) ∧ o (i + 1) = o i * (1 - p i) + e i * p i)
    (len : 0 < n) :
    let F := fun i => e i*p i/h
    let W := fun i => a*F i+(1-a)*o i*p i/b
    fit n F (fun i => W i/F i) p h a ((1-a)*h/b) := by
  intro F W
  have pre i (ix : i≤n) : e i=1-h*mass F i ∧ 0<e i := by
    induction i with
    | zero => simp [mass,init.1]
    | succ i ih =>
      have earlier:=ih (by omega); have row:=update i (by omega); have rt:=rates i (by omega)
      refine ⟨?_,row.1 ▸ mul_pos earlier.2 (sub_pos.mpr rt.2)⟩
      rw [row.1]; dsimp only [mass]; rw [sum_range_succ]; dsimp [F,mass] at *
      field_simp [hp.ne']; nlinarith only [earlier.1]
  have ratio i (ix : i<n) : W i/F i=a+((1-a)*h/b)*(o i/e i) := by
    have ep:=(pre i (by omega)).2; have pp:=(rates i ix).1
    dsimp [W,F]; field_simp [hp.ne',bp.ne',ep.ne',pp.ne']
  refine ⟨hp,div_pos (mul_pos (sub_pos.mpr mix) hp) bp,?_,?_,?_⟩
  · change W 0/F 0=a; rw [ratio 0 len,init.2]; simp
  · intro i ix; obtain ⟨l,r⟩:=rates i ix; have eq:=pre i (by omega)
    refine ⟨l,r,eq.1 ▸ eq.2,?_⟩; rw [←eq.1]; dsimp [F]; field_simp
  · intro i ix; change W (i+1)/F (i+1)-W i/F i=_
    rw [ratio (i+1) ix,ratio i (by omega)]; obtain ⟨l,r⟩:=update i (by omega)
    rw [l,r]; have pp:=(rates i (by omega)).2; have ep:=(pre i (by omega)).2
    field_simp [bp.ne',ep.ne',(sub_pos.mpr pp).ne']; ring

/-- **Three positive sites calibrate the missing first-hit mass and the runner-up scale.**
Sorting the known runner-to-first label ratios gives the hidden order, with no
ties. On that order, observing the first normalized histogram and all these
ratios fixes the omitted hit probability, the contamination weight, the unknown
positive odds scale and every individual trial rate. Three sites suffice; the
last trial does not itself have to precede a measured ratio increment.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies random trials. The
censored scan identification is local. Proved here. -/
theorem identify (n : Nat) (three : 3 ≤ n) (F R p : Nat → ℚ) (h a c : ℚ)
    (data : fit n F R p h a c) :
    (∀ i j,i<j → j<n → R i<R j) ∧ ∀ P H A C,fit n F R P H A C →
      h=H ∧ a=A ∧ c=C ∧ ∀ i<n,p i=P i := by
  have incr i (k : i+1<n) : R i<R (i+1) := by
    have o:=data.2.2.2.1 i (by omega); have e:=data.2.2.2.2 i k
    have pos:=div_pos (mul_pos data.2.1 o.1) (sub_pos.mpr o.2.1); linarith
  constructor
  · intro i j ij jn; induction j with
    | zero => omega
    | succ j ih => by_cases e : i=j; · exact e ▸ incr j jn
                   exact (ih (by omega) (by omega)).trans (incr j jn)
  · intro P H A C alt
    let d := fun i => (R (i+1)-R i)/F i
    have row q h b c (ok : fit n F R q h b c) i (ix : i+1<n) :
        d i*(1-h*mass F (i+1))=c*h := by
      obtain ⟨hp,cp,_,rates,step⟩:=ok; obtain ⟨up,uq,gap,eq⟩:=rates i (by omega)
      have w : 0<F i := pos_of_mul_pos_right (eq ▸ mul_pos up gap) hp.le
      have k : 1-h*mass F (i+1)=(1-q i)*(1-h*mass F i) := by
        dsimp [mass]; rw [sum_range_succ]; dsimp [mass] at eq; linarith only [eq]
      have feedback:= (eq_div_iff (sub_ne_zero.mpr (Ne.symm uq.ne))).1 (step i ix)
      dsimp [d]; rw [k]; field_simp [w.ne']; linear_combination (1-h*mass F i)*feedback+c*eq
    have r₀:=row p h a c data 0 (by omega); have r₁:=row p h a c data 1 (by omega)
    have s₀:=row P H A C alt 0 (by omega); have s₁:=row P H A C alt 1 (by omega)
    have first : 0<F 1 := by
      have z:=data.2.2.2.1 1 (by omega)
      exact pos_of_mul_pos_right (z.2.2.2 ▸ mul_pos z.1 z.2.2.1) data.1.le
    have dj : d 0≠d 1 := by
      intro e; rw [e] at r₀
      have live : d 1≠0 := by
        intro zero; rw [zero,zero_mul] at r₁; nlinarith [mul_pos data.2.1 data.1]
      have z : (d 1*h)*(mass F 2-mass F 1)=0 := by linear_combination r₀-r₁
      rw [show mass F 2-mass F 1=F 1 by simp [mass,sum_range_succ]] at z
      exact (mul_ne_zero (mul_ne_zero live data.1.ne') first.ne') z
    have z : (h-H)*(d 0-d 1)=0 := by
      linear_combination h*(s₀-s₁)-H*(r₀-r₁)
    have equal := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr dj)
    have eh:=sub_eq_zero.mp equal
    subst H; have ec : c=C := mul_right_cancel₀ data.1.ne' (r₀.symm.trans s₀)
    refine ⟨rfl,data.2.2.1.symm.trans alt.2.2.1,ec,?_⟩
    intro i ix; have x:=data.2.2.2.1 i ix; have y:=alt.2.2.2.1 i ix
    exact mul_right_cancel₀ x.2.2.1.ne' (x.2.2.2.trans y.2.2.2.symm)

end RunnerScan
