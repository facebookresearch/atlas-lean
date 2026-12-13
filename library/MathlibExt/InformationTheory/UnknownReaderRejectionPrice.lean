/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **A rejection price switches which kind of reader agreement must be acted on.**
Two binary readers observe the same bit. Their accuracies are $3/4$ and $2/3$, with arbitrary
dependence of their correctness indicators at those marginals: their joint success chance is
$(5+3h)/12$ for $0≤h≤1$. Follow the more accurate reader unless rejecting at cost $c$ between
zero and $3/11$. Error costs one. Rejection uses an independent coin whose probability depends
only on agreement status: $x$ on agreement and $y$ on disagreement. Minimize worst regret
against rules of the same kind that know the dependence. Write $d=4c/(3-6c)$. Below
$c=1/4$ the only optimum rejects every disagreement and a fraction $1-d$ of agreements. Above it
the only optimum accepts every agreement and rejects fraction $d$ of disagreements. At equality
the whole segment $y=x+d$ is optimal. In units of twelve times loss the minimax regret is
$(1-d)\min(5c,3-7c)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §17.2, p. 345, discusses decisions from repeated binary reports.
Proved here: the regret frontier when the overlap of two reader-error events is unreported.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unknown_reader_rejection_price (c : ℝ) (price : c ∈ Ioo (0 : ℝ) (3 / 11)) :
    let I:=Icc (0:ℝ) 1; let d:=4*c/(3-6*c); let V:=(1-d)*min (5*c) (3-7*c)
    let bill:=fun h x y : ℝ => 3+(c*(5+6*h)-3*h)*x+(c*(7-6*h)-3*(1-h))*y
    let safe:=fun x y => ∀ h∈I,∀ X∈I,∀ Y∈I,bill h x y-bill h X Y≤V
    (∃ x∈I,∃ y∈I,safe x y) ∧ ∀ x∈I,∀ y∈I,
      safe x y ↔ y=x+d ∧ (c<1/4 → y=1) ∧ (1/4<c → x=0) := by
  intro I d V bill safe; obtain ⟨cp,cu⟩:=price
  have den : 0<3-6*c := by linarith
  have dp : 0<d := div_pos (by positivity) den
  have du : d<1 := by apply (div_lt_one den).mpr; linarith
  have dv : d*(3-6*c)=4*c := div_mul_cancel₀ _ den.ne'
  let L:=fun x y : ℝ => 5*c*x+(3-7*c)*(1-y)
  let H:=fun x y : ℝ => (3-11*c)*(1-x)+c*y
  have ii : (0:ℝ)∈I ∧ (1:ℝ)∈I := ⟨⟨le_rfl,zero_le_one⟩,⟨zero_le_one,le_rfl⟩⟩
  have ends x y : safe x y ↔ L x y≤V ∧ H x y≤V := by
    constructor
    · intro s; have l:=s 0 ii.1 0 ii.1 1 ii.2; have h:=s 1 ii.2 1 ii.2 0 ii.1
      dsimp only [bill,L,H] at l h ⊢; constructor <;> linarith only [l,h]
    · rintro ⟨l,r⟩ h hi X xi Y yi
      have l0 : bill 0 x y-bill 0 X Y≤V := by
        dsimp only [L,bill] at l ⊢; nlinarith only [l,mul_nonneg cp.le xi.1,
          mul_nonneg (by linarith : 0≤3-7*c) (sub_nonneg.mpr yi.2)]
      have h1 : bill 1 x y-bill 1 X Y≤V := by
        dsimp only [H,bill] at r ⊢; nlinarith only [r,mul_nonneg cp.le yi.1,
          mul_nonneg (by linarith : 0≤3-11*c) (sub_nonneg.mpr xi.2)]
      have interp := add_le_add (mul_le_mul_of_nonneg_left l0 (sub_nonneg.mpr hi.2))
        (mul_le_mul_of_nonneg_left h1 hi.1); dsimp only [bill] at interp ⊢; linarith only [interp]
  have pin (r s k A B : ℝ) (ap : 0<A) (bp : 0<B) (kp : 0≤k)
      (u : r=k-A*s) (w : k+B*s≤0) (z : r≤0) : k=0 ∧ s=0 := by
    have lo : 0≤s := by by_contra! e; nlinarith only [u,z,kp,mul_neg_of_pos_of_neg ap e]
    have hi : s≤0 := by by_contra! e; nlinarith only [w,kp,mul_pos bp e]
    have eq:=le_antisymm hi lo; exact ⟨by rw [eq] at w; linarith,eq⟩
  have classify x (xi : x∈I) y (yi : y∈I) : safe x y ↔
      y=x+d ∧ (c<1/4 → y=1) ∧ (1/4<c → x=0) := by
    rw [ends]; by_cases cheap : c<1/4
    · have val : V=(1-d)*(5*c) := by dsimp only [V]; rw [min_eq_left (by linarith)]
      rw [val]; let k:=(12*c-3)*(y-1); let s:=y-x-d
      have kp : 0≤k := mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr yi.2)
      have l : L x y-(1-d)*(5*c)=k-5*c*s := by dsimp [L,k,s]; ring
      have h : H x y-(1-d)*(5*c)=k+(3-11*c)*s := by dsimp [H,k,s]; linear_combination dv
      constructor
      · rintro ⟨lo,hi⟩; obtain ⟨eq,z⟩:=pin _ s k (5*c) (3-11*c) (by positivity) (by linarith) kp l
          (by linarith only [h,hi]) (sub_nonpos.mpr lo)
        have yy:=sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by linarith : 12*c-3≠0))
        exact ⟨by dsimp [s] at z; linarith,fun _=>yy,by intro e; linarith⟩
      · rintro ⟨same,yy,_⟩; have eq:=yy cheap; have z : s=0 := by dsimp [s]; linarith
        have e : k=0 := by dsimp [k]; rw [eq]; ring
        rw [e,z] at l h; constructor <;> linarith
    · have val : V=(1-d)*(3-7*c) := by
        dsimp only [V]; rw [min_eq_right (by linarith only [not_lt.mp cheap])]
      rw [val]; let k:=(12*c-3)*x; let s:=y-x-d
      have kp : 0≤k := mul_nonneg (by linarith only [not_lt.mp cheap]) xi.1
      have l : L x y-(1-d)*(3-7*c)=k-(3-7*c)*s := by dsimp [L,k,s]; ring
      have h : H x y-(1-d)*(3-7*c)=k+c*s := by dsimp [H,k,s]; linear_combination dv
      constructor
      · rintro ⟨lo,hi⟩; obtain ⟨eq,z⟩:=pin _ s k (3-7*c) c (by linarith) cp kp l
          (by linarith only [h,hi]) (sub_nonpos.mpr lo)
        exact ⟨by dsimp [s] at z; linarith,fun e=>(cheap e).elim,fun e=>
          (mul_eq_zero.mp eq).resolve_left (by linarith : 12*c-3≠0)⟩
      · rintro ⟨same,_,xx⟩; have z : s=0 := by dsimp [s]; linarith
        have e : k=0 := by
          rcases eq_or_lt_of_le (not_lt.mp cheap) with e|e
          · dsimp only [k]; rw [←e]; ring
          · dsimp only [k]; rw [xx e,mul_zero]
        rw [e,z] at l h; constructor <;> linarith
  refine ⟨?_,classify⟩; by_cases low : c<1/4
  · have ok : 1-d∈I := ⟨by linarith,by linarith⟩
    exact ⟨1-d,ok,1,ii.2,(classify _ ok _ ii.2).mpr ⟨by ring,fun _=>rfl,by intro e; linarith⟩⟩
  · have ok : d∈I := ⟨dp.le,du.le⟩
    exact ⟨0,ii.1,d,ok,(classify _ ii.1 _ ok).mpr ⟨by ring,fun e=>(low e).elim,fun _=>rfl⟩⟩

end InformationTheory
