/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Pell
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Four signed unit orbits of norm fifty-seven

## References

* Keith Conrad, *Pell's equation, II*, Example 4.2.
-/

namespace Pell
private abbrev unitSeven : Solution₁ 7 := Solution₁.mk 8 3 (by decide)
private def r (i : Fin 4) : ℤ := if i.val<2 then 8 else 13
private def s (i : Fin 4) : ℤ := ![1,-1,4,-4] i
private lemma rs (i : Fin 4) : r i^2-7*s i^2=57 := by fin_cases i <;> decide
private def ok (i : Fin 4) (x y : ZMod 57) :=
  (r i:ZMod 57)*x-7*(s i:ZMod 57)*y=0 ∧ (r i:ZMod 57)*y-(s i:ZMod 57)*x=0
private instance psnfsInst1 (i : Fin 4) (x y : ZMod 57) : Decidable (ok i x y) :=
  by unfold ok; infer_instance
private abbrev signed (e : Bool) (k : ℤ) : Solution₁ 7 := if e then -(unitSeven^k) else unitSeven^k
private def orbit (i : Fin 4) (v : Solution₁ 7) : ℤ × ℤ :=
  (r i*v.x+7*s i*v.y,s i*v.x+r i*v.y)
private lemma fund : IsFundamental unitSeven := by
  refine ⟨by decide,by decide,?_⟩; intro u hx; change 8≤u.x; by_contra! h
  have p := u.prop
  have small : -3 ≤ u.y ∧ u.y ≤ 3 := by
    constructor <;> by_contra! E <;> nlinarith [
      mul_nonneg (show 0≤7-u.x by omega) (show 0≤7+u.x by omega),
      sq_nonneg (u.y-4),sq_nonneg (u.y+4),sq_nonneg (u.y-3),sq_nonneg (u.y+3)]
  obtain ⟨lo,hi⟩ := small
  interval_cases z : u.x <;> interval_cases j : u.y <;> norm_num at p

/-- **Four distinct signed unit orbits describe every solution of norm fifty-seven.**
There is exactly one choice of a marked representative, an overall sign and an integer
exponent of $8+3\sqrt7$. The four representatives have coefficient pairs $(8,1),(8,-1)$,
$(13,4),(13,-4)$. Both field coordinates are kept, including signs.

Source: Keith Conrad, [*Pell's equation, II*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn2.pdf), Example 4.2, equation (4.1), p. 8. The residue-pair proof distinguishing the orbits is derived here. -/
public theorem pell_seven_norm_fifty_seven_four_orbits (x y : ℤ) :
    let f := fun (w : Fin 4 × Bool × ℤ) =>
      let a : ℤ := if w.1.val<2 then 8 else 13; let b : ℤ := ![1,-1,4,-4] w.1
      let u := (Solution₁.mk 8 3 (by decide) : Solution₁ 7)^w.2.2
      let v := if w.2.1 then -u else u
      (a*v.x+7*b*v.y,b*v.x+a*v.y)
    x^2-7*y^2=57 ↔ ∃! w, f w=(x,y) := by
  intro f
  have eq (i : Fin 4) (e : Bool) (k : ℤ) : f (i,e,k)=orbit i (signed e k) := rfl
  have compat {i : Fin 4} {v : Solution₁ 7} (h : orbit i v=(x,y)) : ok i x y := by
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    have X : r i*x-7*s i*y=57*v.x := by rw [←hx,←hy]; linear_combination v.x*rs i
    have Y : r i*y-s i*x=57*v.y := by rw [←hx,←hy]; linear_combination v.y*rs i
    constructor
    · simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,show (57:ZMod 57)=0 by decide,
        zero_mul] using congrArg (fun z : ℤ => (z:ZMod 57)) X
    · simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,show (57:ZMod 57)=0 by decide,
        zero_mul] using congrArg (fun z : ℤ => (z:ZMod 57)) Y
  constructor
  · intro h
    have primitive (p : ℕ) (hp : p=3 ∨ p=19) : ¬(p:ℤ)∣x ∨ ¬(p:ℤ)∣y := by
      by_contra! H; obtain ⟨a,ha⟩ := H.1; obtain ⟨b,hb⟩ := H.2
      have d : (p:ℤ)^2∣57 := ⟨a^2-7*b^2,by rw [←h,ha,hb]; ring⟩
      rcases hp with rfl|rfl <;> norm_num at d
    have key (p : ℕ) (hp : p=3 ∨ p=19) : (x:ZMod 57).val%p≠0 ∨ (y:ZMod 57).val%p≠0 := by
      have a := ZMod.val_intCast (n := 57) x; have b := ZMod.val_intCast (n := 57) y
      have pr := primitive p hp; rcases hp with rfl|rfl <;> omega
    have cert : ∀ a b : ZMod 57, a^2-7*b^2=0 →
        (a.val%3≠0 ∨ b.val%3≠0) → (a.val%19≠0 ∨ b.val%19≠0) →
        ∃ i : Fin 4, ok i a b ∧ ∀ j : Fin 4, ok j a b → j=i := by decide +kernel
    have H := congrArg (Int.castRingHom (ZMod 57)) h
    obtain ⟨i,hi,unique⟩ := cert x y (by simpa [show (57:ZMod 57)=0 by decide] using H)
      (key 3 (Or.inl rfl)) (key 19 (Or.inr rfl))
    obtain ⟨A,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (r i*x-7*s i*y) 57).mp
      (by push_cast; exact hi.1)
    obtain ⟨B,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (r i*y-s i*x) 57).mp
      (by push_cast; exact hi.2)
    change r i*x-7*s i*y=57*A at ha; change r i*y-s i*x=57*B at hb
    have reconstruct : (r i*A+7*s i*B,s i*A+r i*B)=(x,y) := by
      apply Prod.ext
      · change _=x
        nlinarith only [congrArg (·*r i) ha,congrArg (·*(7*s i)) hb,congrArg (·*x) (rs i)]
      · change _=y; nlinarith only [congrArg (·*s i) ha,congrArg (·*r i) hb,congrArg (·*y) (rs i)]
    have n : A^2-7*B^2=1 := by
      obtain ⟨ax,ay⟩ := Prod.mk.inj reconstruct
      have id : x^2-7*y^2=(r i^2-7*s i^2)*(A^2-7*B^2) := by rw [←ax,←ay]; ring
      rw [h,rs] at id; omega
    let v : Solution₁ 7 := Solution₁.mk A B n
    obtain ⟨k,hk⟩ := fund.eq_zpow_or_neg_zpow v
    obtain ⟨e,he⟩ : ∃ e, signed e k=v := by
      rcases hk with H|H
      · exact ⟨false,H.symm⟩
      · exact ⟨true,H.symm⟩
    refine ⟨(i,e,k),by change f (i,e,k)=(x,y); rw [eq,he]; exact reconstruct,?_⟩
    rintro ⟨j,b,l⟩ hj; rw [eq] at hj
    have ji := unique j (compat hj); subst j
    have vv : signed b l=v := by
      obtain ⟨X,Y⟩ := Prod.mk.inj hj; apply Solution₁.ext
      · change _=A
        nlinarith only [congrArg (r i*·) X,congrArg (7*s i*·) Y,ha,
          congrArg (·*(signed b l).x) (rs i)]
      · change _=B
        nlinarith only [congrArg (s i*·) X,congrArg (r i*·) Y,hb,
          congrArg (·*(signed b l).y) (rs i)]
    have same := vv.trans he.symm
    cases b <;> cases e <;> simp only [signed,Bool.false_eq_true,↓reduceIte,neg_inj] at same ⊢
    all_goals first
      | exact False.elim (fund.zpow_ne_neg_zpow same)
      | exact False.elim (fund.zpow_ne_neg_zpow same.symm)
      | rw [fund.y_strictMono.injective (congrArg Solution₁.y same)]
  · rintro ⟨⟨i,e,k⟩,hw,_⟩; rw [eq] at hw; obtain ⟨hx,hy⟩ := Prod.mk.inj hw; rw [←hx,←hy]
    have h := (signed e k).prop; have a := rs i
    change (r i*_+7*s i*_)^2-7*(s i*_+r i*_)^2=57
    linear_combination (r i^2-7*s i^2)*h+a

end Pell
