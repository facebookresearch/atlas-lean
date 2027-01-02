/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Blind address geometry of interpolation triples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes by polynomial evaluations. This
address-calibration model observes only unsigned determinants, not the symbols or pairwise gaps.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.UnsignedInterpolationTriangleAddresses
open Finset

/-- **Unsigned three-address interpolation determinant in detector units.** For
quadratic symbols the determinant with columns $1,x,x^2$ is a signed product
of three gaps. Only its magnitude times a common positive gain is recorded;
there is no calibration of a single edge length or orientation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes messages by polynomial evaluations. This
experiment uses the interpolation determinants of triples of real addresses. -/
def volume (g u v w : ℝ) := g * |u-v| * |u-w| * |v-w|

/-- **Five or more named knots identify the whole address bank up to one similarity.**
Take at least five pairwise distinct real addresses in each bank, with positive gains.
All unsigned triple determinants agree exactly when a common signed dilation and
translation relate the addresses and the gain compensates the absolute dilation cubed.
Four distinct knots do not suffice, even at equal gain. The four-knot example
retains every named triple while interchanging the outer two knots only.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan presents evaluation codes on field elements. The unknown
real knots, unsigned determinant readings, and four-knot obstruction are derived here. -/
theorem identify {I : Type*} [Fintype I] (many : 5 ≤ Fintype.card I) (o p : I) (op : o ≠ p)
    (x X : I → ℝ) (ix : Function.Injective x) (iX : Function.Injective X)
    (g G : ℝ) (pG : 0 < G) :
    ((∀ i j k, i≠j → i≠k → j≠k → volume g (x i) (x j) (x k)=volume G (X i) (X j) (X k)) ↔
      ∃ s t : ℝ,s≠0 ∧ G * |s|^3=g ∧ ∀ i,X i=s*x i+t) ∧
      (let u : Fin 4 → ℝ := ![-2,-1,1,2]; let v : Fin 4 → ℝ := ![2,-1,1,-2]
       (∀ i j k,volume 1 (u i) (u j) (u k)=volume 1 (v i) (v j) (v k)) ∧
         ¬∃ s t : ℝ,∀ i,v i=s*u i+t) := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro obs; let q := fun i j ↦ |X i-X j| / |x i-x j|
    have nz i j (e : i≠j) : 0 < |x i-x j| := abs_pos.mpr (sub_ne_zero.mpr (ix.ne e))
    have pos i j (e : i≠j) : 0<q i j := div_pos (abs_pos.mpr (sub_ne_zero.mpr (iX.ne e))) (nz _ _ e)
    have sym i j : q i j=q j i := by dsimp only [q]; rw [abs_sub_comm (X i),abs_sub_comm (x i)]
    have tri i j k (a : i≠j) (b : i≠k) (c : j≠k) : q i j*q i k*q j k=g/G := by
      have e := obs i j k a b c; dsimp only [q,volume] at e ⊢
      field_simp [(nz _ _ a).ne',(nz _ _ b).ne',(nz _ _ c).ne',pG.ne']; linear_combination -e
    have star a b c (ab : a≠b) (ac : a≠c) (bc : b≠c) : q a c=q b c := by
      let pool := (univ : Finset I) \ {a,b,c}; have size : 1<pool.card := by
        dsimp only [pool]; rw [card_sdiff_of_subset (subset_univ _),card_univ]
        have z := card_le_two (a:=b) (b:=c); have h := card_insert_le a ({b,c}:Finset I); omega
      obtain ⟨d,hd,e,he,de⟩ := one_lt_card.mp size
      have outside j (mem : j∈pool) : a≠j ∧ b≠j ∧ c≠j := by
        have z := (mem_sdiff.mp mem).2; simpa [eq_comm] using z
      obtain ⟨ad,bd,cd⟩ := outside d hd; obtain ⟨ae,be,ce⟩ := outside e he
      let r := fun j ↦ q a j/q b j
      have pair j k (aj : a≠j) (ak : a≠k) (bj : b≠j) (bk : b≠k) (jk : j≠k) : r j*r k=1 := by
        dsimp only [r]; field_simp [(pos _ _ bj).ne',(pos _ _ bk).ne']
        apply mul_right_cancel₀ (pos _ _ jk).ne'
        linear_combination tri a j k aj ak jk-tri b j k bj bk jk
      have l := pair c d ac ad bc bd cd; have h := pair c e ac ae bc be ce
      have z := pair d e ad ae bd be de; have pc : 0<r c := div_pos (pos _ _ ac) (pos _ _ bc)
      have pd : 0<r d := div_pos (pos _ _ ad) (pos _ _ bd)
      have eq : r d=r e := mul_left_cancel₀ pc.ne' (l.trans h.symm); rw [←eq] at z
      have one : r d=1 := by nlinarith only [z,pd]
      rw [one,mul_one] at l
      exact (div_eq_one_iff_eq (pos _ _ bc).ne').mp l
    have same i j (ne : i≠j) : q i j=q o p := by
      have base k (ko : k≠o) : q k o=q o p := by
        by_cases eq : k=p
        · subst k; exact sym ..
        · exact (star k p o eq ko (Ne.symm op)).trans (sym ..)
      by_cases a : j=o
      · subst j; exact base _ ne
      · by_cases b : i=o
        · subst i; exact (sym ..).trans (base _ a)
        · exact (star i o j b ne (Ne.symm a)).trans ((sym ..).trans (base _ a))
    let s := (X p-X o)/(x p-x o)
    have ns : s≠0 := div_ne_zero (sub_ne_zero.mpr (iX.ne (Ne.symm op)))
      (sub_ne_zero.mpr (ix.ne (Ne.symm op)))
    have absS : |s|=q o p := by dsimp only [s,q]; rw [abs_div,abs_sub_comm (X p),abs_sub_comm (x p)]
    have len i j : |X i-X j| = |s| * |x i-x j| := by
      by_cases eq : i=j
      · simp [eq]
      · exact (div_eq_iff (nz _ _ eq).ne').mp ((same _ _ eq).trans absS.symm)
    have sq i j : (X i-X j)^2=s^2*(x i-x j)^2 := by
      have h : |X i-X j|^2=(|s| * |x i-x j|)^2 := congrArg (fun z : ℝ ↦ z^2) (len i j)
      simpa only [mul_pow,sq_abs] using h
    have ref : s*(x p-x o)=X p-X o := div_mul_cancel₀ _ (sub_ne_zero.mpr (ix.ne (Ne.symm op)))
    have form i : X i=s*x i+(X o-s*x o) := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr (iX.ne (Ne.symm op)))
      linear_combination (sq i o-sq i p+sq p o)/2+s*(x i-x o)*ref
    obtain ⟨j,hj⟩ : ∃ j,j∉({o,p}:Finset I) := by
      by_contra! h; have z := eq_univ_of_forall h
      have k := card_le_two (a:=o) (b:=p); rw [z,card_univ] at k; omega
    simp only [mem_insert,mem_singleton,not_or] at hj
    have gain := tri o p j op (Ne.symm hj.1) (Ne.symm hj.2)
    rw [same o j (Ne.symm hj.1),same p j (Ne.symm hj.2),←absS] at gain
    refine ⟨s,_,ns,?_,form⟩; field_simp [pG.ne'] at gain; linear_combination gain
  · rintro ⟨s,t,_,gain,h⟩ i j k _ _ _; have e a b : X a-X b=s*(x a-x b) := by rw [h,h]; ring
    dsimp only [volume]; rw [e,e,e,abs_mul,abs_mul,abs_mul,←gain]; ring
  · intro u v; constructor
    · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [u,v,volume]
    · rintro ⟨s,t,h⟩; have a := h 0; have b := h 1; have c := h 2; norm_num [u,v] at a b c; linarith

end MathlibExt.InformationTheory.UnsignedInterpolationTriangleAddresses
