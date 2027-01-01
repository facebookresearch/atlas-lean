/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.QuadraticAlgebra
public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.Tactic

namespace MetaMathlibExt
namespace NearSquareBound

private def poly {R : Type*} [CommRing R] (t x y : R) := x^2+2*t*x*y-y^2
private lemma oddLower {t : ℕ} (ht : 0 < t) {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    (2*t:ℤ)≤|poly (t:ℤ) a b| := by
  classical
  let N := |poly (t:ℤ) a b|
  let P (k : ℕ) := ∃ u v : ℤ, Odd u ∧ Odd v ∧ 0<u ∧ 0<v ∧ |poly (t:ℤ) u v|=N ∧ u^2+v^2=k
  have rotate (x y : ℤ) : poly (t:ℤ) y (-x)= -poly (t:ℤ) x y := by unfold poly; ring
  have neg (x y : ℤ) : poly (t:ℤ) (-x) (-y)=poly (t:ℤ) x y := by unfold poly; ring
  have make (x y : ℤ) (ox : Odd x) (oy : Odd y) (h : |poly (t:ℤ) x y|=N) : P (x^2+y^2).toNat := by
    have X : x≠0 := by obtain ⟨k,h⟩ := ox; omega
    have Y : y≠0 := by obtain ⟨k,h⟩ := oy; omega
    have pos : 0≤x^2+y^2 := by positivity
    have id := Int.toNat_of_nonneg pos
    rcases lt_or_gt_of_ne X with hx|hx <;> rcases lt_or_gt_of_ne Y with hy|hy
    · exact ⟨-x,-y,ox.neg,oy.neg,by omega,by omega,by rwa [neg],by simpa using id.symm⟩
    · exact ⟨y,-x,oy,ox.neg,hy,by omega,by rwa [rotate,abs_neg],by simpa [add_comm] using id.symm⟩
    · exact ⟨-y,x,oy.neg,ox,by omega,hx,by
        rw [show poly (t:ℤ) (-y) x= -poly (t:ℤ) x y by unfold poly; ring,
          abs_neg,h],
      by simpa [add_comm] using id.symm⟩
    · exact ⟨x,y,ox,oy,hx,hy,h,id.symm⟩
  have ex : ∃ k,P k := ⟨_,make a b ha hb rfl⟩
  obtain ⟨u,v,ou,ov,up,vp,e,k⟩ := Nat.find_spec ex
  have tv : v≤t*u := by
    by_contra! lt
    let w := v-2*t*u
    have ow : Odd w := ov.sub_even ⟨(t:ℤ)*u,by ring⟩
    have eq : |poly (t:ℤ) w u|=N := by
      rw [show poly (t:ℤ) w u= -poly (t:ℤ) u v by dsimp [w,poly]; ring,abs_neg,e]
    have small := Nat.find_min' ex (make w u ow ou eq)
    have lo : (Nat.find ex:ℤ)≤w^2+u^2 := by
      exact_mod_cast (show (Nat.find ex:ℤ)≤(w^2+u^2).toNat by exact_mod_cast small)
        |>.trans_eq (Int.toNat_of_nonneg (by positivity))
    have pos : 0<(t:ℤ)*u := mul_pos (by exact_mod_cast ht) up
    dsimp [w] at lo; nlinarith [mul_pos pos (sub_pos.mpr lt)]
  have h : (2*t:ℤ)≤poly (t:ℤ) u v := by
    unfold poly; by_cases c : v≤u
    · have A : 1≤u*v := by nlinarith [mul_pos up vp]
      nlinarith [mul_nonneg (show (0:ℤ)≤t by positivity) (sub_nonneg.mpr A),
        mul_nonneg (sub_nonneg.mpr c) (show 0≤u+v by omega)]
    · have A : 2≤u*v := by nlinarith [mul_nonneg (show 0≤u-1 by omega) vp.le]
      nlinarith [mul_nonneg (show (0:ℤ)≤t by positivity) (sub_nonneg.mpr A),
        mul_nonneg (sub_nonneg.mpr tv) vp.le,sq_nonneg u]
  exact h.trans ((le_abs_self _).trans_eq e)
private lemma pointBound {t : ℕ} (ht : 0 < t) {x y : ℚ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |poly (t:ℚ) x y|≤t/2 ∧ (|poly (t:ℚ) x y|=t/2 → |x|=1/2 ∧ |y|=1/2) := by
  have T : (1:ℚ)≤t := by exact_mod_cast ht
  let a := min |x| |y|; let b := max |x| |y|
  have pos : 0≤a := le_min (abs_nonneg _) (abs_nonneg _)
  have le : a≤b := (min_le_left ..).trans (le_max_left ..)
  have cap : b≤1/2 := max_le hx hy
  have aa : a*b=|x| * |y| := min_mul_max ..
  have diff : |x^2-y^2|=b^2-a^2 := by
    rw [←sq_abs x,←sq_abs y]; rcases le_total |x| |y| with h|h
    · have e := pow_le_pow_left₀ (abs_nonneg x) h 2
      rw [abs_of_nonpos (sub_nonpos.mpr e)]
      simp [a,b,min_eq_left h,max_eq_right h]
    · have e := pow_le_pow_left₀ (abs_nonneg y) h 2
      rw [abs_of_nonneg (sub_nonneg.mpr e)]
      simp [a,b,min_eq_right h,max_eq_left h]
  have bound : |poly (t:ℚ) x y|≤b^2-a^2+2*t*a*b := by
    rw [show poly (t:ℚ) x y=(x^2-y^2)+(2*t*x*y) by unfold poly; ring]
    have H := abs_add_le (x^2-y^2) (2*(t:ℚ)*x*y)
    rw [diff,abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℚ)≤2*t)] at H
    nlinarith only [H,congrArg (2*(t:ℚ)*·) aa]
  have maj : |poly (t:ℚ) x y|≤1/4-a^2+t*a := by
    nlinarith [mul_nonneg (sub_nonneg.mpr cap) (show 0≤1/2+b by linarith),
      mul_nonneg (mul_nonneg (show (0:ℚ)≤t by positivity) pos) (sub_nonneg.mpr cap)]
  have fac : 0≤(1/2-a)*(t-1/2-a) := mul_nonneg (by linarith) (by linarith)
  refine ⟨by nlinarith,?_⟩; intro eq
  have A : a=1/2 := by
    by_contra ne; have h : a<1/2 := lt_of_le_of_ne (le.trans cap) ne
    nlinarith [mul_pos (sub_pos.mpr h) (show 0<t-1/2-a by linarith)]
  exact ⟨le_antisymm hx (A ▸ (min_le_left ..)),le_antisymm hy (A ▸ (min_le_right ..))⟩
private abbrev d (t : ℕ) := t^2+1
private abbrev K (t : ℕ) := QuadraticAlgebra ℚ ((t:ℚ)^2+1) 0
private def pt (t : ℕ) (a b : ℤ) : K t := ⟨a,b⟩
private lemma ints {t : ℕ} (odd : Odd t) (sf : Squarefree (d t)) (z : K t) :
    z ∈ integralClosure ℤ (K t) ↔ ∃ a b,z=pt t a b := by
  have ht : 0<t := (show 0<t by obtain ⟨k,h⟩ := odd; omega)
  have nonsq : ¬IsSquare (d t) := by
    rintro ⟨m,hm⟩; dsimp [d] at hm; by_cases h : m≤t
    · nlinarith [Nat.mul_self_le_mul_self h]
    · nlinarith [Nat.mul_self_le_mul_self (show t+1≤m by omega)]
  have irr : ∀ r : ℚ,r^2≠(t:ℚ)^2+1+0*r := by
    intro r h; apply nonsq; apply Rat.isSquare_natCast_iff.mp
    use r; push_cast; simpa [d,sq] using h.symm
  let irrFact : Fact (∀ r : ℚ,r^2≠(t:ℚ)^2+1+0*r) := ⟨irr⟩
  let nf : NumberField (K t) :=
    { to_charZero := inferInstance,to_finiteDimensional := inferInstance }
  let u : K t := ⟨0,1⟩
  have hr : u^2=((d t:ℕ):ℤ) := by ext <;> simp [u,d,sq]
  have hsf : Squarefree ((d t:ℕ):ℤ) := by rw [←Int.squarefree_natAbs]; exact sf
  have dne : ((d t:ℕ):ℤ)≠1 := by dsimp [d]; exact_mod_cast (by nlinarith : t^2+1≠1)
  have dmod : ((d t:ℕ):ℤ)%4≠1 := by
    obtain ⟨k,rfl⟩ := odd; have h : ((d (2*k+1):ℕ):ℤ)=4*((k:ℤ)^2+k)+2 := by simp [d]; ring
    rw [h]; omega
  rw [NumberField.mem_integralClosure_iff_of_sq_eq (QuadraticAlgebra.finrank_eq_two ..) hr hsf dne]
  simp only [ite_eq_right dmod]; apply exists_congr; intro a; apply exists_congr; intro b
  have e : (a:K t)+b*u=pt t a b := by ext <;> simp [pt,u]
  rw [e]
private lemma valN (t : ℕ) (z : K t) (a b : ℤ) :
    Algebra.norm ℚ (z-pt t (a+t*b) b)=poly (t:ℚ) (z.re-t*z.im-a) (z.im-b) := by
  simp [Algebra.norm_quadraticAlgebra_apply,QuadraticAlgebra.norm_def,pt,poly]; ring
private def exc (t : ℕ) (z : K t) := ∃ a b : ℤ,z.re=a ∧ z.im=b+1/2
private lemma center {t : ℕ} (odd : Odd t) {z : K t} (hz : exc t z) (p q : ℤ) :
    (t:ℚ)/2≤|Algebra.norm ℚ (z-pt t p q)| := by
  obtain ⟨i,j,X,Y⟩ := hz
  let a : ℤ := 2*(i-p)-(t:ℤ)*(2*(j-q)+1); let b := 2*(j-q)+1
  have oa : Odd a := by
    obtain ⟨k,hk⟩ := odd; refine ⟨i-p-((t:ℤ)*(j-q))-(k:ℤ)-1,?_⟩
    dsimp [a]; rw [hk]; push_cast; ring
  have ob : Odd b := ⟨j-q,rfl⟩
  have lo : (2*(t:ℚ))≤|poly (t:ℚ) a b| := by
    unfold poly; exact_mod_cast (show _ from
      oddLower ((show 0<t by obtain ⟨k,h⟩ := odd; omega)) oa ob)
  have id : poly (t:ℚ) a b=4*Algebra.norm ℚ (z-pt t p q) := by
    simp [poly,a,b,Algebra.norm_quadraticAlgebra_apply,QuadraticAlgebra.norm_def,pt,X,Y]; ring
  rw [id,abs_mul,abs_of_pos (by norm_num : (0:ℚ)<4)] at lo; linarith
private lemma nearest {t : ℕ} (odd : Odd t) (z : K t) :
    ∃ a b : ℤ, |Algebra.norm ℚ (z-pt t a b)|≤t/2 ∧
      (|Algebra.norm ℚ (z-pt t a b)|=t/2 → exc t z) := by
  let u := z.re-t*z.im; let i := round u; let j := round z.im
  have H := pointBound (t:=t) ((show 0<t by obtain ⟨k,h⟩ := odd; omega))
    (abs_sub_round u) (abs_sub_round z.im)
  use i+t*j,j; rw [valN]; refine ⟨H.1,?_⟩; intro e; obtain ⟨A,B⟩ := H.2 e
  obtain ⟨k,hk⟩ := odd
  have tQ : (t:ℚ)=2*k+1 := by exact_mod_cast hk
  rcases abs_choice (u-i) with a|a <;> rcases abs_choice (z.im-j) with b|b
  all_goals have h₁ := a.symm.trans A; have h₂ := b.symm.trans B
  all_goals dsimp only [u] at h₁
  all_goals first
    | exact ⟨i+t*j+k+1,j,by push_cast; nlinarith only [tQ,h₁,congrArg ((t:ℚ)*·) h₂],by linarith⟩
    | exact ⟨i+t*j-k,j-1,by push_cast; nlinarith only [tQ,h₁,congrArg ((t:ℚ)*·) h₂],
        by push_cast; linarith⟩
    | exact ⟨i+t*j+k,j,by push_cast; nlinarith only [tQ,h₁,congrArg ((t:ℚ)*·) h₂],by linarith⟩
    | exact ⟨i+t*j-k-1,j-1,by push_cast; nlinarith only [tQ,h₁,congrArg ((t:ℚ)*·) h₂],
        by push_cast; linarith⟩


/-- Inhomogeneous absolute norm minimum of an element in the quadratic algebra of radicand
t²+1 (a field for t>0). -/
public noncomputable def minimum (t : ℕ) (x : QuadraticAlgebra ℚ ((t : ℚ) ^ 2 + 1) 0) : ℝ :=
  sInf (Set.range (fun a : integralClosure ℤ (QuadraticAlgebra ℚ ((t:ℚ)^2+1) 0) =>
    |((Algebra.norm ℚ (x-a.val):ℚ):ℝ)|))
private lemma localUpper {t : ℕ} (odd : Odd t) (sf : Squarefree (d t)) (z : K t) (a b : ℤ) :
    minimum t z≤|((Algebra.norm ℚ (z-pt t a b):ℚ):ℝ)| := by
  let c : integralClosure ℤ (K t) := ⟨_,(ints odd sf _).mpr ⟨a,b,rfl⟩⟩
  apply csInf_le ⟨0,?_⟩ (Set.mem_range_self c); rintro _ ⟨w,rfl⟩; exact abs_nonneg _
private lemma sharp {t : ℕ} (odd : Odd t) (sf : Squarefree (d t)) (z : K t) :
    minimum t z≤(t:ℝ)/2 ∧ (minimum t z=(t:ℝ)/2 ↔ exc t z) := by
  obtain ⟨a,b,h,eq⟩ := nearest odd z
  have h' : |((Algebra.norm ℚ (z-pt t a b):ℚ):ℝ)|≤(t:ℝ)/2 := by
    simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr h
  have U := localUpper odd sf z a b
  refine ⟨U.trans h',⟨fun hz => eq ?_,fun e => le_antisymm (U.trans h') ?_⟩⟩
  · apply Rat.cast_injective (α:=ℝ)
    simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using
      le_antisymm h' (hz ▸ U)
  · apply le_csInf (Set.range_nonempty _); rintro _ ⟨w,rfl⟩
    obtain ⟨p,q,he⟩ := (ints odd sf _).mp w.property
    change _≤|((Algebra.norm ℚ (z-w.val):ℚ):ℝ)|; rw [he]
    simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using
      (Rat.cast_le (K:=ℝ)).mpr (center odd e p q)
private lemma first {t : ℕ} (h : Odd t) (sf : Squarefree (d t)) :
    IsGreatest (Set.range (minimum t)) ((t:ℝ)/2) := by
  refine ⟨⟨(⟨0,1/2⟩:K t),(sharp h sf _).2.mpr ⟨0,0,by norm_num,by norm_num⟩⟩,?_⟩
  rintro _ ⟨u,rfl⟩; exact (sharp h sf u).1

end NearSquareBound

open NearSquareBound in
/-- **The sharp norm division bound in the odd near-square quadratic fields.**
Let t be a positive odd integer for which d=t²+1 is squarefree. In the real quadratic field of
radicand d the integer ring has basis one and the square root of d. For each field element take
the infimum of the absolute field norm of its differences from algebraic integers. The greatest
such minimum is t/2 and occurs on just the coset of half the square root of d. In particular
radicands 10, 26, and 82 have first minima 3/2, 5/2, and 9/2 respectively.

Source: Franz Lemmermeyer, *Euclidean Rings*, [(2.5), pp. 60–62](https://arxiv.org/pdf/2608.23216#page=60).
The lower bound is obtained here by descent on odd coordinate pairs. -/
public theorem the_sharp_norm_division_bound_in_the_odd_near_square_quadratic_fields :
    (∀ t : ℕ, Odd t → Squarefree (t^2+1) →
      let K := QuadraticAlgebra ℚ ((t:ℚ)^2+1) 0
      (∀ z : K, z ∈ integralClosure ℤ K ↔ ∃ a b : ℤ,z=⟨a,b⟩) ∧
      IsGreatest (Set.range (minimum t)) ((t:ℝ)/2) ∧
      (∀ z,minimum t z=(t:ℝ)/2 ↔ ∃ a b : ℤ,z.re=a ∧ z.im=b+1/2)) ∧
    sSup (Set.range (minimum 3))=3/2 ∧ sSup (Set.range (minimum 5))=5/2 ∧
    sSup (Set.range (minimum 9))=9/2 := by
  refine ⟨fun t h sf => ⟨ints h sf,first h sf,fun z => (sharp h sf z).2⟩,?_,?_,?_⟩
  · exact (first (t:=3) (by decide +kernel) (by decide +kernel)).csSup_eq
  · exact (first (t:=5) (by decide +kernel) (by decide +kernel)).csSup_eq
  · exact (first (t:=9) (by decide +kernel) (by decide +kernel)).csSup_eq

end MetaMathlibExt
