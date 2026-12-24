/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SteinGolden
open Finset QuadraticAlgebra
public abbrev K := Fin 8
public def p (k : K) : ℕ := if k.val < 4 then 5 else if k.val < 6 then 7 else 11
public def expn : K → ℕ := ![1,2,3,4,1,2,1,2]
public def m (k : K) := p k ^ expn k
private lemma prime : ∀ k : K, (p k).Prime := by decide +kernel
private lemma exp_pos : ∀ k : K, 0 < expn k := by decide +kernel
public instance sizeNe (k : K) : NeZero (m k) := ⟨pow_ne_zero _ (prime k).ne_zero⟩
public instance pNe (k : K) : NeZero (p k) := ⟨(prime k).ne_zero⟩
public abbrev A (k : K) := QuadraticAlgebra (ZMod (m k)) 1 1
public def red (k : K) : ZMod (m k) →+* ZMod (p k) :=
  ZMod.castHom (dvd_pow_self _ (exp_pos k).ne') _
private lemma unit_iff (k : K) (x : ZMod (m k)) : IsUnit x ↔ red k x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x,map_natCast]
  simp only [ne_eq,ZMod.natCast_eq_zero_iff]
  exact ZMod.isUnit_natCast_iff_not_dvd_pow (prime k) (exp_pos k)
public def normOne (k : K) (z : A k) : Prop := z.norm=1
public def cob (k : K) (z : A k) : Prop := ∃ u : A k, IsUnit u ∧ z*u=star u
public def allowed (k : K) (z : A k) : Prop :=
  p k ≠ 5 ∨ red k z.re + 3 * red k z.im=1
private def qn {R : Type*} [CommRing R] (x y : R) := x*x+x*y-y*y
private lemma nr {k : K} (z : A k) : red k z.norm=qn (red k z.re) (red k z.im) := by
  simp [norm_def,qn]
private lemma nred : ∀ (k : K) (a b c d : ZMod (p k)), p k=5 → qn c d ≠ 0 →
    a*c+b*d=c+d → a*d+b*c+b*d= -d → a+3*b=1 := by decide +kernel
private lemma trials : ∀ (k : K) (x y : ZMod (p k)), qn x y=1 → (p k ≠ 5 ∨ x+3*y=1) →
    qn (1+x+y) (-y) ≠ 0 ∨ qn (x+2*y) (1-x-y) ≠ 0 := by decide +kernel
private lemma criterion (k : K) (z : A k) : cob k z ↔ normOne k z ∧ allowed k z := by
  constructor
  · rintro ⟨u,hu,eq⟩
    have e := congrArg (fun x : A k => x.norm) eq
    change (z*u).norm=(star u).norm at e; rw [map_mul,QuadraticAlgebra.norm_star] at e
    refine ⟨(isUnit_iff_norm_isUnit.mp hu).mul_eq_right.mp e,?_⟩
    by_cases h : p k=5
    · right; apply nred k _ _ (red k u.re) (red k u.im) h
      · rw [←nr,←unit_iff]; exact isUnit_iff_norm_isUnit.mp hu
      · have e := congrArg (fun x : A k => red k x.re) eq
        simpa only [re_mul,re_star,one_mul,map_add,map_mul] using e
      · have e := congrArg (fun x : A k => red k x.im) eq
        simpa only [im_mul,im_star,one_mul,map_add,map_mul,map_neg] using e
    · exact Or.inl h
  · rintro ⟨n,h⟩; change z.norm=1 at n
    have normz : z*star z=1 := by rw [← algebraMap_norm_eq_mul_star,n,map_one]
    have sol (b : A k) : z*(b + star (z*b))=star (b + star (z*b)) := by
      simp only [star_add,star_mul,star_star]; linear_combination (star b) * normz
    have tr := trials k (red k z.re) (red k z.im) (by rw [← nr,n,map_one]) h
    rcases tr with h|h
    · refine ⟨1+star (z*1),?_,sol 1⟩; rw [isUnit_iff_norm_isUnit,unit_iff,nr]
      simpa [add_assoc] using h
    · let w : A k := ⟨0,1⟩
      refine ⟨w+star (z*w),?_,sol w⟩; rw [isUnit_iff_norm_isUnit,unit_iff,nr]
      convert h using 2 <;> simp [w,sub_eq_add_neg] <;> ring
public def kc : K → ℕ := ![10,50,250,1250,8,56,10,110]
public def bc : K → ℕ := ![5,25,125,625,8,56,10,110]
private def choose (k : K) (flag : Bool) (z : A k) := normOne k z ∧ (flag=true → allowed k z)
private instance chooseDec (k : K) (flag : Bool) (z : A k) : Decidable (choose k flag z) := by
  unfold choose normOne allowed; infer_instance
private noncomputable def coord (k : K) : A k ≃ Fin (m k) × Fin (m k) :=
  (equivProd _ _).trans ((ZMod.finEquiv _).symm.toEquiv.prodCongr (ZMod.finEquiv _).symm.toEquiv)
private def yes (k : K) (flag : Bool) (x y : Fin (m k)) : Bool :=
  let a := x.val; let b := y.val; let M := m k
  (a*a+a*b+M*M-b*b)%M==1 && (!flag || p k != 5 || (a+3*b)%p k==1)
private lemma coords (k : K) (flag : Bool) (x y : Fin (m k)) :
    yes k flag x y = true ↔ choose k flag ((coord k).symm (x,y)) := by
  have hm : 1 < m k := (by decide : ∀ k : K, 1 < m k) k
  have hp : 1 < p k := (prime k).one_lt
  have cast (N : ℕ) [NeZero N] (t : Fin N) : ZMod.finEquiv N t=(t.val : ZMod N) := by
    apply ZMod.val_injective N; rw [ZMod.val_natCast_of_lt t.isLt]
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  change _ ↔ choose k flag ⟨ZMod.finEquiv _ x,ZMod.finEquiv _ y⟩
  rw [cast,cast]; unfold choose normOne allowed yes
  have sq : y.val * y.val ≤ m k*m k := Nat.mul_le_mul y.isLt.le y.isLt.le
  have n : (((x.val*x.val+x.val*y.val+m k*m k-y.val*y.val : ℕ) : ZMod (m k))) =
      (⟨(x.val : ZMod (m k)),(y.val : ZMod (m k))⟩ : A k).norm := by
    rw [Nat.cast_sub (by omega)]; simp [norm_def]
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne]
  have he {z N : ℕ} (hN : 1<N) : z%N=1 ↔ (z : ZMod N)=1 := by
    rw [← Nat.mod_eq_of_lt hN, ← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
    simp
  rw [he hm,n,he hp]; simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,map_natCast]
  cases flag <;> simp
private def cnt (k : K) (b : Bool) (x : Fin (m k)) :=
  ∑ y : Fin (m k), if yes k b x y then 1 else 0
private def tab00 : Array ℕ := #[139810]
private def tab01 : Array ℕ := #[69905]
private def tab0 (b : Bool) (x : ℕ) :=
  ((if b then tab01 else tab00).getD (x/32) 0 >>> (4*(x%32))) % 16
private def tab10 : Array ℕ := #[169020080030430586866227094050]
private def tab11 : Array ℕ := #[84510040015215293433113547025]
private def tab1 (b : Bool) (x : ℕ) :=
  ((if b then tab11 else tab10).getD (x/32) 0 >>> (4*(x%32))) % 16
private def tab20 : Array ℕ := #[45370982256125128461783280990902428194,
    45370982256125128461783280990902428194,
    45370982256125128461783280990902428194,11076899964874298940865058835669538]
private def tab21 : Array ℕ := #[22685491128062564230891640495451214097,
    22685491128062564230891640495451214097,
    22685491128062564230891640495451214097,5538449982437149470432529417834769]
private def tab2 (b : Bool) (x : ℕ) :=
  ((if b then tab21 else tab20).getD (x/32) 0 >>> (4*(x%32))) % 16
private def tab30 : Array ℕ := #[45370982256125128461783280990902428194,
    45370982256125128461783280990902428194,
    45370982256125128461783280990902428194,45370982256125128461783280990902428194,
    45370982256125128461783280990902428194,45370982256125128461783280990902428194,
    45370982256125128461783280990902428194,45370982256125128461783280990902428194,
    45370982256125128461783280990902428194,45370982256125128461783280990902428194,
    45370982256125128461783280990902428194,45370982256125128461783280990902428194,
    45370982256125128461783280990902428194,45370982256125128461783280990902428194,
    45370982256125128461783280990902428194,45370982256125128461783280990902428194,
    45370982256125128461783280990902428194,45370982256125128461783280990902428194,
    45370982256125128461783280990902428194,39353054023913710114]
private def tab31 : Array ℕ := #[22685491128062564230891640495451214097,
    22685491128062564230891640495451214097,
    22685491128062564230891640495451214097,22685491128062564230891640495451214097,
    22685491128062564230891640495451214097,22685491128062564230891640495451214097,
    22685491128062564230891640495451214097,22685491128062564230891640495451214097,
    22685491128062564230891640495451214097,22685491128062564230891640495451214097,
    22685491128062564230891640495451214097,22685491128062564230891640495451214097,
    22685491128062564230891640495451214097,22685491128062564230891640495451214097,
    22685491128062564230891640495451214097,22685491128062564230891640495451214097,
    22685491128062564230891640495451214097,22685491128062564230891640495451214097,
    22685491128062564230891640495451214097,19676527011956855057]
private def tab3 (b : Bool) (x : ℕ) :=
  ((if b then tab31 else tab30).getD (x/32) 0 >>> (4*(x%32))) % 16
private def tab40 : Array ℕ := #[35652128]
private def tab41 : Array ℕ := #[35652128]
private def tab4 (b : Bool) (x : ℕ) :=
  ((if b then tab41 else tab40).getD (x/32) 0 >>> (4*(x%32))) % 16
private def tab50 : Array ℕ := #[2825299103494529727216319085183762976,39199929436989424160]
private def tab51 : Array ℕ := #[2825299103494529727216319085183762976,39199929436989424160]
private def tab5 (b : Bool) (x : ℕ) :=
  ((if b then tab51 else tab50).getD (x/32) 0 >>> (4*(x%32))) % 16
private def tab60 : Array ℕ := #[2336480035360]
private def tab61 : Array ℕ := #[2336480035360]
private def tab6 (b : Bool) (x : ℕ) :=
  ((if b then tab61 else tab60).getD (x/32) 0 >>> (4*(x%32))) % 16
private def tab70 : Array ℕ := #[42535296033518256753610013192873837088,
    2694415181131010996222260421122,
    43110642898096175939556166737954,168373143566036379613045850656]
private def tab71 : Array ℕ := #[42535296033518256753610013192873837088,
    2694415181131010996222260421122,
    43110642898096175939556166737954,168373143566036379613045850656]
private def tab7 (b : Bool) (x : ℕ) :=
  ((if b then tab71 else tab70).getD (x/32) 0 >>> (4*(x%32))) % 16
private def tab (k : K) := ![tab0,tab1,tab2,tab3,tab4,tab5,tab6,tab7] k
private def atIndex (k : K) (x : ℕ) : Prop :=
  ∀ b : Bool, cnt k b (Fin.ofNat (m k) x) = tab k b x
private instance ai (k : K) (x : ℕ) : Decidable (atIndex k x) := by unfold atIndex; infer_instance
private abbrev check0 := atIndex 0
private lemma counts0At0 : ∀ u : Fin 5, check0 (0 + u.val) := by decide +kernel
private lemma counts0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 5) : check0 n := by
  exact (show 0 + (n-0) = n by omega) ▸ counts0At0 ⟨n - 0, by omega⟩
private abbrev check1 := atIndex 1
private lemma counts1At0 : ∀ u : Fin 6, check1 (0 + u.val) := by decide +kernel
private lemma counts1At6 : ∀ u : Fin 6, check1 (6 + u.val) := by decide +kernel
private lemma counts1At12 : ∀ u : Fin 6, check1 (12 + u.val) := by decide +kernel
private lemma counts1At18 : ∀ u : Fin 6, check1 (18 + u.val) := by decide +kernel
private lemma counts1At24 : ∀ u : Fin 1, check1 (24 + u.val) := by decide +kernel
private lemma counts1 (n : ℕ) (lo : 0 ≤ n) (hi : n < 25) : check1 n := by
  by_cases h0 : n < 6
  · exact (show 0 + (n-0) = n by omega) ▸ counts1At0 ⟨n - 0, by omega⟩
  by_cases h6 : n < 12
  · exact (show 6 + (n-6) = n by omega) ▸ counts1At6 ⟨n - 6, by omega⟩
  by_cases h12 : n < 18
  · exact (show 12 + (n-12) = n by omega) ▸ counts1At12 ⟨n - 12, by omega⟩
  by_cases h18 : n < 24
  · exact (show 18 + (n-18) = n by omega) ▸ counts1At18 ⟨n - 18, by omega⟩
  exact (show 24 + (n-24) = n by omega) ▸ counts1At24 ⟨n - 24, by omega⟩
private abbrev check2 := atIndex 2
private lemma counts2At0 : ∀ u : Fin 6, check2 (0 + u.val) := by decide +kernel
private lemma counts2At6 : ∀ u : Fin 6, check2 (6 + u.val) := by decide +kernel
private lemma counts2At12 : ∀ u : Fin 6, check2 (12 + u.val) := by decide +kernel
private lemma counts2At18 : ∀ u : Fin 6, check2 (18 + u.val) := by decide +kernel
private lemma counts2At24 : ∀ u : Fin 6, check2 (24 + u.val) := by decide +kernel
private lemma counts2At30 : ∀ u : Fin 6, check2 (30 + u.val) := by decide +kernel
private lemma counts2At36 : ∀ u : Fin 6, check2 (36 + u.val) := by decide +kernel
private lemma counts2At42 : ∀ u : Fin 6, check2 (42 + u.val) := by decide +kernel
private lemma counts2At48 : ∀ u : Fin 6, check2 (48 + u.val) := by decide +kernel
private lemma counts2At54 : ∀ u : Fin 6, check2 (54 + u.val) := by decide +kernel
private lemma counts2At60 : ∀ u : Fin 6, check2 (60 + u.val) := by decide +kernel
private lemma counts2At66 : ∀ u : Fin 6, check2 (66 + u.val) := by decide +kernel
private lemma counts2At72 : ∀ u : Fin 6, check2 (72 + u.val) := by decide +kernel
private lemma counts2At78 : ∀ u : Fin 6, check2 (78 + u.val) := by decide +kernel
private lemma counts2At84 : ∀ u : Fin 6, check2 (84 + u.val) := by decide +kernel
private lemma counts2At90 : ∀ u : Fin 6, check2 (90 + u.val) := by decide +kernel
private lemma counts2At96 : ∀ u : Fin 6, check2 (96 + u.val) := by decide +kernel
private lemma counts2At102 : ∀ u : Fin 6, check2 (102 + u.val) := by decide +kernel
private lemma counts2At108 : ∀ u : Fin 6, check2 (108 + u.val) := by decide +kernel
private lemma counts2At114 : ∀ u : Fin 6, check2 (114 + u.val) := by decide +kernel
private lemma counts2At120 : ∀ u : Fin 5, check2 (120 + u.val) := by decide +kernel
private lemma counts2From0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 72) : check2 n := by
  by_cases h0 : n < 6
  · exact (show 0 + (n-0) = n by omega) ▸ counts2At0 ⟨n - 0, by omega⟩
  by_cases h6 : n < 12
  · exact (show 6 + (n-6) = n by omega) ▸ counts2At6 ⟨n - 6, by omega⟩
  by_cases h12 : n < 18
  · exact (show 12 + (n-12) = n by omega) ▸ counts2At12 ⟨n - 12, by omega⟩
  by_cases h18 : n < 24
  · exact (show 18 + (n-18) = n by omega) ▸ counts2At18 ⟨n - 18, by omega⟩
  by_cases h24 : n < 30
  · exact (show 24 + (n-24) = n by omega) ▸ counts2At24 ⟨n - 24, by omega⟩
  by_cases h30 : n < 36
  · exact (show 30 + (n-30) = n by omega) ▸ counts2At30 ⟨n - 30, by omega⟩
  by_cases h36 : n < 42
  · exact (show 36 + (n-36) = n by omega) ▸ counts2At36 ⟨n - 36, by omega⟩
  by_cases h42 : n < 48
  · exact (show 42 + (n-42) = n by omega) ▸ counts2At42 ⟨n - 42, by omega⟩
  by_cases h48 : n < 54
  · exact (show 48 + (n-48) = n by omega) ▸ counts2At48 ⟨n - 48, by omega⟩
  by_cases h54 : n < 60
  · exact (show 54 + (n-54) = n by omega) ▸ counts2At54 ⟨n - 54, by omega⟩
  by_cases h60 : n < 66
  · exact (show 60 + (n-60) = n by omega) ▸ counts2At60 ⟨n - 60, by omega⟩
  exact (show 66 + (n-66) = n by omega) ▸ counts2At66 ⟨n - 66, by omega⟩
private lemma counts2From72 (n : ℕ) (lo : 72 ≤ n) (hi : n < 125) : check2 n := by
  by_cases h72 : n < 78
  · exact (show 72 + (n-72) = n by omega) ▸ counts2At72 ⟨n - 72, by omega⟩
  by_cases h78 : n < 84
  · exact (show 78 + (n-78) = n by omega) ▸ counts2At78 ⟨n - 78, by omega⟩
  by_cases h84 : n < 90
  · exact (show 84 + (n-84) = n by omega) ▸ counts2At84 ⟨n - 84, by omega⟩
  by_cases h90 : n < 96
  · exact (show 90 + (n-90) = n by omega) ▸ counts2At90 ⟨n - 90, by omega⟩
  by_cases h96 : n < 102
  · exact (show 96 + (n-96) = n by omega) ▸ counts2At96 ⟨n - 96, by omega⟩
  by_cases h102 : n < 108
  · exact (show 102 + (n-102) = n by omega) ▸ counts2At102 ⟨n - 102, by omega⟩
  by_cases h108 : n < 114
  · exact (show 108 + (n-108) = n by omega) ▸ counts2At108 ⟨n - 108, by omega⟩
  by_cases h114 : n < 120
  · exact (show 114 + (n-114) = n by omega) ▸ counts2At114 ⟨n - 114, by omega⟩
  exact (show 120 + (n-120) = n by omega) ▸ counts2At120 ⟨n - 120, by omega⟩
private lemma counts2 (n : ℕ) (lo : 0 ≤ n) (hi : n < 125) : check2 n := by
  by_cases h0 : n < 72
  · exact counts2From0 n (by omega) (by omega)
  exact counts2From72 n (by omega) (by omega)
private abbrev check3 := atIndex 3
private lemma counts3At0 : ∀ u : Fin 6, check3 (0 + u.val) := by decide +kernel
private lemma counts3At6 : ∀ u : Fin 6, check3 (6 + u.val) := by decide +kernel
private lemma counts3At12 : ∀ u : Fin 6, check3 (12 + u.val) := by decide +kernel
private lemma counts3At18 : ∀ u : Fin 6, check3 (18 + u.val) := by decide +kernel
private lemma counts3At24 : ∀ u : Fin 6, check3 (24 + u.val) := by decide +kernel
private lemma counts3At30 : ∀ u : Fin 6, check3 (30 + u.val) := by decide +kernel
private lemma counts3At36 : ∀ u : Fin 6, check3 (36 + u.val) := by decide +kernel
private lemma counts3At42 : ∀ u : Fin 6, check3 (42 + u.val) := by decide +kernel
private lemma counts3At48 : ∀ u : Fin 6, check3 (48 + u.val) := by decide +kernel
private lemma counts3At54 : ∀ u : Fin 6, check3 (54 + u.val) := by decide +kernel
private lemma counts3At60 : ∀ u : Fin 6, check3 (60 + u.val) := by decide +kernel
private lemma counts3At66 : ∀ u : Fin 6, check3 (66 + u.val) := by decide +kernel
private lemma counts3At72 : ∀ u : Fin 6, check3 (72 + u.val) := by decide +kernel
private lemma counts3At78 : ∀ u : Fin 6, check3 (78 + u.val) := by decide +kernel
private lemma counts3At84 : ∀ u : Fin 6, check3 (84 + u.val) := by decide +kernel
private lemma counts3At90 : ∀ u : Fin 6, check3 (90 + u.val) := by decide +kernel
private lemma counts3At96 : ∀ u : Fin 6, check3 (96 + u.val) := by decide +kernel
private lemma counts3At102 : ∀ u : Fin 6, check3 (102 + u.val) := by decide +kernel
private lemma counts3At108 : ∀ u : Fin 6, check3 (108 + u.val) := by decide +kernel
private lemma counts3At114 : ∀ u : Fin 6, check3 (114 + u.val) := by decide +kernel
private lemma counts3At120 : ∀ u : Fin 6, check3 (120 + u.val) := by decide +kernel
private lemma counts3At126 : ∀ u : Fin 6, check3 (126 + u.val) := by decide +kernel
private lemma counts3At132 : ∀ u : Fin 6, check3 (132 + u.val) := by decide +kernel
private lemma counts3At138 : ∀ u : Fin 6, check3 (138 + u.val) := by decide +kernel
private lemma counts3At144 : ∀ u : Fin 6, check3 (144 + u.val) := by decide +kernel
private lemma counts3At150 : ∀ u : Fin 6, check3 (150 + u.val) := by decide +kernel
private lemma counts3At156 : ∀ u : Fin 6, check3 (156 + u.val) := by decide +kernel
private lemma counts3At162 : ∀ u : Fin 6, check3 (162 + u.val) := by decide +kernel
private lemma counts3At168 : ∀ u : Fin 6, check3 (168 + u.val) := by decide +kernel
private lemma counts3At174 : ∀ u : Fin 6, check3 (174 + u.val) := by decide +kernel
private lemma counts3At180 : ∀ u : Fin 6, check3 (180 + u.val) := by decide +kernel
private lemma counts3At186 : ∀ u : Fin 6, check3 (186 + u.val) := by decide +kernel
private lemma counts3At192 : ∀ u : Fin 6, check3 (192 + u.val) := by decide +kernel
private lemma counts3At198 : ∀ u : Fin 6, check3 (198 + u.val) := by decide +kernel
private lemma counts3At204 : ∀ u : Fin 6, check3 (204 + u.val) := by decide +kernel
private lemma counts3At210 : ∀ u : Fin 6, check3 (210 + u.val) := by decide +kernel
private lemma counts3At216 : ∀ u : Fin 6, check3 (216 + u.val) := by decide +kernel
private lemma counts3At222 : ∀ u : Fin 6, check3 (222 + u.val) := by decide +kernel
private lemma counts3At228 : ∀ u : Fin 6, check3 (228 + u.val) := by decide +kernel
private lemma counts3At234 : ∀ u : Fin 6, check3 (234 + u.val) := by decide +kernel
private lemma counts3At240 : ∀ u : Fin 6, check3 (240 + u.val) := by decide +kernel
private lemma counts3At246 : ∀ u : Fin 6, check3 (246 + u.val) := by decide +kernel
private lemma counts3At252 : ∀ u : Fin 6, check3 (252 + u.val) := by decide +kernel
private lemma counts3At258 : ∀ u : Fin 6, check3 (258 + u.val) := by decide +kernel
private lemma counts3At264 : ∀ u : Fin 6, check3 (264 + u.val) := by decide +kernel
private lemma counts3At270 : ∀ u : Fin 6, check3 (270 + u.val) := by decide +kernel
private lemma counts3At276 : ∀ u : Fin 6, check3 (276 + u.val) := by decide +kernel
private lemma counts3At282 : ∀ u : Fin 6, check3 (282 + u.val) := by decide +kernel
private lemma counts3At288 : ∀ u : Fin 6, check3 (288 + u.val) := by decide +kernel
private lemma counts3At294 : ∀ u : Fin 6, check3 (294 + u.val) := by decide +kernel
private lemma counts3At300 : ∀ u : Fin 6, check3 (300 + u.val) := by decide +kernel
private lemma counts3At306 : ∀ u : Fin 6, check3 (306 + u.val) := by decide +kernel
private lemma counts3At312 : ∀ u : Fin 6, check3 (312 + u.val) := by decide +kernel
private lemma counts3At318 : ∀ u : Fin 6, check3 (318 + u.val) := by decide +kernel
private lemma counts3At324 : ∀ u : Fin 6, check3 (324 + u.val) := by decide +kernel
private lemma counts3At330 : ∀ u : Fin 6, check3 (330 + u.val) := by decide +kernel
private lemma counts3At336 : ∀ u : Fin 6, check3 (336 + u.val) := by decide +kernel
private lemma counts3At342 : ∀ u : Fin 6, check3 (342 + u.val) := by decide +kernel
private lemma counts3At348 : ∀ u : Fin 6, check3 (348 + u.val) := by decide +kernel
private lemma counts3At354 : ∀ u : Fin 6, check3 (354 + u.val) := by decide +kernel
private lemma counts3At360 : ∀ u : Fin 6, check3 (360 + u.val) := by decide +kernel
private lemma counts3At366 : ∀ u : Fin 6, check3 (366 + u.val) := by decide +kernel
private lemma counts3At372 : ∀ u : Fin 6, check3 (372 + u.val) := by decide +kernel
private lemma counts3At378 : ∀ u : Fin 6, check3 (378 + u.val) := by decide +kernel
private lemma counts3At384 : ∀ u : Fin 6, check3 (384 + u.val) := by decide +kernel
private lemma counts3At390 : ∀ u : Fin 6, check3 (390 + u.val) := by decide +kernel
private lemma counts3At396 : ∀ u : Fin 6, check3 (396 + u.val) := by decide +kernel
private lemma counts3At402 : ∀ u : Fin 6, check3 (402 + u.val) := by decide +kernel
private lemma counts3At408 : ∀ u : Fin 6, check3 (408 + u.val) := by decide +kernel
private lemma counts3At414 : ∀ u : Fin 6, check3 (414 + u.val) := by decide +kernel
private lemma counts3At420 : ∀ u : Fin 6, check3 (420 + u.val) := by decide +kernel
private lemma counts3At426 : ∀ u : Fin 6, check3 (426 + u.val) := by decide +kernel
private lemma counts3At432 : ∀ u : Fin 6, check3 (432 + u.val) := by decide +kernel
private lemma counts3At438 : ∀ u : Fin 6, check3 (438 + u.val) := by decide +kernel
private lemma counts3At444 : ∀ u : Fin 6, check3 (444 + u.val) := by decide +kernel
private lemma counts3At450 : ∀ u : Fin 6, check3 (450 + u.val) := by decide +kernel
private lemma counts3At456 : ∀ u : Fin 6, check3 (456 + u.val) := by decide +kernel
private lemma counts3At462 : ∀ u : Fin 6, check3 (462 + u.val) := by decide +kernel
private lemma counts3At468 : ∀ u : Fin 6, check3 (468 + u.val) := by decide +kernel
private lemma counts3At474 : ∀ u : Fin 6, check3 (474 + u.val) := by decide +kernel
private lemma counts3At480 : ∀ u : Fin 6, check3 (480 + u.val) := by decide +kernel
private lemma counts3At486 : ∀ u : Fin 6, check3 (486 + u.val) := by decide +kernel
private lemma counts3At492 : ∀ u : Fin 6, check3 (492 + u.val) := by decide +kernel
private lemma counts3At498 : ∀ u : Fin 6, check3 (498 + u.val) := by decide +kernel
private lemma counts3At504 : ∀ u : Fin 6, check3 (504 + u.val) := by decide +kernel
private lemma counts3At510 : ∀ u : Fin 6, check3 (510 + u.val) := by decide +kernel
private lemma counts3At516 : ∀ u : Fin 6, check3 (516 + u.val) := by decide +kernel
private lemma counts3At522 : ∀ u : Fin 6, check3 (522 + u.val) := by decide +kernel
private lemma counts3At528 : ∀ u : Fin 6, check3 (528 + u.val) := by decide +kernel
private lemma counts3At534 : ∀ u : Fin 6, check3 (534 + u.val) := by decide +kernel
private lemma counts3At540 : ∀ u : Fin 6, check3 (540 + u.val) := by decide +kernel
private lemma counts3At546 : ∀ u : Fin 6, check3 (546 + u.val) := by decide +kernel
private lemma counts3At552 : ∀ u : Fin 6, check3 (552 + u.val) := by decide +kernel
private lemma counts3At558 : ∀ u : Fin 6, check3 (558 + u.val) := by decide +kernel
private lemma counts3At564 : ∀ u : Fin 6, check3 (564 + u.val) := by decide +kernel
private lemma counts3At570 : ∀ u : Fin 6, check3 (570 + u.val) := by decide +kernel
private lemma counts3At576 : ∀ u : Fin 6, check3 (576 + u.val) := by decide +kernel
private lemma counts3At582 : ∀ u : Fin 6, check3 (582 + u.val) := by decide +kernel
private lemma counts3At588 : ∀ u : Fin 6, check3 (588 + u.val) := by decide +kernel
private lemma counts3At594 : ∀ u : Fin 6, check3 (594 + u.val) := by decide +kernel
private lemma counts3At600 : ∀ u : Fin 6, check3 (600 + u.val) := by decide +kernel
private lemma counts3At606 : ∀ u : Fin 6, check3 (606 + u.val) := by decide +kernel
private lemma counts3At612 : ∀ u : Fin 6, check3 (612 + u.val) := by decide +kernel
private lemma counts3At618 : ∀ u : Fin 6, check3 (618 + u.val) := by decide +kernel
private lemma counts3At624 : ∀ u : Fin 1, check3 (624 + u.val) := by decide +kernel
private lemma counts3From0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 72) : check3 n := by
  by_cases h0 : n < 6
  · exact (show 0 + (n-0) = n by omega) ▸ counts3At0 ⟨n - 0, by omega⟩
  by_cases h6 : n < 12
  · exact (show 6 + (n-6) = n by omega) ▸ counts3At6 ⟨n - 6, by omega⟩
  by_cases h12 : n < 18
  · exact (show 12 + (n-12) = n by omega) ▸ counts3At12 ⟨n - 12, by omega⟩
  by_cases h18 : n < 24
  · exact (show 18 + (n-18) = n by omega) ▸ counts3At18 ⟨n - 18, by omega⟩
  by_cases h24 : n < 30
  · exact (show 24 + (n-24) = n by omega) ▸ counts3At24 ⟨n - 24, by omega⟩
  by_cases h30 : n < 36
  · exact (show 30 + (n-30) = n by omega) ▸ counts3At30 ⟨n - 30, by omega⟩
  by_cases h36 : n < 42
  · exact (show 36 + (n-36) = n by omega) ▸ counts3At36 ⟨n - 36, by omega⟩
  by_cases h42 : n < 48
  · exact (show 42 + (n-42) = n by omega) ▸ counts3At42 ⟨n - 42, by omega⟩
  by_cases h48 : n < 54
  · exact (show 48 + (n-48) = n by omega) ▸ counts3At48 ⟨n - 48, by omega⟩
  by_cases h54 : n < 60
  · exact (show 54 + (n-54) = n by omega) ▸ counts3At54 ⟨n - 54, by omega⟩
  by_cases h60 : n < 66
  · exact (show 60 + (n-60) = n by omega) ▸ counts3At60 ⟨n - 60, by omega⟩
  exact (show 66 + (n-66) = n by omega) ▸ counts3At66 ⟨n - 66, by omega⟩
private lemma counts3From72 (n : ℕ) (lo : 72 ≤ n) (hi : n < 144) : check3 n := by
  by_cases h72 : n < 78
  · exact (show 72 + (n-72) = n by omega) ▸ counts3At72 ⟨n - 72, by omega⟩
  by_cases h78 : n < 84
  · exact (show 78 + (n-78) = n by omega) ▸ counts3At78 ⟨n - 78, by omega⟩
  by_cases h84 : n < 90
  · exact (show 84 + (n-84) = n by omega) ▸ counts3At84 ⟨n - 84, by omega⟩
  by_cases h90 : n < 96
  · exact (show 90 + (n-90) = n by omega) ▸ counts3At90 ⟨n - 90, by omega⟩
  by_cases h96 : n < 102
  · exact (show 96 + (n-96) = n by omega) ▸ counts3At96 ⟨n - 96, by omega⟩
  by_cases h102 : n < 108
  · exact (show 102 + (n-102) = n by omega) ▸ counts3At102 ⟨n - 102, by omega⟩
  by_cases h108 : n < 114
  · exact (show 108 + (n-108) = n by omega) ▸ counts3At108 ⟨n - 108, by omega⟩
  by_cases h114 : n < 120
  · exact (show 114 + (n-114) = n by omega) ▸ counts3At114 ⟨n - 114, by omega⟩
  by_cases h120 : n < 126
  · exact (show 120 + (n-120) = n by omega) ▸ counts3At120 ⟨n - 120, by omega⟩
  by_cases h126 : n < 132
  · exact (show 126 + (n-126) = n by omega) ▸ counts3At126 ⟨n - 126, by omega⟩
  by_cases h132 : n < 138
  · exact (show 132 + (n-132) = n by omega) ▸ counts3At132 ⟨n - 132, by omega⟩
  exact (show 138 + (n-138) = n by omega) ▸ counts3At138 ⟨n - 138, by omega⟩
private lemma counts3From144 (n : ℕ) (lo : 144 ≤ n) (hi : n < 216) : check3 n := by
  by_cases h144 : n < 150
  · exact (show 144 + (n-144) = n by omega) ▸ counts3At144 ⟨n - 144, by omega⟩
  by_cases h150 : n < 156
  · exact (show 150 + (n-150) = n by omega) ▸ counts3At150 ⟨n - 150, by omega⟩
  by_cases h156 : n < 162
  · exact (show 156 + (n-156) = n by omega) ▸ counts3At156 ⟨n - 156, by omega⟩
  by_cases h162 : n < 168
  · exact (show 162 + (n-162) = n by omega) ▸ counts3At162 ⟨n - 162, by omega⟩
  by_cases h168 : n < 174
  · exact (show 168 + (n-168) = n by omega) ▸ counts3At168 ⟨n - 168, by omega⟩
  by_cases h174 : n < 180
  · exact (show 174 + (n-174) = n by omega) ▸ counts3At174 ⟨n - 174, by omega⟩
  by_cases h180 : n < 186
  · exact (show 180 + (n-180) = n by omega) ▸ counts3At180 ⟨n - 180, by omega⟩
  by_cases h186 : n < 192
  · exact (show 186 + (n-186) = n by omega) ▸ counts3At186 ⟨n - 186, by omega⟩
  by_cases h192 : n < 198
  · exact (show 192 + (n-192) = n by omega) ▸ counts3At192 ⟨n - 192, by omega⟩
  by_cases h198 : n < 204
  · exact (show 198 + (n-198) = n by omega) ▸ counts3At198 ⟨n - 198, by omega⟩
  by_cases h204 : n < 210
  · exact (show 204 + (n-204) = n by omega) ▸ counts3At204 ⟨n - 204, by omega⟩
  exact (show 210 + (n-210) = n by omega) ▸ counts3At210 ⟨n - 210, by omega⟩
private lemma counts3From216 (n : ℕ) (lo : 216 ≤ n) (hi : n < 288) : check3 n := by
  by_cases h216 : n < 222
  · exact (show 216 + (n-216) = n by omega) ▸ counts3At216 ⟨n - 216, by omega⟩
  by_cases h222 : n < 228
  · exact (show 222 + (n-222) = n by omega) ▸ counts3At222 ⟨n - 222, by omega⟩
  by_cases h228 : n < 234
  · exact (show 228 + (n-228) = n by omega) ▸ counts3At228 ⟨n - 228, by omega⟩
  by_cases h234 : n < 240
  · exact (show 234 + (n-234) = n by omega) ▸ counts3At234 ⟨n - 234, by omega⟩
  by_cases h240 : n < 246
  · exact (show 240 + (n-240) = n by omega) ▸ counts3At240 ⟨n - 240, by omega⟩
  by_cases h246 : n < 252
  · exact (show 246 + (n-246) = n by omega) ▸ counts3At246 ⟨n - 246, by omega⟩
  by_cases h252 : n < 258
  · exact (show 252 + (n-252) = n by omega) ▸ counts3At252 ⟨n - 252, by omega⟩
  by_cases h258 : n < 264
  · exact (show 258 + (n-258) = n by omega) ▸ counts3At258 ⟨n - 258, by omega⟩
  by_cases h264 : n < 270
  · exact (show 264 + (n-264) = n by omega) ▸ counts3At264 ⟨n - 264, by omega⟩
  by_cases h270 : n < 276
  · exact (show 270 + (n-270) = n by omega) ▸ counts3At270 ⟨n - 270, by omega⟩
  by_cases h276 : n < 282
  · exact (show 276 + (n-276) = n by omega) ▸ counts3At276 ⟨n - 276, by omega⟩
  exact (show 282 + (n-282) = n by omega) ▸ counts3At282 ⟨n - 282, by omega⟩
private lemma counts3From288 (n : ℕ) (lo : 288 ≤ n) (hi : n < 360) : check3 n := by
  by_cases h288 : n < 294
  · exact (show 288 + (n-288) = n by omega) ▸ counts3At288 ⟨n - 288, by omega⟩
  by_cases h294 : n < 300
  · exact (show 294 + (n-294) = n by omega) ▸ counts3At294 ⟨n - 294, by omega⟩
  by_cases h300 : n < 306
  · exact (show 300 + (n-300) = n by omega) ▸ counts3At300 ⟨n - 300, by omega⟩
  by_cases h306 : n < 312
  · exact (show 306 + (n-306) = n by omega) ▸ counts3At306 ⟨n - 306, by omega⟩
  by_cases h312 : n < 318
  · exact (show 312 + (n-312) = n by omega) ▸ counts3At312 ⟨n - 312, by omega⟩
  by_cases h318 : n < 324
  · exact (show 318 + (n-318) = n by omega) ▸ counts3At318 ⟨n - 318, by omega⟩
  by_cases h324 : n < 330
  · exact (show 324 + (n-324) = n by omega) ▸ counts3At324 ⟨n - 324, by omega⟩
  by_cases h330 : n < 336
  · exact (show 330 + (n-330) = n by omega) ▸ counts3At330 ⟨n - 330, by omega⟩
  by_cases h336 : n < 342
  · exact (show 336 + (n-336) = n by omega) ▸ counts3At336 ⟨n - 336, by omega⟩
  by_cases h342 : n < 348
  · exact (show 342 + (n-342) = n by omega) ▸ counts3At342 ⟨n - 342, by omega⟩
  by_cases h348 : n < 354
  · exact (show 348 + (n-348) = n by omega) ▸ counts3At348 ⟨n - 348, by omega⟩
  exact (show 354 + (n-354) = n by omega) ▸ counts3At354 ⟨n - 354, by omega⟩
private lemma counts3From360 (n : ℕ) (lo : 360 ≤ n) (hi : n < 432) : check3 n := by
  by_cases h360 : n < 366
  · exact (show 360 + (n-360) = n by omega) ▸ counts3At360 ⟨n - 360, by omega⟩
  by_cases h366 : n < 372
  · exact (show 366 + (n-366) = n by omega) ▸ counts3At366 ⟨n - 366, by omega⟩
  by_cases h372 : n < 378
  · exact (show 372 + (n-372) = n by omega) ▸ counts3At372 ⟨n - 372, by omega⟩
  by_cases h378 : n < 384
  · exact (show 378 + (n-378) = n by omega) ▸ counts3At378 ⟨n - 378, by omega⟩
  by_cases h384 : n < 390
  · exact (show 384 + (n-384) = n by omega) ▸ counts3At384 ⟨n - 384, by omega⟩
  by_cases h390 : n < 396
  · exact (show 390 + (n-390) = n by omega) ▸ counts3At390 ⟨n - 390, by omega⟩
  by_cases h396 : n < 402
  · exact (show 396 + (n-396) = n by omega) ▸ counts3At396 ⟨n - 396, by omega⟩
  by_cases h402 : n < 408
  · exact (show 402 + (n-402) = n by omega) ▸ counts3At402 ⟨n - 402, by omega⟩
  by_cases h408 : n < 414
  · exact (show 408 + (n-408) = n by omega) ▸ counts3At408 ⟨n - 408, by omega⟩
  by_cases h414 : n < 420
  · exact (show 414 + (n-414) = n by omega) ▸ counts3At414 ⟨n - 414, by omega⟩
  by_cases h420 : n < 426
  · exact (show 420 + (n-420) = n by omega) ▸ counts3At420 ⟨n - 420, by omega⟩
  exact (show 426 + (n-426) = n by omega) ▸ counts3At426 ⟨n - 426, by omega⟩
private lemma counts3From432 (n : ℕ) (lo : 432 ≤ n) (hi : n < 504) : check3 n := by
  by_cases h432 : n < 438
  · exact (show 432 + (n-432) = n by omega) ▸ counts3At432 ⟨n - 432, by omega⟩
  by_cases h438 : n < 444
  · exact (show 438 + (n-438) = n by omega) ▸ counts3At438 ⟨n - 438, by omega⟩
  by_cases h444 : n < 450
  · exact (show 444 + (n-444) = n by omega) ▸ counts3At444 ⟨n - 444, by omega⟩
  by_cases h450 : n < 456
  · exact (show 450 + (n-450) = n by omega) ▸ counts3At450 ⟨n - 450, by omega⟩
  by_cases h456 : n < 462
  · exact (show 456 + (n-456) = n by omega) ▸ counts3At456 ⟨n - 456, by omega⟩
  by_cases h462 : n < 468
  · exact (show 462 + (n-462) = n by omega) ▸ counts3At462 ⟨n - 462, by omega⟩
  by_cases h468 : n < 474
  · exact (show 468 + (n-468) = n by omega) ▸ counts3At468 ⟨n - 468, by omega⟩
  by_cases h474 : n < 480
  · exact (show 474 + (n-474) = n by omega) ▸ counts3At474 ⟨n - 474, by omega⟩
  by_cases h480 : n < 486
  · exact (show 480 + (n-480) = n by omega) ▸ counts3At480 ⟨n - 480, by omega⟩
  by_cases h486 : n < 492
  · exact (show 486 + (n-486) = n by omega) ▸ counts3At486 ⟨n - 486, by omega⟩
  by_cases h492 : n < 498
  · exact (show 492 + (n-492) = n by omega) ▸ counts3At492 ⟨n - 492, by omega⟩
  exact (show 498 + (n-498) = n by omega) ▸ counts3At498 ⟨n - 498, by omega⟩
private lemma counts3From504 (n : ℕ) (lo : 504 ≤ n) (hi : n < 576) : check3 n := by
  by_cases h504 : n < 510
  · exact (show 504 + (n-504) = n by omega) ▸ counts3At504 ⟨n - 504, by omega⟩
  by_cases h510 : n < 516
  · exact (show 510 + (n-510) = n by omega) ▸ counts3At510 ⟨n - 510, by omega⟩
  by_cases h516 : n < 522
  · exact (show 516 + (n-516) = n by omega) ▸ counts3At516 ⟨n - 516, by omega⟩
  by_cases h522 : n < 528
  · exact (show 522 + (n-522) = n by omega) ▸ counts3At522 ⟨n - 522, by omega⟩
  by_cases h528 : n < 534
  · exact (show 528 + (n-528) = n by omega) ▸ counts3At528 ⟨n - 528, by omega⟩
  by_cases h534 : n < 540
  · exact (show 534 + (n-534) = n by omega) ▸ counts3At534 ⟨n - 534, by omega⟩
  by_cases h540 : n < 546
  · exact (show 540 + (n-540) = n by omega) ▸ counts3At540 ⟨n - 540, by omega⟩
  by_cases h546 : n < 552
  · exact (show 546 + (n-546) = n by omega) ▸ counts3At546 ⟨n - 546, by omega⟩
  by_cases h552 : n < 558
  · exact (show 552 + (n-552) = n by omega) ▸ counts3At552 ⟨n - 552, by omega⟩
  by_cases h558 : n < 564
  · exact (show 558 + (n-558) = n by omega) ▸ counts3At558 ⟨n - 558, by omega⟩
  by_cases h564 : n < 570
  · exact (show 564 + (n-564) = n by omega) ▸ counts3At564 ⟨n - 564, by omega⟩
  exact (show 570 + (n-570) = n by omega) ▸ counts3At570 ⟨n - 570, by omega⟩
private lemma counts3From576 (n : ℕ) (lo : 576 ≤ n) (hi : n < 625) : check3 n := by
  by_cases h576 : n < 582
  · exact (show 576 + (n-576) = n by omega) ▸ counts3At576 ⟨n - 576, by omega⟩
  by_cases h582 : n < 588
  · exact (show 582 + (n-582) = n by omega) ▸ counts3At582 ⟨n - 582, by omega⟩
  by_cases h588 : n < 594
  · exact (show 588 + (n-588) = n by omega) ▸ counts3At588 ⟨n - 588, by omega⟩
  by_cases h594 : n < 600
  · exact (show 594 + (n-594) = n by omega) ▸ counts3At594 ⟨n - 594, by omega⟩
  by_cases h600 : n < 606
  · exact (show 600 + (n-600) = n by omega) ▸ counts3At600 ⟨n - 600, by omega⟩
  by_cases h606 : n < 612
  · exact (show 606 + (n-606) = n by omega) ▸ counts3At606 ⟨n - 606, by omega⟩
  by_cases h612 : n < 618
  · exact (show 612 + (n-612) = n by omega) ▸ counts3At612 ⟨n - 612, by omega⟩
  by_cases h618 : n < 624
  · exact (show 618 + (n-618) = n by omega) ▸ counts3At618 ⟨n - 618, by omega⟩
  exact (show 624 + (n-624) = n by omega) ▸ counts3At624 ⟨n - 624, by omega⟩
private lemma counts3 (n : ℕ) (lo : 0 ≤ n) (hi : n < 625) : check3 n := by
  by_cases h0 : n < 72
  · exact counts3From0 n (by omega) (by omega)
  by_cases h72 : n < 144
  · exact counts3From72 n (by omega) (by omega)
  by_cases h144 : n < 216
  · exact counts3From144 n (by omega) (by omega)
  by_cases h216 : n < 288
  · exact counts3From216 n (by omega) (by omega)
  by_cases h288 : n < 360
  · exact counts3From288 n (by omega) (by omega)
  by_cases h360 : n < 432
  · exact counts3From360 n (by omega) (by omega)
  by_cases h432 : n < 504
  · exact counts3From432 n (by omega) (by omega)
  by_cases h504 : n < 576
  · exact counts3From504 n (by omega) (by omega)
  exact counts3From576 n (by omega) (by omega)
private abbrev check4 := atIndex 4
private lemma counts4At0 : ∀ u : Fin 6, check4 (0 + u.val) := by decide +kernel
private lemma counts4At6 : ∀ u : Fin 1, check4 (6 + u.val) := by decide +kernel
private lemma counts4 (n : ℕ) (lo : 0 ≤ n) (hi : n < 7) : check4 n := by
  by_cases h0 : n < 6
  · exact (show 0 + (n-0) = n by omega) ▸ counts4At0 ⟨n - 0, by omega⟩
  exact (show 6 + (n-6) = n by omega) ▸ counts4At6 ⟨n - 6, by omega⟩
private abbrev check5 := atIndex 5
private lemma counts5At0 : ∀ u : Fin 6, check5 (0 + u.val) := by decide +kernel
private lemma counts5At6 : ∀ u : Fin 6, check5 (6 + u.val) := by decide +kernel
private lemma counts5At12 : ∀ u : Fin 6, check5 (12 + u.val) := by decide +kernel
private lemma counts5At18 : ∀ u : Fin 6, check5 (18 + u.val) := by decide +kernel
private lemma counts5At24 : ∀ u : Fin 6, check5 (24 + u.val) := by decide +kernel
private lemma counts5At30 : ∀ u : Fin 6, check5 (30 + u.val) := by decide +kernel
private lemma counts5At36 : ∀ u : Fin 6, check5 (36 + u.val) := by decide +kernel
private lemma counts5At42 : ∀ u : Fin 6, check5 (42 + u.val) := by decide +kernel
private lemma counts5At48 : ∀ u : Fin 1, check5 (48 + u.val) := by decide +kernel
private lemma counts5 (n : ℕ) (lo : 0 ≤ n) (hi : n < 49) : check5 n := by
  by_cases h0 : n < 6
  · exact (show 0 + (n-0) = n by omega) ▸ counts5At0 ⟨n - 0, by omega⟩
  by_cases h6 : n < 12
  · exact (show 6 + (n-6) = n by omega) ▸ counts5At6 ⟨n - 6, by omega⟩
  by_cases h12 : n < 18
  · exact (show 12 + (n-12) = n by omega) ▸ counts5At12 ⟨n - 12, by omega⟩
  by_cases h18 : n < 24
  · exact (show 18 + (n-18) = n by omega) ▸ counts5At18 ⟨n - 18, by omega⟩
  by_cases h24 : n < 30
  · exact (show 24 + (n-24) = n by omega) ▸ counts5At24 ⟨n - 24, by omega⟩
  by_cases h30 : n < 36
  · exact (show 30 + (n-30) = n by omega) ▸ counts5At30 ⟨n - 30, by omega⟩
  by_cases h36 : n < 42
  · exact (show 36 + (n-36) = n by omega) ▸ counts5At36 ⟨n - 36, by omega⟩
  by_cases h42 : n < 48
  · exact (show 42 + (n-42) = n by omega) ▸ counts5At42 ⟨n - 42, by omega⟩
  exact (show 48 + (n-48) = n by omega) ▸ counts5At48 ⟨n - 48, by omega⟩
private abbrev check6 := atIndex 6
private lemma counts6At0 : ∀ u : Fin 6, check6 (0 + u.val) := by decide +kernel
private lemma counts6At6 : ∀ u : Fin 5, check6 (6 + u.val) := by decide +kernel
private lemma counts6 (n : ℕ) (lo : 0 ≤ n) (hi : n < 11) : check6 n := by
  by_cases h0 : n < 6
  · exact (show 0 + (n-0) = n by omega) ▸ counts6At0 ⟨n - 0, by omega⟩
  exact (show 6 + (n-6) = n by omega) ▸ counts6At6 ⟨n - 6, by omega⟩
private abbrev check7 := atIndex 7
private lemma counts7At0 : ∀ u : Fin 6, check7 (0 + u.val) := by decide +kernel
private lemma counts7At6 : ∀ u : Fin 6, check7 (6 + u.val) := by decide +kernel
private lemma counts7At12 : ∀ u : Fin 6, check7 (12 + u.val) := by decide +kernel
private lemma counts7At18 : ∀ u : Fin 6, check7 (18 + u.val) := by decide +kernel
private lemma counts7At24 : ∀ u : Fin 6, check7 (24 + u.val) := by decide +kernel
private lemma counts7At30 : ∀ u : Fin 6, check7 (30 + u.val) := by decide +kernel
private lemma counts7At36 : ∀ u : Fin 6, check7 (36 + u.val) := by decide +kernel
private lemma counts7At42 : ∀ u : Fin 6, check7 (42 + u.val) := by decide +kernel
private lemma counts7At48 : ∀ u : Fin 6, check7 (48 + u.val) := by decide +kernel
private lemma counts7At54 : ∀ u : Fin 6, check7 (54 + u.val) := by decide +kernel
private lemma counts7At60 : ∀ u : Fin 6, check7 (60 + u.val) := by decide +kernel
private lemma counts7At66 : ∀ u : Fin 6, check7 (66 + u.val) := by decide +kernel
private lemma counts7At72 : ∀ u : Fin 6, check7 (72 + u.val) := by decide +kernel
private lemma counts7At78 : ∀ u : Fin 6, check7 (78 + u.val) := by decide +kernel
private lemma counts7At84 : ∀ u : Fin 6, check7 (84 + u.val) := by decide +kernel
private lemma counts7At90 : ∀ u : Fin 6, check7 (90 + u.val) := by decide +kernel
private lemma counts7At96 : ∀ u : Fin 6, check7 (96 + u.val) := by decide +kernel
private lemma counts7At102 : ∀ u : Fin 6, check7 (102 + u.val) := by decide +kernel
private lemma counts7At108 : ∀ u : Fin 6, check7 (108 + u.val) := by decide +kernel
private lemma counts7At114 : ∀ u : Fin 6, check7 (114 + u.val) := by decide +kernel
private lemma counts7At120 : ∀ u : Fin 1, check7 (120 + u.val) := by decide +kernel
private lemma counts7From0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 72) : check7 n := by
  by_cases h0 : n < 6
  · exact (show 0 + (n-0) = n by omega) ▸ counts7At0 ⟨n - 0, by omega⟩
  by_cases h6 : n < 12
  · exact (show 6 + (n-6) = n by omega) ▸ counts7At6 ⟨n - 6, by omega⟩
  by_cases h12 : n < 18
  · exact (show 12 + (n-12) = n by omega) ▸ counts7At12 ⟨n - 12, by omega⟩
  by_cases h18 : n < 24
  · exact (show 18 + (n-18) = n by omega) ▸ counts7At18 ⟨n - 18, by omega⟩
  by_cases h24 : n < 30
  · exact (show 24 + (n-24) = n by omega) ▸ counts7At24 ⟨n - 24, by omega⟩
  by_cases h30 : n < 36
  · exact (show 30 + (n-30) = n by omega) ▸ counts7At30 ⟨n - 30, by omega⟩
  by_cases h36 : n < 42
  · exact (show 36 + (n-36) = n by omega) ▸ counts7At36 ⟨n - 36, by omega⟩
  by_cases h42 : n < 48
  · exact (show 42 + (n-42) = n by omega) ▸ counts7At42 ⟨n - 42, by omega⟩
  by_cases h48 : n < 54
  · exact (show 48 + (n-48) = n by omega) ▸ counts7At48 ⟨n - 48, by omega⟩
  by_cases h54 : n < 60
  · exact (show 54 + (n-54) = n by omega) ▸ counts7At54 ⟨n - 54, by omega⟩
  by_cases h60 : n < 66
  · exact (show 60 + (n-60) = n by omega) ▸ counts7At60 ⟨n - 60, by omega⟩
  exact (show 66 + (n-66) = n by omega) ▸ counts7At66 ⟨n - 66, by omega⟩
private lemma counts7From72 (n : ℕ) (lo : 72 ≤ n) (hi : n < 121) : check7 n := by
  by_cases h72 : n < 78
  · exact (show 72 + (n-72) = n by omega) ▸ counts7At72 ⟨n - 72, by omega⟩
  by_cases h78 : n < 84
  · exact (show 78 + (n-78) = n by omega) ▸ counts7At78 ⟨n - 78, by omega⟩
  by_cases h84 : n < 90
  · exact (show 84 + (n-84) = n by omega) ▸ counts7At84 ⟨n - 84, by omega⟩
  by_cases h90 : n < 96
  · exact (show 90 + (n-90) = n by omega) ▸ counts7At90 ⟨n - 90, by omega⟩
  by_cases h96 : n < 102
  · exact (show 96 + (n-96) = n by omega) ▸ counts7At96 ⟨n - 96, by omega⟩
  by_cases h102 : n < 108
  · exact (show 102 + (n-102) = n by omega) ▸ counts7At102 ⟨n - 102, by omega⟩
  by_cases h108 : n < 114
  · exact (show 108 + (n-108) = n by omega) ▸ counts7At108 ⟨n - 108, by omega⟩
  by_cases h114 : n < 120
  · exact (show 114 + (n-114) = n by omega) ▸ counts7At114 ⟨n - 114, by omega⟩
  exact (show 120 + (n-120) = n by omega) ▸ counts7At120 ⟨n - 120, by omega⟩
private lemma counts7 (n : ℕ) (lo : 0 ≤ n) (hi : n < 121) : check7 n := by
  by_cases h0 : n < 72
  · exact counts7From0 n (by omega) (by omega)
  exact counts7From72 n (by omega) (by omega)
private lemma count (k : K) (b : Bool) (x : Fin (m k)) : cnt k b x=tab k b x.val := by
  have step : atIndex k x.val := by
    fin_cases k
    · exact counts0 _ (by omega) x.isLt
    · exact counts1 _ (by omega) x.isLt
    · exact counts2 _ (by omega) x.isLt
    · exact counts3 _ (by omega) x.isLt
    · exact counts4 _ (by omega) x.isLt
    · exact counts5 _ (by omega) x.isLt
    · exact counts6 _ (by omega) x.isLt
    · exact counts7 _ (by omega) x.isLt
  have val : Fin.ofNat (m k) x.val=x := by simp
  have h := step b; change cnt k b (Fin.ofNat (m k) x.val)=_ at h; rwa [val] at h
private lemma num (k : K) (b : Bool) : Nat.card {z : A k // choose k b z}=
    if b then bc k else kc k := by
  classical
  let ok (w : Fin (m k) × Fin (m k)) := yes k b w.1 w.2=true
  let e : {z : A k // choose k b z} ≃ {w // ok w} := (coord k).subtypeEquiv (by
    intro z; simpa [ok] using (coords k b ((coord k z).1) ((coord k z).2)).symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,
    Fintype.sum_prod_type]; change (∑ i, cnt k b i)=_
  simp_rw [count]; exact (by decide +kernel : ∀ (k : K) (b : Bool),
    (∑ x : Fin (m k), tab k b x.val)=if b then bc k else kc k) k b
private lemma all (k : K) : Nat.card {z : A k // normOne k z}=kc k ∧
    Nat.card {z : A k // cob k z}=bc k := by
  have hc : cob k = fun z => normOne k z ∧ allowed k z := by
    funext z; exact propext (criterion k z)
  constructor
  · simpa [choose] using num k false
  · rw [hc]; simpa [choose] using num k true
end SteinGolden
open SteinGolden

/-- **A ramified norm-one obstruction in golden integer quotients.**
In the residue ring of $\mathbb Z[\omega]$, $\omega^2=\omega+1$, conjugation sends
$\omega$ to $1-\omega$. At moduli $5,25,125,625$ the numbers of norm-one units are
$10,50,250,1250$; exactly half have the form $\sigma(u)/u$, distinguished by
$x+3y=1$ modulo five for $x+y\omega$. The other class contains $-1$. At $7,49,11,121$
every norm-one unit is of this form, and the counts are $8,56,10,110$.

Source: William Stein, *Algebraic Number Theory, a Computational Approach*,
[Ch. 20, Exercise 42, p. 208](https://wstein.org/books/ant/ant.pdf#page=208).
The global conjugation question is posed as an exercise in Stein. The finite residue
counts and the ramified coboundary criterion are derived here. -/
public theorem a_ramified_norm_one_obstruction_in_golden_integer_quotients :
    (∀ k : K, Nat.card {z : A k // normOne k z}=kc k ∧
      Nat.card {z : A k // cob k z}=bc k) ∧
    (∀ (k : K) (z : A k), cob k z ↔ normOne k z ∧ allowed k z) ∧
    (∀ (k : K) (z : A k), normOne k z → IsUnit z) := by
  refine ⟨all,criterion,?_⟩; intro k z h; rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  change z.norm=1 at h; rw [h]; exact isUnit_one
end MetaMathlibExt
