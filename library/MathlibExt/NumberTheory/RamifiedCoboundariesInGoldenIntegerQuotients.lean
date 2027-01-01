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
/-- `HoldsOn P a b` says that the predicate `P` holds at every natural number `n` with
`a ≤ n` and `n < b`. -/
private def HoldsOn (P : ℕ → Prop) (a b : ℕ) : Prop := ∀ n : ℕ, a ≤ n → n < b → P n
/-- If `P` holds on `[a, b)` and on `[b, c)`, then `P` holds on `[a, c)`. -/
private lemma HoldsOn.append {P : ℕ → Prop} {a b c : ℕ} (h : HoldsOn P a b)
    (h' : HoldsOn P b c) : HoldsOn P a c := fun n lo hi =>
  (lt_or_ge n b).elim (h n lo) (h' n · hi)
/-- If `P (a + u)` holds for every `u : Fin l`, then `P` holds on `[a, a + l)`. -/
private lemma HoldsOn.block {P : ℕ → Prop} {a l : ℕ} (h : ∀ u : Fin l, P (a + u.val)) :
    HoldsOn P a (a + l) := fun n lo hi =>
  Nat.add_sub_of_le lo ▸ h ⟨n - a, by omega⟩
/-- If `P` holds on `[a, b)` and `P (b + u)` holds for every `u : Fin l`, then `P` holds
on `[a, b + l)`. -/
private lemma HoldsOn.extend {P : ℕ → Prop} {a b l : ℕ} (h : HoldsOn P a b)
    (h' : ∀ u : Fin l, P (b + u.val)) : HoldsOn P a (b + l) := h.append (.block h')
private abbrev check0 := atIndex 0
private lemma counts0At0 : ∀ u : Fin 5, check0 (0 + u.val) := by decide +kernel
private lemma counts0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 5) : check0 n :=
  HoldsOn.block counts0At0 n lo hi
private abbrev check1 := atIndex 1
private lemma counts1At0 : ∀ u : Fin 6, check1 (0 + u.val) := by decide +kernel
private lemma counts1At6 : ∀ u : Fin 6, check1 (6 + u.val) := by decide +kernel
private lemma counts1At12 : ∀ u : Fin 6, check1 (12 + u.val) := by decide +kernel
private lemma counts1At18 : ∀ u : Fin 6, check1 (18 + u.val) := by decide +kernel
private lemma counts1At24 : ∀ u : Fin 1, check1 (24 + u.val) := by decide +kernel
private lemma counts1 (n : ℕ) (lo : 0 ≤ n) (hi : n < 25) : check1 n :=
  (HoldsOn.block counts1At0 |>.extend counts1At6 |>.extend counts1At12 |>.extend counts1At18
    |>.extend counts1At24) n lo hi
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
private lemma counts2From0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 72) : check2 n :=
  (HoldsOn.block counts2At0 |>.extend counts2At6 |>.extend counts2At12 |>.extend counts2At18
    |>.extend counts2At24 |>.extend counts2At30 |>.extend counts2At36 |>.extend counts2At42
    |>.extend counts2At48 |>.extend counts2At54 |>.extend counts2At60 |>.extend counts2At66) n lo hi
private lemma counts2From72 (n : ℕ) (lo : 72 ≤ n) (hi : n < 125) : check2 n :=
  (HoldsOn.block counts2At72 |>.extend counts2At78 |>.extend counts2At84 |>.extend counts2At90
    |>.extend counts2At96 |>.extend counts2At102 |>.extend counts2At108 |>.extend counts2At114
    |>.extend counts2At120) n lo hi
private lemma counts2 (n : ℕ) (lo : 0 ≤ n) (hi : n < 125) : check2 n :=
  HoldsOn.append counts2From0 counts2From72 n lo hi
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
private lemma counts3From0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 72) : check3 n :=
  (HoldsOn.block counts3At0 |>.extend counts3At6 |>.extend counts3At12 |>.extend counts3At18
    |>.extend counts3At24 |>.extend counts3At30 |>.extend counts3At36 |>.extend counts3At42
    |>.extend counts3At48 |>.extend counts3At54 |>.extend counts3At60 |>.extend counts3At66) n lo hi
private lemma counts3From72 (n : ℕ) (lo : 72 ≤ n) (hi : n < 144) : check3 n :=
  (HoldsOn.block counts3At72 |>.extend counts3At78 |>.extend counts3At84 |>.extend counts3At90
    |>.extend counts3At96 |>.extend counts3At102 |>.extend counts3At108 |>.extend counts3At114
    |>.extend counts3At120 |>.extend counts3At126 |>.extend counts3At132
    |>.extend counts3At138) n lo hi
private lemma counts3From144 (n : ℕ) (lo : 144 ≤ n) (hi : n < 216) : check3 n :=
  (HoldsOn.block counts3At144 |>.extend counts3At150 |>.extend counts3At156 |>.extend counts3At162
    |>.extend counts3At168 |>.extend counts3At174 |>.extend counts3At180 |>.extend counts3At186
    |>.extend counts3At192 |>.extend counts3At198 |>.extend counts3At204
    |>.extend counts3At210) n lo hi
private lemma counts3From216 (n : ℕ) (lo : 216 ≤ n) (hi : n < 288) : check3 n :=
  (HoldsOn.block counts3At216 |>.extend counts3At222 |>.extend counts3At228 |>.extend counts3At234
    |>.extend counts3At240 |>.extend counts3At246 |>.extend counts3At252 |>.extend counts3At258
    |>.extend counts3At264 |>.extend counts3At270 |>.extend counts3At276
    |>.extend counts3At282) n lo hi
private lemma counts3From288 (n : ℕ) (lo : 288 ≤ n) (hi : n < 360) : check3 n :=
  (HoldsOn.block counts3At288 |>.extend counts3At294 |>.extend counts3At300 |>.extend counts3At306
    |>.extend counts3At312 |>.extend counts3At318 |>.extend counts3At324 |>.extend counts3At330
    |>.extend counts3At336 |>.extend counts3At342 |>.extend counts3At348
    |>.extend counts3At354) n lo hi
private lemma counts3From360 (n : ℕ) (lo : 360 ≤ n) (hi : n < 432) : check3 n :=
  (HoldsOn.block counts3At360 |>.extend counts3At366 |>.extend counts3At372 |>.extend counts3At378
    |>.extend counts3At384 |>.extend counts3At390 |>.extend counts3At396 |>.extend counts3At402
    |>.extend counts3At408 |>.extend counts3At414 |>.extend counts3At420
    |>.extend counts3At426) n lo hi
private lemma counts3From432 (n : ℕ) (lo : 432 ≤ n) (hi : n < 504) : check3 n :=
  (HoldsOn.block counts3At432 |>.extend counts3At438 |>.extend counts3At444 |>.extend counts3At450
    |>.extend counts3At456 |>.extend counts3At462 |>.extend counts3At468 |>.extend counts3At474
    |>.extend counts3At480 |>.extend counts3At486 |>.extend counts3At492
    |>.extend counts3At498) n lo hi
private lemma counts3From504 (n : ℕ) (lo : 504 ≤ n) (hi : n < 576) : check3 n :=
  (HoldsOn.block counts3At504 |>.extend counts3At510 |>.extend counts3At516 |>.extend counts3At522
    |>.extend counts3At528 |>.extend counts3At534 |>.extend counts3At540 |>.extend counts3At546
    |>.extend counts3At552 |>.extend counts3At558 |>.extend counts3At564
    |>.extend counts3At570) n lo hi
private lemma counts3From576 (n : ℕ) (lo : 576 ≤ n) (hi : n < 625) : check3 n :=
  (HoldsOn.block counts3At576 |>.extend counts3At582 |>.extend counts3At588 |>.extend counts3At594
    |>.extend counts3At600 |>.extend counts3At606 |>.extend counts3At612 |>.extend counts3At618
    |>.extend counts3At624) n lo hi
private lemma counts3 (n : ℕ) (lo : 0 ≤ n) (hi : n < 625) : check3 n :=
  (HoldsOn.append counts3From0 counts3From72 |>.append counts3From144 |>.append counts3From216
    |>.append counts3From288 |>.append counts3From360 |>.append counts3From432
    |>.append counts3From504 |>.append counts3From576) n lo hi
private abbrev check4 := atIndex 4
private lemma counts4At0 : ∀ u : Fin 6, check4 (0 + u.val) := by decide +kernel
private lemma counts4At6 : ∀ u : Fin 1, check4 (6 + u.val) := by decide +kernel
private lemma counts4 (n : ℕ) (lo : 0 ≤ n) (hi : n < 7) : check4 n :=
  (HoldsOn.block counts4At0 |>.extend counts4At6) n lo hi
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
private lemma counts5 (n : ℕ) (lo : 0 ≤ n) (hi : n < 49) : check5 n :=
  (HoldsOn.block counts5At0 |>.extend counts5At6 |>.extend counts5At12 |>.extend counts5At18
    |>.extend counts5At24 |>.extend counts5At30 |>.extend counts5At36 |>.extend counts5At42
    |>.extend counts5At48) n lo hi
private abbrev check6 := atIndex 6
private lemma counts6At0 : ∀ u : Fin 6, check6 (0 + u.val) := by decide +kernel
private lemma counts6At6 : ∀ u : Fin 5, check6 (6 + u.val) := by decide +kernel
private lemma counts6 (n : ℕ) (lo : 0 ≤ n) (hi : n < 11) : check6 n :=
  (HoldsOn.block counts6At0 |>.extend counts6At6) n lo hi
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
private lemma counts7From0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 72) : check7 n :=
  (HoldsOn.block counts7At0 |>.extend counts7At6 |>.extend counts7At12 |>.extend counts7At18
    |>.extend counts7At24 |>.extend counts7At30 |>.extend counts7At36 |>.extend counts7At42
    |>.extend counts7At48 |>.extend counts7At54 |>.extend counts7At60 |>.extend counts7At66) n lo hi
private lemma counts7From72 (n : ℕ) (lo : 72 ≤ n) (hi : n < 121) : check7 n :=
  (HoldsOn.block counts7At72 |>.extend counts7At78 |>.extend counts7At84 |>.extend counts7At90
    |>.extend counts7At96 |>.extend counts7At102 |>.extend counts7At108 |>.extend counts7At114
    |>.extend counts7At120) n lo hi
private lemma counts7 (n : ℕ) (lo : 0 ≤ n) (hi : n < 121) : check7 n :=
  HoldsOn.append counts7From0 counts7From72 n lo hi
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
