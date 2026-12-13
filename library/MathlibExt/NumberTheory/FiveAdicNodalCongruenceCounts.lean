/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FiveAdicNode
/-- The affine Weierstrass equation and the equation after dividing out the singular residue. -/
@[expose] public def F {A : Type*} [CommRing A] (x y : A) := y^2-x^3-2*x+28
/-- The equation in the coordinates x=1+5a and y=5b. -/
@[expose] public def G {A : Type*} [CommRing A] (a b : A) := b^2+1-a-3*a^2-5*a^3
private lemma blow {A : Type*} [CommRing A] (a b : A) : F (1+5*a) (5*b)=25*G a b := by
  unfold F G; ring
private lemma charTest (K : Type*) [Field K] [CharP K 5] [Fintype K]
    {r : ℕ} (q : Fintype.card K = 5 ^ r) :
    IsSquare (3:K) ↔ Even r := by
  have p : (5:K)=0 := CharP.cast_eq_zero K 5
  have nz : (3:K)≠0 := fun h => one_ne_zero (α:=K) (by linear_combination 2*h-p)
  rw [FiniteField.isSquare_iff (by rw [ringChar.eq K 5]; decide) nz,q]
  have power (n : ℕ) : (3:K)^(5^n/2)=(-1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have mod2 : 5^n%2=1 := by rw [Nat.pow_mod]; simp
      have e : 5^(n+1)/2=5^n/2+2*5^n := by rw [pow_succ]; omega
      rw [e,pow_add,pow_mul,show (3:K)^2= -1 by linear_combination 2*p,ih,pow_succ,
        (Nat.odd_iff.mpr mod2).neg_one_pow]
  rw [power]; rcases Nat.even_or_odd r with h|h
  · simp [h,h.neg_one_pow]
  · have ne : (-1:K)≠1 := by intro h; exact one_ne_zero (α:=K) (by linear_combination p+2*h)
    simp [h.neg_one_pow,ne,Nat.not_even_iff_odd.mpr h]
private abbrev Sol {R : Type*} [CommRing R] (f : R → R → R) := {v : R × R // f v.1 v.2=0}
private def regular {K : Type*} [Field K] (v : K × K) := F v.1 v.2=0 ∧ v≠(1,0)
private lemma special {K : Type*} [Field K] [CharP K 5] (x y : K) :
    F x y=0 ↔ y^2=(x-1)^2*(x+2) := by
  have p : (5:K)=0 := CharP.cast_eq_zero K 5; unfold F; constructor <;> intro h
  · linear_combination h+(x-6)*p
  · linear_combination h-(x-6)*p
private def regularEquiv {K : Type*} [Field K] [CharP K 5] :
    {v : K × K // regular v} ≃ {t : K // t^2≠3} where
  toFun v := by
    obtain ⟨⟨x,y⟩,e,n⟩ := v; have h := (special x y).mp e
    have nx : x-1≠0 := by intro t; obtain rfl := sub_eq_zero.mp t; apply n; simp_all
    refine ⟨y/(x-1),?_⟩; rw [div_pow,h,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ nx)]
    intro t; exact nx (by linear_combination t)
  invFun t := ⟨(t.val^2-2,t.val*(t.val^2-3)),(special ..).mpr (by dsimp only; ring),
    fun e => t.prop (by linear_combination (Prod.mk.inj e).1)⟩
  left_inv v := by
    obtain ⟨⟨x,y⟩,e,n⟩ := v; have h := (special x y).mp e
    have nx : x-1≠0 := by intro t; obtain rfl := sub_eq_zero.mp t; apply n; simp_all
    apply Subtype.ext; apply Prod.ext
    · change (y/(x-1))^2-2=x; field_simp; linear_combination h
    · change y/(x-1)*((y/(x-1))^2-3)=y; field_simp; linear_combination y*h
  right_inv t := by apply Subtype.ext; change t.val*(t.val^2-3)/(t.val^2-2-1)=t.val
                    have nz : t.val^2-2-1≠0 := by intro e; apply t.prop; linear_combination e
                    field_simp; ring
private lemma regularCount {K : Type*} [Field K] [Fintype K] [CharP K 5] (r : ℕ)
    (size : Fintype.card K = 5 ^ r) :
    (Nat.card {v : K × K // regular v}:ℤ)=(Fintype.card K:ℤ)-1-(-1)^r := by
  classical
  have p : (5:K)=0 := CharP.cast_eq_zero K 5
  have nz : (3:K)≠0 := fun h => one_ne_zero (α:=K) (by linear_combination 2*h-p)
  have ck := quadraticChar_card_sqrts (F:=K) (by rw [ringChar.eq K 5]; decide) (3:K)
  rw [Nat.card_congr regularEquiv,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
    Nat.cast_sub (Fintype.card_subtype_le _)]
  rw [Fintype.card_subtype]; simp only [Set.toFinset_ofPred] at ck
  have val : quadraticChar K (3:K)=(-1:ℤ)^r := by
    rcases Nat.even_or_odd r with h|h
    · rw [h.neg_one_pow]; exact (quadraticChar_one_iff_isSquare nz).mpr ((charTest K size).mpr h)
    · rw [h.neg_one_pow]
      exact quadraticChar_neg_one_iff_not_isSquare.mpr
        ((charTest K size).not.mpr (Nat.not_even_iff_odd.mpr h))
  rw [val] at ck; omega
private lemma conicCount {K : Type*} [Field K] [Fintype K] [CharP K 5] (r : ℕ)
    (size : Fintype.card K = 5 ^ r) :
    (Nat.card (Sol (G (A:=K))):ℤ)=(Fintype.card K:ℤ)-(-1)^r := by
  classical
  have p : (5:K)=0 := CharP.cast_eq_zero K 5
  have same (a b : K) : G a b=0 ↔ b^2=3*a^2+a-1 := by
    unfold G; rw [p,zero_mul,sub_zero]
    constructor <;> intro h <;> linear_combination h
  let N := Fintype.card K; let χ := quadraticChar K
  have odd : ringChar K≠2 := by rw [ringChar.eq K 5]; decide
  have conic : (Nat.card (Sol (G (A:=K))):ℤ)=∑ a : K, (χ (3*a^2+a-1)+1) := by
    have h := Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun a b : K => G a b=0))
    rw [h,Nat.card_sigma,Nat.cast_sum]; apply Finset.sum_congr rfl; intro a _
    rw [Nat.card_congr (Equiv.subtypeEquivRight (same a))]; change (Nat.card ↥{b : K | b^2=_}:ℤ)=_
    rw [Nat.card_eq_fintype_card,←Set.toFinset_card,quadraticChar_card_sqrts odd]
  have n3 : (3:K)≠0 := fun h => one_ne_zero (α:=K) (by linear_combination 2*h-p)
  have n2 : (2:K)≠0 := fun h => one_ne_zero (α:=K) (by linear_combination p-2*h)
  have diff : ∑ x : K,χ (x^2+2)= -1 := by
    let A := {w : K × K // w.2^2=w.1^2+2}
    let e : A ≃ Kˣ :=
      { toFun := fun w => Units.mk0 (w.val.2-w.val.1) (by
          intro h; have y := w.prop; rw [sub_eq_zero.mp h] at y
          exact n2 (by linear_combination -y))
        invFun := fun z => ⟨((2/(z:K)-z)/2,(2/(z:K)+z)/2),by dsimp only; field_simp; ring⟩
        left_inv := by
          rintro ⟨⟨x,y⟩,h⟩
          have ny : y-x≠0 := by
            intro z; rw [sub_eq_zero.mp z] at h; exact n2 (by linear_combination -h)
          have yy : 2/(y-x)=y+x := (div_eq_iff ny).mpr (by linear_combination -h)
          apply Subtype.ext; apply Prod.ext
          · change (2/(y-x)-(y-x))/2=x; rw [yy]; field_simp; ring
          · change (2/(y-x)+(y-x))/2=y; rw [yy]; field_simp; ring
        right_inv := fun z => by
          apply Units.ext; change ((2/(z:K)+z)/2)-((2/(z:K)-z)/2)=_
          ring_nf; field_simp }
    have co := Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun a b : K => b^2=a^2+2))
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_units,Nat.card_sigma] at co
    have cast := congrArg (Nat.cast : ℕ → ℤ) co
    rw [Nat.cast_sub Fintype.card_pos,Nat.cast_sum] at cast
    have term (x : K) : (Nat.card {b : K // b^2=x^2+2}:ℤ)=χ (x^2+2)+1 := by
      change (Nat.card ↥{b : K | b^2=x^2+2}:ℤ)=_
      rw [Nat.card_eq_fintype_card,←Set.toFinset_card,quadraticChar_card_sqrts odd]
    simp_rw [term] at cast; rw [Finset.sum_add_distrib] at cast
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_one] at cast
    linarith
  have form (a : K) : 3*a^2+a-1=3*((a+1)^2+2) := by linear_combination -(a+2)*p
  have tr : ∑ a : K,χ ((a+1)^2+2)= -1 :=
    (Equiv.sum_comp (Equiv.addRight (1:K)) (fun x : K => χ (x^2+2))).trans diff
  simp_rw [form,map_mul] at conic; rw [Finset.sum_add_distrib,←Finset.mul_sum,tr] at conic
  have val : χ 3=(-1:ℤ)^r := by
    rcases Nat.even_or_odd r with h|h
    · rw [h.neg_one_pow]; exact (quadraticChar_one_iff_isSquare n3).mpr ((charTest K size).mpr h)
    · rw [h.neg_one_pow]
      exact quadraticChar_neg_one_iff_not_isSquare.mpr
        ((charTest K size).not.mpr (Nat.not_even_iff_odd.mpr h))
  simpa [val,sub_eq_add_neg,add_comm] using conic

section Quotients
variable (O : Type*) [CommRing O] [IsDomain O] [CharZero O]
private abbrev I (n : ℕ) : Ideal O := Ideal.span {(5:O)^n}
/-- The residue ring modulo the n-th power of five. -/
public abbrev L (n : ℕ) := O ⧸ Ideal.span {(5:O)^n}
private abbrev mk (n : ℕ) := Ideal.Quotient.mk (I O n)
/-- Reduction from a higher power of five to a lower one. -/
public def lower {n m : ℕ} (le : m ≤ n) : L O n →+* L O m := Ideal.Quotient.factor
  (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ le))
omit [IsDomain O] [CharZero O] in
private lemma lc {n m : ℕ} (le : m ≤ n) (x : O) : lower O le (mk O n x)=mk O m x := rfl
private def pt {n m : ℕ} (le : m ≤ n) (v : L O n × L O n) : L O m × L O m :=
  (lower O le v.1,lower O le v.2)
private noncomputable def digit (n : ℕ) (b : O) (v : L O n) : L O (n+1) :=
  mk O (n+1) (b+5*(Function.surjInv (Ideal.Quotient.mk_surjective (I:=I O n)) v))
omit [IsDomain O] [CharZero O] in
private lemma digMk (n : ℕ) (b x : O) : digit O n b (mk O n x)=mk O (n+1) (b+5*x) := by
  rw [digit,Ideal.Quotient.eq,Ideal.mem_span_singleton]
  have e := Function.surjInv_eq (Ideal.Quotient.mk_surjective (I:=I O n)) (mk O n x)
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  exact ⟨u,by rw [pow_succ]; linear_combination 5*hu⟩
private lemma digitInj (n : ℕ) (b : O) : Function.Injective (digit O n b) := by
  intro a c; obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I O n) a
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I O n) c
  rw [digMk,digMk,Ideal.Quotient.eq,Ideal.Quotient.eq,
    Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  rintro ⟨u,h⟩
  exact ⟨u,by
    apply mul_left_cancel₀ (by norm_num : (5:O)≠0)
    rw [pow_succ] at h; linear_combination h⟩
omit [IsDomain O] [CharZero O] in
private lemma digitImage (n : ℕ) (b : O) (v : L O (n + 1)) :
    (∃ a,digit O n b a=v) ↔ lower O (by omega : 1≤n+1) v=mk O 1 b := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I O (n+1)) v
  rw [lc,Ideal.Quotient.eq,Ideal.mem_span_singleton,pow_one]; constructor
  · rintro ⟨a,h⟩; obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I O n) a
    rw [digMk,Ideal.Quotient.eq,Ideal.mem_span_singleton] at h; obtain ⟨u,hu⟩ := h
    refine ⟨y-5^n*u,?_⟩; rw [pow_succ] at hu; linear_combination -hu
  · rintro ⟨y,h⟩; refine ⟨mk O n y,?_⟩
    rw [digMk]; exact congrArg (mk O (n+1)) (by linear_combination -h)
private def cubic {A : Type*} [CommRing A] (a b c d : ℤ) (x y : A) : A := y^2-(a*x^3+b*x^2+c*x+d)
/-- The simple Hensel count: a smooth residue solution of any integral cubic
lifts q times per step. -/
public def SmoothLifts [Fintype (L O 1)] := ∀ (a b c d : ℤ) (x y : L O 1),
    y ^ 2 = a * x ^ 3 + b * x ^ 2 + c * x + d →
    (2 * y ≠ 0 ∨ 3 * a * x ^ 2 + 2 * b * x + c ≠ 0) → ∀ n : ℕ,
    Nat.card {v : L O (n+1) × L O (n+1) // v.2^2=a*v.1^3+b*v.1^2+c*v.1+d ∧
      lower O (by omega : 1≤n+1) v.1=x ∧ lower O (by omega : 1≤n+1) v.2=y}=(Fintype.card (L O 1))^n
private lemma oneDigit {n : ℕ} (v : L O n) :
    Nat.card {w : L O (n+1) // lower O (Nat.le_succ n) w=v}=Nat.card (L O 1) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I O n) v
  let g (x : L O 1) :=
    mk O (n+1) (a+5^n*Function.surjInv (Ideal.Quotient.mk_surjective (I:=I O 1)) x)
  have val (x : O) : g (mk O 1 x)=mk O (n+1) (a+5^n*x) := by
    rw [show g _=mk O (n+1) _ from rfl,Ideal.Quotient.eq,Ideal.mem_span_singleton]
    have h := Function.surjInv_eq (Ideal.Quotient.mk_surjective (I:=I O 1)) (mk O 1 x)
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h); rw [pow_one] at hu
    exact ⟨u,by rw [pow_succ]; linear_combination 5^n*hu⟩
  have lands (x : L O 1) : lower O (Nat.le_succ n) (g x)=mk O n a := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I O 1) x
    rw [val,lc,Ideal.Quotient.eq,Ideal.mem_span_singleton]; exact ⟨x,by ring⟩
  let f (x : L O 1) : {w : L O (n+1) // lower O (Nat.le_succ n) w=mk O n a} := ⟨g x,lands x⟩
  symm; apply Nat.card_congr; apply Equiv.ofBijective f; constructor
  · intro u v h; obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I O 1) u
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I O 1) v
    have e := congrArg Subtype.val h; change g _=g _ at e
    rw [val,val,Ideal.Quotient.eq,Ideal.mem_span_singleton] at e
    rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,pow_one]; obtain ⟨q,hq⟩ := e
    exact ⟨q,by
      apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (5:O)≠0))
      rw [pow_succ] at hq; linear_combination hq⟩
  · rintro ⟨z,hz⟩; obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I O (n+1)) z
    rw [lc,Ideal.Quotient.eq,Ideal.mem_span_singleton] at hz; obtain ⟨b,hb⟩ := hz
    refine ⟨mk O 1 b,Subtype.ext ?_⟩; change g _=_; rw [val]
    exact congrArg _ (by linear_combination -hb)
private def Sing (n : ℕ) :=
  {v : L O (n+1) × L O (n+1) // F v.1 v.2=0 ∧ pt O (by omega : 1≤n+1) v=(1,0)}
private noncomputable def liftPair (n : ℕ) (v : L O n × L O n) := (digit O n 1 v.1,digit O n 0 v.2)
private lemma scaled (n : ℕ) (a b : O) :
    F (digit O (n+1) 1 (mk O (n+1) a)) (digit O (n+1) 0 (mk O (n+1) b))=0 ↔
    G (mk O n a) (mk O n b)=0 := by
  rw [digMk,digMk,show F (mk O (n+2) (1+5*a)) (mk O (n+2) (0+5*b))=mk O (n+2) (25*G a b) by
    rw [zero_add,←blow]; simp [F,map_ofNat],
    show G (mk O n a) (mk O n b)=mk O n (G a b) by simp [G,map_ofNat]]
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton,Ideal.mem_span_singleton,pow_add]
  constructor
  · rintro ⟨t,h⟩; refine ⟨t,?_⟩
    apply mul_left_cancel₀ (by norm_num : (25:O)≠0); linear_combination h
  · rintro ⟨t,h⟩; exact ⟨t,by linear_combination 25*h⟩
omit [IsDomain O] [CharZero O] in
private lemma allDigits (n : ℕ) (v : L O n × L O n) :
    pt O (by omega : 1≤n+1) (liftPair O n v)=(1,0) := by
  apply Prod.ext
  · exact (digitImage O n 1 _).mp ⟨_,rfl⟩ |>.trans (map_one _)
  · exact (digitImage O n 0 _).mp ⟨_,rfl⟩ |>.trans (map_zero _)
private lemma singularCount [∀ n, Finite (L O n)] (n : ℕ) :
    Nat.card (Sing O (n+1))=Nat.card (Sol (G (A:=L O n)))*(Nat.card (L O 1))^2 := by
  classical
  let inst (n : ℕ) : Fintype (L O n) := Fintype.ofFinite _
  let Z := {v : L O (n+1) × L O (n+1) // G (pt O (Nat.le_succ n) v).1 (pt O (Nat.le_succ n) v).2=0}
  have scaleAll (a b : L O (n+1)) : F (digit O (n+1) 1 a) (digit O (n+1) 0 b)=0 ↔
      G (lower O (Nat.le_succ n) a) (lower O (Nat.le_succ n) b)=0 := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I O _) a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I O _) b
    exact scaled O n a b
  let f (v : Z) : Sing O (n+1) := ⟨liftPair O (n+1) v.val,(scaleAll ..).mpr v.prop,allDigits ..⟩
  have fi : Function.Injective f := by
    intro u v e; obtain ⟨a,b⟩ := Prod.mk.inj (congrArg Subtype.val e)
    exact Subtype.ext (Prod.ext (digitInj O _ 1 a) (digitInj O _ 0 b))
  have su : Function.Surjective f := by
    rintro ⟨⟨x,y⟩,eq,cen⟩
    obtain ⟨a,ha⟩ := (digitImage O (n+1) 1 x).mpr ((Prod.mk.inj cen).1.trans (map_one _).symm)
    obtain ⟨b,hb⟩ := (digitImage O (n+1) 0 y).mpr ((Prod.mk.inj cen).2.trans (map_zero _).symm)
    obtain rfl := ha.symm; obtain rfl := hb.symm; exact ⟨⟨(a,b),(scaleAll a b).mp eq⟩,rfl⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨fi,su⟩)]
  let g (v : Z) : Sol (G (A:=L O n)) := ⟨pt O (Nat.le_succ n) v.val,v.prop⟩
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv g),Nat.card_sigma]
  have one (t : Sol (G (A:=L O n))) : Nat.card {v : Z // g v=t}=(Nat.card (L O 1))^2 := by
    let e : {v : Z // g v=t} ≃ {x : L O (n+1) // lower O (Nat.le_succ n) x=t.val.1} ×
        {y : L O (n+1) // lower O (Nat.le_succ n) y=t.val.2} :=
      { toFun := fun v => (⟨v.val.val.1,(Prod.mk.inj (congrArg Subtype.val v.prop)).1⟩,
          ⟨v.val.val.2,(Prod.mk.inj (congrArg Subtype.val v.prop)).2⟩)
        invFun := fun w => by
          have k : pt O (Nat.le_succ n) (w.1.val,w.2.val)=t.val := Prod.ext w.1.prop w.2.prop
          exact ⟨⟨_,by rw [k]; exact t.prop⟩,Subtype.ext k⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [Nat.card_congr e,Nat.card_prod,oneDigit,oneDigit,pow_two]
  simp_rw [one]; simp [Nat.card_eq_fintype_card]

private def Fib {R : Type*} [CommRing R] (a b c d : ℤ) (v : R × R) := cubic a b c d v.1 v.2=0
private lemma cubicMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (a b c d : ℤ) (x y : A) :
    f (cubic a b c d x y)=cubic a b c d (f x) (f y) := by simp [cubic]
omit [IsDomain O] [CharZero O] in
private lemma countSubset [∀ n, Fintype (L O n)] (lift : SmoothLifts O) (a b c d : ℤ)
    (S : L O 1 × L O 1 → Prop) (smooth : ∀ t, S t → Fib a b c d t ∧
      (2 * t.2 ≠ 0 ∨ 3 * a * t.1 ^ 2 + 2 * b * t.1 + c ≠ 0)) (n : ℕ) :
    Nat.card {v : L O (n+1) × L O (n+1) // Fib a b c d v ∧ S (pt O (by omega : 1≤n+1) v)}=
      Nat.card {t // S t}*(Fintype.card (L O 1))^n := by
  classical
  let V := {v : L O (n+1) × L O (n+1) // Fib a b c d v ∧ S (pt O (by omega : 1≤n+1) v)}
  let f (v : V) : {t // S t} := ⟨pt O (by omega) v.val,v.prop.2⟩
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  have eq (t : {t // S t}) : Nat.card {v : V // f v=t}=(Fintype.card (L O 1))^n := by
    let T := {v : L O (n+1) × L O (n+1) // v.2^2=a*v.1^3+b*v.1^2+c*v.1+d ∧
      lower O (by omega : 1≤n+1) v.1=t.val.1 ∧ lower O (by omega : 1≤n+1) v.2=t.val.2}
    have e : {v : V // f v=t} ≃ T :=
      { toFun := fun v => ⟨v.val.val,sub_eq_zero.mp v.val.prop.1,
          Prod.mk.inj (congrArg Subtype.val v.prop)⟩
        invFun := fun v => by
          have h : pt O (by omega : 1≤n+1) v.val=t.val := Prod.ext v.prop.2.1 v.prop.2.2
          exact ⟨⟨v.val,sub_eq_zero.mpr v.prop.1,(congrArg S h).mpr t.prop⟩,Subtype.ext h⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [Nat.card_congr e]
    exact lift _ _ _ _ _ _ (sub_eq_zero.mp (smooth _ t.prop).1) (smooth _ t.prop).2 n
  simp_rw [eq]; simp [Nat.card_eq_fintype_card]
omit [IsDomain O] [CharZero O] in
private lemma splitClass [∀ n, Finite (L O n)] (n : ℕ) :
    Nat.card (Sol (F (A:=L O (n+1))))=Nat.card (Sing O n)+Nat.card {v : L O (n+1) × L O (n+1) //
      F v.1 v.2=0 ∧ pt O (by omega : 1≤n+1) v≠(1,0)} := by
  classical
  let P (v : Sol (F (A:=L O (n+1)))) := pt O (by omega : 1≤n+1) v.val=(1,0)
  rw [←Nat.card_congr (Equiv.sumCompl P),Nat.card_sum]; congr 1 <;> apply Nat.card_congr
  · exact Equiv.subtypeSubtypeEquivSubtypeInter (fun v => F v.1 v.2=0)
      (fun v => pt O (by omega : 1≤n+1) v=(1,0))
  · exact Equiv.subtypeSubtypeEquivSubtypeInter (fun v => F v.1 v.2=0)
      (fun v => pt O (by omega : 1≤n+1) v≠(1,0))
omit [IsDomain O] [CharZero O] in
private lemma zeroLevel : Nat.card (Sol (G (A:=L O 0)))=1 := by
  have univ : Subsingleton (L O 0) := by
    apply subsingleton_of_zero_eq_one
    rw [←map_zero (mk O 0),←map_one (mk O 0),Ideal.Quotient.eq,
      Ideal.mem_span_singleton,pow_zero]; simp
  let t : Nonempty (Sol (G (A:=L O 0))) := ⟨⟨(0,0),Subsingleton.elim _ _⟩⟩; exact Nat.card_unique
private lemma regFirst {O : Type*} [CommRing O] {K : Type*} [Field K] [CharP K 5]
    (e : L O 1 ≃+* K) (v : L O 1 × L O 1) (h : F v.1 v.2 = 0) (ns : v ≠ (1, 0)) :
    2*v.2≠0 ∨ 3*(1:ℤ)*v.1^2+2*(0:ℤ)*v.1+(2:ℤ)≠0 := by
  have p : (5:K)=0 := CharP.cast_eq_zero K 5
  have n2 : (2:K)≠0 := fun z => one_ne_zero (α:=K) (by linear_combination p-2*z)
  by_contra! b; obtain ⟨b1,b2⟩ := b; have y := congrArg e b1
  simp only [map_mul,map_ofNat,map_zero,mul_eq_zero] at y
  have y0 := y.resolve_left n2; have hx := congrArg e b2
  simp only [map_add,map_mul,map_pow,map_intCast,map_ofNat,map_zero] at hx
  have he := congrArg e h; simp only [F,map_add,map_mul,map_pow,map_sub,map_ofNat,map_zero,y0] at he
  have x1 : e v.1=1 := by linear_combination (norm:=ring) (3*he+(e v.1)*hx+(e v.1-17)*p)
  apply ns; apply Prod.ext <;> apply e.injective
  · simpa only [map_one] using x1
  · simpa only [map_zero] using y0
private lemma gSmooth {O : Type*} [CommRing O] {K : Type*} [Field K] [CharP K 5]
    (e : L O 1 ≃+* K) (x y : L O 1) (h : G x y = 0) :
    2*y≠0 ∨ 3*(5:ℤ)*x^2+2*(3:ℤ)*x+(1:ℤ)≠0 := by
  have p : (5:K)=0 := CharP.cast_eq_zero K 5
  have n2 : (2:K)≠0 := fun z => one_ne_zero (α:=K) (by linear_combination p-2*z)
  by_contra! b; obtain ⟨b1,b2⟩ := b; have y0 := congrArg e b1
  simp only [map_mul,map_ofNat,map_zero,mul_eq_zero] at y0; replace y0 := y0.resolve_left n2
  have hx := congrArg e b2
  have hx2 : 2*3*e x+1=0 := by simpa [p,map_ofNat] using hx
  have x0 : e x= -1 := by linear_combination hx2-(e x)*p
  have he := congrArg e h
  simp only [G,map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero,p,y0,x0,map_one] at he
  apply one_ne_zero (α:=K); linear_combination -he
private lemma polynomialEq {A : Type*} [CommRing A] (x y : A) :
    F x y=cubic 1 0 2 (-28) x y ∧ G x y=cubic 5 3 1 (-1) x y := by
  unfold F G cubic; push_cast; constructor <;> ring
omit [IsDomain O] [CharZero O] in
private lemma regCount [∀ n, Fintype (L O n)] {K : Type*} [Field K] [Fintype K] [CharP K 5]
    (e : L O 1 ≃+* K) (r : ℕ) (q : Fintype.card K = 5 ^ r) (lift : SmoothLifts O) (n : ℕ) :
    (Nat.card {v : L O (n+1) × L O (n+1) // F v.1 v.2=0 ∧ pt O (by omega : 1≤n+1) v≠(1,0)}:ℤ)=
      ((Fintype.card K:ℤ)-1-(-1)^r)*(Fintype.card K)^n := by
  let S (v : L O 1 × L O 1) := F v.1 v.2=0 ∧ v≠(1,0)
  have m := countSubset O lift 1 0 2 (-28) S
    (fun t h => ⟨((polynomialEq t.1 t.2).1.symm.trans h.1),regFirst e t h.1 h.2⟩) n
  have eq (v : L O (n+1) × L O (n+1)) : (F v.1 v.2=0 ∧ pt O (by omega : 1≤n+1) v≠(1,0)) ↔
      (Fib 1 0 2 (-28) v ∧ S (pt O (by omega) v)) := by
    constructor
    · rintro ⟨h,ns⟩; refine ⟨((polynomialEq v.1 v.2).1.symm.trans h),?_,ns⟩
      change F (lower O _ v.1) (lower O _ v.2)=0
      simpa [F,map_ofNat] using congrArg (lower O (by omega : 1≤n+1)) h
    · rintro ⟨h,_,ns⟩; exact ⟨((polynomialEq v.1 v.2).1.trans h),ns⟩
  have eqR : {t // S t} ≃ {t : K × K // regular t} :=
      (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun ⟨x,y⟩ => by
    change (F x y=0 ∧ _≠_) ↔ (F (e x) (e y)=0 ∧ _≠_)
    have h : e (F x y)=F (e x) (e y) := by simp [F,map_ofNat]
    rw [←h,map_eq_zero_iff _ e.injective]; simp [Prod.ext_iff]
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq),m,Nat.cast_mul,Nat.card_congr eqR,
    regularCount r q,Fintype.card_congr e.toEquiv,Nat.cast_pow]
omit [IsDomain O] [CharZero O] in
private lemma gCount [∀ n, Fintype (L O n)] {K : Type*} [Field K] [Fintype K] [CharP K 5]
    (e : L O 1 ≃+* K) (r : ℕ) (q : Fintype.card K = 5 ^ r) (lift : SmoothLifts O) (n : ℕ) :
    (Nat.card (Sol (G (A:=L O (n+1)))):ℤ)=((Fintype.card K:ℤ)-(-1)^r)*(Fintype.card K)^n := by
  let S (v : L O 1 × L O 1) := G v.1 v.2=0
  have m := countSubset O lift 5 3 1 (-1) S
    (fun t h => ⟨((polynomialEq t.1 t.2).2.symm.trans h),gSmooth e _ _ h⟩) n
  have eq (v : L O (n+1) × L O (n+1)) : G v.1 v.2=0 ↔ Fib 5 3 1 (-1) v ∧ S (pt O (by omega) v) := by
    constructor
    · intro h; refine ⟨((polynomialEq v.1 v.2).2.symm.trans h),?_⟩
      change G (lower O _ v.1) (lower O _ v.2)=0
      simpa [G,map_ofNat] using congrArg (lower O (by omega : 1≤n+1)) h
    · intro h; exact ((polynomialEq v.1 v.2).2.trans h.1)
  have eqR : {t // S t} ≃ Sol (G (A:=K)) :=
      (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun ⟨x,y⟩ => by
    change G x y=0 ↔ G (e x) (e y)=0; have h : e (G x y)=G (e x) (e y) := by simp [G,map_ofNat]
    rw [←h,map_eq_zero_iff _ e.injective]
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq),m,Nat.cast_mul,Nat.card_congr eqR,
    conicCount r q,Fintype.card_congr e.toEquiv,Nat.cast_pow]

/-- Number of affine solutions modulo 5ⁿ, with constant coefficient zero for its series. -/
public noncomputable def N (n : ℕ) : ℤ := if n=0 then 0 else Nat.card (Sol (F (A:=L O n)))
omit [IsDomain O] [CharZero O] in
private lemma Nsucc (n : ℕ) : N O (n+1)=(Nat.card (Sol (F (A:=L O (n+1)))):ℤ) := by simp [N]
omit [IsDomain O] [CharZero O] in
private lemma oneSing : Nat.card (Sing O 0)=1 := by
  have id (x : L O 1) : lower O (by decide : 1≤1) x=x := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I O 1) x; rfl
  have ptId (v : L O 1 × L O 1) : pt O (by decide : 1≤1) v=v := Prod.ext (id _) (id _)
  have un : Subsingleton (Sing O 0) :=
    ⟨fun u v => Subtype.ext ((ptId _).symm.trans (u.prop.2.trans (v.prop.2.symm.trans (ptId _))))⟩
  have elem : Nonempty (Sing O 0) := by
    refine ⟨⟨(1,0),?_,rfl⟩⟩; change F 1 0=0
    have e : mk O 1 5=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (by rw [pow_one]))
    rw [map_ofNat] at e; unfold F; linear_combination 5*e
  exact Nat.card_unique
private lemma numbers [∀ n, Fintype (L O n)] {K : Type*} [Field K] [Fintype K] [CharP K 5]
    (e : L O 1 ≃+* K) (r : ℕ) (q : Fintype.card K = 5 ^ r) (lift : SmoothLifts O) :
    let q : ℤ := Fintype.card K; let ε := (-1:ℤ)^r
    N O 1=q-ε ∧ N O 2=q*(q-1-ε)+q^2 ∧ ∀ n : ℕ,N O (n+3)=(2*q-1-2*ε)*q^(n+2) := by
  have reg := regCount O e r q lift; have aux := gCount O e r q lift
  have pair (n : ℕ) := congrArg (Nat.cast : ℕ → ℤ) (splitClass O n)
  have sing (n : ℕ) := congrArg (Nat.cast : ℕ → ℤ) (singularCount O n)
  simp only [Nat.cast_add,reg] at pair; simp only [Nat.cast_mul,Nat.cast_pow,
    Nat.card_eq_fintype_card (α:=L O 1),Fintype.card_congr e.toEquiv] at sing
  dsimp only; constructor
  · rw [Nsucc,pair,oneSing]; ring
  constructor
  · rw [Nsucc,pair,sing,zeroLevel]; ring
  · intro n; rw [Nsucc,pair,sing,aux]; ring
private lemma series (a : ℕ → ℤ) (q ε : ℤ) (h0 : a 0 = 0) (h1 : a 1 = q - ε)
    (h2 : a 2 = q * (q - 1 - ε) + q ^ 2)
    (h : ∀ n : ℕ,a (n+3)=(2*q-1-2*ε)*q^(n+2)) :
    (PowerSeries.mk a)*(1-PowerSeries.C q*PowerSeries.X)=
      PowerSeries.monomial 1 (q-ε)+PowerSeries.monomial 2 (q^2-q)+
        PowerSeries.monomial 3 (-ε*q^2) := by
  rw [mul_sub,mul_one,←mul_assoc]; ext n
  cases n with
  | zero => rw [map_sub,map_add,map_add,PowerSeries.coeff_monomial,PowerSeries.coeff_monomial,
      PowerSeries.coeff_monomial,PowerSeries.coeff_mk,h0]; simp
  | succ n =>
    rw [map_sub,PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul_C,
      PowerSeries.coeff_mk,PowerSeries.coeff_mk]
    simp only [map_add,PowerSeries.coeff_monomial]
    obtain _|n := n
    · norm_num [h0,h1]
    obtain _|n := n
    · norm_num [h1,h2]; ring
    obtain _|n := n
    · norm_num [h2,h 0]; ring
    · change a (n+1+3)-a (n+3)*q=_; rw [h,h]; simp; ring
end Quotients
end FiveAdicNode
open FiveAdicNode

/-- **Congruence point counts at every unramified five-adic level of a nodal cubic.**
For y²=x³+2x−28 in an unramified extension of ℚ₅ of residue degree r, put q=5ʳ and ε=(−1)ʳ.
Let Nₙ count all affine pairs modulo 5ⁿ, including pairs with no lift to a point in the field.
At 5 the node is (1,0). The other points are (t²−2,t(t²−3)) with t²≠3, so they number
q−1−ε. In the class of the node write x=1+5a and y=5b; the divided equation is
b²=−1+a+3a²+5a³. Modulo 5 it is the smooth conic (6a+1)²−12b²=13 with q−ε points.
Use ordinary simple Hensel lifting: above a smooth solution modulo 5 of a cubic equation in
two variables there are qⁿ solutions modulo 5ⁿ⁺¹. At the node first divide the substituted
equation by 25, retaining two free digits; apply simple lifting to the resulting smooth
equation, not directly at the node.
Then N₁=q−ε, N₂=q(q−1−ε)+q² and Nₙ=(2q−1−2ε)qⁿ⁻¹ for n≥3. Equivalently,
(1−qT)Σₙ≥₁NₙTⁿ=(q−ε)T+(q²−q)T²−εq²T³. Over ℤ₅ this gives (6T+20T²+25T³)/(1−5T),
whose first three coefficients are 6,50,275.

Source: I. Connell, *Elliptic Curve Handbook*, February 1999,
[§1.8.1, student project, p. 159](https://www.math.rug.nl/~top/ian.pdf#page=65).
The project asks for the series over ℤ; the unramified-extension formula is derived here. -/
public theorem congruence_point_counts_at_every_unramified_five_adic_level_of_a_nodal_cubic :
    (∀ (A : Type) [CommRing A] (a b : A),F (1+5*a) (5*b)=25*G a b) ∧
    ∀ (O K : Type) [CommRing O] [IsDomain O] [CharZero O] [Field K] [Fintype K] [CharP K 5]
      [∀ n,Fintype (L O n)], (L O 1 ≃+* K) → ∀ r : ℕ,Fintype.card K=5^r → SmoothLifts O →
      let q : ℤ := Fintype.card K; let ε := (-1:ℤ)^r
      (∀ x y : K,F x y=0 ↔ y^2=(x-1)^2*(x+2)) ∧
      (Nat.card {v : K × K // F v.1 v.2=0 ∧ v≠(1,0)}:ℤ)=q-1-ε ∧
      (Nat.card {v : K × K // G v.1 v.2=0}:ℤ)=q-ε ∧
      N O 1=q-ε ∧ N O 2=q*(q-1-ε)+q^2 ∧ (∀ n : ℕ,N O (n+3)=(2*q-1-2*ε)*q^(n+2)) ∧
      PowerSeries.mk (N O)*(1-PowerSeries.C q*PowerSeries.X)=
        PowerSeries.monomial 1 (q-ε)+PowerSeries.monomial 2 (q^2-q)+
          PowerSeries.monomial 3 (-ε*q^2) ∧
      (r=1 → N O 1=6 ∧ N O 2=50 ∧ N O 3=275 ∧
        PowerSeries.mk (N O)*(1-PowerSeries.C 5*PowerSeries.X)=
        PowerSeries.monomial 1 6+PowerSeries.monomial 2 20+PowerSeries.monomial 3 25) := by
  refine ⟨fun _ _ => blow,?_⟩; intro O K _ _ _ _ _ _ _ e r q h
  obtain ⟨one,two,high⟩ := numbers O e r q h; have s := series (N O) _ _ (by simp [N]) one two high
  refine ⟨special,regularCount r q,conicCount r q,one,two,high,s,?_⟩
  rintro rfl; have t := high 0; norm_num [q] at one two t s; exact ⟨one,two,t,s⟩

end MetaMathlibExt
