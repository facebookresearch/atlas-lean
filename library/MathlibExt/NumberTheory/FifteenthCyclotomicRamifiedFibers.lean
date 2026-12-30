/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.Tactic

open Polynomial NumberField IsCyclotomicExtension Finset Module
open scoped NumberField

namespace MetaMathlibExt
namespace RamifiedFifteen

private abbrev T (F : Type*) [Field F] (e : ℕ) := AdjoinRoot (X^e : F[X])
private noncomputable abbrev eps (F : Type*) [Field F] (e : ℕ) : T F e := AdjoinRoot.root _

variable {F : Type*} [Field F] {e : ℕ}

private lemma nil (F : Type*) [Field F] (e : ℕ) : eps F e ^ e = 0 := by
  simpa only [eval₂_pow, eval₂_X] using AdjoinRoot.eval₂_root (X^e : F[X])

private noncomputable def aug (F : Type*) [Field F] (e : ℕ) (he : 0 < e) : T F e →+* F :=
  AdjoinRoot.lift (RingHom.id F) 0 (by simp [he.ne'])

private lemma aug_of (he : 0 < e) (a : F) : aug F e he (AdjoinRoot.of _ a) = a := by simp [aug]
private lemma aug_eps (he : 0 < e) : aug F e he (eps F e) = 0 := by simp [aug,eps]

private lemma difference (he : 0 < e) (x : T F e) :
    eps F e ∣ x - AdjoinRoot.of _ (aug F e he x) := by
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective x
  have a : aug F e he (AdjoinRoot.mk _ g) = g.eval 0 := by simp [aug,coeff_zero_eq_eval_zero]
  rw [a]; change AdjoinRoot.mk _ X ∣ AdjoinRoot.mk _ g - AdjoinRoot.mk _ (C (g.eval 0))
  rw [← map_sub]; apply _root_.map_dvd
  simpa using (dvd_iff_isRoot.mpr (by simp [IsRoot]) : X-C (0:F) ∣ g-C (g.eval 0))

private lemma nil_diff (he : 0 < e) (x : T F e) :
    (x-AdjoinRoot.of _ (aug F e he x))^e = 0 := by
  obtain ⟨y,hy⟩ := difference he x
  rw [hy,mul_pow,nil,zero_mul]

private lemma unit_iff (he : 0 < e) (x : T F e) : IsUnit x ↔ aug F e he x ≠ 0 := by
  constructor
  · exact fun h => isUnit_iff_ne_zero.mp (h.map (aug F e he))
  · intro h
    have hu := (isUnit_iff_ne_zero.mpr h).map (AdjoinRoot.of (X^e : F[X]))
    have hn : IsNilpotent (x-AdjoinRoot.of _ (aug F e he x)) := ⟨e,nil_diff he x⟩
    simpa using hn.isUnit_add_left_of_commute hu (Commute.all ..)

private lemma total (F : Type*) [Field F] [Fintype F] (e : ℕ) (he : 0 < e) :
    Nat.card (T F e) = Fintype.card F ^ e := by
  let nt : Nontrivial (T F e) := AdjoinRoot.nontrivial (X^e : F[X]) (by simp [he.ne'])
  let b := AdjoinRoot.powerBasis (show (X^e:F[X]) ≠ 0 from pow_ne_zero _ X_ne_zero)
  have fin : Module.Finite F (T F e) := b.finite
  rw [Module.natCard_eq_pow_finrank (K:=F), Nat.card_eq_fintype_card (α:=F), b.finrank,
    AdjoinRoot.powerBasis_dim, natDegree_X_pow]

variable [Fintype F]

private lemma kernel_card (he : 0 < e) : Nat.card (RingHom.ker (aug F e he)) =
    Fintype.card F ^ (e-1) := by
  let A := aug F e he
  let C := AdjoinRoot.of (X^e:F[X])
  let E : T F e ≃ F × (RingHom.ker A) := {
    toFun x := (A x,⟨x-C (A x),by change A _=0; rw [map_sub,aug_of,sub_self]⟩)
    invFun x := C x.1 + x.2
    left_inv x := by simp
    right_inv x := by
      have hx : A x.2=0 := x.2.property
      apply Prod.ext
      · simp [A,C,hx,aug_of]
      · apply Subtype.ext; simp [show A (C x.1)=x.1 from aug_of he _, hx] }
  have ht := (Nat.card_congr E).trans (Nat.card_prod ..)
  rw [total F e he,Nat.card_eq_fintype_card (α:=F)] at ht
  have hk : Fintype.card F ^ e = Fintype.card F * Fintype.card F ^ (e-1) := by
    rw [← pow_succ',Nat.sub_add_cancel he]
  rw [hk] at ht
  exact (Nat.mul_left_cancel Fintype.card_pos ht).symm

private noncomputable def splitUnits (he : 0 < e) :
    (T F e)ˣ ≃* Fˣ × (Units.map (aug F e he).toMonoidHom).ker := by
  let C := Units.map (AdjoinRoot.of (X^e:F[X])).toMonoidHom
  let A := Units.map (aug F e he).toMonoidHom
  have ac (x) : A (C x)=x := Units.ext (aug_of he _)
  exact {
    toFun x := (A x,⟨(C (A x))⁻¹*x,by change A _=1; rw [map_mul,map_inv,ac,inv_mul_cancel]⟩)
    invFun x := C x.1*x.2
    left_inv x := by simp
    right_inv x := by
      have hx : A (x.2: (T F e)ˣ) = 1 := x.2.property
      apply Prod.ext
      · simp [hx,ac]
      · apply Subtype.ext; simp [map_mul,hx,ac]
    map_mul' x y := by
      apply Prod.ext (map_mul A x y)
      apply Subtype.ext
      change (C (A (x*y)))⁻¹*(x*y) = ((C (A x))⁻¹*x)*((C (A y))⁻¹*y)
      simp only [map_mul,mul_inv_rev]; ac_rfl }

private lemma principal_card (he : 0 < e) :
    Nat.card (Units.map (aug F e he).toMonoidHom).ker = Fintype.card F ^ (e-1) := by
  let A := aug F e he
  let H := (Units.map A.toMonoidHom).ker
  let E : H ≃ (RingHom.ker A) := {
    toFun u := ⟨u.val.val-1, by
      change A _=0; have h := congrArg Units.val u.2
      change A u.val.val = 1 at h
      rw [map_sub,map_one,h,sub_self]⟩
    invFun x := ⟨((unit_iff he _).mpr (show A (1+x.val) ≠ 0 by
      have h : A x.val=0 := x.2; simp [h])).unit, Units.ext (by
        change A (1+x.val) = 1; have h : A x.val=0 := x.2; simp [h])⟩
    left_inv u := Subtype.ext (Units.ext (by simp))
    right_inv x := Subtype.ext (by simp) }
  exact (Nat.card_congr E).trans (kernel_card he)

omit [Fintype F] in
private lemma principal_exponent {p : ℕ} [Fact p.Prime] [CharP F p] (he : 0 < e) (hep : e ≤ p)
    (u : (Units.map (aug F e he).toMonoidHom).ker) : u ^ p = 1 := by
  let A := aug F e he
  let x : T F e := u.val.val
  have h : A x = 1 := congrArg Units.val u.2
  have hn := nil_diff he x
  change (x-AdjoinRoot.of _ (A x))^e=0 at hn
  rw [h,map_one] at hn
  have hj : Function.Injective (AdjoinRoot.of (X^e:F[X])) :=
    Function.LeftInverse.injective (fun x => aug_of he x)
  have hc : CharP (T F e) p := charP_of_injective_ringHom hj p
  apply Subtype.ext; apply Units.ext
  change x^p=1
  have h' := pow_eq_zero_of_le hep hn
  rwa [sub_pow_char,one_pow,sub_eq_zero] at h'

private lemma elementary {H : Type*} [CommGroup H] {p d : ℕ} [Fact p.Prime]
    (hc : Nat.card H = p ^ d) (hp : ∀ x : H, x ^ p = 1) :
    Nonempty (H ≃* Multiplicative (Fin d → ZMod p)) := by
  let M := Additive H
  have finiteH : Finite H := Nat.finite_of_card_ne_zero (by
    rw [hc]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let act : Module (ZMod p) M := AddCommGroup.zmodModule (fun x =>
    show Additive.ofMul (x.toMul^p) = Additive.ofMul 1 from congrArg Additive.ofMul (hp x.toMul))
  have fm : Finite M := finiteH
  have finiteM : Module.Finite (ZMod p) M := Module.Finite.of_finite
  have freeM : Module.Free (ZMod p) M := Module.Free.of_divisionRing _ _
  have rk := @Module.natCard_eq_pow_finrank (ZMod p) M _ _ act finiteM
  rw [Nat.card_zmod,show Nat.card M=Nat.card H from rfl,hc] at rk
  have hd := Nat.pow_right_injective (Fact.out : p.Prime).one_lt rk
  let B := @Module.finBasis (ZMod p) M _ _ act freeM _ finiteM
  exact ⟨(B.reindex (finCongr hd.symm)).equivFun.toAddEquiv.toMultiplicative⟩

private lemma unit_structure {p d r : ℕ} [Fact p.Prime] [CharP F p] (he : 0 < e) (hep : e ≤ p)
    (hf : Fintype.card F = p ^ d) (hr : r = d * (e - 1)) :
    Nonempty ((T F e)ˣ ≃* Multiplicative (ZMod (p^d-1)) × Multiplicative (Fin r → ZMod p)) := by
  classical
  have card := principal_card (F:=F) he
  rw [hf,← pow_mul,←hr] at card
  obtain ⟨E⟩ := elementary card (principal_exponent he hep)
  have hh : Nat.card Fˣ = p^d-1 := by rw [Nat.card_eq_fintype_card,Fintype.card_units,hf]
  obtain ⟨g,hg⟩ := (inferInstance : IsCyclic Fˣ).exists_generator
  exact ⟨(splitUnits (F:=F) he).trans ((zmodMulEquivOfGenerator hg hh).symm.prodCongr E)⟩

private noncomputable abbrev Fld (p m : ℕ) [Fact p.Prime] := AdjoinRoot (cyclotomic m (ZMod p))
private noncomputable abbrev gen (p m : ℕ) [Fact p.Prime] : Fld p m := AdjoinRoot.root _

private lemma generator_prim (p m : ℕ) [Fact p.Prime] [Fact (Irreducible (cyclotomic m (ZMod p)))]
    [NeZero (m : Fld p m)] : IsPrimitiveRoot (gen p m) m := by
  apply isRoot_cyclotomic_iff.mp
  have hg := AdjoinRoot.isRoot_root (cyclotomic m (ZMod p))
  simpa [Polynomial.map_cyclotomic,gen] using hg

omit [Fintype F] in
private lemma char_trunc (p e : ℕ) [Fact p.Prime] [CharP F p] (he : 0 < e) : CharP (T F e) p :=
  charP_of_injective_ringHom (f:=AdjoinRoot.of _)
    (Function.LeftInverse.injective (aug_of (F:=F) he)) p

private lemma model (p m e d j : ℕ) [Fact p.Prime] [NeZero m]
    [Irr : Fact (Irreducible (cyclotomic m (ZMod p)))] [NeZero (m : Fld p m)]
    (he : 0 < e) (hep : e ≤ p) (hd : m.totient = d) (hj : (p * j) % m = 1) :
    Nonempty (AdjoinRoot ((cyclotomic m (ZMod p))^e) ≃+* T (Fld p m) e) := by
  let L := Fld p m
  let U := T L e
  let α := gen p m
  let a := AdjoinRoot.of (X^e:L[X]) α
  let t := eps L e
  let x := a+t
  have ha := generator_prim p m
  have charL : CharP L p :=
    charP_of_injective_ringHom (AdjoinRoot.of (cyclotomic m (ZMod p))).injective p
  let ch := char_trunc (F:=L) p e he
  let ι := algebraMap (ZMod p) U
  have hz : (cyclotomic m (ZMod p)).eval₂ ι x ^ e = 0 := by
    let y := (cyclotomic m (ZMod p)).eval₂ ι x
    have h : aug L e he y = 0 := by
      rw [show aug L e he y =
        (cyclotomic m (ZMod p)).eval₂ ((aug L e he).comp ι) ((aug L e he) x) from
          Polynomial.hom_eval₂ ..]
      have hi : (aug L e he).comp ι = algebraMap (ZMod p) L := Subsingleton.elim ..
      rw [hi,show aug L e he x = α by simp [x,a,t,aug_eps,aug_of]]
      exact AdjoinRoot.eval₂_root _
    simpa only [h,map_zero,sub_zero] using nil_diff (F:=L) he y
  let Φ := AdjoinRoot.lift ι x (show ((cyclotomic m (ZMod p))^e).eval₂ ι x = 0 by rw [eval₂_pow,hz])
  have hx : x ∈ Φ.range := ⟨AdjoinRoot.root _,AdjoinRoot.lift_root ..⟩
  have hx' : x^p = a^p := by
    change (a+t)^p = _
    rw [add_pow_char, pow_eq_zero_of_le hep (nil L e), add_zero]
  have hpow : a^m=1 := by change (AdjoinRoot.of _ α)^m=1; rw [← map_pow,ha.pow_eq_one,map_one]
  have ain : a ∈ Φ.range := by
    have H := Φ.range.pow_mem (Φ.range.pow_mem hx p) j
    rw [hx',← pow_mul,pow_eq_pow_mod (p*j) hpow,hj,pow_one] at H
    exact H
  have tin : t ∈ Φ.range := by simpa [x] using Φ.range.sub_mem hx ain
  have cin (c : ZMod p) : ι c ∈ Φ.range := ⟨AdjoinRoot.of _ c, AdjoinRoot.lift_of _⟩
  have lin (v : L) : AdjoinRoot.of (X^e : L[X]) v ∈ Φ.range := by
    obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective v
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simpa only [map_add] using Φ.range.add_mem hf hg
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,
        map_mul,map_pow]
      exact Φ.range.mul_mem (cin c) (Φ.range.pow_mem ain _)
  have sur : Function.Surjective Φ := by
    intro v
    obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective v
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact Φ.range.add_mem hf hg
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
      exact Φ.range.mul_mem (lin c) (Φ.range.pow_mem tin _)
  have hne : cyclotomic m (ZMod p) ≠ 0 := cyclotomic_ne_zero m (ZMod p)
  let fb := AdjoinRoot.powerBasis hne
  let tf := AdjoinRoot.powerBasis (pow_ne_zero e hne)
  have fdL : Module.Finite (ZMod p) L := fb.finite
  have fdA : Module.Finite (ZMod p) (AdjoinRoot ((cyclotomic m (ZMod p))^e)) := tf.finite
  have finiteL : Finite L := Module.finite_of_finite (ZMod p)
  have finiteA : Finite (AdjoinRoot ((cyclotomic m (ZMod p))^e)) := Module.finite_of_finite (ZMod p)
  let finL : Fintype L := Fintype.ofFinite _
  have cL : Fintype.card L = p^d := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_zmod,
      fb.finrank,AdjoinRoot.powerBasis_dim,natDegree_cyclotomic,hd]
  have card : Nat.card (AdjoinRoot ((cyclotomic m (ZMod p))^e)) = Nat.card U := by
    rw [total L e he,cL,Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_zmod,
      tf.finrank,AdjoinRoot.powerBasis_dim,natDegree_pow,natDegree_cyclotomic,hd,pow_mul]
    exact pow_right_comm ..
  have fl : Finite U := Nat.finite_of_card_ne_zero (by
    rw [total L e he,cL]; exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  exact ⟨RingEquiv.ofBijective Φ (sur.bijective_of_nat_card_le card.le)⟩

private lemma fiber (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {15} ℚ K]
    (p m e d j : ℕ) [Fact p.Prime] [NeZero m] [Fact (Irreducible (cyclotomic m (ZMod p)))]
    [NeZero (m : Fld p m)] (he : 0 < e) (hep : e ≤ p) (hd : m.totient = d) (hj : (p * j) % m = 1)
    (hf : cyclotomic 15 (ZMod p) = cyclotomic m (ZMod p) ^ e) :
    Nonempty ((𝓞 K ⧸ Ideal.span {(p:𝓞 K)}) ≃+* T (Fld p m) e) := by
  let z := (zeta_spec 15 ℚ K).toInteger
  have exp : ¬p ∣ NumberField.RingOfIntegers.exponent z := by
    rw [NumberField.RingOfIntegers.exponent_eq_one_iff.mpr
      (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top (zeta_spec 15 ℚ K))]
    exact (Fact.out : p.Prime).not_dvd_one
  have E := NumberField.RingOfIntegers.ZModXQuotSpanEquivQuotSpan exp
  have hmin : (minpoly ℤ z).map (Int.castRingHom (ZMod p)) = cyclotomic m (ZMod p)^e := by
    rw [← RingOfIntegers.minpoly_coe]; change (minpoly ℤ (zeta 15 ℚ K)).map _ = _
    rw [← cyclotomic_eq_minpoly (zeta_spec 15 ℚ K) (by decide),map_cyclotomic_int,hf]
  obtain ⟨M⟩ := model p m e d j he hep hd hj
  exact ⟨(E.symm.trans (Ideal.quotEquivOfEq (congrArg (fun f => Ideal.span {f}) hmin))).trans M⟩

private abbrev root (S : Type*) [CommRing S] := {x : S // (cyclotomic 15 S).IsRoot x}

private lemma invariant {S U : Type*} [CommRing S] [CommRing U] (E : S ≃+* U) (x : S) :
    (cyclotomic 15 S).IsRoot x ↔ (cyclotomic 15 U).IsRoot (E x) := by
  change (cyclotomic 15 S).eval x = 0 ↔ (cyclotomic 15 U).eval (E x) = 0
  rw [← E.injective.eq_iff, map_zero]
  change E.toRingHom _ = 0 ↔ _
  rw [← Polynomial.eval_map_apply, map_cyclotomic]
  rfl

private def fromRoots {S U : Type*} [CommRing S] [CommRing U] (E : S ≃+* U) : root S ≃ root U :=
  E.toEquiv.subtypeEquiv (fun x => invariant E x)

private lemma counts_on_trunc {p m : ℕ} [Fact p.Prime] [CharP F p] [NeZero (m : F)]
    {a : F} (ha : IsPrimitiveRoot a m) (he : 0 < e) (hep : e ≤ p)
    (h15 : m * p = 15) (he' : e = p - 1)
    (inv : ℕ) (hinv : (p * inv) % m = 1) :
    Nat.card (root (T F e)) = m.totient * Fintype.card F^(e-1) ∧
      Nat.card {x : root (T F e) // orderOf x.val = m} = m.totient ∧
      Nat.card {x : root (T F e) // orderOf x.val = 15} = m.totient*(Fintype.card F^(e-1)-1) := by
  classical
  let U := T F e
  let A := aug F e he
  let C := AdjoinRoot.of (X^e:F[X])
  have ac (x) : A (C x)=x := aug_of he _
  have cp : CharP U p := char_trunc p e he
  have hm : 0<m := (NeZero.of_neZero_natCast F).out.bot_lt
  have nd : ¬p ∣ m := NeZero.not_char_dvd F p m
  have fac : cyclotomic 15 U = (cyclotomic m U)^e := by
    rw [←h15,cyclotomic_mul_prime_eq_pow_of_not_dvd U nd]
    exact congrArg ((cyclotomic m U)^·) he'.symm
  have redroot (x : U) : (cyclotomic 15 U).IsRoot x ↔ IsPrimitiveRoot (A x) m := by
    rw [IsRoot.def,fac,eval_pow,← isRoot_cyclotomic_iff,IsRoot.def]
    have hmap : A ((cyclotomic m U).eval x) = (cyclotomic m F).eval (A x) := by
      rw [← Polynomial.eval_map_apply,map_cyclotomic]
    constructor
    · intro h; apply_fun A at h; rw [map_pow,map_zero,hmap] at h; exact eq_zero_of_pow_eq_zero h
    · intro h; have hn := nil_diff he ((cyclotomic m U).eval x)
      change (_ - C (A _))^e=0 at hn
      simpa only [hmap,h,map_zero,sub_zero] using hn
  let E : root U ≃ (primitiveRoots m F) × RingHom.ker A := {
    toFun x := (⟨A x.val,(mem_primitiveRoots hm).mpr ((redroot _).mp x.2)⟩,
      ⟨x.val-C (A x.val),by change A _=0; rw [map_sub,ac,sub_self]⟩)
    invFun y := ⟨C y.1.val+y.2.val,(redroot _).mpr (by
      have hh : A y.2.val=0 := y.2.2
      rw [map_add,ac,hh,add_zero]; exact (mem_primitiveRoots hm).mp y.1.2)⟩
    left_inv x := Subtype.ext (by simp)
    right_inv y := by
      have hh : A y.2.val = 0 := y.2.2
      apply Prod.ext <;> apply Subtype.ext <;> simp [map_add,ac,hh] }
  have powers (x : root U) : x.val^p = C ((A x.val)^p) := by
    have hh : (x.val - C (A x.val))^p = 0 := pow_eq_zero_of_le hep (nil_diff he x.val)
    rw [sub_pow_char,sub_eq_zero,← map_pow] at hh; exact hh
  have baseOrd (x : root U) : orderOf (A x.val) = m := ((redroot _).mp x.2).eq_orderOf.symm
  have unitPow (x : root U) := ((redroot _).mp x.2).pow_eq_one
  have opts (x : root U) : orderOf x.val = m ∨ orderOf x.val = 15 := by
    have h := orderOf_map_dvd A.toMonoidHom x.val
    change orderOf (A x.val) ∣ orderOf x.val at h
    rw [baseOrd] at h
    have h' : orderOf x.val ∣ p*m := orderOf_dvd_of_pow_eq_one (by
      rw [pow_mul,powers,← map_pow,pow_right_comm,unitPow,one_pow,map_one])
    obtain ⟨k,hk⟩ := h
    rw [hk,mul_comm p,Nat.mul_dvd_mul_iff_left hm] at h'
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp h' with rfl|rfl
    · exact Or.inl (by simpa using hk)
    · exact Or.inr (hk.trans h15)
  have small (x : root U) : orderOf x.val = m ↔ (E x).2=0 := by
    change _ ↔ (⟨x.val-C (A x.val),_⟩ : RingHom.ker A)=0
    rw [Subtype.ext_iff]; change _ ↔ x.val-C (A x.val)=0
    rw [sub_eq_zero]
    constructor
    · intro h
      have H := congrArg (·^inv) (powers x)
      rw [←pow_mul,←map_pow,←pow_mul,←pow_mod_orderOf x.val,←pow_mod_orderOf (A x.val),
        h,baseOrd,hinv,pow_one,pow_one] at H
      exact H
    · intro h
      calc orderOf x.val = orderOf (C (A x.val)) := congrArg orderOf h
           _ = m := (orderOf_injective C.toMonoidHom (Function.LeftInverse.injective ac) _).trans
             (baseOrd x)
  have card1 : Nat.card (primitiveRoots m F) = m.totient :=
    (Nat.card_eq_finsetCard _).trans ha.card_primitiveRoots
  have big (x : root U) : orderOf x.val = 15 ↔ (E x).2≠0 := by
    change _ ↔ ¬ (E x).2=0
    rw [←small]; have := opts x
    have hn : m ≠ 15 := by
      intro h
      have hh := Nat.mul_left_cancel hm (h15.trans (h.symm.trans (mul_one _).symm))
      exact (Fact.out : p.Prime).ne_one hh
    omega
  let V := ↥(primitiveRoots m F)
  let H := ↥(RingHom.ker A)
  let E₀ : {y : V × H // y.2=0} ≃ V := {
    toFun := fun x => x.val.1
    invFun := fun z => ⟨(z,0),rfl⟩
    left_inv := fun ⟨⟨u,v⟩,h⟩ => by change v=0 at h; subst v; rfl
    right_inv := fun _ => rfl }
  let E₁ : {y : V × H // y.2≠0} ≃ V × {z : H // z≠0} := {
    toFun := fun y => (y.val.1,⟨y.val.2,y.2⟩)
    invFun := fun y => ⟨(y.1,y.2.val),y.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hc : Nat.card H=Fintype.card F^(e-1) := kernel_card he
  have hfH : Finite H := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ Fintype.card_ne_zero)
  have hrem : Nat.card {z : H // z≠0} = Nat.card H-1 := by
    let ft : Fintype H := Fintype.ofFinite H
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  exact ⟨(Nat.card_congr E).trans (by rw [Nat.card_prod,card1,hc]),
    (Nat.card_congr ((E.subtypeEquiv small).trans E₀)).trans card1,
    (Nat.card_congr ((E.subtypeEquiv big).trans E₁)).trans (by
      rw [Nat.card_prod,hrem,hc]; exact congrArg (·*_) card1)⟩

/-- The residue ring, its units, and the numbers of roots of each multiplicative order. -/
@[expose] public def FiberProfile (S : Type*) [CommRing S]
    (p m e q r total short long : ℕ) : Prop :=
  let F := AdjoinRoot (cyclotomic m (ZMod p))
  let V := {x : S // (cyclotomic 15 S).IsRoot x}
  Irreducible (cyclotomic m (ZMod p)) ∧ Nat.card F = q ∧
    Nonempty (S ≃+* AdjoinRoot (X ^ e : F[X])) ∧
    Nonempty (Sˣ ≃* Multiplicative (ZMod (q-1)) × Multiplicative (Fin r → ZMod p)) ∧
    Nat.card V = total ∧ Nat.card {x : V // orderOf x.val = m} = short ∧
    Nat.card {x : V // orderOf x.val = 15} = long

private lemma assemble (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {15} ℚ K]
    (p m e d j : ℕ) [Fact p.Prime] [NeZero m] (irr : Irreducible (cyclotomic m (ZMod p)))
    (he : 0 < e) (hep : e ≤ p) (hd : m.totient = d) (hj : (p * j) % m = 1) (hprod : m * p = 15)
    (he' : e = p - 1) (nd : ¬ p ∣ m) :
    FiberProfile (𝓞 K ⧸ Ideal.span {(p:𝓞 K)}) p m e (p^d) (d*(e-1))
      (d*(p^d)^(e-1)) d (d*((p^d)^(e-1)-1)) := by
  classical
  let irrFact : Fact (Irreducible (cyclotomic m (ZMod p))) := ⟨irr⟩
  let L := Fld p m
  have cL : CharP L p :=
    charP_of_injective_ringHom (AdjoinRoot.of (cyclotomic m (ZMod p))).injective p
  have nz : NeZero (m:L) := ⟨fun hz => nd ((CharP.cast_eq_zero_iff L p m).mp hz)⟩
  let b := AdjoinRoot.powerBasis (cyclotomic_ne_zero m (ZMod p))
  have finiteL : Module.Finite (ZMod p) L := b.finite
  have finL : Finite L := Module.finite_of_finite (ZMod p)
  let ft : Fintype L := Fintype.ofFinite L
  have hc : Fintype.card L = p^d := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_zmod,
      b.finrank,AdjoinRoot.powerBasis_dim,natDegree_cyclotomic,hd]
  have fac : cyclotomic 15 (ZMod p) = cyclotomic m (ZMod p)^e := by
    rw [←hprod,he',cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod p) nd]
  obtain ⟨E⟩ := fiber K p m e d j he hep hd hj fac
  obtain ⟨G⟩ := unit_structure (F:=L) (p:=p) (d:=d) he hep hc rfl
  have counts := counts_on_trunc (F:=L) (p:=p) (generator_prim p m) he hep hprod he' j hj
  rw [hc,hd] at counts
  let F₁ := fromRoots E
  have eq (k : ℕ) := Nat.card_congr (F₁.subtypeEquiv (p := fun x => orderOf x.val=k)
    (q := fun y => orderOf y.val=k) (fun x => by
      change orderOf x.val=k ↔ orderOf (E.toMulEquiv x.val)=k
      rw [E.toMulEquiv.orderOf_eq]))
  exact ⟨irr,Nat.card_eq_fintype_card.trans hc,⟨E⟩,⟨(Units.mapEquiv E.toMulEquiv).trans G⟩,
    (Nat.card_congr F₁).trans counts.1,(eq m).trans counts.2.1,(eq 15).trans counts.2.2⟩

end RamifiedFifteen

open RamifiedFifteen in
/-- **Nilpotents and cyclotomic roots in the two ramified fibers at conductor fifteen.**
Let O be the ring of integers of the fifteenth cyclotomic field. Modulo three its residue ring
is the polynomial ring over the field of 81 elements modulo ε²; modulo five it is the polynomial
ring over the field of 25 elements modulo ε⁴. In the first ring the unit group is a cyclic group
of order 80 times four cyclic groups of order three. In the second it is a cyclic group of order
24 times six cyclic groups of order five. The fifteenth cyclotomic polynomial has 324 distinct
roots in the first ring: four of order five and 320 of order fifteen. In the second ring it has
31,250 distinct roots: two of order three and 31,248 of order fifteen.

Source: Tom Weston, *Algebraic Number Theory*, [Exercise 3.20, p. 75](https://drive.google.com/file/d/1GxOODZ_D4NoOrEwdINpGNeUvF4BUwGlr/view#page=75)
and [solution, p. 158](https://drive.google.com/file/d/1GxOODZ_D4NoOrEwdINpGNeUvF4BUwGlr/view#page=158).
Weston computes the factorization modulo the two primes. The ring and unit-group descriptions
and the counts by order are derived here. -/
public theorem nilpotents_and_cyclotomic_roots_in_the_two_fibers_at_conductor_fifteen
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {15} ℚ K] :
    FiberProfile (𝓞 K ⧸ Ideal.span {(3:𝓞 K)}) 3 5 2 81 4 324 4 320 ∧
      FiberProfile (𝓞 K ⧸ Ideal.span {(5:𝓞 K)}) 5 3 4 25 6 31250 2 31248 := by
  have prime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · apply assemble K 3 5 2 4 2 <;> try decide
    apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (by decide : ¬3 ∣ 5) dvd_rfl
    rw [natDegree_cyclotomic,show Nat.totient 5=4 by decide]
    change _ = orderOf (ZMod.unitOfCoprime _ (by decide : Nat.Coprime 3 5))
    symm; apply (orderOf_eq_iff (by decide)).mpr
    exact ⟨by decide +kernel,fun k hl hp => by interval_cases k <;> decide +kernel⟩
  · apply assemble K 5 3 4 2 2 <;> try decide
    apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (by decide : ¬5 ∣ 3) dvd_rfl
    rw [natDegree_cyclotomic,show Nat.totient 3=2 by decide]
    change _ = orderOf (ZMod.unitOfCoprime _ (by decide : Nat.Coprime 5 3))
    symm; apply (orderOf_eq_iff (by decide)).mpr
    exact ⟨by decide +kernel,fun k hl hp => by interval_cases k; decide +kernel⟩

end MetaMathlibExt
