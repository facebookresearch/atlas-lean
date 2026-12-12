/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

open Matrix
namespace MetaMathlibExt
namespace FiveAdicCartan

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev Z := ℤ_[5]
private abbrev k := ZMod 5
private abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R
private abbrev K := QuadraticAlgebra k 2 0
private noncomputable abbrev p (r : ℕ) : Z := 5^r
private noncomputable abbrev red := PadicInt.toZMod (p:=5)
private noncomputable abbrev redM : M Z →+* M k := red.mapMatrix
private def cart {R : Type*} [CommRing R] (a b : R) : M R := !![a,2*b;b,a]
private def off {R : Type*} [CommRing R] (x : M R) : Fin 2 → R :=
  ![x 0 0-x 1 1,x 0 1-2*x 1 0]
private def shape {R : Type*} [CommRing R] (x : M R) : Prop := x=cart (x 1 1) (x 1 0)
private lemma shp {R : Type*} [CommRing R] (x : M R) : shape x ↔ ∀ i, off x i=0 := by
  constructor
  · intro h i; rw [show x=cart (x 1 1) (x 1 0) from h]; fin_cases i <;> simp [off,cart]
  · intro h; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      first | exact sub_eq_zero.mp (h 0) | exact sub_eq_zero.mp (h 1) | rfl
private lemma cmul {R : Type*} [CommRing R] (a b c d : R) :
    cart a b*cart c d=cart (a*c+2*b*d) (a*d+b*c) := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [cart] <;> ring
private def C (R : Type*) [CommRing R] : Subring (M R) where
  carrier := {x | shape x}
  one_mem' := by apply (shp _).mpr; intro i; fin_cases i <;> simp [off]
  zero_mem' := by apply (shp _).mpr; intro i; fin_cases i <;> simp [off]
  add_mem' := by
    intro x y hx hy; rw [show x=cart _ _ from hx,show y=cart _ _ from hy]
    apply (shp _).mpr; intro i; fin_cases i <;> simp [off,cart]; ring
  neg_mem' := by
    intro x hx; rw [show x=cart _ _ from hx]
    apply (shp _).mpr; intro i; fin_cases i <;> simp [off,cart]
  mul_mem' := by intro x y hx hy; rw [show x=cart _ _ from hx,show y=cart _ _ from hy,cmul]; rfl
private noncomputable abbrev trunc (r : ℕ) := PadicInt.toZModPow (p:=5) r
private noncomputable abbrev modM (r : ℕ) : M Z →+* M (ZMod (5^r)) := (trunc r).mapMatrix
/-- The matrices whose reduction at the given depth belongs to the nonsplit Cartan subalgebra. -/
public noncomputable def order (r : ℕ) :
    letI five : Fact (Nat.Prime 5) := ⟨by decide⟩
    Subring (Matrix (Fin 2) (Fin 2) ℤ_[5]) :=
  (C (ZMod (5^r))).comap (modM r)
private lemma dvdiff (r : ℕ) (a : Z) : p r∣a ↔ trunc r a=0 := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]; norm_num [p]
private lemma mem (r : ℕ) (x : M Z) : x ∈ order r ↔ ∀ i, p r∣off x i := by
  change shape (modM r x) ↔ _; rw [shp]; apply forall_congr'; intro i; rw [dvdiff]
  fin_cases i <;> simp [off,RingHom.mapMatrix_apply,Matrix.map_apply,map_ofNat]
private lemma model (r : ℕ) (x : M Z) : x ∈ order r ↔ ∃ a b : Z, ∃ y : M Z, x=cart a b+p r • y := by
  rw [mem]; constructor
  · intro h; choose v hv using h
    have h0 : x 0 0-x 1 1=(5:Z)^r*v 0 := hv 0
    have h1 : x 0 1-2*x 1 0=(5:Z)^r*v 1 := hv 1
    exact ⟨x 1 1,x 1 0,!![v 0,v 1;0,0],by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j
      · change x 0 0=x 1 1+p r*v 0; linear_combination h0
      · change x 0 1=2*x 1 0+p r*v 1; linear_combination h1
      all_goals simp [cart]⟩
  · rintro ⟨a,b,y,rfl⟩ i; use off y i; fin_cases i <;> simp [off,cart] <;> ring
private lemma zero_level (x : M Z) : x ∈ order 0 := (mem ..).mpr (by simp [p])
private lemma nest (r : ℕ) : order (r+1)≤order r := by
  intro x hx; apply (mem ..).mpr; intro i
  exact dvd_trans (pow_dvd_pow _ (Nat.le_succ r)) ((mem ..).mp hx i)
private lemma unit_red (a : Z) : IsUnit a ↔ red a≠0 := by
  have h : red a=0 ↔ ¬IsUnit a := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal]; rfl
  tauto
private lemma red0 (a : Z) : red a=0 ↔ (5:Z)∣a := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
  rfl
private noncomputable def fieldMap (r : ℕ) : order (r+1) →+* K where
  toFun x := ⟨red (x.val 1 1),red (x.val 1 0)⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp [map_add]
  map_mul' x y := by
    obtain ⟨a,b,u,hu⟩ := (model ..).mp x.property; obtain ⟨c,d,v,hv⟩ := (model ..).mp y.property
    have R (a b : Z) (u : M Z) : redM (cart a b+p (r+1) • u)=cart (red a) (red b) := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [cart,redM,RingHom.mapMatrix_apply,Matrix.map_apply,p,
          pow_succ,map_ofNat,show (5:k)=0 by decide]
    have eq : redM (x.val*y.val)=cart (red a*red c+2*red b*red d) (red a*red d+red b*red c) := by
      rw [map_mul,hu,hv,R,R,cmul]
    have X := R a b u; rw [←hu] at X; have Y := R c d v; rw [←hv] at Y
    ext
    · change redM (x.val*y.val) 1 1=_
      change _=redM x.val 1 1*redM y.val 1 1+2*redM x.val 1 0*redM y.val 1 0
      rw [eq,X,Y]; simp [cart]
    · change redM (x.val*y.val) 1 0=_
      change _=redM x.val 1 1*redM y.val 1 0+redM x.val 1 0*redM y.val 1 1+
        0*redM x.val 1 0*redM y.val 1 0
      rw [eq,X,Y]; simp [cart]


private lemma cart_mem {R : Type*} [CommRing R] (a b : R) : cart a b ∈ C R := rfl
private lemma commute_iff {R : Type*} [CommRing R] (x : M R) :
    x*cart 0 1=cart 0 1*x ↔ shape x := by
  constructor
  · intro h; apply (shp _).mpr; intro i; fin_cases i
    · have H := congrArg (fun m : M R => m 1 0) h
      apply sub_eq_zero.mpr; simpa [Matrix.mul_apply,Fin.sum_univ_two,cart] using H.symm
    · have H := congrArg (fun m : M R => m 0 0) h
      simpa [Matrix.mul_apply,Fin.sum_univ_two,cart,off,sub_eq_zero] using H
  · intro h; rw [show x=cart _ _ from h,cmul,cmul]; simp
private lemma stable_inv {R : Type*} [CommRing R] (u : (M R)ˣ) (h : shape u.val) :
    shape (↑u⁻¹:M R) := by
  rw [←commute_iff] at h ⊢; have H := congrArg (fun a : M R => (↑u⁻¹:M R)*a*↑u⁻¹) h
  simpa only [←mul_assoc,u.inv_mul,one_mul,mul_assoc,u.mul_inv,mul_one,
    Units.inv_mul_cancel_left,Units.mul_inv_cancel_right] using H.symm
private lemma unit_iff (r : ℕ) (x : order r) : IsUnit x ↔ IsUnit x.val := by
  refine ⟨fun h => h.map (order r).subtype,fun h => ?_⟩
  let u := h.unit
  have redinv := stable_inv (Units.map (modM r).toMonoidHom u)
    (show shape (modM r u.val) from x.property)
  have meminv : (↑u⁻¹:M Z) ∈ order r := redinv
  exact ⟨⟨x,⟨_,meminv⟩,Subtype.ext u.mul_inv,Subtype.ext u.inv_mul⟩,rfl⟩
private lemma red_shape (r : ℕ) (x : order (r + 1)) :
    redM x.val = cart ((fieldMap r x).re) ((fieldMap r x).im) := by
  obtain ⟨a,b,y,h⟩ := (model ..).mp x.property
  change shape (redM x.val); rw [h]; apply (shp _).mpr; intro i
  fin_cases i <;> simp [off,cart,redM,RingHom.mapMatrix_apply,Matrix.map_apply,
    p,pow_succ,map_ofNat,show (5:k)=0 by decide]
private lemma residueUnit (r : ℕ) (x : order (r + 1)) : IsUnit x ↔ fieldMap r x ≠ 0 := by
  rw [unit_iff,Matrix.isUnit_iff_isUnit_det,unit_red,RingHom.map_det,red_shape,Matrix.det_fin_two]
  exact (by decide +kernel : ∀ a b : k, a*a-(2*b)*b≠0 ↔ (⟨a,b⟩:K)≠0) _ _
private lemma residue_sur (r : ℕ) : Function.Surjective (fieldMap r) := by
  intro a; let A := cart (a.re.val:Z) (a.im.val:Z)
  have h : A ∈ order (r+1) := (model ..).mpr ⟨a.re.val,a.im.val,0,by simp [A]⟩
  exact ⟨⟨_,h⟩,by apply QuadraticAlgebra.ext <;> simp [fieldMap,A,cart]⟩
private lemma residue_field : ∀ x : K, x≠0 → ∃ y, x*y=1 := by
  rintro ⟨a,b⟩ h
  exact (by decide +kernel : ∀ a b : k, (⟨a,b⟩:K)≠0 → ∃ c d : k, (⟨a,b⟩:K)*⟨c,d⟩=1) a b h
    |>.elim (fun c ⟨d,hd⟩ => ⟨_,hd⟩)
private lemma radical (r : ℕ) (x : order (r + 1)) :
    x ∈ Ring.jacobson (order (r + 1)) ↔ fieldMap r x = 0 := by
  rw [←Ideal.jacobson_bot,Ideal.mem_jacobson_iff]; constructor
  · intro h; by_contra nx; obtain ⟨c,hc⟩ := residue_field _ nx
    obtain ⟨y,hy⟩ := residue_sur r (-c); obtain ⟨z,hz⟩ := h y
    change z*y*x+z-1=0 at hz
    have H := congrArg (fieldMap r) hz
    simp only [map_mul,map_add,map_sub,map_zero,map_one,hy,mul_assoc,neg_mul,
      mul_comm c (fieldMap r x),hc,mul_neg,mul_one,neg_add_cancel,zero_sub] at H
    exact one_ne_zero (neg_eq_zero.mp H)
  · intro hx y; let w := y*x+1
    have e : fieldMap r w=1 := by simp [w,hx]
    have hw := (residueUnit r w).mpr (e ▸ one_ne_zero)
    let u := hw.unit; use (↑u⁻¹:order (r+1)); change _=0
    have h : (↑u⁻¹:order (r+1))*(y*x+1)=1 := u.inv_mul
    rwa [mul_add,mul_one,←mul_assoc,←sub_eq_zero] at h
private lemma five_off (x : M Z) (i : Fin 2) : off ((5:Z) • x) i=5*off x i := by
  fin_cases i <;> simp [off] <;> ring
private lemma rad_lattice (r : ℕ) (x : M Z) :
    (∃ hx : x ∈ order (r+1), (⟨x,hx⟩:order (r+1)) ∈ Ring.jacobson _) ↔
    ∃ y ∈ order r, x=(5:Z) • y := by
  constructor
  · rintro ⟨hx,hr⟩; rw [radical] at hr
    have h := red_shape r ⟨x,hx⟩; rw [hr] at h
    have div (i j : Fin 2) : (5:Z)∣x i j := (red0 _).mp (by
      have H := congrArg (fun m : M k => m i j) h
      fin_cases i <;> fin_cases j <;> simpa [cart] using H)
    choose y hy using div; let Y : M Z := y
    have he : x=(5:Z) • Y := Matrix.ext hy
    refine ⟨Y,(mem ..).mpr ?_,he⟩; intro i; obtain ⟨z,hz⟩ := (mem ..).mp hx i
    use z; rw [he,five_off] at hz
    apply mul_left_cancel₀ (show (5:Z)≠0 by norm_num)
    simpa only [p,pow_succ',mul_assoc] using hz
  · rintro ⟨y,hy,rfl⟩
    have h : (5:Z) • y ∈ order (r+1) := by
      apply (mem ..).mpr; intro i; obtain ⟨z,hz⟩ := (mem ..).mp hy i
      use z; rw [five_off,hz]; simp only [p,pow_succ',mul_assoc]
    use h; rw [radical]; apply QuadraticAlgebra.ext <;>
      simp [fieldMap,map_ofNat,show (5:k)=0 by decide]
private lemma idealizer (r : ℕ) (x : M ℚ_[5]) :
    (∀ y ∈ order r, ∃ z ∈ order r,
      x*((5:Z) • y).map PadicInt.Coe.ringHom=((5:Z) • z).map PadicInt.Coe.ringHom) ↔
    ∃ z ∈ order r, x=z.map PadicInt.Coe.ringHom := by
  constructor
  · intro h; obtain ⟨z,hz,eq⟩ := h 1 (order r).one_mem; use z,hz
    have E (y : M Z) : ((5:Z) • y).map PadicInt.Coe.ringHom=
        (5:ℚ_[5]) • y.map PadicInt.Coe.ringHom := by ext i j; rfl
    rw [E,E,mul_smul_comm] at eq
    have H : (1:M Z).map PadicInt.Coe.ringHom=1 := map_one
      (PadicInt.Coe.ringHom.mapMatrix : M Z →+* M ℚ_[5])
    rw [H,mul_one] at eq; exact (smul_right_injective (M ℚ_[5]) (by norm_num : (5:ℚ_[5])≠0)) eq
  · rintro ⟨z,hz,rfl⟩ y hy; use z*y,(order r).mul_mem hz hy
    change PadicInt.Coe.ringHom.mapMatrix z*PadicInt.Coe.ringHom.mapMatrix ((5:Z) • y)=
      PadicInt.Coe.ringHom.mapMatrix ((5:Z) • (z*y))
    rw [←map_mul,mul_smul_comm]


private lemma rIdealizer (r : ℕ) (x : M ℚ_[5]) :
    (∀ y ∈ order r, ∃ z ∈ order r,
      ((5:Z) • y).map PadicInt.Coe.ringHom*x=((5:Z) • z).map PadicInt.Coe.ringHom) ↔
    ∃ z ∈ order r, x=z.map PadicInt.Coe.ringHom := by
  constructor
  · intro h; obtain ⟨z,hz,eq⟩ := h 1 (order r).one_mem; use z,hz
    have E (y : M Z) : ((5:Z) • y).map PadicInt.Coe.ringHom=
        (5:ℚ_[5]) • y.map PadicInt.Coe.ringHom := by ext i j; rfl
    rw [E,E,smul_mul_assoc] at eq
    have H : (1:M Z).map PadicInt.Coe.ringHom=1 := map_one
      (PadicInt.Coe.ringHom.mapMatrix : M Z →+* M ℚ_[5])
    rw [H,one_mul] at eq
    exact (smul_right_injective (M ℚ_[5]) (by norm_num : (5:ℚ_[5])≠0)) eq
  · rintro ⟨z,hz,rfl⟩ y hy; use y*z,(order r).mul_mem hy hz
    change PadicInt.Coe.ringHom.mapMatrix ((5:Z) • y)*PadicInt.Coe.ringHom.mapMatrix z=_
    rw [←map_mul,smul_mul_assoc]; rfl
private noncomputable def addMap (r : ℕ) : M Z →+ (Fin 2 → ZMod (5^r)) where
  toFun x i := trunc r (off x i)
  map_zero' := by funext i; fin_cases i <;> simp [off]
  map_add' x y := by funext i; fin_cases i <;> simp [off,map_ofNat] <;> ring
private lemma addIndex (r : ℕ) : (order r).toAddSubgroup.index=(5^r)^2 := by
  have ker : (addMap r).ker=(order r).toAddSubgroup := by
    ext x; change (fun i => trunc r (off x i))=0 ↔ x ∈ order r
    rw [mem,funext_iff]; exact forall_congr' fun i => (dvdiff r _).symm
  have sur : Function.Surjective (addMap r) := by
    intro v; use !![((v 0).val:Z),((v 1).val:Z);0,0]; funext i
    fin_cases i <;> simp [addMap,off]
  rw [←ker,AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr sur,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv]
  simp [Nat.card_eq_fintype_card]
private noncomputable abbrev U (r : ℕ) := (Units.map (order r).subtype.toMonoidHom).range
private lemma umem (r : ℕ) (x : (M Z)ˣ) : x ∈ U r ↔ x.val ∈ order r := by
  constructor
  · rintro ⟨v,rfl⟩; exact v.val.property
  · intro h; let y : order r := ⟨x.val,h⟩; have u := (unit_iff r y).mpr x.isUnit
    use u.unit; apply Units.ext; exact congrArg Subtype.val u.unit_spec
private def tr {R : Type*} [CommRing R] (a b : R) : M R := !![a,b;0,1]
private def tri {R : Type*} [CommRing R] (a : Rˣ) (b : R) : (M R)ˣ :=
  ⟨tr a b,tr (↑a⁻¹) (-((↑a⁻¹:R)*b)),by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [tr,←mul_assoc],by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [tr]⟩
private lemma decompose (r : ℕ) (x : (M Z)ˣ) :
    ∃ (a : Zˣ) (b : Z) (v : (M Z)ˣ), v ∈ U r ∧ x=tri a b*v := by
  let c := x.val 1 0; let d := x.val 1 1
  have detx := (unit_red _).mp ((x.val.isUnit_iff_isUnit_det).mp x.isUnit)
  have cd : red c≠0 ∨ red d≠0 := by
    by_contra! h; apply detx
    rw [det_fin_two,map_sub,map_mul,map_mul]; change _*red d-_ * red c=0; simp [h]
  have unit : IsUnit (cart d c) := (Matrix.isUnit_iff_isUnit_det _).mpr ((unit_red _).mpr (by
    rw [det_fin_two]; change red (d*d-2*c*c)≠0; rw [map_sub,map_mul,map_mul,map_mul,map_ofNat]
    exact (by decide +kernel : ∀ c d : k, c≠0 ∨ d≠0 → d*d-2*c*c≠0) _ _ cd))
  let v := unit.unit; have hv : v.val=cart d c := unit.unit_spec
  let y := x*v⁻¹
  have eq : y*v=x := by simp [y]
  have row1 (j : Fin 2) : y.val 1 j=(1:M Z) 1 j := by
    change (x.val*(↑v⁻¹:M Z):M Z) 1 j=_
    rw [show (1:M Z)=v.val*(↑v⁻¹:M Z) from v.mul_inv.symm,Matrix.mul_apply,Matrix.mul_apply,hv]
    simp [Fin.sum_univ_two,cart,c,d]
  have ht : y.val=tr (y.val 0 0) (y.val 0 1) := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> first | rfl | exact row1 _
  have det : IsUnit (y.val 0 0) := by
    have hdet := (y.val.isUnit_iff_isUnit_det).mp y.isUnit
    rw [det_fin_two,row1 0,row1 1] at hdet; simpa using hdet
  refine ⟨det.unit,y.val 0 1,v,(umem ..).mpr ?_,?_⟩
  · rw [hv]; exact (model ..).mpr ⟨d,c,0,by simp⟩
  · have H : y=tri det.unit (y.val 0 1) := by
      apply Units.ext; change y.val=tr (↑det.unit:Z) _; rwa [det.unit_spec]
    exact eq.symm.trans (congrArg (· * v) H)
private lemma tri_cosets (r : ℕ) (a b : Zˣ) (c d : Z) :
    ((tri a c : (M Z)ˣ) : (M Z)ˣ ⧸ U r)=tri b d ↔
      trunc r (a:Z)=trunc r (b:Z) ∧ trunc r c=trunc r d := by
  rw [QuotientGroup.eq,umem]
  change shape (modM r (tr (↑a⁻¹:Z) (-((↑a⁻¹:Z)*c))*tr (b:Z) d)) ↔ _
  let A := Units.map (trunc r).toMonoidHom a
  have mapped (u v : Z) : modM r (tr u v)=tr (trunc r u) (trunc r v) := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [tr,modM,RingHom.mapMatrix_apply,Matrix.map_apply]
  rw [map_mul,mapped,mapped,shp]; constructor
  · intro h
    have eq₀ : (↑A⁻¹:ZMod (5^r))*trunc r (b:Z)=1 := by
      change trunc r (↑a⁻¹:Z)*trunc r (b:Z)=1
      apply sub_eq_zero.mp; simpa [off,tr] using h 0
    have h₁ : trunc r (↑a⁻¹:Z)*trunc r d - trunc r (↑a⁻¹:Z)*trunc r c=0 := by
      simpa [off,tr,sub_eq_add_neg] using h 1
    have eq₁ : (↑A⁻¹:ZMod (5^r))*(trunc r d-trunc r c)=0 := by
      change trunc r (↑a⁻¹:Z)*_=0; linear_combination h₁
    constructor
    · have E := congrArg (fun z => (A:ZMod (5^r))*z) eq₀
      change (A : ZMod (5^r))=trunc r (b:Z)
      simpa only [←mul_assoc,A.mul_inv,one_mul,mul_one] using E.symm
    · exact (sub_eq_zero.mp ((A⁻¹.isUnit.mul_right_inj).mp (eq₁.trans (mul_zero _).symm))).symm
  · rintro ⟨h,k⟩ i; rw [←h,←k]; fin_cases i <;> simp [off,tr,←map_mul]



private noncomputable def liftUnit (r : ℕ) (x : (ZMod (5 ^ (r + 1)))ˣ) : Zˣ := by
  let t := (x.val.val:Z)
  have primeTo : ¬5∣x.val.val :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_five (Nat.succ_pos r)).mp
    (by simp)
  have h : IsUnit t := (unit_red _).mpr (by
    rw [show red t=(x.val.val:k) from map_natCast ..,ne_eq,ZMod.natCast_eq_zero_iff]; exact primeTo)
  exact h.unit
private lemma lift_spec (r : ℕ) (x : (ZMod (5 ^ (r + 1)))ˣ) :
    trunc (r + 1) (liftUnit r x : Z) = x.val := by
  simp only [liftUnit,IsUnit.unit_spec,map_natCast,ZMod.natCast_zmod_val]
private noncomputable def cosets (r : ℕ) :
    (ZMod (5^(r+1)))ˣ × ZMod (5^(r+1)) ≃ (M Z)ˣ ⧸ U (r+1) := by
  let f := fun z : (ZMod (5^(r+1)))ˣ × ZMod (5^(r+1)) =>
    ((tri (liftUnit r z.1) (z.2.val:Z) : (M Z)ˣ) : (M Z)ˣ ⧸ U (r+1))
  apply Equiv.ofBijective f; constructor
  · rintro ⟨u,x⟩ ⟨v,y⟩ h
    obtain ⟨hu,hx⟩ := (tri_cosets ..).mp h
    rw [lift_spec,lift_spec] at hu
    exact Prod.ext (Units.ext hu) (by simpa using hx)
  · intro q; refine Quotient.inductionOn' q (fun x => ?_)
    obtain ⟨a,b,v,hv,he⟩ := decompose (r+1) x
    use (Units.map (trunc (r+1)).toMonoidHom a,trunc (r+1) b)
    trans ((tri a b : (M Z)ˣ) : (M Z)ˣ ⧸ U (r+1))
    · apply (tri_cosets ..).mpr; exact ⟨lift_spec ..,by simp⟩
    · rw [he,QuotientGroup.eq,inv_mul_cancel_left]; exact hv
private lemma unitIndex (r : ℕ) : (U (r+1)).index=20*25^r := by
  rw [Subgroup.index,←Nat.card_congr (cosets r),Nat.card_prod,Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ Nat.prime_five,
    Nat.card_eq_fintype_card,ZMod.card]
  rw [show 25=5*5 by decide,mul_pow,pow_succ]; ring
private lemma stepIndex (r : ℕ) :
    (order (r+1)).toAddSubgroup.relIndex (order r).toAddSubgroup=25 := by
  have h := AddSubgroup.relIndex_mul_index (H:=(order (r+1)).toAddSubgroup)
    (K:=(order r).toAddSubgroup) (nest r)
  rw [addIndex,addIndex] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0<(5^r)^2)
    (by rw [h,pow_succ 5 r]; ring)
private lemma autocard : Nat.card K=25 := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd (R:=k) 2 0),Nat.card_prod,
    Nat.card_eq_fintype_card,ZMod.card]

end FiveAdicCartan

open FiveAdicCartan in
/-- **The nonsplit Cartan order chain over the five-adic integers.**
In the two-by-two integral matrices let S consist of the matrices
$\begin{pmatrix}a&2b\\b&a\end{pmatrix}$ with $a,b\in\mathbb Z_5$. At depth r take S plus all
matrices divisible by 5ʳ. Depth zero is the whole matrix ring. At every positive depth the Jacobson
radical is five times the preceding order. Its residue ring is the field of twenty-five elements,
and both multiplier orders of the radical are the preceding order in the rational matrix algebra.
Each additive step has index twenty-five. At depth r+1 the unit group has index twenty times 25ʳ in
the integral general linear group.

Source: John Voight, *Quaternion Algebras*, [§24.4.9, p. 393](https://jvoight.github.io/quat-book.pdf#page=413),
Proposition 24.5.14, p. 397, and Lemma 26.6.7, pp. 433–434. The chain and its unit indices
are specialized to the unramified algebra obtained by adjoining a square root of two. -/
public theorem the_nonsplit_cartan_order_chain_over_the_five_adic_integers (r : ℕ) :
    letI primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
    let M := Matrix (Fin 2) (Fin 2) ℤ_[5]
    let ι : M →+* Matrix (Fin 2) (Fin 2) ℚ_[5] := PadicInt.Coe.ringHom.mapMatrix
    let A := order (r+1); let B := order r
    let J := fun x : M => ∃ h : x ∈ A, (⟨x,h⟩:A) ∈ Ring.jacobson A
    (∀ x : M, x ∈ B ↔ ∃ a b : ℤ_[5], ∃ y : M, x=!![a,2*b;b,a]+(5:ℤ_[5])^r • y) ∧
    (∀ x : M, J x ↔ ∃ y ∈ B, x=(5:ℤ_[5]) • y) ∧
    (∀ x, ((∀ y, J y → ∃ z, J z ∧ x*ι y=ι z) ↔ ∃ z ∈ B, x=ι z) ∧
      ((∀ y, J y → ∃ z, J z ∧ ι y*x=ι z) ↔ ∃ z ∈ B, x=ι z)) ∧
    (∃ f : A →+* QuadraticAlgebra (ZMod 5) 2 0, Function.Surjective f ∧
      (∀ x, x ∈ Ring.jacobson A ↔ f x=0)) ∧
    Nat.card (QuadraticAlgebra (ZMod 5) 2 0)=25 ∧
    (∀ x : QuadraticAlgebra (ZMod 5) 2 0, x≠0 → ∃ y, x*y=1) ∧
    A.toAddSubgroup.relIndex B.toAddSubgroup=25 ∧
    (Units.map A.subtype.toMonoidHom).range.index=20*25^r := by
  refine ⟨model r,rad_lattice r,fun x => ?_,⟨fieldMap r,residue_sur r,radical r⟩,
    autocard,residue_field,stepIndex r,unitIndex r⟩
  constructor
  · refine Iff.trans ?_ (idealizer r x)
    constructor
    · intro h y hy
      obtain ⟨z,hz,eq⟩ := h _ ((rad_lattice ..).mpr ⟨y,hy,rfl⟩)
      obtain ⟨w,hw,rfl⟩ := (rad_lattice ..).mp hz
      exact ⟨w,hw,eq⟩
    · intro h y hy
      obtain ⟨a,ha,rfl⟩ := (rad_lattice ..).mp hy
      obtain ⟨z,hz,eq⟩ := h a ha
      exact ⟨_,(rad_lattice ..).mpr ⟨z,hz,rfl⟩,eq⟩
  · refine Iff.trans ?_ (rIdealizer r x)
    constructor
    · intro h y hy
      obtain ⟨z,hz,eq⟩ := h _ ((rad_lattice ..).mpr ⟨y,hy,rfl⟩)
      obtain ⟨w,hw,rfl⟩ := (rad_lattice ..).mp hz
      exact ⟨w,hw,eq⟩
    · intro h y hy
      obtain ⟨a,ha,rfl⟩ := (rad_lattice ..).mp hy
      obtain ⟨z,hz,eq⟩ := h a ha
      exact ⟨_,(rad_lattice ..).mpr ⟨z,hz,rfl⟩,eq⟩

end MetaMathlibExt
