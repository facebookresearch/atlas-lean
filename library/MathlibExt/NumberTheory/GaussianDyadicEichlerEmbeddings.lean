/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

open Matrix
namespace MetaMathlibExt
namespace DyadicGaussian

private abbrev Z := ℤ_[2]
private abbrev M := Matrix (Fin 2) (Fin 2) Z
private noncomputable abbrev n (e : ℕ) : Z := 2^e
private lemma nz (e : ℕ) : n e≠0 := pow_ne_zero _ (by norm_num)
private noncomputable def mat (e : ℕ) (a b c d : Z) : M := !![a,b;n e*c,d]
/-- The integral matrix order with lower-left entry divisible by the chosen power of two. -/
public def eichler (e : ℕ) : Subalgebra ℤ_[2] (Matrix (Fin 2) (Fin 2) ℤ_[2]) where
  carrier := {A | (2:Z)^e ∣ A 1 0}
  zero_mem' := dvd_zero _
  add_mem' := fun hx hy => dvd_add hx hy
  one_mem' := by change _ ∣ (1:M) 1 0; simp
  mul_mem' {A B} hA hB := by
    change _ ∣ (A*B) 1 0; rw [Matrix.mul_apply,Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_right hB _)
  algebraMap_mem' r := by change _∣(algebraMap Z M r) 1 0; simp [Algebra.algebraMap_eq_smul_one]
private lemma mmem (e : ℕ) (a b c d : Z) : mat e a b c d ∈ eichler e := dvd_mul_right _ _
private noncomputable def arr (e : ℕ) (a b c : Z) := mat e a b c (-a)
private lemma compose (e : ℕ) (a b c d u v w z : Z) :
    mat e a b c d*mat e u v w z =
      mat e (a*u+n e*b*w) (a*v+b*z) (c*u+d*w) (n e*c*v+d*z) := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [mat] <;> ring
private lemma adj (e : ℕ) (a b c d s : Z) (h : (a * d - n e * b * c) * s = 1) :
    mat e a b c d*mat e (s*d) (-s*b) (-s*c) (s*a)=1 ∧
    mat e (s*d) (-s*b) (-s*c) (s*a)*mat e a b c d=1 := by
  have idm : mat e 1 0 0 1=1 := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [mat]
  rw [←idm,compose,compose]; constructor <;> congr 1 <;> first | linear_combination h | ring1
private noncomputable def matrixUnit (e : ℕ) (a b c d : Z)
    (h : IsUnit (a * d - n e * b * c)) : (eichler e)ˣ :=
  let s := (↑h.unit⁻¹ : Z)
  let p : eichler e := ⟨mat e a b c d,mmem ..⟩
  let q : eichler e := ⟨mat e (s*d) (-s*b) (-s*c) (s*a),mmem ..⟩
  have inv : (a*d-n e*b*c)*s=1 := h.unit.mul_inv
  ⟨p,q,Subtype.ext (adj e a b c d s inv).1,Subtype.ext (adj e a b c d s inv).2⟩
private def valU {e : ℕ} (u : (eichler e)ˣ) : M := (u.val : M)
private def rel (e : ℕ) (X Y : M) := ∃ u : (eichler e)ˣ, X*valU u=valU u*Y
private lemma refl (e : ℕ) (X : M) : rel e X X := ⟨1,by change X*1=1*X; simp⟩
private lemma sym {e : ℕ} {X Y : M} : rel e X Y → rel e Y X := by
  rintro ⟨u,h⟩; refine ⟨u⁻¹,?_⟩
  have l : valU u⁻¹ * valU u=1 := congrArg Subtype.val u.inv_mul
  have r : valU u * valU u⁻¹=1 := congrArg Subtype.val u.mul_inv
  calc Y*valU u⁻¹ = (valU u⁻¹*valU u)*Y*valU u⁻¹ := by rw [l,one_mul]
       _ = valU u⁻¹*X := by rw [mul_assoc (valU u⁻¹),←h,mul_assoc,mul_assoc X,r,mul_one]
private lemma trans {e : ℕ} {X Y W : M} : rel e X Y → rel e Y W → rel e X W := by
  rintro ⟨u,hu⟩ ⟨v,hv⟩; refine ⟨u*v,?_⟩; change X*(valU u*valU v)=(valU u*valU v)*W
  rw [←mul_assoc,hu,mul_assoc,hv,mul_assoc]
private lemma normal (e : ℕ) (f a b c r t : Z) (h : a ^ 2 + n e * b * c = -f ^ 2)
    (hr : r ^ 2 + n e * t = -f ^ 2) (hb : IsUnit b) (ha : n e ∣ r - a) :
    rel e (arr e a b c) (arr e r 1 t) := by
  obtain ⟨q,hq⟩ := ha
  let u := matrixUnit e b 0 q 1 (by simpa using hb)
  refine ⟨u,?_⟩; change arr e a b c*mat e b 0 q 1=mat e b 0 q 1*arr e r 1 t
  rw [arr,arr,compose,compose]; congr 1
  all_goals first | linear_combination -b*hq | linear_combination -hq
                  | linear_combination hq | ring1
                  | apply mul_left_cancel₀ (nz e); linear_combination h-hr+(r+a)*hq
private lemma lower (e : ℕ) (f a b c r t : Z) (h : a ^ 2 + n e * b * c = -f ^ 2)
    (hr : r ^ 2 + n e * t = -f ^ 2) (hc : IsUnit c) (ha : n e ∣ r + a) :
    rel e (arr e a b c) (arr e (-r) t 1) := by
  obtain ⟨q,hq⟩ := ha
  let u := matrixUnit e 1 q 0 c (by simpa using hc)
  refine ⟨u,?_⟩; change arr e a b c*mat e 1 q 0 c=mat e 1 q 0 c*arr e (-r) t 1
  rw [arr,arr,compose,compose]; congr 1
  all_goals first | linear_combination hq | linear_combination -c*hq | ring1
                  | apply mul_left_cancel₀ (nz e); linear_combination h-hr+(r-a)*hq

private lemma divisible (e : ℕ) (a b : Z) :
    n e∣a-b ↔ PadicInt.toZModPow e a=PadicInt.toZModPow e b := by
  rw [←sub_eq_zero,←map_sub,←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  norm_num [n]
private lemma nonunit (z : Z) : ¬IsUnit z ↔ (2:Z)∣z :=
  PadicInt.not_isUnit_iff.trans (PadicInt.norm_lt_one_iff_dvd z)
private lemma unit_red (z : Z) : IsUnit z ↔ PadicInt.toZMod z=1 := by
  have h : PadicInt.toZMod z=0 ↔ (2:Z)∣z := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]; norm_num
  have h' := nonunit z; have h₂ := (by decide : ∀ v : ZMod 2, v=0 ∨ v=1) (PadicInt.toZMod z)
  constructor
  · intro hu; exact h₂.resolve_left fun hz => (h'.mpr (h.mp hz)) hu
  · intro hu; by_contra hn; exact (by decide : (0:ZMod 2)≠1) ((h.mpr (h'.mp hn)).symm.trans hu)

private lemma ent {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R} (h : A = B) (i j : Fin 2) :
    A i j = B i j := congrArg (fun M => M i j) h
private abbrev F := ℚ_[2]
private abbrev base (c : Bool) : ℤ := if c then 2 else 1
private abbrev Alg (c : Bool) := QuadraticAlgebra Z (-((base c:Z)^2)) 0
private noncomputable abbrev gen (c : Bool) : Alg c := QuadraticAlgebra.omega
private abbrev Hom (c : Bool) := Alg c →ₐ[Z] M
@[expose] public def plane (e : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ_[2]) : Prop := ∀ u v : ℚ_[2],
  (∃ B ∈ eichler e, B.map PadicInt.Coe.ringHom=
      u • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2])+v • A.map PadicInt.Coe.ringHom) →
    (∃ r : ℤ_[2], (r:ℚ_[2])=u) ∧ (∃ r : ℤ_[2], (r:ℚ_[2])=v)
/-- Optimal embeddings into an integral Eichler order via intersection with the rational plane. -/
@[expose] public def Emb (c : Bool) (e : ℕ) :=
  {f : QuadraticAlgebra ℤ_[2] (-(((if c then 2 else 1 : ℤ):ℤ_[2])^2)) 0 →ₐ[ℤ_[2]]
    Matrix (Fin 2) (Fin 2) ℤ_[2] //
    Function.Injective f ∧ f QuadraticAlgebra.omega ∈ eichler e ∧
    plane e (f QuadraticAlgebra.omega)}
/-- Conjugacy by units of the matrix order. -/
public def conjugacy (c : Bool) (e : ℕ) : Setoid (Emb c e) where
  r f g := rel e (f.val QuadraticAlgebra.omega) (g.val QuadraticAlgebra.omega)
  iseqv := ⟨fun _ => refl ..,fun h => sym h,fun h g => trans h g⟩
private lemma plane_test (e : ℕ) (a b c : Z) : plane e (arr e a b c) ↔ IsUnit b ∨ IsUnit c := by
  have ns : ((n e:F))≠0 := PadicInt.coe_ne_zero.mpr (nz e)
  constructor
  · contrapose!; rintro ⟨hb,hc⟩ H
    obtain ⟨d,hd⟩ := (nonunit b).mp hb; obtain ⟨l,hl⟩ := (nonunit c).mp hc
    have half := (H (-(a:F)/2) (1/2) ⟨mat e 0 d l (-a),mmem ..,?_⟩).2
    · obtain ⟨v,hv⟩ := half
      have eq : (2:Z)*v=1 := by
        apply PadicInt.coe_inj.mp; push_cast
        rw [hv,show ((2:Z):F)=2 from PadicInt.coe_natCast 2]; norm_num
      exact (show ¬(2:Z)∣1 by rw [←nonunit]; simp) ⟨v,eq.symm⟩
    · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [arr,mat,Matrix.map_apply,hd,hl,show ((2:Z):F)=2 from PadicInt.coe_natCast 2] <;> ring
  · intro h u v given; obtain ⟨B,hB,eq⟩ := given
    have diag : ((B 0 0:Z):F)=u+v*a := by simpa [mat,arr,Matrix.map_apply] using ent eq 0 0
    have source : ∃ t : Z, (t:F)=v := by
      rcases h with ⟨t,ht⟩|⟨t,ht⟩
      · have H : ((B 0 1:Z):F)=v*b := by
          simpa [mat,arr,Matrix.map_apply,Matrix.one_apply] using ent eq 0 1
        exact ⟨B 0 1*↑t⁻¹,by push_cast; rw [H,←ht,mul_assoc,←PadicInt.coe_mul,t.mul_inv]; simp⟩
      · obtain ⟨l,hl⟩ := hB
        have H : ((B 1 0:Z):F)=v*((n e:F)*(c:F)) := by
          simpa [mat,arr,Matrix.map_apply,Matrix.one_apply] using ent eq 1 0
        rw [hl,PadicInt.coe_mul,mul_left_comm] at H
        have H' := mul_left_cancel₀ ns H
        exact ⟨l*↑t⁻¹,by push_cast; rw [H',←ht,mul_assoc,←PadicInt.coe_mul,t.mul_inv]; simp⟩
    obtain ⟨t,ht⟩ := source; exact ⟨⟨B 0 0-t*a,by push_cast; rw [ht,diag]; ring⟩,t,ht⟩
private lemma no_scalar (f : Bool) (a : Z) : a^2≠ -((base f:Z)^2) := by
  intro h; have eq := congrArg (PadicInt.toZModPow (p:=2) 4) h
  cases f <;> simp only [base,Bool.false_eq_true,ite_false,ite_true,Int.cast_ofNat,Int.cast_one,
    map_neg,map_pow,map_ofNat,map_one] at eq
  · exact (by decide +kernel : ∀ a : ZMod 16, a^2≠ -(1^2)) _ eq
  · exact (by decide +kernel : ∀ a : ZMod 16, a^2≠ -(2^2)) _ eq
private lemma unpack {e : ℕ} {f : Bool} (φ : Emb f e) : ∃ a b c : Z,
    φ.val QuadraticAlgebra.omega=arr e a b c ∧ a^2+n e*b*c= -((base f:Z)^2) ∧
      (IsUnit b ∨ IsUnit c) := by
  let X := φ.val QuadraticAlgebra.omega; let a := X 0 0; let b := X 0 1; let d := X 1 1
  obtain ⟨c,hc⟩ := φ.property.2.1
  have xx : X*X= -((base f:Z)^2) • (1:M) := by
    have h := ((QuadraticAlgebra.lift (R:=Z) (A:=M)).symm φ.val).property
    simpa [X] using h
  have H : a^2+n e*b*c= -((base f:Z)^2) := by
    simpa [X,a,b,Matrix.mul_apply,Fin.sum_univ_two,hc,sq,mul_left_comm,mul_assoc] using
      ent xx 0 0
  have B : b*(a+d)=0 := by
    simpa [a,b,d,mul_add,Matrix.mul_apply,Fin.sum_univ_two,mul_comm,Matrix.one_apply] using
      ent xx 0 1
  have nb : b≠0 := by intro he; rw [he,mul_zero,zero_mul,add_zero] at H; exact no_scalar f a H
  have D : d= -a := by linear_combination (mul_eq_zero.mp B).resolve_left nb
  have E : X=arr e a b c := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      first | rfl | exact hc | exact D
  exact ⟨a,b,c,E,H,(plane_test e a b c).mp (by rw [←E]; exact φ.property.2.2)⟩

private noncomputable def make {f : Bool} (e : ℕ) (a b c : Z)
    (h : a ^ 2 + n e * b * c = -((base f : Z) ^ 2)) (hu : IsUnit b ∨ IsUnit c) : Emb f e := by
  let X := arr e a b c
  have scalar (z : Z) (i j : Fin 2) : (z • (1:M)) i j= z*((1:M) i j) := rfl
  have sq : X*X=(-((base f:Z)^2)) • (1:M)+(0:Z) • X := by
    rw [zero_smul,add_zero]; apply Matrix.ext; intro i j; rw [scalar]
    cases f <;> fin_cases i <;> fin_cases j <;>
      norm_num [X,arr,mat,n,base,Matrix.one_apply] at h ⊢ <;>
      first | linear_combination h | ring1
  let φ : Hom f := QuadraticAlgebra.lift ⟨X,sq⟩
  have gen_eq : φ QuadraticAlgebra.omega=X := by simp [φ]
  refine ⟨φ,?_,gen_eq.symm ▸ mmem ..,gen_eq.symm ▸ (plane_test ..).mpr hu⟩
  apply (injective_iff_map_eq_zero φ).mpr; intro x hx
  change x.re • (1:M)+x.im • X=0 at hx
  have im : x.im=0 := by
    rcases hu with h|h
    · have H := ent hx 0 1; simpa [X,arr,mat,Matrix.one_apply,h.ne_zero] using H
    · have H := ent hx 1 0; simpa [X,arr,mat,Matrix.one_apply,h.ne_zero,nz] using H
  have H : x.re=0 := by simpa [im,X,arr,mat] using ent hx 0 0
  exact QuadraticAlgebra.ext H im
private lemma make_gen {f : Bool} (e : ℕ) (a b c : Z) (h hu) :
    (make (f:=f) e a b c h hu).val QuadraticAlgebra.omega=arr e a b c := by simp [make]

private def count (f : Bool) (e : ℕ) : ℕ := if f then [1,2,3,2][e]?.getD 0 else [1,1][e]?.getD 0
private abbrev Row := Fin 3 → ℤ
private def row (f : Bool) (e j : ℕ) : Row :=
  match f,e,j with
  | false,0,_ => ![0,1,-1]
  | false,1,_ => ![1,1,-1]
  | true,0,_ => ![0,1,-4]
  | true,1,0 => ![0,1,-2]
  | true,1,_ => ![0,-2,1]
  | true,2,0 => ![0,1,-1]
  | true,2,1 => ![2,1,-2]
  | true,2,_ => ![-2,-2,1]
  | true,3,0 => ![2,1,-1]
  | true,3,_ => ![6,1,-5]
  | _,_,_ => 0
private lemma small {e : ℕ} {f : Bool} {a b c : Z}
    (h : a ^ 2 + n e * b * c = -((base f : Z) ^ 2)) : e < 4 := by
  by_contra! he; obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  have eq := congrArg (PadicInt.toZModPow (p:=2) 4) h
  have z : (2:ZMod 16)^4=0 := by decide
  simp only [n,pow_add,map_add,map_mul,map_pow,
    map_ofNat,map_neg,map_intCast,z,zero_mul,add_zero] at eq
  cases f <;> first
    | exact (by decide +kernel : ∀ a : ZMod 16, a^2≠ -((1:ℤ):ZMod 16)^2) _ eq
    | exact (by decide +kernel : ∀ a : ZMod 16, a^2≠ -((2:ℤ):ZMod 16)^2) _ eq
private lemma under (f : Bool) {e : ℕ} (j : Fin (count f e)) : e<4 := by
  by_contra! h; obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have zero : count f (4+k)=0 := by rw [Nat.add_comm]; cases f <;> rfl
  exact Nat.not_lt_zero j.val (j.isLt.trans_le zero.le)
private lemma row_laws (f : Bool) (e : ℕ) (j : Fin (count f e)) :
    let v := row f e j
    (v 0)^2+2^e*v 1*v 2= -(base f)^2 ∧ (v 1=1 ∨ v 2=1) :=
  (by decide +kernel : ∀ (f : Bool) (e : Fin 4) (j : Fin (count f e)),
    let v := row f e j;
    (v 0)^2+(2:ℤ)^e.val*v 1*v 2= -(base f)^2 ∧ (v 1=1 ∨ v 2=1)) f ⟨e,under f j⟩ j
private noncomputable def canonical (f : Bool) (e : ℕ) (j : Fin (count f e)) : Emb f e :=
  let v := row f e j
  make e (v 0) (v 1) (v 2) (by
      simpa only [map_add,map_pow,map_mul,map_neg,map_ofNat,eq_intCast] using
        congrArg (Int.castRingHom Z) (row_laws f e j).1)
    (by rcases (row_laws f e j).2 with h|h <;> simp [v,h])
private lemma cg (f : Bool) (e : ℕ) (j : Fin (count f e)) :
    (canonical f e j).val QuadraticAlgebra.omega =
      arr e (row f e j 0) (row f e j 1) (row f e j 2) := by
  unfold canonical; apply make_gen
private lemma flip0 (r t : Z) : rel 0 (arr 0 (-r) t 1) (arr 0 r 1 t) := by
  let u := matrixUnit 0 0 1 1 0 (by simp [n])
  refine ⟨u,?_⟩; change arr 0 (-r) t 1*mat 0 0 1 1 0=mat 0 0 1 1 0*arr 0 r 1 t
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [mat,arr,n]
private abbrev R := ZMod 16
private noncomputable abbrev red := PadicInt.toZModPow (p:=2) 4
private lemma parity (z : Z) : IsUnit z ↔ Odd (red z).val := by
  have mod16 : n 4∣z-((red z).val:Z) := (divisible 4 ..).mpr (by simp [red])
  obtain ⟨w,hw⟩ := mod16
  have eq : PadicInt.toZMod z=((red z).val:ZMod 2) := by
    have h := congrArg (PadicInt.toZMod (p:=2)) hw
    change PadicInt.toZMod (z-((red z).val:Z))=PadicInt.toZMod ((2:Z)^4*w) at h
    simpa only [map_sub,map_natCast,map_mul,map_pow,map_ofNat,show (2:ZMod 2)=0 by decide,
      zero_pow (by decide : 4≠0),zero_mul,sub_eq_zero] using h
  rw [unit_red,eq]; exact (by decide +kernel : ∀ x : R, (x.val:ZMod 2)=1 ↔ Odd x.val) _
private def valid (f : Bool) (e : Fin 4) (a b c : R) : Bool :=
  decide (a^2+(2:R)^e.val*b*c= -((base f:R)^2) ∧ (Odd b.val ∨ Odd c.val))
private def fitsRow (f : Bool) (e : Fin 4) (a b c : R) (j : Fin (count f e)) : Bool :=
  decide ((2^e.val:ℤ)∣(a.val:ℤ)-row f e j 0 ∧
      ((Odd b.val ∧ row f e j 1=1) ∨ (Odd c.val ∧ (row f e j 2=1 ∨ e=0))))
private def found (f : Bool) (e : Fin 4) (a b c : R) : Bool :=
  (List.finRange (count f e)).any (fitsRow f e a b c)
private lemma root_lookup (f : Bool) (e : Fin 4) (a b c : R)
    (h : a ^ 2 + (2 : R) ^ e.val * b * c = -((base f : R) ^ 2)) (u : Odd b.val ∨ Odd c.val) :
    ∃ j : Fin (count f e), (2^e.val:ℤ)∣(a.val:ℤ)-row f e j 0 ∧
      ((Odd b.val ∧ row f e j 1=1) ∨ (Odd c.val ∧ (row f e j 2=1 ∨ e=0))) := by
  have all (f : Bool) (e : Fin 4) : ∀ a b c, valid f e a b c=true → found f e a b c=true := by
    cases f <;> fin_cases e <;> decide +kernel
  have hh := all f e a b c (by simpa [valid] using And.intro h u)
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hh; exact ⟨j,of_decide_eq_true hj⟩
private lemma cover (f : Bool) (e : ℕ) (φ : Emb f e) :
    ∃ j, (conjugacy f e).r φ (canonical f e j) := by
  obtain ⟨a,b,c,eq,h,hu⟩ := unpack φ
  let k : Fin 4 := ⟨e,small h⟩
  have hh := congrArg red h
  simp only [map_add,map_pow,map_mul,map_intCast,map_neg,map_ofNat,n] at hh
  obtain ⟨j,div,hj⟩ := root_lookup f k (red a) (red b) (red c) hh
    (hu.imp (parity b).mp (parity c).mp)
  use j; change rel e _ _; rw [eq,cg]
  let v := row f e j
  have lift : n e∣a-(v 0:Z) := by
    have d := (divisible 4 a ((red a).val:Z)).mpr (by simp [red])
    have d₁ := dvd_trans (pow_dvd_pow (2:Z) (show e≤4 from k.isLt.le)) d
    have d₂ : n e∣((red a).val:Z)-(v 0:Z) := by
      obtain ⟨q,hq⟩ := div; use (q:Z)
      simpa only [map_sub,map_natCast,map_mul,map_pow,map_ofNat,eq_intCast] using
        congrArg (Int.castRingHom Z) hq
    convert dvd_add d₁ d₂ using 2; ring
  have he : (v 0:Z)^2+n e*(v 1:Z)*(v 2:Z)= -((base f:Z)^2) := by
    simpa only [map_add,map_pow,map_mul,map_neg,map_ofNat,eq_intCast] using
      congrArg (Int.castRingHom Z) (row_laws f e j).1
  change rel e (arr e a b c) (arr e (v 0) (v 1) (v 2))
  rcases hj with ⟨ub,one⟩|⟨uc,one|zero⟩
  · have o : (v 1:Z)=1 := by exact_mod_cast one
    rw [o] at he ⊢
    exact normal e _ _ _ _ _ _ h (by simpa using he) ((parity _).mpr ub)
      (by rwa [←dvd_neg,neg_sub])
  · have o : (v 2:Z)=1 := by exact_mod_cast one
    rw [o] at he ⊢
    simpa using lower e _ _ _ _ (-(v 0:Z)) (v 1) h (by simpa using he)
      ((parity _).mpr uc) (by simpa [sub_eq_neg_add,add_comm] using lift)
  · have ev : e=0 := congrArg Fin.val zero
    subst e; have jz : (j:ℕ)=0 := by have := j.isLt; cases f <;> simp [count,k] at this <;> omega
    have h₁ : v 0=0 ∧ v 1=1 := by dsimp [v]; rw [jz]; cases f <;> decide
    have o : (v 1:Z)=1 := by exact_mod_cast h₁.2
    rw [o] at he ⊢
    refine trans (lower 0 _ _ _ _ (v 0) (v 2) h (by simpa using he)
      ((parity _).mpr uc) (by simp [n])) (flip0 ..)


private lemma invariants {e : ℕ} (pos : e ≠ 0) {a b c r t l : Z}
    (h : rel e (arr e a b c) (arr e r t l)) : n e∣a-r ∧ PadicInt.toZMod b=PadicInt.toZMod t := by
  obtain ⟨u,H⟩ := h; let P := valU u; let v := P 0 0; let w := P 0 1; let z := P 1 1
  obtain ⟨j,hj⟩ := u.val.property
  change P 1 0=n e*j at hj
  have eq : P=mat e v w j z := by
    apply Matrix.ext; intro i k; fin_cases i <;> fin_cases k <;> first | rfl | exact hj
  change arr e a b c*P=P*arr e r t l at H; rw [eq] at H
  have hu : IsUnit P.det := Matrix.isUnit_det_of_right_inverse (B:=valU u⁻¹)
    (congrArg Subtype.val u.mul_inv)
  have ht := (unit_red _).mp hu
  rw [eq,Matrix.det_fin_two] at ht
  change PadicInt.toZMod (v*z-w*(n e*j))=1 at ht
  have hz : PadicInt.toZMod (n e)=0 := by simp [n,map_ofNat,show (2:ZMod 2)=0 by decide,pos]
  simp only [map_sub,map_mul,hz,zero_mul,mul_zero,sub_zero] at ht
  have H₁ := (by decide +kernel : ∀ a b : ZMod 2, a*b=1 → a=1 ∧ b=1) _ _ ht
  obtain ⟨g,hg⟩ := (unit_red _).mpr H₁.1
  have a0 := ent H 0 0; have a1 := ent H 0 1
  simp only [arr,mat,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at a0 a1
  have expr : (a-r)*v=n e*(w*l-b*j) := by linear_combination a0
  have dv : n e∣a-r := ⟨(w*l-b*j)*↑g⁻¹,by rw [←mul_assoc,←expr,←hg,mul_assoc,g.mul_inv,mul_one]⟩
  refine ⟨dv,?_⟩
  obtain ⟨m,hm⟩ := dv; have hm' := congrArg PadicInt.toZMod hm
  simp only [map_sub,map_mul,hz,zero_mul,sub_eq_zero] at hm'
  have eq' := congrArg PadicInt.toZMod a1
  simp only [map_add,map_mul,map_neg,H₁.1,H₁.2,one_mul,mul_one,hm'] at eq'
  exact (by decide +kernel : ∀ r w b t : ZMod 2, r*w+b=t+w*(-r) → b=t) _ _ _ _ eq'
private lemma separate (f : Bool) (e : ℕ) {i j : Fin (count f e)}
    (h : (conjugacy f e).r (canonical f e i) (canonical f e j)) : i=j := by
  by_cases he : e=0
  · subst e; apply Fin.ext; have a := i.isLt; have b := j.isLt
    cases f <;> simp [count] at a b <;> omega
  change rel e _ _ at h; rw [cg,cg] at h
  obtain ⟨dv,hu⟩ := invariants he h
  have eq := (divisible e ..).mp dv
  simp only [map_intCast] at eq hu
  have table (f : Bool) (e : Fin 4) (i j : Fin (count f e)) :
      (row f e i 0:ZMod (2^e.val))=(row f e j 0) → (row f e i 1:ZMod 2)=(row f e j 1) → i=j := by
    cases f <;> fin_cases e <;> revert i j <;> decide +kernel
  exact table f ⟨e,under f i⟩ i j eq hu
private noncomputable def classes (f : Bool) (e : ℕ) : Fin (count f e) ≃ Quotient (conjugacy f e) :=
  Equiv.ofBijective (fun j => Quotient.mk (conjugacy f e) (canonical f e j))
    ⟨fun _ _ h => separate f e (Quotient.exact h),fun q => Quotient.inductionOn q fun φ => by
      obtain ⟨j,h⟩ := cover f e φ; exact ⟨j,(Quotient.sound h).symm⟩⟩

end DyadicGaussian

open DyadicGaussian in
/-- **Gaussian optimal embeddings in the dyadic Eichler tower.**
For each nonnegative exponent e, take the order of integral two-by-two matrices over the dyadic
integers whose lower-left entry is divisible by 2ᵉ. Count embeddings up to conjugacy by its
units, requiring that the rational Gaussian plane intersect the matrix order in precisely the
embedded quadratic order. For the dyadic Gaussian integers the counts are one at exponents
zero and one, and zero afterwards. For the order generated by twice the square root of minus
one the counts are one, two, three and two at exponents zero through three, and zero afterwards.

Source: John Voight, *Quaternion Algebras*, [§30.6, pp. 542–544](https://jvoight.github.io/quat-book.pdf#page=562).
Example 30.6.14 treats the full Gaussian order; the conductor-two counts are derived here. -/
public theorem gaussian_optimal_embeddings_in_the_dyadic_eichler_tower (e : ℕ) :
    Nat.card (Quotient (conjugacy false e))=[1,1][e]?.getD 0 ∧
    Nat.card (Quotient (conjugacy true e))=[1,2,3,2][e]?.getD 0 := by
  constructor
  · rw [←Nat.card_congr (classes false e),Nat.card_fin]; rfl
  · rw [←Nat.card_congr (classes true e),Nat.card_fin]; rfl

end MetaMathlibExt
