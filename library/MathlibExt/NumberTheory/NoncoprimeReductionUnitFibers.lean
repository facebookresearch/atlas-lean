/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
private abbrev cm (m n : ℕ) := ZMod.castHom (dvd_mul_right m n) (ZMod m)
private abbrev cn (m n : ℕ) := ZMod.castHom (dvd_mul_left n m) (ZMod n)
/-- Reduction modulo each factor, without a coprimality assumption. -/
public def pairedReduction (m n : ℕ) : ZMod (m*n) →+* ZMod m × ZMod n :=
  (cm m n).prod (cn m n)
/-- Reduction of the unit group to the pair of unit groups. -/
public def pairedUnitReduction (m n : ℕ) : (ZMod (m*n))ˣ →* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.map (cm m n).toMonoidHom).prod (Units.map (cn m n).toMonoidHom)
private abbrev compatible {m n : ℕ} (a : ZMod m) (b : ZMod n) :=
  ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (m.gcd n)) a =
    ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (m.gcd n)) b
private lemma char (m n : ℕ) (M : m ≠ 0) (N : n ≠ 0) (a : ZMod m) (b : ZMod n) :
    (∃ z, pairedReduction m n z=(a,b)) ↔ compatible a b := by
  let parML : NeZero m := ⟨M⟩; let parNR : NeZero n := ⟨N⟩
  constructor
  · rintro ⟨z,eq⟩; obtain ⟨t,rfl⟩ := ZMod.intCast_surjective z
    have h1 := congrArg Prod.fst eq; have h2 := congrArg Prod.snd eq
    change cm m n (t:ZMod (m*n))=a at h1; change cn m n (t:ZMod (m*n))=b at h2
    rw [map_intCast] at h1 h2; rw [← h1,← h2]; simp [compatible]
  · intro e; have H : a.val ≡ b.val [MOD m.gcd n] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      calc (a.val:ZMod (m.gcd n)) = ZMod.castHom (Nat.gcd_dvd_left m n) _ a := by
               conv_rhs => arg 2; rw [← ZMod.natCast_zmod_val a]
               rw [map_natCast]
           _ = _ := e
           _ = (b.val:ZMod (m.gcd n)) := by
               conv_lhs => arg 2; rw [← ZMod.natCast_zmod_val b]
               rw [map_natCast]
    obtain ⟨z,hz⟩ := Nat.chineseRemainder' H
    refine ⟨z,Prod.ext ?_ ?_⟩
    · change cm m n _ = a; rw [map_natCast,← ZMod.natCast_zmod_val a]
      exact (ZMod.natCast_eq_natCast_iff ..).mpr hz.1
    · change cn m n _ = b; rw [map_natCast,← ZMod.natCast_zmod_val b]
      exact (ZMod.natCast_eq_natCast_iff ..).mpr hz.2
private lemma zeroCrit (m n : ℕ) (z : ℤ) : pairedReduction m n (z:ZMod (m*n))=0 ↔
    (m.lcm n:ℤ) ∣ z := by
  rw [Prod.ext_iff]; change cm m n _=0 ∧ cn m n _=0 ↔ _
  rw [map_intCast,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun h ↦ Int.coe_lcm_dvd h.1 h.2,fun h ↦
    ⟨(Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left ..)).trans h,
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right ..)).trans h⟩⟩
private def linear (m n : ℕ) : ℤ →+ ZMod (m*n) where
  toFun z := (m.lcm n:ZMod (m*n))*(z:ℤ)
  map_zero' := by simp
  map_add' := fun _ _ ↦ by simp [mul_add]
private def param (m n : ℕ) : ZMod (m.gcd n) →+ ZMod (m*n) :=
  ZMod.lift _ ⟨linear m n,by
    change (_:ZMod (m*n))*((m.gcd n:ℤ):ZMod (m*n))=0
    rw [Int.cast_natCast,← Nat.cast_mul,Nat.mul_comm (m.lcm n) (m.gcd n),
      Nat.gcd_mul_lcm,ZMod.natCast_self]⟩
private lemma paramZ (m n : ℕ) (t : ℤ) : param m n (t:ZMod (m.gcd n)) = ((m.lcm n:ℤ)*t:ℤ) := by
  simp only [param,ZMod.lift_coe,Int.cast_mul,Int.cast_natCast]; rfl
private lemma parametrizes (m n : ℕ) (M : 0 < m) (N : 0 < n) :
    Function.Injective (param m n) ∧
    (∀ z, pairedReduction m n z=0 ↔ ∃ t,param m n t=z) := by
  have times : ((m*n:ℕ):ℤ)=(m.gcd n:ℤ)*(m.lcm n:ℤ) := by exact_mod_cast (Nat.gcd_mul_lcm m n).symm
  have lpos : (m.lcm n:ℤ)≠0 := by exact_mod_cast Nat.lcm_ne_zero M.ne' N.ne'
  constructor
  · apply (AddMonoidHom.ker_eq_bot_iff ..).mp; apply le_antisymm _ bot_le
    intro u h; obtain ⟨z,rfl⟩ := ZMod.intCast_surjective u
    change (z:ZMod (m.gcd n))=0; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change param m n _=0 at h
    rw [paramZ,ZMod.intCast_zmod_eq_zero_iff_dvd,times,mul_comm (m.gcd n:ℤ)] at h
    exact (mul_dvd_mul_iff_left lpos).mp h
  · intro z; obtain ⟨a,rfl⟩ := ZMod.intCast_surjective z; rw [zeroCrit]; constructor
    · rintro ⟨t,rfl⟩; exact ⟨t,paramZ m n t⟩
    · rintro ⟨u,e⟩; obtain ⟨t,rfl⟩ := ZMod.intCast_surjective u
      rw [paramZ] at e; have d := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp e)
      have div : (m.lcm n:ℤ)∣((m*n:ℕ):ℤ) := times ▸ dvd_mul_left ..
      have H := div.trans d; exact (dvd_sub_left (dvd_mul_right (m.lcm n:ℤ) t)).mp H
private lemma squareZero (m n : ℕ) (x y : ZMod (m.gcd n)) : param m n x*param m n y=0 := by
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective x; obtain ⟨v,rfl⟩ := ZMod.intCast_surjective y
  rw [paramZ,paramZ,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have d := (Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left m n)
  obtain ⟨r,e⟩ := d; refine ⟨(r:ℤ)*u*v,?_⟩
  have mul : ((m*n:ℕ):ℤ)=(m.gcd n:ℤ)*(m.lcm n:ℤ) := by exact_mod_cast (Nat.gcd_mul_lcm m n).symm
  rw [mul]; have h : (m.lcm n:ℤ)=(m.gcd n:ℤ)*r := by exact_mod_cast e
  rw [h]; ring
private lemma fiber (m n : ℕ) (M : 0 < m) (N : 0 < n) (a : ZMod m) (b : ZMod n) :
    Nat.card {x // pairedReduction m n x=(a,b)}=if compatible a b then m.gcd n else 0 := by
  classical
  let fiberGcdNZ : NeZero (m.gcd n) := ⟨(Nat.gcd_pos_of_pos_left n M).ne'⟩
  obtain ⟨inj,ran⟩ := parametrizes m n M N
  by_cases h : compatible a b
  · rw [ite_eq_left h]; obtain ⟨v,hv⟩ := (char m n M.ne' N.ne' a b).mpr h
    let f (t : ZMod (m.gcd n)) : {x // pairedReduction m n x=(a,b)} :=
      ⟨v+param m n t,by rw [map_add,hv,(ran _).mpr ⟨_,rfl⟩,add_zero]⟩
    have bij : Function.Bijective f := by
      constructor
      · intro t s eq; exact inj (add_left_cancel (congrArg Subtype.val eq))
      · rintro ⟨x,hx⟩; obtain ⟨t,ht⟩ := (ran (x-v)).mp (by rw [map_sub,hx,hv,sub_self])
        exact ⟨t,Subtype.ext (by change v+param m n t=x; rw [ht]; abel)⟩
    rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,ZMod.card]
  · rw [ite_eq_right h]; apply Nat.card_eq_zero.mpr; left
    exact ⟨fun x ↦ h ((char m n M.ne' N.ne' a b).mp ⟨x.val,x.property⟩)⟩
private lemma isUnitLift (m n : ℕ) (M : 0 < m) (N : 0 < n) (x : ZMod (m * n))
    (a : (ZMod m)ˣ) (b : (ZMod n)ˣ) (h : pairedReduction m n x = (a.val, b.val)) : IsUnit x := by
  let prodNZ : NeZero (m*n) := ⟨Nat.mul_ne_zero M.ne' N.ne'⟩
  rw [← ZMod.natCast_zmod_val x] at h ⊢; rw [ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_right]
  have u := congrArg Prod.fst h; have v := congrArg Prod.snd h
  change cm m n _ = a.val at u; change cn m n _ = b.val at v
  rw [map_natCast] at u v; exact ⟨(ZMod.isUnit_iff_coprime ..).mp (u ▸ a.isUnit),
    (ZMod.isUnit_iff_coprime ..).mp (v ▸ b.isUnit)⟩
private lemma unitFiber (m n : ℕ) (M : 0 < m) (N : 0 < n) (a : (ZMod m)ˣ) (b : (ZMod n)ˣ) :
    Nat.card {u // pairedUnitReduction m n u=(a,b)}=
      if compatible a.val b.val then m.gcd n else 0 := by
  classical
  let eqv : {u // pairedUnitReduction m n u=(a,b)} ≃ {x // pairedReduction m n x=(a.val,b.val)} :=
    { toFun := fun u ↦ ⟨u.val.val,Prod.ext (congrArg (fun p ↦ (p.1:(ZMod m)ˣ).val) u.2)
        (congrArg (fun p ↦ (p.2:(ZMod n)ˣ).val) u.2)⟩
      invFun := fun x ↦ ⟨(isUnitLift m n M N _ a b x.2).unit,Prod.ext
        (Units.ext (congrArg Prod.fst x.2)) (Units.ext (congrArg Prod.snd x.2))⟩
      left_inv := fun u ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eqv,fiber _ _ M N]
private lemma unitIso (m n : ℕ) (M : 0 < m) (N : 0 < n) :
    ∃ e : Multiplicative (ZMod (m.gcd n)) ≃* (pairedUnitReduction m n).ker,
      ∀ t : ℤ, ((e (Multiplicative.ofAdd (t:ZMod (m.gcd n)))).val:ZMod (m*n))=1+(m.lcm n:ℤ)*t := by
  obtain ⟨inj,ran⟩ := parametrizes m n M N
  let u (t : ZMod (m.gcd n)) : (ZMod (m*n))ˣ :=
    ⟨1+param m n t,1-param m n t,by linear_combination -(squareZero m n t t),
      by linear_combination -(squareZero m n t t)⟩
  let f (k : Multiplicative (ZMod (m.gcd n))) : (pairedUnitReduction m n).ker :=
    ⟨u k.toAdd,by
      have h := (ran _).mpr ⟨k.toAdd,rfl⟩
      apply Prod.ext <;> apply Units.ext
      · change cm m n (1+_)=1
        rw [map_add,map_one,show cm m n _=0 from congrArg Prod.fst h,add_zero]
      · change cn m n (1+_)=1
        rw [map_add,map_one,show cn m n _=0 from congrArg Prod.snd h,add_zero]⟩
  have mul (v w) : f (v*w)=f v*f w := by
    apply Subtype.ext; apply Units.ext
    change 1+param m n (v.toAdd+w.toAdd)=(1+param m n v.toAdd)*(1+param m n w.toAdd)
    rw [map_add]; linear_combination -(squareZero m n v.toAdd w.toAdd)
  have bij : Function.Bijective f := by
    constructor
    · intro t s eq; apply Multiplicative.toAdd.injective; apply inj; apply add_left_cancel (a:=1)
      exact congrArg (fun v : (pairedUnitReduction m n).ker ↦ v.val.val) eq
    · rintro ⟨w,hw⟩; have h : pairedReduction m n (w.val-1)=0 := by
        rw [map_sub,map_one,sub_eq_zero]; exact Prod.ext
          (congrArg (fun v ↦ (v.1:(ZMod m)ˣ).val) hw) (congrArg (fun v ↦ (v.2:(ZMod n)ˣ).val) hw)
      obtain ⟨t,ht⟩ := (ran _).mp h; refine ⟨Multiplicative.ofAdd t,Subtype.ext (Units.ext ?_)⟩
      change 1+param m n t=w.val; rw [ht]; abel
  let hom : Multiplicative (ZMod (m.gcd n)) →* (pairedUnitReduction m n).ker :=
    { toFun := f, map_one' := by apply Subtype.ext; apply Units.ext; change 1+param m n 0=1; simp
      map_mul' := mul }
  refine ⟨MulEquiv.ofBijective hom bij,?_⟩
  intro t; change 1+param m n (t:ZMod (m.gcd n))=_; rw [paramZ]; push_cast; rfl

private lemma sharing (k : ℕ) : (k%7=6 ∧ k%6=2 ∧ k%5=1 ∧ k%4=0) ↔ k%420=356 := by
  have eq (d : ℕ) (h : d∣420) : k%420%d=k%d := Nat.mod_mod_of_dvd _ h
  rw [← eq 7 (by decide),← eq 6 (by decide),← eq 5 (by decide),← eq 4 (by decide)]
  exact (by decide +kernel : ∀ j : Fin 420,
    (j.val%7=6 ∧ j.val%6=2 ∧ j.val%5=1 ∧ j.val%4=0) ↔ j.val=356)
    ⟨_,Nat.mod_lt _ (by decide)⟩
/-- **The square-zero kernel and unit fibers of noncoprime Chinese remaindering.**
For positive moduli, a pair of residues lifts precisely when its two reductions modulo their
greatest common divisor agree. Each compatible pair has that many lifts, also for units.
Products of kernel elements vanish. The kernel on units is isomorphic to the additive residues
modulo the greatest common divisor: the class of $t$ maps to $1+\operatorname{lcm}(m,n)\,t$. In
the book-sharing example the least admissible total is 356 and all totals are congruent to it
modulo 420.

Source: posed as an exercise in William Stein, *Elementary Number Theory: Primes,
Congruences, and Secrets*, §2.6, Exercises 2.16–2.17, p. 46,
<https://wstein.org/ent/ent.pdf#page=53>. The kernel structure, fiber counts and complete
class in the example are derived. -/
public theorem noncoprime_reduction_square_zero_unit_fibers (m n : ℕ) (M : 0 < m) (N : 0 < n) :
    let g := m.gcd n; let L := m.lcm n; let f := pairedReduction m n
    let C (a : ZMod m) (b : ZMod n) := ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod g) a =
      ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod g) b
    (∀ a b,(∃ z,f z=(a,b)) ↔ C a b) ∧
    (∀ a b,Nat.card {x // f x=(a,b)}=if C a b then g else 0) ∧
    (∀ z : ZMod (m*n),f z=0 ↔ ∃ t : ℤ,z=(L:ℤ)*t) ∧
    (∀ x y : ZMod (m*n),f x=0 → f y=0 → x*y=0) ∧
    (∀ (a : (ZMod m)ˣ) (b : (ZMod n)ˣ), Nat.card {u // pairedUnitReduction m n u=(a,b)}=
      if C a.val b.val then g else 0) ∧
    (∃ e : Multiplicative (ZMod g) ≃* (pairedUnitReduction m n).ker,
      ∀ t : ℤ, ((e (Multiplicative.ofAdd (t:ZMod g))).val:ZMod (m*n))=1+(L:ℤ)*t) ∧
    (Function.Bijective f ↔ m.Coprime n) ∧ (m.Coprime n → (m*n).totient=m.totient*n.totient) ∧
    (∀ k : ℕ, (k%7=6 ∧ k%6=2 ∧ k%5=1 ∧ k%4=0) ↔ k%420=356) := by
  have ker := (parametrizes m n M N).2
  refine ⟨char _ _ M.ne' N.ne',fiber _ _ M N,?_,?_,unitFiber _ _ M N,unitIso _ _ M N,?_,
    Nat.totient_mul,sharing⟩
  · intro z; rw [ker]; constructor
    · rintro ⟨t,rfl⟩; obtain ⟨s,rfl⟩ := ZMod.intCast_surjective t
      exact ⟨s,by rw [paramZ]; push_cast; rfl⟩
    · rintro ⟨s,rfl⟩; exact ⟨s,by rw [paramZ]; push_cast; rfl⟩
  · intro x y hx hy; obtain ⟨t,rfl⟩ := (ker _).mp hx; obtain ⟨s,rfl⟩ := (ker _).mp hy
    exact squareZero ..
  · constructor
    · intro bij; have h := fiber m n M N 0 0
      have eq : Nat.card {x // pairedReduction m n x=(0,0)}=1 := by
        let zero := (⟨0,by rw [map_zero]; rfl⟩ : {x // pairedReduction m n x=(0,0)})
        have one : ∀ v : {x // pairedReduction m n x=(0,0)},v=zero := fun v ↦
          Subtype.ext (bij.1 (v.property.trans zero.property.symm))
        let uniq : Unique {x // pairedReduction m n x=(0,0)} := ⟨⟨zero⟩,one⟩
        exact Nat.card_unique
      simpa [compatible,eq] using h.symm
    · intro co
      have eq : (pairedReduction m n : ZMod (m*n) →+* ZMod m × ZMod n)=
          (ZMod.chineseRemainder co).toRingHom := RingHom.ext_zmod ..
      rw [eq]; exact (ZMod.chineseRemainder co).bijective

end
end MetaMathlibExt
