/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-!
# Primitive points and projective lifts of a thirteen-adic conic

## References

* J. S. Milne, *Elliptic Curves*, second edition, I, Exercise 2.16.
-/
namespace ZMod
local instance conicThirteenPrime : Fact (Nat.Prime 13) := ⟨by decide⟩
private abbrev modN (n : ℕ) :=
  13 ^ (n + 1)

private abbrev R (n : ℕ) :=
  ZMod (modN n)

private abbrev V (A : Type*) :=
  Fin 3 → A

private def quad {A : Type*} [CommRing A] (x : V A) :=
  5 * x 0 ^ 2 + 3 * x 1 ^ 2 + 8 * x 2 ^ 2 + 6 * (x 1 * x 2 + x 2 * x 0 + x 0 * x 1)

private def lin {A : Type*} [CommRing A] (v t : V A) :=
  (10 * v 0 + 6 * v 1 + 6 * v 2) * t 0 + (6 * v 0 + 6 * v 1 + 6 * v 2) * t 1 +
    (6 * v 0 + 6 * v 1 + 16 * v 2) * t 2

private lemma mapQ {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x : V A) :
    quad (f ∘ x) = f (quad x) := by simp [quad, map_ofNat]

private lemma mapL {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (v t : V A) :
    lin (f ∘ v) (f ∘ t) = f (lin v t) := by simp [lin, map_ofNat]

private lemma scaleQ {A : Type*} [CommRing A] (a : A) (x : V A) :
    quad (a • x) = a ^ 2 * quad x := by simp [quad, Pi.smul_apply, smul_eq_mul]; ring

private def down (n : ℕ) : R (n + 1) →+* R n :=
  ZMod.castHom (show modN n ∣ modN (n + 1) by exact pow_dvd_pow 13 (by omega)) _

private def res (n : ℕ) : R n →+* ZMod 13 :=
  ZMod.castHom (dvd_pow_self _ (by omega : n + 1 ≠ 0)) _

private lemma tower (n : ℕ) (z : R (n + 1)) : res n (down n z) = res (n + 1) z :=
  DFunLike.congr_fun
    (ZMod.castHom_comp (show 13 ∣ modN n from dvd_pow_self _ (by omega))
      (show modN n ∣ modN (n + 1) from pow_dvd_pow 13 (by omega)))
    z

private abbrev primitive (n : ℕ) (x : V (R n)) :=
  ∃ i, res n (x i) ≠ 0

private abbrev S (n : ℕ) :=
  { x : V (R n) // quad x = 0 ∧ primitive n x }

private def proj (n : ℕ) (x : S (n + 1)) : S n :=
  ⟨down n ∘ x.val, by
    constructor
    · rw [mapQ, x.prop.1, map_zero]
    · obtain ⟨i, hi⟩ := x.prop.2
      exact ⟨i, by simpa only [Function.comp_apply, tower] using hi⟩⟩

private def digits (n : ℕ) (a : R n) (t : ZMod 13) : R (n + 1) :=
  (a.val : R (n + 1)) + (modN n : R (n + 1)) * t.val

private lemma digitDown (n : ℕ) (a : R n) (t : ZMod 13) : down n (digits n a t) = a := by
  simp only [digits, map_add, map_mul, map_natCast, ZMod.natCast_zmod_val,
    ZMod.natCast_self, zero_mul, add_zero]

private lemma digitVal (n : ℕ) (a : R n) (t : ZMod 13) :
    (digits n a t).val = a.val + modN n * t.val := by
  have ha := a.val_lt; have ht := t.val_lt; have hp : 0 < modN n := pow_pos (by decide) _
  have h : a.val + modN n * t.val < modN (n + 1) := by
    change _ < 13 ^ (n + 1 + 1)
    rw [pow_succ]
    exact
      (Nat.add_lt_add_right ha _).trans_le
        (by
          rw [show modN n + modN n * t.val = modN n * (t.val + 1) by ring]
          exact Nat.mul_le_mul_left _ ht)
  change ((a.val : R (n + 1)) + (modN n : R (n + 1)) * t.val).val = _
  rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast_of_lt h]

private lemma digitInj {n : ℕ} (a : R n) : Function.Injective (digits n a) := by
  intro t u h; have he := congrArg ZMod.val h; rw [digitVal, digitVal] at he
  exact
    ZMod.val_injective 13
      ((Nat.mul_left_cancel (pow_pos (by decide) _) (Nat.add_left_cancel he)))

private lemma digitSur {n : ℕ} {a : R n} {z : R (n + 1)} (h : down n z = a) :
    ∃ t : ZMod 13, digits n a t = z := by
  have hv := z.val_lt; change z.val < 13 ^ (n + 1 + 1) at hv; rw [pow_succ] at hv
  have hp : 0 < modN n := pow_pos (by decide) _
  have lt : z.val / modN n < 13 :=
    (Nat.div_lt_iff_lt_mul hp).mpr (by simpa only [mul_comm] using hv)
  let t : ZMod 13 := ((z.val / modN n : ℕ) : ZMod 13)
  have ht : t.val = z.val / modN n := ZMod.val_natCast_of_lt lt
  have ma : z.val % modN n = a.val := by
    rw [← ZMod.val_natCast]; apply congrArg ZMod.val
    rw [← h, ← ZMod.natCast_zmod_val z, map_natCast]
    exact congrArg Nat.cast (ZMod.val_natCast_of_lt z.val_lt)
  refine ⟨t, ZMod.val_injective _ ?_⟩; rw [digitVal, ht, ← ma, Nat.mod_add_div]

private def liftVec (n : ℕ) (a : V (R n)) (t : V (ZMod 13)) : V (R (n + 1)) := fun i =>
  digits n (a i) (t i)

private lemma linearize {n : ℕ} (a : S n) :
    ∃ b : ZMod 13,
      ∀ t : V (ZMod 13), quad (liftVec n a.val t) = 0 ↔ b + lin (res n ∘ a.val) t = 0 := by
  let N : ℤ := modN n; let A (i : Fin 3) : ℤ := (a.val i).val
  have ca : ∀ i, (A i : R n) = a.val i := fun i => by
    dsimp [A]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have Za : (Int.castRingHom (R n)) ∘ A = a.val := funext ca; have aq := a.prop.1
  rw [← Za, mapQ] at aq
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (quad A) (modN n)).mp aq
  refine ⟨(k : ZMod 13), ?_⟩; intro t; let T (i : Fin 3) : ℤ := (t i).val
  let Z (i : Fin 3) := A i + N * T i
  have cZ : Int.castRingHom (R (n + 1)) ∘ Z = liftVec n a.val t := by
    funext i
    simp [Z, A, N, T, liftVec, digits]
  have cT : Int.castRingHom (ZMod 13) ∘ T = t := by funext i; simp [T]
  have cA : Int.castRingHom (ZMod 13) ∘ A = res n ∘ a.val := by
    funext i
    rw [Function.comp_apply, Function.comp_apply, ← ca, map_intCast]; rfl
  have linEq : quad Z = N * (k + lin A T + N * quad T) := by
    change quad (fun i => A i + N * T i) = _
    calc
      quad (fun i => A i + N * T i) = quad A + N * lin A T + N ^ 2 * quad T := by
        dsimp [quad, lin]; ring
      _ = _ := by rw [hk]; dsimp [N]; ring
  have nn : N ≠ 0 := by dsimp [N, modN]; positivity
  have dz : (13 : ℤ) ∣ N := by
    dsimp [N, modN]
    exact_mod_cast dvd_pow_self 13 (by omega : n + 1 ≠ 0)
  rw [← cZ, mapQ]; change (((quad Z : ℤ) : R (n + 1)) = 0) ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, linEq,
    show ((modN (n + 1) : ℕ) : ℤ) = N * 13 by dsimp [modN, N]; ring,
    Int.mul_dvd_mul_iff_left nn]
  change (((13 : ℕ) : ℤ) ∣ k + lin A T + N * quad T) ↔ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd N 13).mpr dz,
    zero_mul, add_zero]
  rw [← cA, ← cT, mapL]; rfl

private lemma linearCount (x : V (ZMod 13)) (h : x ≠ 0) (b : ZMod 13) :
    Nat.card { t : V (ZMod 13) // b + lin x t = 0 } = 169 := by
  classical
  let G : V (ZMod 13) :=
    ![10 * x 0 + 6 * x 1 + 6 * x 2, 6 * x 0 + 6 * x 1 + 6 * x 2,
      6 * x 0 + 6 * x 1 + 16 * x 2]
  have nz : ∃ i, G i ≠ 0 := by
    by_contra! e; apply h; have e0 := e 0; have e1 := e 1; have e2 := e 2
    dsimp [G] at e0 e1 e2
    have chk :
      ∀ a b c : ZMod 13,
        10 * a + 6 * b + 6 * c = 0 →
          6 * a + 6 * b + 6 * c = 0 →
            6 * a + 6 * b + 16 * c = 0 → a = 0 ∧ b = 0 ∧ c = 0 :=
      by decide +kernel
    obtain ⟨z0, z1, z2⟩ := chk _ _ _ e0 e1 e2; funext j
    fin_cases j <;>
      first
      | exact z0
      | exact z1
      | exact z2
  obtain ⟨i, ni⟩ := nz
  have eq (t : V (ZMod 13)) :
    lin x t = G i * t i + ∑ j : Fin 2, G (i.succAbove j) * t (i.succAbove j) := by
    rw [← Fin.sum_univ_succAbove (fun j => G j * t j) i, Fin.sum_univ_three]; rfl
  let e : { t : V (ZMod 13) // b + lin x t = 0 } ≃ (Fin 2 → ZMod 13) :=
    { toFun := fun v j => v.val (i.succAbove j),
      invFun := fun t =>
        ⟨i.insertNth ((-b - ∑ j, G (i.succAbove j) * t j) / G i) t, by
          rw [eq]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; field_simp
          ring⟩,
      left_inv := by
        rintro ⟨t, ht⟩; apply Subtype.ext
        change
          i.insertNth ((-b - ∑ j, G (i.succAbove j) * t (i.succAbove j)) / G i)
              (fun j => t (i.succAbove j)) =
            t
        apply Fin.insertNth_eq_iff.mpr; rw [eq] at ht
        refine ⟨(div_eq_iff ni).mpr (by linear_combination -ht), rfl⟩,
      right_inv := by
        intro t; funext j
        exact
          Fin.insertNth_apply_succAbove (α := fun _ => ZMod 13) i
            ((-b - ∑ j, G (i.succAbove j) * t j) / G i) t j }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; decide

private lemma affineFib (n : ℕ) (a : S n) :
    Nat.card { z : S (n + 1) // proj n z = a } = 169 := by
  classical
  obtain ⟨b, crit⟩ := linearize a
  let D := { t : V (ZMod 13) // b + lin (res n ∘ a.val) t = 0 }
  let F := { z : S (n + 1) // proj n z = a }
  have nr : (res n ∘ a.val) ≠ 0 := by
    obtain ⟨i, h⟩ := a.prop.2
    exact fun e => h (congrFun e i)
  have projT (t : V (ZMod 13)) (i : Fin 3) : down n (liftVec n a.val t i) = a.val i :=
    digitDown ..
  let f (t : D) : F :=
    ⟨⟨liftVec n a.val t.val, (crit _).mpr t.prop, by
        obtain ⟨i, hi⟩ := a.prop.2; use i
        rw [← tower n, projT]; exact hi⟩,
      Subtype.ext (funext (projT _))⟩
  have bij : Function.Bijective f := by
    constructor
    · intro u v eq; apply Subtype.ext; funext i; apply digitInj (a.val i)
      exact congrArg (fun z : F => z.val.val i) eq
    · rintro ⟨z, hz⟩
      have comp (i : Fin 3) : down n (z.val i) = a.val i :=
        congrArg (fun y : S n => y.val i) hz
      choose t ht using fun i => digitSur (comp i)
      have eq : liftVec n a.val t = z.val := funext ht
      exact ⟨⟨t, (crit _).mp (eq ▸ z.prop.1)⟩, Subtype.ext (Subtype.ext eq)⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm.trans (linearCount _ nr _)

private lemma uniformCard {A B : Type*} [Finite A] [Finite B] (f : A → B) {d : ℕ}
    (h : ∀ b, Nat.card { x // f x = b } = d) : Nat.card A = Nat.card B * d := by
  classical let ft := Fintype.ofFinite B
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Nat.cast_id]

private lemma mod13Count :
    Fintype.card { v : Fin 3 → ZMod 13 // quad v = 0 ∧ ∃ i, v i ≠ 0 } = 168 := by
  decide +kernel

private lemma rawCount (n : ℕ) : Nat.card (S n) = 168 * 169 ^ n := by
  induction n with
  |
    zero =>
    have id (x : R 0) : res 0 x = x := by
      exact DFunLike.congr_fun (ZMod.castHom_self (n := 13)) x
    let e :=
      Equiv.subtypeEquivRight
        (fun x : V (R 0) =>
          show (quad x = 0 ∧ primitive 0 x) ↔ (quad x = 0 ∧ ∃ i, x i ≠ 0) by
            simp only [primitive, id])
    have base : Nat.card { x : V (R 0) // quad x = 0 ∧ ∃ i, x i ≠ 0 } = 168 := by
      change Nat.card { x : Fin 3 → ZMod 13 // quad x = 0 ∧ ∃ i, x i ≠ 0 } = 168
      rw [Nat.card_eq_fintype_card]; exact mod13Count
    rw [Nat.card_congr e, base, pow_zero, mul_one]
  | succ n h => rw [uniformCard (proj n) (affineFib n), h, pow_succ, mul_assoc]

private lemma unitCoord (n : ℕ) (v : S n) : ∃ i, IsUnit (v.val i) := by
  obtain ⟨i, nz⟩ := v.prop.2; use i; let y := v.val i
  have eq : (y.val : R n) = y := ZMod.natCast_zmod_val _; change IsUnit y; rw [← eq]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 13) (by omega)).mpr
  intro dv; apply nz; change res n y = 0
  rw [← eq, map_natCast, ZMod.natCast_eq_zero_iff]; exact dv

private def act {n : ℕ} (u : (R n)ˣ) (x : S n) : S n :=
  ⟨(u.val : R n) • x.val, by rw [scaleQ, x.prop.1, mul_zero], by
    obtain ⟨i, hi⟩ := x.prop.2; use i; change res n (u.val * x.val i) ≠ 0; rw [map_mul]
    exact mul_ne_zero (u.isUnit.map (res n).toMonoidHom).ne_zero hi⟩

local instance conicUnitAction (n : ℕ) : MulAction (R n)ˣ (S n)
    where
  smul := act
  one_smul x := Subtype.ext (one_smul (R n) x.val)
  mul_smul u v x := Subtype.ext (mul_smul u.val v.val x.val)

private lemma free {n : ℕ} (x : S n) {u v : (R n)ˣ} (h : u • x = v • x) : u = v := by
  obtain ⟨i, hi⟩ := unitCoord n x; apply Units.ext; apply hi.mul_left_inj.mp
  exact congrArg (fun z : S n => z.val i) h

private abbrev P (n : ℕ) :=
  Quotient (MulAction.orbitRel (R n)ˣ (S n))

private abbrev cls {n : ℕ} (x : S n) : P n :=
  Quotient.mk _ x

private lemma clsEq {n : ℕ} (x y : S n) : cls x = cls y ↔ ∃ u : (R n)ˣ, u • y = x :=
  Quotient.eq

private lemma orbitCard {n : ℕ} (x : S n) :
    Nat.card { z : S n // cls z = cls x } = Nat.card (R n)ˣ := by
  let f (u : (R n)ˣ) : { z : S n // cls z = cls x } := ⟨u • x, (clsEq ..).mpr ⟨u, rfl⟩⟩
  exact
    (Nat.card_congr
        (Equiv.ofBijective f
          ⟨fun _ _ e => free x (congrArg Subtype.val e), by
            rintro ⟨z, e⟩
            obtain ⟨u, hu⟩ := (clsEq ..).mp e; exact ⟨u, Subtype.ext hu⟩⟩)).symm

private lemma unitsCard (n : ℕ) : Nat.card (R n)ˣ = 12 * 13 ^ n := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow (by decide : Nat.Prime 13) (by omega : 0 < n + 1)]
  simp [mul_comm]

private lemma projectiveCount (n : ℕ) : Nat.card (P n) = 14 * 13 ^ n := by
  have h :=
    uniformCard (cls (n := n)) (fun z => Quotient.inductionOn z fun x => orbitCard x)
  rw [unitsCard, rawCount] at h
  apply Nat.mul_right_cancel (m := 12 * 13 ^ n) (by positivity)
  rw [← h, show (169 : ℕ) = 13 * 13 by decide, mul_pow]; ring

private noncomputable abbrev unitMap (n : ℕ) :=
  Units.map (down n).toMonoidHom

private lemma equivariant (n : ℕ) (u : (R (n + 1))ˣ) (v : S (n + 1)) :
    proj n (u • v) = (unitMap n u) • proj n v :=
  Subtype.ext (funext fun i => map_mul (down n) u.val (v.val i))

private def projP (n : ℕ) : P (n + 1) → P n :=
  Quotient.map (proj n)
    (by rintro a b ⟨u, rfl⟩; exact ⟨unitMap n u, equivariant n u b |>.symm⟩)

private lemma classFib (n : ℕ) (a : P n) :
    Nat.card { z : P (n + 1) // projP n z = a } = 13 := by
  classical
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  let F := { z : S (n + 1) // cls (proj n z) = cls a }
  let Q := { z : P (n + 1) // projP n z = cls a }; let D := { z : S n // cls z = cls a }
  let f (x : F) : Q := ⟨cls x.val, x.prop⟩; let g (x : F) : D := ⟨proj n x.val, x.prop⟩
  have h1 (y : D) : Nat.card { z : F // g z = y } = 169 := by
    let e : { z : F // g z = y } ≃ { z : S (n + 1) // proj n z = y.val } :=
      { toFun := fun v => ⟨v.val.val, congrArg Subtype.val v.prop⟩,
        invFun := fun v =>
          ⟨⟨v.val, (congrArg cls v.prop).trans y.prop⟩, Subtype.ext v.prop⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (affineFib ..)
  have h2 (y : Q) : Nat.card { z : F // f z = y } = Nat.card (R (n + 1))ˣ := by
    obtain ⟨v, hv⟩ := Quotient.exists_rep y.val; change cls v = y.val at hv
    let e : { z : F // f z = y } ≃ { z : S (n + 1) // cls z = cls v } :=
      { toFun := fun z => ⟨z.val.val, (congrArg Subtype.val z.prop).trans hv.symm⟩,
        invFun := fun z =>
          ⟨⟨z.val, (congrArg (projP n) (z.prop.trans hv)).trans y.prop⟩,
            Subtype.ext (z.prop.trans hv)⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (orbitCard v)
  have e := (uniformCard g h1).symm.trans (uniformCard f h2)
  change Nat.card D * 169 = Nat.card Q * Nat.card (R (n + 1))ˣ at e
  rw [show Nat.card D = Nat.card (R n)ˣ from orbitCard a, unitsCard, unitsCard,
    pow_succ] at e
  change Nat.card Q = 13
  apply Nat.mul_right_cancel (m := 12 * 13 ^ n * 13) (by positivity)
  calc
    Nat.card Q * (12 * 13 ^ n * 13) = 12 * 13 ^ n * 169 := by convert e.symm using 1; ring
    _ = 13 * (12 * 13 ^ n * 13) := by ring

/-- **Primitive lifts on the thirteen-adic conic.**
Let $F=5x^2+3y^2+8z^2+6(yz+zx+xy)$. The triple $(1,4,2)$ gives $F=169$.
Modulo $13^m$, for every positive $m$, the number of primitive zero triples is
$168\cdot13^{2(m-1)}$. Identifying triples that differ by an invertible scalar gives
$14\cdot13^{m-1}$ projective classes. From one level to the next each primitive zero has exactly 169
lifts that are primitive zeros at the next level, and each projective class has exactly thirteen.

Source: posed as an exercise in J. S. Milne, [*Elliptic
Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second edition, I, Exercise 2.16, p.
24. The exercise asks for a primitive solution modulo 169; the counts at all levels are
derived here.
-/
public theorem thirteen_adic_conic_primitive_lift_counts :
    let F {A : Type} [CommRing A] (v : Fin 3 → A) :=
      5 * v 0 ^ 2 + 3 * v 1 ^ 2 + 8 * v 2 ^ 2 + 6 * (v 1 * v 2 + v 2 * v 0 + v 0 * v 1)
    let R (n : ℕ) := ZMod (13 ^ (n + 1))
    let S (n : ℕ) :=
      { v : Fin 3 → R n //
        F v = 0 ∧
          ∃ i, ZMod.castHom (dvd_pow_self 13 (Nat.succ_ne_zero n)) (ZMod 13) (v i) ≠ 0 }
    F (![1, 4, 2] : Fin 3 → ℤ) = 169 ∧
      ¬(13 : ℤ) ∣ 1 ∧
        ∃ (rel : ∀ n, Setoid (S n)) (red : ∀ n, S (n + 1) → S n) (onClasses :
          ∀ n, Quotient (rel (n + 1)) → Quotient (rel n)),
          (∀ n (x y : S n),
              (rel n).r x y ↔ ∃ u : (R n)ˣ, ∀ i, u.val * y.val i = x.val i) ∧
            (∀ n (z : S (n + 1)) i,
                (red n z).val i =
                  ZMod.castHom (pow_dvd_pow 13 (by omega : n + 1 ≤ n + 1 + 1)) (R n)
                    (z.val i)) ∧
              (∀ n (z : S (n + 1)),
                  onClasses n (Quotient.mk _ z) = Quotient.mk _ (red n z)) ∧
                ∀ n,
                  Nat.card (S n) = 168 * 13 ^ (2 * n) ∧
                    Nat.card (Quotient (rel n)) = 14 * 13 ^ n ∧
                      (∀ a : S n, Nat.card { z : S (n + 1) // red n z = a } = 169) ∧
                        ∀ c : Quotient (rel n),
                          Nat.card { z : Quotient (rel (n + 1)) // onClasses n z = c } =
                            13 := by
  intro F R' S'
  refine
    ⟨by decide +kernel, by decide, fun n => MulAction.orbitRel (R n)ˣ (S n), proj, projP,
      ?_, fun _ _ _ => rfl, fun _ _ => rfl, ?_⟩
  · intro n x y; constructor
    · rintro ⟨u, hu⟩; exact ⟨u, fun i => congrArg (fun z : S n => z.val i) hu⟩
    · rintro ⟨u, h⟩; exact ⟨u, Subtype.ext (funext h)⟩
  · intro n
    exact
      ⟨by change Nat.card (S n) = _; rw [rawCount, pow_mul, show 13 ^ 2 = 169 by decide],
        projectiveCount n, affineFib n, classFib n⟩


end ZMod
