/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib

/-! # Square symmetries on the Gaussian principal parts -/
namespace MetaMathlibExt
namespace GaussianPrincipalParts
noncomputable section
open Finset
private variable {R : Type*} [CommRing R]

private def lin (a b : R) : AddSubgroup (R × R) :=
  ((AddMonoidHom.mulRight a).prod (AddMonoidHom.mulRight b)).range

private def Pt (R : Type*) [CommRing R] :=
  { L : AddSubgroup (R × R) // ∃ a b : R, IsCoprime a b ∧ L = lin a b }

private def pt (a b : R) (P : IsCoprime a b) : Pt R :=
  ⟨lin a b, a, b, P, rfl⟩

private lemma detMem (a b : R) (P : IsCoprime a b) (v : R × R) :
    v ∈ lin a b ↔ a * v.2 = b * v.1 := by
  constructor
  · rintro ⟨s, rfl⟩; change a * (s * b) = b * (s * a); ring
  · intro H; obtain ⟨i, j, K⟩ := P;
    refine ⟨i * v.1 + j * v.2, Prod.ext ?_ ?_⟩
    · change (i * v.1 + j * v.2) * a = v.1; linear_combination j * H + v.1 * K
    · change (i * v.1 + j * v.2) * b = v.2; linear_combination -i * H + v.2 * K

private lemma detEq {a b x y : R} (P : IsCoprime a b) (Q : IsCoprime x y) :
    pt a b P = pt x y Q ↔ a * y = b * x := by
  constructor
  · intro E; apply (detMem _ _ P (x, y)).mp; change (x, y) ∈ (pt a b P).val; rw [E];
    apply (detMem _ _ Q _).mpr; ring
  · intro E; apply Subtype.ext; apply le_antisymm
    · rintro _ ⟨s, rfl⟩; apply (detMem _ _ Q _).mpr; change x * (s * b) = y * (s * a);
      linear_combination -s * E
    · rintro _ ⟨s, rfl⟩; apply (detMem _ _ P _).mpr; change a * (s * y) = b * (s * x);
      linear_combination s * E

private def xy (q : Pt R) : R × R :=
  (q.prop.choose, q.prop.choose_spec.choose)

private lemma prim (q : Pt R) : IsCoprime (xy q).1 (xy q).2 :=
  q.prop.choose_spec.choose_spec.1

private lemma rep (q : Pt R) : pt (xy q).1 (xy q).2 (prim q) = q :=
  Subtype.ext q.prop.choose_spec.choose_spec.2.symm

private def turnH : R × R ≃+ R × R
    where
  toFun z := (-z.2, z.1)
  invFun z := (z.2, -z.1)
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by ext <;> simp [add_comm]

private def conjH : R × R ≃+ R × R
    where
  toFun z := (z.1, -z.2)
  invFun z := (z.1, -z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by ext <;> simp [add_comm]

private def r (q : Pt R) : Pt R :=
  ⟨q.val.map turnH.toAddMonoidHom,
    by
    obtain ⟨a, b, P, E⟩ := q.prop; refine ⟨-b, a, P.symm.neg_left, ?_⟩; rw [E]; ext z;
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; use t;
      apply Prod.ext <;> simp [turnH, AddMonoidHom.mulRight]
    · rintro ⟨t, rfl⟩; refine ⟨(t * a, t * b), ⟨t, rfl⟩, ?_⟩;
      apply Prod.ext <;> simp [turnH, AddMonoidHom.mulRight]⟩

private def c (q : Pt R) : Pt R :=
  ⟨q.val.map conjH.toAddMonoidHom,
    by
    obtain ⟨a, b, P, E⟩ := q.prop; refine ⟨a, -b, P.neg_right, ?_⟩; rw [E]; ext z; constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; use t;
      apply Prod.ext <;> simp [conjH, AddMonoidHom.mulRight]
    · rintro ⟨t, rfl⟩; refine ⟨(t * a, t * b), ⟨t, rfl⟩, ?_⟩;
      apply Prod.ext <;> simp [conjH, AddMonoidHom.mulRight]⟩

private lemma rp {a b : R} (P : IsCoprime a b) : r (pt a b P) = pt (-b) a P.symm.neg_left := by
  apply Subtype.ext; change (lin a b).map _ = lin (-b) a; ext z; constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; use t; apply Prod.ext <;> simp [turnH, AddMonoidHom.mulRight]
  · rintro ⟨t, rfl⟩;
    exact ⟨(t * a, t * b), ⟨t, rfl⟩, Prod.ext (by simp [turnH, AddMonoidHom.mulRight]) rfl⟩

private lemma cp {a b : R} (P : IsCoprime a b) : c (pt a b P) = pt a (-b) P.neg_right := by
  apply Subtype.ext; change (lin a b).map _ = lin a (-b); ext z; constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; use t; apply Prod.ext <;> simp [conjH, AddMonoidHom.mulRight]
  · rintro ⟨t, rfl⟩;
    exact ⟨(t * a, t * b), ⟨t, rfl⟩, Prod.ext rfl (by simp [conjH, AddMonoidHom.mulRight])⟩

private lemma rr (q : Pt R) : r (r q) = q := by rw [← rep q, rp, rp, detEq]; ring

private lemma cc (q : Pt R) : c (c q) = q := by rw [← rep q, cp, cp, detEq]; ring

private lemma rc (q : Pt R) : r (c q) = c (r q) := by
  rw [← rep q, cp, rp, rp, cp, detEq];
  ring

private def tr (k : Fin 4) (q : Pt R) : Pt R :=
  ![q, r q, c q, r (c q)] k

private lemma fixCond (k : Fin 4) (a b : R) (P : IsCoprime a b) :
    tr k (pt a b P) = pt a b P ↔ ![True, a ^ 2 + b ^ 2 = 0, 2 * a * b = 0, a ^ 2 = b ^ 2] k := by
  fin_cases k
  · exact iff_of_true rfl trivial
  · change r (pt a b P) = pt a b P ↔ a ^ 2 + b ^ 2 = 0; rw [rp, detEq];
    constructor <;> intro H <;> linear_combination -H
  · change c (pt a b P) = pt a b P ↔ 2 * a * b = 0; rw [cp, detEq];
    constructor <;> intro H <;> linear_combination H
  · change r (c (pt a b P)) = pt a b P ↔ a ^ 2 = b ^ 2; rw [cp, rp, detEq];
    constructor <;> intro H <;> linear_combination -H

private abbrev Ch (R : Type*) [CommRing R] :=
  R ⊕ { a : R // ¬IsUnit a }

private def ptCh {R : Type*} [CommRing R] (z : Ch R) : Pt R :=
  match z with
  | .inl a => pt 1 a isCoprime_one_left
  | .inr b => pt b.val 1 isCoprime_one_right

private lemma chart {R : Type*} [CommRing R]
    (localP : ∀ a b : R, IsCoprime a b → IsUnit a ∨ IsUnit b) :
    Function.Bijective (ptCh (R := R)) := by
  constructor
  · intro v w;
    cases v with
    | inl a =>
      cases w with
      | inl b =>
        intro H; apply congrArg Sum.inl
        simpa using ((detEq isCoprime_one_left isCoprime_one_left).mp H).symm
      | inr b =>
        intro H;
        have K : 1 = a * b.val := by
          simpa using (detEq isCoprime_one_left isCoprime_one_right).mp H
        exact (b.prop (IsUnit.of_mul_eq_one a (by rw [mul_comm, K.symm]))).elim
    | inr a =>
      cases w with
      | inl b =>
        intro H;
        have K : a.val * b = 1 := by
          simpa using (detEq isCoprime_one_right isCoprime_one_left).mp H
        exact (a.prop (IsUnit.of_mul_eq_one b K)).elim
      | inr b =>
        intro H; apply congrArg Sum.inr; apply Subtype.ext
        simpa using (detEq isCoprime_one_right isCoprime_one_right).mp H
  · intro q; rw [← rep q]; let a := (xy q).1; let b := (xy q).2; by_cases U : IsUnit a
    · refine ⟨.inl (↑U.unit⁻¹ * b), ?_⟩; apply (detEq isCoprime_one_left (prim q)).mpr;
      change 1 * b = ↑U.unit⁻¹ * b * a;
      calc
        _ = b := one_mul _
        _ = b * (↑U.unit⁻¹ * ↑U.unit) := by simp
        _ = _ := by change _ = ↑U.unit⁻¹ * b * ↑U.unit; ring
    · have V : IsUnit b := (localP a b (prim q)).resolve_left U;
      have T : ¬IsUnit (a * ↑V.unit⁻¹) := fun H ↦ U (isUnit_of_mul_isUnit_left H);
      refine ⟨.inr ⟨_, T⟩, ?_⟩; apply (detEq isCoprime_one_right (prim q)).mpr;
      change a * ↑V.unit⁻¹ * b = 1 * a; change a * ↑V.unit⁻¹ * ↑V.unit = 1 * a;
      rw [mul_assoc, Units.inv_mul, mul_one, one_mul]

private abbrev Z (p e : ℕ) :=
  ZMod (p ^ e)

private abbrev kerPow {G : Type*} [CommGroup G] (k : ℕ) :=
  (powMonoidHom k : G →* G).ker

private lemma equivKer {G H : Type*} [CommGroup G] [CommGroup H] (e : G ≃* H) (n : ℕ) :
    Nat.card (kerPow (G := G) n) = Nat.card (kerPow (G := H) n) := by
  apply Nat.card_congr;
  exact
    e.toEquiv.subtypeEquiv
      (fun x ↦ by
        change x ^ n = 1 ↔ e x ^ n = 1; rw [← map_pow, ← map_one e];
        exact e.injective.eq_iff.symm)

private lemma prodKer {G H : Type*} [CommGroup G] [CommGroup H] [Finite G] [Finite H]
    (n : ℕ) :
    Nat.card (kerPow (G := G × H) n) =
      Nat.card (kerPow (G := G) n) * Nat.card (kerPow (G := H) n) := by
  let e : kerPow (G := G × H) n ≃ kerPow (G := G) n × kerPow (G := H) n :=
    ⟨fun x ↦ (⟨x.val.1, congrArg Prod.fst x.prop⟩, ⟨x.val.2, congrArg Prod.snd x.prop⟩),
      fun x ↦ ⟨(x.1.val, x.2.val), Prod.ext x.1.prop x.2.prop⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩;
  rw [Nat.card_congr e, Nat.card_prod]

private def d (p e k : ℕ) :=
  if p = 2 ∧ 3 ≤ e then (Nat.gcd k 2) * (Nat.gcd k (2 ^ (e - 2)))
  else Nat.gcd k ((p - 1) * p ^ (e - 1))

private lemma dExact {p e : ℕ} (P : p.Prime) (E : 0 < e) (k : ℕ) :
    Nat.card (kerPow (G := (Z p e)ˣ) k) = d p e k := by
  let nz : NeZero (p ^ e) := ⟨pow_ne_zero _ P.ne_zero⟩;
  classical
  by_cases X : p = 2 ∧ 3 ≤ e
  · obtain ⟨rfl, E3⟩ := X; let nt : Fact (1 < 2 ^ e) := ⟨Nat.one_lt_pow E.ne' (by decide)⟩;
    let G := (Z 2 e)ˣ; let A := Subgroup.zpowers (ZMod.unitFive : (Z 2 e)ˣ);
    let B := Subgroup.zpowers (-1 : G);
    let C : Subgroup.IsComplement (A : Set G) (B : Set G) :=
      ZMod.isComplement'_zpowers_unitFive_neg_one e
    let φ : A × B →* G :=
      { toFun := fun x ↦ x.1.val * x.2.val, map_one' := by simp,
        map_mul' := by intro x y; dsimp; ac_rfl };
    have I : Function.Bijective φ := C.equiv.symm.bijective;
    rw [← equivKer (MulEquiv.ofBijective φ I), prodKer, IsCyclic.card_powMonoidHom_ker,
      IsCyclic.card_powMonoidHom_ker, Nat.card_zpowers, Nat.card_zpowers,
      ZMod.orderOf_unitFive, Units.orderOf_neg_one, ZMod.ringChar_zmod_n];
    dsimp [d];
    simp [E3,
      show 2 ^ e ≠ 2 by
          have T := Nat.one_lt_pow (by omega : e - 1 ≠ 0) (by decide : 1 < 2);
          rw [show e = (e - 1) + 1 by omega, pow_succ]; omega,
      Nat.gcd_comm, mul_comm]
  · have cy : IsCyclic (Z p e)ˣ := by
      by_cases Z : p = 2; · subst p; apply (ZMod.isCyclic_units_two_pow_iff _).mpr; omega
      exact ZMod.isCyclic_units_of_prime_pow p P Z e
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow P E, d, ite_eq_right X, Nat.gcd_comm, Nat.mul_comm]

private lemma localLaw {p e : ℕ} (P : p.Prime) (E : 0 < e) (a b : Z p e) (H : IsCoprime a b) :
    IsUnit a ∨ IsUnit b := by
  let red := ZMod.castHom (dvd_pow_self p E.ne') (ZMod p);
  let nz : NeZero (p ^ e) := ⟨pow_ne_zero _ P.ne_zero⟩
  have test (x : Z p e) : IsUnit x ↔ red x ≠ 0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    rw [ne_eq, ZMod.natCast_eq_zero_iff]; constructor
    · intro C d; exact P.not_dvd_one (C.gcd_eq_one ▸ Nat.dvd_gcd d (dvd_pow_self _ E.ne'))
    · intro h; exact (P.coprime_iff_not_dvd.mpr h).symm.pow_right _
  let primeP : Fact p.Prime := ⟨P⟩; rw [test, test]; by_contra! C; obtain ⟨i, j, I⟩ := H;
  have W := congrArg red I; simp [C.1, C.2] at W

private lemma countNonunit {p e : ℕ} (P : p.Prime) (E : 0 < e) :
    Nat.card { a : Z p e // ¬IsUnit a } = p ^ (e - 1) := by
  classical
  let nz : NeZero (p ^ e) := ⟨pow_ne_zero _ P.ne_zero⟩;
  let f : (Z p e)ˣ ≃ { a : Z p e // IsUnit a } :=
    ⟨fun u ↦ ⟨u, u.isUnit⟩, fun u ↦ u.prop.unit, fun u ↦ Units.ext rfl, fun u ↦ rfl⟩
  have K := Nat.card_congr (Equiv.sumCompl (fun a : Z p e ↦ IsUnit a));
  rw [Nat.card_sum, ← Nat.card_congr f, Nat.card_eq_fintype_card (α := (Z p e)ˣ),
    ZMod.card_units_eq_totient, Nat.totient_prime_pow P E, Nat.card_zmod] at K
  have c : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, show e - 1 + 1 = e by omega]
  have W : p ^ (e - 1) * (p - 1) + p ^ (e - 1) = p ^ e := by
    rw [mul_comm (p ^ (e - 1)) (p - 1), c, ← Nat.succ_mul,
      show (p - 1).succ = p by have := P.pos; omega, mul_comm]
  omega

private lemma toKer {R : Type*} [CommRing R] (n : ℕ) (H : 0 < n) :
    Nat.card { a : R // a ^ n = 1 } = Nat.card (kerPow (G := Rˣ) n) := by
  let e : { a : R // a ^ n = 1 } ≃ kerPow (G := Rˣ) n := by
    let U (x : { a : R // a ^ n = 1 }) : IsUnit x.val :=
      IsUnit.of_mul_eq_one (x.val ^ (n - 1))
        (by rw [← pow_succ', show n - 1 + 1 = n by omega, x.prop])
    exact
      ⟨fun x ↦ ⟨(U x).unit, Units.ext (by simpa using x.prop)⟩, fun y ↦
        ⟨y.val.val, by
          have t := congrArg Units.val (show y.val ^ n = 1 from y.prop);
          simpa using t⟩,
        fun _ ↦ rfl, fun _ ↦ Subtype.ext (Units.ext rfl)⟩
  exact Nat.card_congr e

private def reflCount (p e : ℕ) : ℕ :=
  if p = 2 then if e = 1 then 1 else if e = 2 then 2 else 4 else 2

private def rotCount (p e : ℕ) : ℕ :=
  if p = 2 then if e = 1 then 1 else 0 else if p % 4 = 1 then 2 else 0

private def conjCount (p e : ℕ) : ℕ :=
  if p = 2 then if e = 1 then 3 else 4 else 2

private lemma sqRoots {p e : ℕ} (P : p.Prime) (E : 0 < e) :
    Nat.card { a : Z p e // a ^ 2 = 1 } = reflCount p e := by
  rw [toKer 2 (by decide), dExact P E, reflCount, d]; by_cases H : p = 2
  · subst p; rcases e with _ | e; · omega
    rcases e with _ | e; · decide
    rcases e with _ | e; · decide
    simp [show 3 ≤ e + 1 + 1 + 1 by omega, show e + 1 + 1 + 1 - 2 = e + 1 by omega,
      Nat.gcd_eq_left (dvd_pow_self 2 (by omega : e + 1 ≠ 0))]
  · have V : 2 ∣ p - 1 := by have O := P.odd_of_ne_two H; obtain ⟨k, K⟩ := O; omega
    simp [H, Nat.gcd_eq_left (dvd_mul_of_dvd_left V (p ^ (e - 1)))]

private lemma twoMinus : Nat.card { a : ZMod 2 // a ^ 2 = -1 } = 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel

private lemma minusRoots {p e : ℕ} (P : p.Prime) (E : 0 < e) :
    Nat.card { a : Z p e // a ^ 2 = -1 } = rotCount p e := by
  classical
  let nz : NeZero (p ^ e) := ⟨pow_ne_zero _ P.ne_zero⟩; by_cases H : p = 2
  · subst p; by_cases X : e = 1; · subst e; exact twoMinus
    rw [rotCount, ite_eq_left rfl, ite_eq_right X]; apply Nat.card_eq_zero.mpr; left;
    constructor; rintro ⟨x, Y⟩;
    let f := ZMod.castHom (show 4 ∣ 2 ^ e from pow_dvd_pow 2 (by omega : 2 ≤ e)) (ZMod 4);
    exact
      (by decide +kernel : ∀ a : ZMod 4, a ^ 2 ≠ -1) (f x)
        (by rw [← map_pow, Y, map_neg, map_one])
  · have U : IsUnit (2 : Z p e) :=
      (ZMod.isUnit_iff_coprime 2 _).mpr
        ((Nat.prime_two.coprime_iff_not_dvd.mpr
              ((P.odd_of_ne_two H).not_two_dvd_nat)).pow_right
          _)
    have N : (1 : Z p e) ≠ -1 := by
      let nt : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow E.ne' P.one_lt⟩; intro h;
      have Z : (2 : Z p e) = 0 := by linear_combination h
      exact U.ne_zero Z
    have cut (a : Z p e) : a ^ 4 = 1 ↔ a ^ 2 = 1 ∨ a ^ 2 = -1 := by
      constructor
      · intro W; have V : (a ^ 2 - 1) * (a ^ 2 + 1) = 0 := by linear_combination W
        have C : IsCoprime (a ^ 2 - 1) (a ^ 2 + 1) := by
          refine ⟨-(↑U.unit⁻¹), ↑U.unit⁻¹, ?_⟩;
          calc
            _ = (↑U.unit⁻¹ : Z p e) * 2 := by ring
            _ = 1 := U.unit.inv_mul
        rcases localLaw P E _ _ C with A | A
        · right; have Q := A.mul_left_cancel (V.trans (mul_zero _).symm); linear_combination Q
        · left; have Q := A.mul_right_cancel (V.trans (zero_mul _).symm); linear_combination Q
      · rintro (W | W) <;> rw [show 4 = 2 * 2 by decide, pow_mul, W] <;> norm_num
    let S := { a : Z p e // a ^ 4 = 1 };
    let q : S ≃ ({ a : Z p e // a ^ 2 = 1 } ⊕ { a : Z p e // a ^ 2 = -1 }) := by
      let f (x : S) : { a : Z p e // a ^ 2 = 1 } ⊕ { a : Z p e // a ^ 2 = -1 } :=
        if h : x.val ^ 2 = 1 then .inl ⟨x.val, h⟩
        else .inr ⟨x.val, ((cut _).mp x.prop).resolve_left h⟩
      exact
        ⟨f,
          Sum.elim (fun x ↦ ⟨x.val, (cut _).mpr (Or.inl x.prop)⟩)
            (fun x ↦ ⟨x.val, (cut _).mpr (Or.inr x.prop)⟩),
          by intro x; dsimp [f]; split <;> rfl,
          by
          rintro (x | x)
          · simp [f, x.prop]
          · simp [f, x.prop, N.symm]⟩
    have W := Nat.card_congr q; change Nat.card { a : Z p e // a ^ 4 = 1 } = _ at W;
    rw [Nat.card_sum, toKer 4 (by decide), dExact P E, sqRoots P E] at W;
    replace W : Nat.gcd 4 ((p - 1) * p ^ (e - 1)) =
        2 + Nat.card { a : Z p e // a ^ 2 = -1 } := by
      simpa [reflCount, d, H] using W
    rw [rotCount, ite_eq_right H]
    have O := P.odd_of_ne_two H; have O' : Odd (p ^ (e - 1)) := O.pow; by_cases P4 : p % 4 = 1
    · have V : 4 ∣ p - 1 := by omega
      rw [Nat.gcd_eq_left (dvd_mul_of_dvd_left V (p ^ (e - 1)))] at W; rw [ite_eq_left P4];
      omega
    · obtain ⟨k, K⟩ := O; obtain ⟨l, L⟩ := O';
      have v : ((p - 1) * p ^ (e - 1)) % 4 = 2 := by
        rw [Nat.mul_mod]; have q : p ^ (e - 1) % 4 = 1 ∨ p ^ (e - 1) % 4 = 3 := by omega
        rcases q with q | q <;> rw [q, show (p - 1) % 4 = 2 by omega]
      rw [Nat.gcd_rec, v, show Nat.gcd 2 4 = 2 by decide] at W
      rw [ite_eq_right P4]
      omega

private def fixes (R : Type*) [CommRing R] (k : Fin 4) :=
  { x : Pt R // tr k x = x }

private def test (k : Fin 4) (a b : R) : Prop :=
  ![True, a ^ 2 + b ^ 2 = 0, 2 * a * b = 0, a ^ 2 = b ^ 2] k

private def localCounts (p e : ℕ) (k : Fin 4) : ℕ :=
  ![p ^ e + p ^ (e - 1), rotCount p e, conjCount p e, reflCount p e] k

private lemma unitNeg {x : R} (h : x ^ 2 = -1) : IsUnit x :=
  IsUnit.of_mul_eq_one (-x) (by rw [mul_neg, ← sq, h, neg_neg])

private lemma unitOne {x : R} (h : x ^ 2 = 1) : IsUnit x :=
  IsUnit.of_mul_eq_one x (by rw [← sq, h])

private lemma splitChart {p e : ℕ} (P : p.Prime) (E : 0 < e) (k : Fin 4) :
    Nat.card (fixes (Z p e) k) =
      Nat.card { x : Z p e // test k 1 x } +
        Nat.card { x : { y : Z p e // ¬IsUnit y } // test k x.val 1 } := by
  classical
  let nz : NeZero (p ^ e) := ⟨pow_ne_zero _ P.ne_zero⟩;
  let h := Equiv.ofBijective ptCh (chart (localLaw P E));
  let f (v : Ch (Z p e)) :=
    match v with
    | .inl x => test k 1 x
    | .inr y => test k y.val 1
  have W : Nat.card (fixes (Z p e) k) = Nat.card { v : Ch (Z p e) // f v } := by
    apply Nat.card_congr; apply Equiv.symm; apply h.subtypeEquiv; intro v;
    cases v with
    | inl x => exact (fixCond k 1 x isCoprime_one_left).symm
    | inr x => exact (fixCond k x.val 1 isCoprime_one_right).symm
  rw [W, Nat.card_congr Equiv.subtypeSum, Nat.card_sum]

private lemma swapCount {p e : ℕ} (P : p.Prime) (E : 0 < e) (k : Fin 4) (K : k = 1 ∨ k = 3) :
    Nat.card (fixes (Z p e) k) = localCounts p e k := by
  classical
  let nz : NeZero (p ^ e) := ⟨pow_ne_zero _ P.ne_zero⟩; rw [splitChart P E];
  rcases K with rfl | rfl
  · have T (x : Z p e) : test 1 1 x ↔ x ^ 2 = -1 := by
      change 1 ^ 2 + x ^ 2 = 0 ↔ _;
      rw [one_pow, add_comm]; exact add_eq_zero_iff_eq_neg
    have W : Nat.card { x : { y : Z p e // ¬IsUnit y } // test 1 x.val 1 } = 0 := by
      apply Nat.card_eq_zero.mpr; left; constructor; rintro ⟨⟨x, X⟩, V⟩; apply X;
      apply unitNeg; change x ^ 2 + 1 ^ 2 = 0 at V; rw [one_pow] at V;
      exact eq_neg_of_add_eq_zero_left V
    rw [W, add_zero,
      Nat.card_congr ((Equiv.refl _).subtypeEquiv (q := fun x : Z p e ↦ x ^ 2 = -1) T)];
    exact minusRoots P E
  · have T (x : Z p e) : test 3 1 x ↔ x ^ 2 = 1 := by
      change 1 ^ 2 = x ^ 2 ↔ _; rw [one_pow];
      exact eq_comm
    have W : Nat.card { x : { y : Z p e // ¬IsUnit y } // test 3 x.val 1 } = 0 := by
      apply Nat.card_eq_zero.mpr; left; constructor; rintro ⟨⟨x, X⟩, V⟩; apply X;
      apply unitOne; change x ^ 2 = 1 ^ 2 at V; simpa using V
    rw [W, add_zero,
      Nat.card_congr ((Equiv.refl _).subtypeEquiv (q := fun x : Z p e ↦ x ^ 2 = 1) T)];
    exact sqRoots P E

private lemma loc {p e : ℕ} (P : p.Prime) (E : 0 < e) (k : Fin 4) :
    Nat.card (fixes (Z p e) k) = localCounts p e k := by
  classical
  let nz : NeZero (p ^ e) := ⟨pow_ne_zero _ P.ne_zero⟩; by_cases K0 : k = 0
  · subst k; rw [splitChart P E];
    change
      Nat.card { x : Z p e // True } + Nat.card { x : { y : Z p e // ¬IsUnit y } // True } =
        _;
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : Z p e ↦ trivial)),
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : { y : Z p e // ¬IsUnit y } ↦ trivial)),
      countNonunit P E, Nat.card_zmod];
    rfl
  by_cases X : k = 2
  · subst k; rw [splitChart P E]; let A := Z p e; let ann := { x : A // (2 : A) * x = 0 }
    have f (x : A) : test 2 1 x ↔ (2 : A) * x = 0 := by change 2 * 1 * x = 0 ↔ _; rw [mul_one]
    have g (x : { y : A // ¬IsUnit y }) : test 2 x.val 1 ↔ (2 : A) * x.val = 0 := by
      change 2 * x.val * 1 = 0 ↔ _; rw [mul_one]
    rw [Nat.card_congr ((Equiv.refl _).subtypeEquiv (q := fun x : A ↦ 2 * x = 0) f),
      Nat.card_congr
        ((Equiv.refl _).subtypeEquiv (q := fun x : { y : A // ¬IsUnit y } ↦ 2 * x.val = 0) g)]
    change
      Nat.card ann + Nat.card { x : { y : A // ¬IsUnit y } // (2 : A) * x.val = 0 } =
        conjCount p e
    have cardAnn : Nat.card ann = (p ^ e).gcd 2 := by
      have h : Nat.card ann = Nat.card (nsmulAddMonoidHom 2 : A →+ A).ker := by
        apply Nat.card_congr; apply (Equiv.refl _).subtypeEquiv; intro x;
        change 2 * x = 0 ↔ (2 : ℕ) • x = 0; rw [two_nsmul, two_mul]
      rw [h, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod]
    by_cases L : p = 2 ∧ e = 1
    · obtain ⟨rfl, rfl⟩ := L; rw [cardAnn];
      have h :
        Nat.card { x : { y : Z 2 1 // ¬IsUnit y } // (2 : Z 2 1) * x.val = 0 } =
          Nat.card { y : Z 2 1 // ¬IsUnit y } :=
        by
        apply Nat.card_congr;
        exact
          Equiv.subtypeUnivEquiv (p := fun x : { y : Z 2 1 // ¬IsUnit y } ↦
            (2 : Z 2 1) * x.val = 0)
            (by intro x; rw [show (2 : Z 2 1) = 0 by decide, zero_mul])
      rw [h, countNonunit Nat.prime_two (by decide : 0 < 1)]; rfl
    · have M : 2 < p ^ e := by
        by_cases H : p = 2
        · subst p;
          exact
            lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
              (Nat.pow_le_pow_right (by decide) (by omega))
        · exact lt_of_lt_of_le (by have := P.two_le; omega : 2 < p) (Nat.le_self_pow E.ne' _)
      have N : (2 : A) ≠ 0 := fun h ↦
        (Nat.not_dvd_of_pos_of_lt (by decide) M) ((ZMod.natCast_eq_zero_iff 2 _).mp h)
      let h : { x : { y : A // ¬IsUnit y } // (2 : A) * x.val = 0 } ≃ ann :=
        ⟨fun x ↦ ⟨x.val.val, x.prop⟩, fun x ↦
          ⟨⟨x.val, fun u ↦ N (u.mul_right_cancel (x.prop.trans (zero_mul _).symm))⟩, x.prop⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr h, cardAnn, conjCount]; by_cases H : p = 2
      · subst p; rw [Nat.gcd_eq_right (dvd_pow_self _ E.ne')]; simp [show e ≠ 1 by tauto]
      · have C :=
          ((Nat.prime_two.coprime_iff_not_dvd.mpr
                  (P.odd_of_ne_two H).not_two_dvd_nat).pow_right
              e).symm;
        rw [C.gcd_eq_one, ite_eq_right H]
  exact swapCount P E k (by fin_cases k <;> simp_all)

private abbrev J (n : ℕ) :=
  ↥n.primeFactors

private abbrev B (n : ℕ) (p : J n) :=
  Z p.val (n.factorization p.val)

private def proj {n : ℕ} (N : n ≠ 0) (p : J n) : ZMod n →+* B n p :=
  (Pi.evalRingHom _ p).comp (ZMod.equivPi n N).toRingHom

private def localPt {n : ℕ} (N : n ≠ 0) (q : Pt (ZMod n)) (p : J n) : Pt (B n p) :=
  pt (proj N p (xy q).1) (proj N p (xy q).2) ((prim q).map _)

private lemma localRep {n : ℕ} (N : n ≠ 0) (p : J n) (a b : ZMod n) (H : IsCoprime a b) :
    localPt N (pt a b H) p = pt (proj N p a) (proj N p b) (H.map _) := by
  apply (detEq _ _).mpr; rw [← map_mul, ← map_mul]; apply congrArg;
  exact (detEq _ _).mp (rep (pt a b H))

private def crt {n : ℕ} (N : n ≠ 0) : Pt (ZMod n) ≃ ((p : J n) → Pt (B n p)) := by
  classical
  let E := ZMod.equivPi n N;
  have eqn (x y : ZMod n) : x = y ↔ ∀ p : J n, proj N p x = proj N p y :=
    E.injective.eq_iff.symm.trans funext_iff
  apply Equiv.ofBijective (localPt N); constructor
  · intro u v H; rw [← rep u, ← rep v, detEq, eqn]; intro p; rw [map_mul, map_mul];
    exact (detEq _ _).mp (congrFun H p)
  · intro f; let x := E.symm (fun p ↦ (xy (f p)).1); let y := E.symm (fun p ↦ (xy (f p)).2)
    have X (p : J n) : proj N p x = (xy (f p)).1 := congrFun (E.apply_symm_apply _) p
    have Y (p : J n) : proj N p y = (xy (f p)).2 := congrFun (E.apply_symm_apply _) p
    choose a b H using fun p ↦ prim (f p);
    have G : IsCoprime x y := by
      refine ⟨E.symm a, E.symm b, (eqn _ _).mpr ?_⟩; intro p;
      rw [map_add, map_mul, map_mul, X, Y, map_one];
      change E (E.symm a) p * _ + E (E.symm b) p * _ = 1;
      rw [E.apply_symm_apply, E.apply_symm_apply]; exact H p
    use pt x y G; funext p; rw [localRep, ← rep (f p), detEq, X, Y, mul_comm]

private lemma crtCnt {n : ℕ} (N : n ≠ 0) (k : Fin 4) :
    Nat.card (fixes (ZMod n) k) = ∏ p : J n, localCounts p.val (n.factorization p.val) k := by
  classical
  let E := crt N;
  have h (q : Pt (ZMod n)) : tr k q = q ↔ ∀ p : J n, tr k (E q p) = E q p := by
    obtain ⟨a, b, P, h⟩ := q.prop; have F : q = pt a b P := Subtype.ext h; subst q;
    rw [fixCond]; change test k a b ↔ ∀ p, _;
    have R (p : J n) : E (pt a b P) p = pt (proj N p a) (proj N p b) (P.map _) := localRep ..;
    simp_rw [R, fixCond]
    have eqn (x y : ZMod n) : x = y ↔ ∀ p : J n, proj N p x = proj N p y :=
      (ZMod.equivPi n N).injective.eq_iff.symm.trans funext_iff
    fin_cases k
    · exact iff_of_true trivial (fun _ ↦ trivial)
    · change a ^ 2 + b ^ 2 = 0 ↔ ∀ p, (proj N p a) ^ 2 + (proj N p b) ^ 2 = 0; rw [eqn];
      simp only [map_add, map_pow, map_zero]
    · change 2 * a * b = 0 ↔ ∀ p, 2 * proj N p a * proj N p b = 0; rw [eqn];
      simp only [map_mul, map_ofNat, map_zero]
    · change a ^ 2 = b ^ 2 ↔ ∀ p, (proj N p a) ^ 2 = (proj N p b) ^ 2; rw [eqn];
      simp only [map_pow]
  let e : fixes (ZMod n) k ≃ ((p : J n) → fixes (B n p) k) :=
    (E.subtypeEquiv h).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr e, Nat.card_pi]; apply prod_congr rfl; intro p _;
  exact
    loc (Nat.prime_of_mem_primeFactors p.prop)
      (Nat.pos_of_ne_zero (by simpa [← Nat.support_factorization] using p.prop)) k

private lemma notBoth {n : ℕ} (N : 3 ≤ n) (q : Pt (ZMod n)) : ¬(r q = q ∧ c q = q) := by
  intro H; let a := (xy q).1; let b := (xy q).2;
  have R : a ^ 2 + b ^ 2 = 0 :=
    (fixCond 1 a b (prim q)).mp (by change r (pt a b _) = pt a b _; rw [rep]; exact H.1)
  have C : 2 * a * b = 0 :=
    (fixCond 2 a b (prim q)).mp (by change c (pt a b _) = pt a b _; rw [rep]; exact H.2)
  have I : 2 * a ^ 3 = 0 := by linear_combination 2 * a * R - b * C
  have K : 2 * b ^ 3 = 0 := by linear_combination 2 * b * R - a * C
  obtain ⟨u, v, T⟩ := ((prim q).pow_left (m := 3)).pow_right (n := 3);
  change u * a ^ 3 + v * b ^ 3 = 1 at T
  have Z : (2 : ZMod n) = 0 := by linear_combination u * I + v * K - 2 * T
  exact
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < n))
      ((ZMod.natCast_eq_zero_iff 2 n).mp Z)

private lemma charLines {n : ℕ} (N : 3 ≤ n) (H : AddSubgroup (ZMod n × ZMod n)) :
    (∃ a b, IsCoprime a b ∧ H = lin a b) ↔ IsAddCyclic H ∧ Nat.card H = n := by
  classical
  let A := ZMod n; let nz : NeZero n := ⟨by omega⟩;
  let f (a b : A) : A →+ A × A := (AddMonoidHom.mulRight a).prod (AddMonoidHom.mulRight b)
  have valF (a b t : A) : f a b t = (t * a, t * b) := rfl
  constructor
  · rintro ⟨a, b, ⟨u, v, K⟩, rfl⟩;
    have inj : Function.Injective (f a b) := by
      intro x y E; have L := congrArg Prod.fst E;
      have M := congrArg Prod.snd E; change x * a = y * a at L; change x * b = y * b at M;
      linear_combination u * L + v * M - (x - y) * K
    exact
      ⟨isAddCyclic_of_surjective (f a b).rangeRestrict (f a b).rangeRestrict_surjective,
        (Nat.card_range_of_injective inj).trans (Nat.card_zmod n)⟩
  · rintro ⟨I, K⟩; let cyc : IsAddCyclic H := I;
    obtain ⟨v, V⟩ := IsAddCyclic.exists_zsmul_surjective (G := H); let a := v.val.1;
    let b := v.val.2;
    have E : H = lin a b := by
      ext z; constructor
      · intro h; obtain ⟨k, F⟩ := V ⟨z, h⟩; refine ⟨(k : A), ?_⟩;
        have G := congrArg Subtype.val F; change k • v.val = z at G; rw [zsmul_eq_mul] at G;
        exact G
      · rintro ⟨t, rfl⟩; obtain ⟨k, rfl⟩ := ZMod.intCast_surjective t;
        have G := H.zsmul_mem v.prop k; rw [zsmul_eq_mul] at G; convert G using 1;
        apply Prod.ext <;> simp [a, b, AddMonoidHom.mulRight]
    refine ⟨a, b, ?_, E⟩; let g := (a.val.gcd b.val).gcd n;
    have D : g ∣ n := Nat.gcd_dvd_right ..;
    have U : g ∣ a.val := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..);
    have W : g ∣ b.val := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
    have h : g = 1 := by
      by_contra Z; let d := n / g; have G : 0 < g := Nat.pos_of_dvd_of_pos D (by omega);
      have dpos : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) D) G;
      have B : d < n := Nat.div_lt_self (by omega) (by omega)
      have card : Fintype.card A = Fintype.card (f a b).range := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card];
        exact (Nat.card_zmod n).trans (E ▸ K).symm
      have J :=
        ((Fintype.bijective_iff_surjective_and_card _).mpr
            ⟨(f a b).rangeRestrict_surjective, card⟩).1
      have kill (x : A) (D' : g ∣ x.val) : (d : A) * x = 0 := by
        obtain ⟨t, T⟩ := D';
        conv_lhs =>
          rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, T, ← mul_assoc, Nat.div_mul_cancel D,
            Nat.cast_mul, ZMod.natCast_self, zero_mul]
      have Eq : (d : A) = 0 :=
        J
          (Subtype.ext
            (Prod.ext (by change (d : A) * a = 0 * a; rw [kill _ U, zero_mul])
              (by change (d : A) * b = 0 * b; rw [kill _ W, zero_mul])))
      exact (Nat.not_dvd_of_pos_of_lt dpos B) ((ZMod.natCast_eq_zero_iff d n).mp Eq)
    let q := a.val.gcd b.val;
    have H1 := congrArg (Int.castRingHom A) (Nat.gcd_eq_gcd_ab a.val b.val);
    have H2 := congrArg (Int.castRingHom A) (Nat.gcd_eq_gcd_ab q n);
    change (q.gcd n) = 1 at h; rw [h] at H2;
    simp only [map_add, map_mul, Int.coe_castRingHom, Int.cast_natCast] at H1 H2
    refine
      ⟨((a.val.gcdA b.val : ℤ) : A) * ((q.gcdA n : ℤ) : A),
        ((a.val.gcdB b.val : ℤ) : A) * ((q.gcdA n : ℤ) : A), ?_⟩;
    dsimp only [A] at H1 H2;
    simp only [Nat.cast_one, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] at H1 H2;
    linear_combination -((q.gcdA n : ℤ) : A) * H1 - H2

private def orb (q : Pt R) : Finset (Pt R) := by classical exact {q, r q, c q, r (c q)}

private lemma orbR (q : Pt R) : orb (r q) = orb q := by
  classical ext x; simp only [orb, mem_insert, mem_singleton, rr, ← rc, rr]; tauto

private lemma orbC (q : Pt R) : orb (c q) = orb q := by
  classical ext x; simp only [orb, mem_insert, mem_singleton, cc]; tauto

private lemma orbitFiber (u v : Pt R) : orb u = orb v ↔ u ∈ orb v := by
  classical
  constructor
  · intro h; rw [← h]; simp [orb]
  · simp only [orb, mem_insert, mem_singleton]; rintro (rfl | rfl | rfl | rfl); · rfl
    · exact orbR _
    · exact orbC _
    · exact (orbR _).trans (orbC _)

open scoped Classical in
private lemma orbCard {n : ℕ} (N : 3 ≤ n) (q : Pt (ZMod n)) :
    ((orb q).card = 2 ∨ (orb q).card = 4) ∧
      (if r q = q then 1 else 0) + (if c q = q then 1 else 0) +
          (if r (c q) = q then 1 else 0) =
        (if (orb q).card = 2 then (1 : ℕ) else 0) := by
  classical
  have NC := notBoth N q;
  have A : r q = c q ↔ r (c q) = q := by
    constructor
    · intro h; rw [← h, rr]
    · intro h; simpa only [rr] using (congrArg r h).symm
  have B : r (c q) = c q ↔ r q = q := by
    rw [rc];
    exact ⟨fun h ↦ by simpa only [cc] using congrArg c h, congrArg c⟩
  have C : r (c q) = r q ↔ c q = q :=
    ⟨fun h ↦ by simpa only [rr] using congrArg r h, congrArg r⟩
  by_cases X : r q = q
  · have Y : c q ≠ q := fun h ↦ NC ⟨X, h⟩; have D : r (c q) = c q := B.mpr X;
    have V : (orb q).card = 2 := by simp [orb, X, D, Ne.symm Y]
    simp [X, Y, D, V]
  by_cases Y : c q = q
  · have V : (orb q).card = 2 := by simp [orb, Y, X, Ne.symm X]
    simp [X, Y, V]
  by_cases D : r (c q) = q
  · have Q := A.mpr D; have V : (orb q).card = 2 := by simp [orb, D, Q, Y, Ne.symm Y]
    simp [X, Y, D, V]
  have Q := mt A.mp D; have I := mt B.mp X; have J := mt C.mp Y;
  have V : (orb q).card = 4 := by
    simp [orb, card_insert_of_notMem, Q, Ne.symm X, Ne.symm Y, Ne.symm D,
      Ne.symm I, Ne.symm J]
  simp [X, Y, D, V]

private def total (n : ℕ) (k : Fin 4) : ℕ :=
  ∏ p : J n, localCounts p.val (n.factorization p.val) k

private lemma orbitCensus {n : ℕ} (N : 3 ≤ n) :
    let X := Pt (ZMod n);
    ∃ ss : Finset (Finset X),
      (∀ s, s ∈ ss ↔ ∃ q : X, orb q = s) ∧
        (∀ s ∈ ss, s.card = 2 ∨ s.card = 4) ∧
          (ss.filter (fun s ↦ s.card = 2)).card * 2 = total n 1 + total n 2 + total n 3 ∧
            (ss.filter (fun s ↦ s.card = 4)).card * 4 + (total n 1 + total n 2 + total n 3) =
              total n 0 := by
  classical
  intro X; let nz : NeZero n := ⟨by omega⟩;
  let fx : Finite X := by unfold X Pt; infer_instance
  let ft : Fintype X := Fintype.ofFinite _; let F : X → Finset X := orb; let S := univ.image F
  have K (k : Fin 4) : (univ.filter (fun q : X ↦ tr k q = q)).card = total n k := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact crtCnt (by omega : n ≠ 0) k
  have member (s : Finset X) : s ∈ S ↔ ∃ q : X, F q = s := by simp [S]
  have sz (s : Finset X) (H : s ∈ S) : s.card = 2 ∨ s.card = 4 := by
    obtain ⟨q, rfl⟩ := (member s).mp H; exact (orbCard N q).1
  have fiber (s : Finset X) (H : s ∈ S) : (univ.filter (fun q : X ↦ F q = s)) = s := by
    obtain ⟨v, rfl⟩ := (member s).mp H; ext u;
    exact (mem_filter.trans (and_iff_right (mem_univ u))).trans (orbitFiber u v)
  have num (k : ℕ) :
    (S.filter (fun s ↦ s.card = k)).card * k =
      (univ.filter (fun q : X ↦ (F q).card = k)).card := by
    let T := S.filter (fun s ↦ s.card = k);
    have H := sum_card_fiberwise_eq_card_filter (univ : Finset X) T F;
    have E : (univ.filter (fun q : X ↦ F q ∈ T)) = univ.filter (fun q : X ↦ (F q).card = k) :=
      by ext q; simp [T, S]
    rw [E] at H;
    have B : (∑ s ∈ T, (univ.filter (fun q : X ↦ F q = s)).card) = ∑ s ∈ T, k :=
      sum_congr rfl (fun s h ↦ by rw [fiber _ (mem_filter.mp h).1, (mem_filter.mp h).2]);
    rw [B] at H; simpa [T] using H
  have sumEq :
    (univ.filter (fun q : X ↦ (F q).card = 2)).card = total n 1 + total n 2 + total n 3 := by
    rw [← K 1, ← K 2, ← K 3]; simp only [card_filter];
    rw [← sum_add_distrib, ← sum_add_distrib];
    exact sum_congr rfl (fun x _ ↦ (orbCard N x).2.symm)
  have E :
    univ.filter (fun q : X ↦ ¬(F q).card = 2) = univ.filter (fun q : X ↦ (F q).card = 4) := by
    ext q; have W := (orbCard N q).1; simp only [mem_filter, mem_univ, true_and];
    change (¬(orb q).card = 2) ↔ (orb q).card = 4; omega
  have L := card_filter_add_card_filter_not (s := (univ : Finset X)) (fun q ↦ (F q).card = 2);
  rw [E, sumEq] at L; have U : (univ : Finset X).card = total n 0 := by simpa [tr] using K 0
  exact ⟨S, member, sz, (num 2).trans sumEq, by rw [num 4, add_comm, L, U]⟩

private abbrev CircleQ :=
  AddCircle (1 : ℚ)

private abbrev tors (n : ℕ) :=
  (nsmulAddMonoidHom n : CircleQ →+ CircleQ).ker

private lemma fractions {n : ℕ} (N : 0 < n) :
    ∃ e : ZMod n ≃+ tors n,
      ∀ k : ℤ, ((e (k : ZMod n)).val : CircleQ) = ((k / n : ℚ) : CircleQ) := by
  let n0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne';
  let gen : CircleQ := ((1 / (n : ℚ) : ℚ) : CircleQ)
  have T : addOrderOf gen = n := by
    simpa [gen, one_div] using AddCircle.addOrderOf_period_div (p := (1 : ℚ)) N
  let h : ℤ →+ CircleQ := zmultiplesHom _ gen;
  have hI (k : ℤ) : h k = ((k / n : ℚ) : CircleQ) := by
    change k • ((1 / (n : ℚ) : ℚ) : CircleQ) = _;
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div]
  let f :=
    ZMod.lift n ⟨h, by change (n : ℤ) • gen = 0; rw [← addOrderOf_dvd_iff_zsmul_eq_zero, T]⟩
  have fI (k : ℤ) : f (k : ZMod n) = h k := ZMod.lift_coe ..
  have inj : Function.Injective f :=
    (injective_iff_map_eq_zero _).mpr
      (by
        intro x; obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x;
        rw [fI, ZMod.intCast_zmod_eq_zero_iff_dvd]; change k • gen = 0 → _;
        rw [← addOrderOf_dvd_iff_zsmul_eq_zero, T]; exact id)
  let g :=
    f.codRestrict (tors n)
      (fun x ↦ by
        change n • f x = 0;
        rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]);
  have sur : Function.Surjective g := by
    intro y;
    obtain ⟨m, _, H⟩ :=
      (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) N).mp (show n • y.val = 0 from y.prop);
    use (m : ZMod n); apply Subtype.ext; change f (m : ZMod n) = _; have K := fI (m : ℤ);
    rw [hI] at K; simpa using K.trans (by simpa using H)
  exact
    ⟨AddEquiv.ofBijective g ⟨fun _ _ h ↦ inj (congrArg Subtype.val h), sur⟩, fun k ↦
      (fI k).trans (hI k)⟩

end
end GaussianPrincipalParts
open GaussianPrincipalParts Finset

/-- **Square-symmetry orbits of cyclic Gaussian adelic principal parts.**

Let $n\geq3$. The Gaussian principal-parts isomorphism identifies the additive direct
sum of the local principal parts with $\mathbb Q(i)/\mathbb Z[i]$. In real and imaginary
coordinates the latter group is $(\mathbb Q/\mathbb Z)^2$. Its $n$-torsion uses residues
modulo $n$, with a residue $j$ representing $j/n$ modulo the integers.
Multiplication by $i$ and conjugation act by $(a,b)\mapsto(-b,a)$ and
$(a,b)\mapsto(a,-b)$. On cyclic subgroups of order $n$ these symmetries give four actions.
For each prime power $p^e$ exactly dividing $n$, the identity fixes $p^e+p^{e-1}$
local subgroups. At odd primes rotation fixes two for $p\equiv1\pmod4$ and none
otherwise; each reflection fixes two. At two, the three nonidentity fixed counts
are $(1,3,1)$ at exponent one, $(0,4,2)$ at exponent two and $(0,4,4)$ thereafter.
Multiply the local factors for each action. If the products are $T,R,C,D$ in order,
there are $(R+C+D)/2$ orbits of size two and $(T-R-C-D)/4$ of size four.
These are all the orbits; at modulus sixty their counts are twelve and thirty.

Source: Brian Conrad, [A lattice in the adele ring](https://math.stanford.edu/~conrad/248APage/handouts/adelelattice.pdf#page=2),
Stanford Math 248A, Theorem 2.0.1, gives the diagonal principal-parts identification
for a Dedekind domain with trivial class group. The symmetry census is derived here. -/
public theorem square_symmetry_orbits_of_gaussian_principal_parts (n : ℕ) (N : 3 ≤ n) :
    let A := ZMod n;
    let M := A × A;
    let G := AddCircle (1 : ℚ);
    let U := (nsmulAddMonoidHom n : G →+ G).ker
    let factors (k : Fin 4) : ℕ :=
      ∏ p : ↥n.primeFactors,
        let e := n.factorization p.val;
        ![p.val ^ e + p.val ^ (e - 1),
            if p.val = 2 then (if e = 1 then 1 else 0) else if p.val % 4 = 1 then 2 else 0,
            if p.val = 2 then (if e = 1 then 3 else 4) else 2,
            if p.val = 2 then (if e = 1 then 1 else if e = 2 then 2 else 4) else 2]
          k
    (∃ e : A ≃+ U, ∀ j : ℤ, (e (j : A)).val = ((j / n : ℚ) : G)) ∧
      ∃ L : Set (AddSubgroup M),
        (∀ H, H ∈ L ↔ IsAddCyclic H ∧ Nat.card H = n) ∧
          ∃ rot conj : M ≃+ M,
            (∀ v, rot v = (-v.2, v.1) ∧ conj v = (v.1, -v.2)) ∧
              ∃ F : Fin 4 → L → L,
                (∀ q : L,
                    (F 0 q).val = q.val ∧
                      (F 1 q).val = q.val.map rot.toAddMonoidHom ∧
                        (F 2 q).val = q.val.map conj.toAddMonoidHom ∧ F 3 q = F 1 (F 2 q)) ∧
                  (∀ k : Fin 4, Nat.card { q : L // F k q = q } = factors k) ∧
                    ∃ ss : Finset (Finset L),
                      (∀ s,
                          s ∈ ss ↔
                            ∃ q : L,
                              ∀ x : L, x ∈ s ↔ x = q ∨ x = F 1 q ∨ x = F 2 q ∨ x = F 3 q) ∧
                        (∀ s ∈ ss, s.card = 2 ∨ s.card = 4) ∧
                          (ss.filter (fun s ↦ s.card = 2)).card * 2 =
                              factors 1 + factors 2 + factors 3 ∧
                            (ss.filter (fun s ↦ s.card = 4)).card * 4 +
                                (factors 1 + factors 2 + factors 3) =
                              factors 0 := by
  intro A M G U factors;
  refine
    ⟨fractions (by omega), {H | ∃ a b : ZMod n, IsCoprime a b ∧ H = lin a b}, charLines N,
      turnH, conjH, fun _ ↦ ⟨rfl, rfl⟩, tr, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun k ↦
      crtCnt (by omega) k, ?_⟩
  obtain ⟨ss, E, B, C, D⟩ := orbitCensus N; refine ⟨ss, ?_, B, C, D⟩; intro s;
  refine (E s).trans ?_; apply exists_congr; intro q
  have mem (u : Pt (ZMod n)) : u ∈ orb q ↔ u = q ∨ u = r q ∨ u = c q ∨ u = r (c q) := by
    simp [orb]
  constructor
  · intro h u; exact (h ▸ mem u)
  · intro h; exact Finset.ext (fun u ↦ (mem u).trans (h u).symm)

end MetaMathlibExt
