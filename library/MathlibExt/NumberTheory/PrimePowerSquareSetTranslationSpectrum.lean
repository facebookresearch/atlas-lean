/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ConsecutiveQuadraticPairs
public import MathlibExt.NumberTheory.Padics.SquareClasses
import Mathlib.Tactic

/-!
# Translates of the set of square classes in odd prime-power residue rings
-/

namespace SquareTranslate
open Finset
private abbrev R (p k : ℕ) :=
  ZMod (p ^ k)

private noncomputable def C (p k : ℕ) (h : ℤ) :=
  Nat.card { x : R p k // IsSquare x ∧ IsSquare (x + h) }

private abbrev rho (p k : ℕ) [Fact p.Prime] :=
  ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)

private noncomputable def non (p k : ℕ) [Fact p.Prime] :=
  Nat.card { x : R p (k + 1) // rho p k x = 0 ∧ IsSquare x }

private lemma unit_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) (x : R p (k + 1))
    (hx : rho p k x ≠ 0) : IsSquare x ↔ quadraticChar (ZMod p) (rho p k x) = 1 := by
  rw [quadraticChar_one_iff_isSquare hx]; constructor
  · exact fun h => h.map (rho p k)
  · intro h; let y : ℤ_[p] := x.val
    have r : PadicInt.toZMod y = rho p k x := by
      dsimp only [y]; rw [map_natCast]
      exact
        (map_natCast (rho p k) x.val).symm.trans
          (congrArg (rho p k) (ZMod.natCast_zmod_val x))
    have s := PadicInt.isSquare_of_isSquare_toZMod hp (r ▸ hx) (r ▸ h)
    have eq : PadicInt.toZModPow (k + 1) y = x := by
      dsimp [y]
      rw [map_natCast, ZMod.natCast_zmod_val]
    exact eq ▸ s.map (PadicInt.toZModPow (k + 1))

private lemma fibers {p : ℕ} [Fact p.Prime] (k : ℕ) (P : ZMod p → Prop) :
    Nat.card { x : R p (k + 1) // P (rho p k x) } =
      p ^ k * Nat.card { y : ZMod p // P y } := by
  classical
  let f : R p (k + 1) →+ ZMod p := (rho p k).toAddMonoidHom
  have onto : Function.Surjective f :=
    ZMod.castHom_surjective (dvd_pow_self p (Nat.succ_ne_zero k))
  have card := AddSubgroup.card_ker_mul_card_of_surjective onto
  rw [Nat.card_zmod, Nat.card_zmod] at card
  have ker : Nat.card f.ker = p ^ k :=
    Nat.eq_of_mul_eq_mul_right (Fact.out : Nat.Prime p).pos (card.trans (pow_succ p k))
  let e :
    { x : R p (k + 1) // P (f x) } ≃
      (Σ y : { y : ZMod p // P y }, { x : R p (k + 1) // f x = y.val }) :=
    { toFun := fun x => ⟨⟨f x.val, x.prop⟩, ⟨x.val, rfl⟩⟩,
      invFun := fun ⟨y, x⟩ => ⟨x.val, (congrArg P x.prop).mpr y.prop⟩,
      left_inv := fun _ => rfl,
      right_inv := by rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩; change f x = y at hx; subst y; rfl }
  have b (y : ZMod p) : Nat.card { x : R p (k + 1) // f x = y } = p ^ k :=
    (Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective onto y)).trans ker
  change Nat.card { x // P (f x) } = _; rw [Nat.card_congr e, Nat.card_sigma]
  simp only [b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  exact mul_comm _ _

private lemma splitCard {A : Type*} [Finite A] (P Q : A → Prop) :
    Nat.card { a // P a } = Nat.card { a // P a ∧ Q a } + Nat.card { a // P a ∧ ¬Q a } := by
  classical
  let e : { a // P a } ≃ { a // P a ∧ Q a } ⊕ { a // P a ∧ ¬Q a } :=
    {
      toFun := fun a =>
        if h : Q a.val then .inl ⟨a.val, a.prop, h⟩ else .inr ⟨a.val, a.prop, h⟩,
      invFun := Sum.elim (fun a => ⟨a.val, a.prop.1⟩) (fun a => ⟨a.val, a.prop.1⟩),
      left_inv := by intro x; by_cases h : Q x.val <;> simp [h],
      right_inv := by rintro (x | x) <;> simp [x.prop.2] }
  exact (Nat.card_congr e).trans Nat.card_sum

private lemma changeCard {A : Type*} {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) :
    Nat.card { a // P a } = Nat.card { a // Q a } :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

private lemma sqzero {p : ℕ} [Fact p.Prime] (x : ZMod p) : x * x = 0 ↔ x = 0 := by simp

private noncomputable def scale (p k : ℕ) : R p k →+ R p (k + 2) :=
  ZMod.lift (p ^ k)
    ⟨(p ^ 2 : ℕ) • Int.castAddHom _, by
      simp only [AddMonoidHom.smul_apply, Int.coe_castAddHom, nsmul_eq_mul]; push_cast
      rw [← pow_add, show 2 + k = k + 2 by omega, ← Nat.cast_pow, ZMod.natCast_self]⟩

private lemma scaleInt (p k : ℕ) (z : ℤ) :
    scale p k (z : R p k) = (p : R p (k + 2)) ^ 2 * z := by
  change (ZMod.lift (p ^ k) _) (Int.castAddHom _ z) = _; rw [ZMod.lift_castAddHom]
  simp [nsmul_eq_mul]

private lemma scaleInj {p : ℕ} [Fact p.Prime] (k : ℕ) : Function.Injective (scale p k) := by
  intro x y; obtain ⟨u, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨v, rfl⟩ := ZMod.intCast_surjective y
  rw [scaleInt, scaleInt, ← Int.cast_natCast p, ← Int.cast_pow, ← Int.cast_mul, ←
    Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub,
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rw [← mul_sub, pow_add, mul_comm ((p : ℤ) ^ k),
    mul_dvd_mul_iff_left
      (pow_ne_zero 2 (Int.natCast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero))]
  exact id

private lemma resScale {p : ℕ} [Fact p.Prime] (k : ℕ) (x : R p k) :
    rho p (k + 1) (scale p k x) = 0 := by
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective x
  rw [scaleInt, map_mul, map_pow, map_natCast, ZMod.natCast_self, zero_pow (by decide),
    zero_mul]

private lemma scaleSq {p : ℕ} [Fact p.Prime] (k : ℕ) (x : R p k) :
    IsSquare (scale p k x) ↔ IsSquare x := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x; constructor
  · rintro ⟨y, hy⟩; obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    have h := congrArg (rho p (k + 1)) hy; rw [resScale, map_mul, map_intCast] at h
    have z := (sqzero (b : ZMod p)).mp h.symm
    obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z
    refine ⟨(w : R p k), scaleInj k ?_⟩; rw [← Int.cast_mul, hy, scaleInt, hw]; push_cast
    ring
  · rintro ⟨y, hy⟩; obtain ⟨w, rfl⟩ := ZMod.intCast_surjective y
    refine ⟨(p : R p (k + 2)) * (w : R p (k + 2)), ?_⟩; rw [hy, ← Int.cast_mul, scaleInt]
    push_cast; ring

private lemma nonLift {p : ℕ} [Fact p.Prime] (k : ℕ) {x : R p (k + 2)}
    (hx : rho p (k + 1) x = 0) (sq : IsSquare x) : ∃ y : R p k, x = scale p k y := by
  obtain ⟨b, rfl⟩ := sq; obtain ⟨z, rfl⟩ := ZMod.intCast_surjective b
  rw [map_mul, map_intCast] at hx
  obtain ⟨w, hw⟩ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ((sqzero (z : ZMod p)).mp hx)
  refine ⟨((w * w : ℤ) : R p k), ?_⟩; rw [scaleInt, hw]; push_cast; ring

private lemma chiNonzero {p : ℕ} [Fact p.Prime] {u : ZMod p}
    (h : quadraticChar (ZMod p) u = 1) : u ≠ 0 := by
  intro e
  rw [e, quadraticChar_zero] at h; contradiction

private lemma chiCount {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Nat.card { u : ZMod p // quadraticChar (ZMod p) u = 1 } = (p - 1) / 2 := by
  classical
  let χ := quadraticChar (ZMod p); let X := univ.filter (fun x => χ x = 1)
  let Y := univ.filter (fun x => χ x = -1)
  have ec (x : ZMod p) : χ x = (if χ x = 1 then 1 else 0) - (if χ x = -1 then 1 else 0) := by
    by_cases z : x = 0
    · simp [χ, z]
    · rcases quadraticChar_dichotomy z with e | e <;> simp [χ, e]
  have cc (x : ZMod p) :
    (if χ x = 1 then 1 else 0) + (if χ x = -1 then 1 else 0) =
      (if x ≠ 0 then 1 else 0 : ℤ) := by
    by_cases z : x = 0
    · simp [χ, z]
    · rcases quadraticChar_dichotomy z with e | e <;> simp [χ, e, z]
  have hχ := quadraticChar_sum_zero (F := ZMod p) ((ZMod.ringChar_zmod_n p).substr hp)
  have sz := congrArg (fun f : ZMod p → ℤ => ∑ i, f i) (funext cc)
  have eq := congrArg (fun f : ZMod p → ℤ => ∑ i, f i) (funext ec)
  have n0 : ((univ.filter (fun x : ZMod p => x ≠ 0)).card) = p - 1 := by
    rw [show (univ.filter (fun x : ZMod p => x ≠ 0)) = univ.erase 0 by
    ext x; simp]
    simp [ZMod.card]
  simp only [sum_sub_distrib, sum_add_distrib, sum_boole] at eq sz
  rw [show (∑ i, χ i) = 0 from hχ] at eq; rw [n0] at sz
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; change X.card = _
  change 0 = (X.card : ℤ) - Y.card at eq; change (X.card : ℤ) + Y.card = _ at sz; omega

private lemma regular {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) :
    Nat.card { x : R p (k + 1) // IsSquare x ∧ rho p k x ≠ 0 } = p ^ k * ((p - 1) / 2) := by
  rw [← chiCount hp, ← fibers k]; apply changeCard; intro x
  exact
    ⟨fun ⟨h, n⟩ => (unit_iff hp k x n).mp h, fun h =>
      ⟨(unit_iff hp k x (chiNonzero h)).mpr h, chiNonzero h⟩⟩

private lemma twoRegular {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (t : ZMod p) (ht : t ≠ 0) :
    let χ := quadraticChar (ZMod p)
    4 * (Nat.card { u : ZMod p // χ u = 1 ∧ χ (u + t) = 1 } : ℤ) = p - 3 - χ t - χ (-t) := by
  classical
  intro χ; have n : χ t = 1 ∨ χ t = -1 := quadraticChar_dichotomy ht
  let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ t ht
  have h (x : ZMod p) : (χ x = χ t ∧ χ (x + 1) = χ t) ↔ (χ (e x) = 1 ∧ χ (e x + t) = 1) := by
    change _ ↔ χ (t * x) = 1 ∧ χ (t * x + t) = 1
    rw [show t * x + t = t * (x + 1) by
    ring, map_mul, map_mul]
    rcases n with z | z <;> rw [z] <;> simp; omega
  let f :=
    Equiv.subtypeEquiv (p := fun x => χ x = χ t ∧ χ (x + 1) = χ t) (q := fun x =>
      χ x = 1 ∧ χ (x + t) = 1) e h
  rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have c := ZMod.card_consecutive_quadratic_signs p hp (χ t) (χ t) n n
  change 4 * _ = (p : ℤ) - 2 - χ t * χ (-1) - χ t - χ t * χ t at c
  rw [show -t = (-1) * t by
  ring, map_mul]
  rcases n with z | z <;> rw [z] at c ⊢ <;> linarith

private lemma moveCard {A : Type*} [AddGroup A] (P : A → Prop) (h : A) :
    Nat.card { x // P (x + h) } = Nat.card { x // P x } :=
  Nat.card_congr (Equiv.subtypeEquiv (Equiv.addRight h) (fun _ => Iff.rfl))

private lemma charPiece {A : Type*} [Finite A] (P : A → Prop) (q : Prop) [Decidable q] :
    Nat.card { x // P x ∧ q } = (if q then Nat.card { x // P x } else 0) := by
  by_cases h : q
  · rw [ite_eq_left h]; apply changeCard; intro x; simp [h]
  · rw [ite_eq_right h]
    let _emptySquarePiece : IsEmpty { x // P x ∧ q } := ⟨fun x => h x.prop.2⟩
    exact Nat.card_of_isEmpty

private lemma unitShift {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) (h : ℤ)
    (ht : (h : ZMod p) ≠ 0) :
    (4 : ℤ) * C p (k + 1) h =
      p ^ k *
          ((p : ℤ) - 3 - quadraticChar (ZMod p) (h : ZMod p) -
            quadraticChar (ZMod p) (-(h : ZMod p))) +
        4 * non p k *
          ((if quadraticChar (ZMod p) (h : ZMod p) = 1 then 1 else 0) +
            (if quadraticChar (ZMod p) (-(h : ZMod p)) = 1 then 1 else 0)) := by
  classical
  let χ := quadraticChar (ZMod p); let f := rho p k; let t : ZMod p := h
  let H : R p (k + 1) := h; have fh : f H = t := map_intCast _ _
  let sq (x : R p (k + 1)) := IsSquare x ∧ IsSquare (x + H)
  let nz (x : R p (k + 1)) := f x = 0 ∧ IsSquare x
  have n₁ (x : R p (k + 1)) (z : f x = 0) : f (x + H) = t := by
    rw [map_add, z, zero_add, fh]
  have n₂ (x : R p (k + 1)) (z : f (x + H) = 0) : f x = -t := by
    rw [map_add, fh] at z
    exact eq_neg_of_add_eq_zero_left z
  have p₁ :=
    changeCard (P := fun x => sq x ∧ f x = 0) (Q := fun x => nz x ∧ χ t = 1)
      (by
        intro x; constructor
        · rintro ⟨⟨u, v⟩, z⟩
          exact ⟨⟨z, u⟩, n₁ x z ▸ (unit_iff hp k _ ((n₁ x z).trans_ne ht)).mp v⟩
        · rintro ⟨⟨z, u⟩, v⟩
          exact ⟨⟨u, (unit_iff hp k _ ((n₁ x z).trans_ne ht)).mpr ((n₁ x z) ▸ v)⟩, z⟩)
  have p₂ :=
    changeCard (P := fun x => (sq x ∧ f x ≠ 0) ∧ f (x + H) = 0) (Q := fun x =>
      nz (x + H) ∧ χ (-t) = 1)
      (by
        intro x; constructor
        · rintro ⟨⟨⟨u, v⟩, n⟩, z⟩; exact ⟨⟨z, v⟩, n₂ x z ▸ (unit_iff hp k _ n).mp u⟩
        · rintro ⟨⟨z, v⟩, u⟩; have n : f x ≠ 0 := (n₂ x z).trans_ne (neg_ne_zero.mpr ht)
          exact ⟨⟨⟨(unit_iff hp k _ n).mpr ((n₂ x z) ▸ u), v⟩, n⟩, z⟩)
  have p₃ :=
    changeCard (P := fun x => (sq x ∧ f x ≠ 0) ∧ f (x + H) ≠ 0) (Q := fun x =>
      χ (f x) = 1 ∧ χ (f x + t) = 1)
      (by
        intro x; have e : f (x + H) = f x + t := by rw [map_add, fh]
        rw [← e]; constructor
        · rintro ⟨⟨⟨u, v⟩, a⟩, b⟩
          exact ⟨(unit_iff hp k _ a).mp u, (unit_iff hp k _ b).mp v⟩
        · rintro ⟨u, v⟩
          exact
            ⟨⟨⟨(unit_iff hp k _ (chiNonzero u)).mpr u,
                  (unit_iff hp k _ (chiNonzero v)).mpr v⟩,
                chiNonzero u⟩,
              chiNonzero v⟩)
  have count := splitCard sq (fun x => f x = 0)
  rw [splitCard (fun x => sq x ∧ f x ≠ 0) (fun x => f (x + H) = 0), p₁, p₂, p₃, charPiece,
    charPiece, moveCard] at count
  have blocks := fibers k (fun y => χ y = 1 ∧ χ (y + t) = 1); rw [blocks] at count
  have formula := twoRegular hp t ht
  change
    C p (k + 1) h =
      (if χ t = 1 then non p k else 0) +
        ((if χ (-t) = 1 then non p k else 0) + _) at count
  rw [count]; push_cast
  split_ifs <;> push_cast <;> nlinarith [congrArg (fun z : ℤ => (p : ℤ) ^ k * z) formula]

private lemma evenPart {p : ℕ} [Fact p.Prime] (k : ℕ) (P : R p (k + 2) → Prop) :
    Nat.card { x : R p (k + 2) // IsSquare x ∧ rho p (k + 1) x = 0 ∧ P x } =
      Nat.card { y : R p k // IsSquare y ∧ P (scale p k y) } := by
  let f (y : { y : R p k // IsSquare y ∧ P (scale p k y) }) :
    { x : R p (k + 2) // IsSquare x ∧ rho p (k + 1) x = 0 ∧ P x } :=
    ⟨scale p k y.val, (scaleSq k _).mpr y.prop.1, resScale k _, y.prop.2⟩
  have hi : Function.Injective f := fun _ _ e =>
    Subtype.ext (scaleInj k (congrArg Subtype.val e))
  have hs : Function.Surjective f := by
    rintro ⟨x, sq, z, mem⟩
    obtain ⟨y, rfl⟩ := nonLift k z sq; exact ⟨⟨y, (scaleSq k _).mp sq, mem⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩).symm

private lemma nonBase {p : ℕ} [Fact p.Prime] : non p 0 = 1 := by
  let S := { x : R p 1 // rho p 0 x = 0 ∧ IsSquare x }
  have zero (x : S) : x.val = 0 := by
    obtain ⟨z, e⟩ := ZMod.intCast_surjective x.val
    have h := x.prop.1; rw [← e, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    rw [← e, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]; exact h
  exact
    Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun x y => Subtype.ext ((zero x).trans (zero y).symm)⟩,
        ⟨⟨0, by simp, ⟨0, by simp⟩⟩⟩⟩

private lemma nonRec {p : ℕ} [Fact p.Prime] (k : ℕ) : non p (k + 1) = C p k 0 := by
  calc
    non p (k + 1) =
        Nat.card { x : R p (k + 2) // IsSquare x ∧ rho p (k + 1) x = 0 ∧ True } :=
      changeCard (fun x => by tauto)
    _ = Nat.card { y : R p k // IsSquare y ∧ True } := (evenPart k (fun _ => True))
    _ = C p k 0 := changeCard (fun x => by simp)

private lemma unshifted {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) :
    C p (k + 1) 0 = non p k + p ^ k * ((p - 1) / 2) := by
  have e := splitCard (fun x : R p (k + 1) => IsSquare x) (fun x => rho p k x = 0)
  rw [regular hp k] at e
  calc
    C p (k + 1) 0 = Nat.card { x : R p (k + 1) // IsSquare x } :=
      changeCard (fun x => by simp)
    _ = _ := by rw [e]; congr 1; exact changeCard (fun x => and_comm)

private lemma modulusOne (p : ℕ) (h : ℤ) : C p 0 h = 1 := by
  change Nat.card { x : ZMod 1 // IsSquare x ∧ IsSquare (x + h) } = 1
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨inferInstance, ⟨⟨0, ⟨0, by simp⟩, ⟨0, Subsingleton.elim _ _⟩⟩⟩⟩

private def U (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => U p k + p ^ k * ((p - 1) / 2)

private lemma exactNon {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) : non p k = U p k := by
  induction k using Nat.twoStepInduction with
  | zero => exact nonBase
  | one => exact (nonRec 0).trans (modulusOne p 0)
  | more k ih _ => rw [nonRec, unshifted hp, ih]; rfl

private lemma noCommon {p : ℕ} [Fact p.Prime] {k : ℕ} {h : ℤ} (nh : ¬(p : ℤ) ^ 2 ∣ h)
    (x : R p (k + 2)) (z : rho p (k + 1) x = 0) (sq : IsSquare x) (sq' : IsSquare (x + h))
    (hz : (h : ZMod p) = 0) : False := by
  obtain ⟨y, e⟩ := nonLift k z sq
  obtain ⟨w, f⟩ :=
    nonLift k
      (show rho p (k + 1) (x + h) = 0 by rw [map_add, map_intCast, z, hz, add_zero]) sq'
  have eq : (h : R p (k + 2)) = scale p k (w - y) := by rw [map_sub, ← e, ← f]; abel
  obtain ⟨v, hv⟩ := ZMod.intCast_surjective (w - y)
  rw [← hv, scaleInt, ← Int.cast_natCast p, ← Int.cast_pow, ← Int.cast_mul,
    ZMod.intCast_eq_intCast_iff_dvd_sub] at eq
  push_cast at eq
  have dv : ((p : ℤ) ^ 2) ∣ (p : ℤ) ^ 2 * v - h :=
    (pow_dvd_pow _ (by omega : 2 ≤ k + 2)).trans eq
  exact nh ((dvd_sub_right (dvd_mul_right _ _)).mp dv)

private lemma ramShift {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) (h : ℤ)
    (ht : (h : ZMod p) = 0) :
    C p (k + 2) h =
      p ^ (k + 1) * ((p - 1) / 2) +
        (if (p : ℤ) ^ 2 ∣ h then C p k (h / (p : ℤ) ^ 2) else 0) := by
  let f := rho p (k + 1); let H : R p (k + 2) := h
  let P (x : R p (k + 2)) := IsSquare x ∧ IsSquare (x + H)
  have same (x : R p (k + 2)) : f (x + H) = f x := by
    rw [map_add, map_intCast, ht, add_zero]
  have reg :=
    changeCard (P := fun x => P x ∧ f x ≠ 0) (Q := fun x => IsSquare x ∧ f x ≠ 0)
      (by
        intro x; constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · rintro ⟨a, b⟩
          have t : quadraticChar (ZMod p) (f (x + H)) = 1 := by
            rw [same]
            exact (unit_iff hp _ _ b).mp a
          exact ⟨⟨a, (unit_iff hp _ _ ((same x).trans_ne b)).mpr t⟩, b⟩)
  have cnt := splitCard P (fun x => f x = 0); rw [reg, regular hp (k + 1)] at cnt
  change C p (k + 2) h = _ at cnt; rw [cnt, add_comm]; congr 1
  by_cases dv : (p : ℤ) ^ 2 ∣ h
  · rw [ite_eq_left dv]; let z := h / (p : ℤ) ^ 2
    have ez : (p : ℤ) ^ 2 * z = h := Int.mul_ediv_cancel' dv
    have shift : scale p k (z : R p k) = H := by
      rw [scaleInt]
      exact_mod_cast congrArg (fun a : ℤ => (a : R p (k + 2))) ez
    rw [changeCard (P := fun x => P x ∧ f x = 0) (Q := fun x =>
        IsSquare x ∧ f x = 0 ∧ IsSquare (x + H)) (fun x => by dsimp [P]; tauto),
      evenPart k (fun x => IsSquare (x + H))]
    apply changeCard; intro x; rw [← shift, ← map_add, scaleSq]
  · rw [ite_eq_right dv]
    let _emptyTranslationFiber : IsEmpty { x // P x ∧ f x = 0 } :=
      ⟨fun x => noCommon dv x.val x.prop.2 x.prop.1.1 x.prop.1.2 ht⟩
    exact Nat.card_of_isEmpty

private lemma unitSum (p k : ℕ) :
    U p k = 1 + ∑ j ∈ range (k / 2), p ^ (2 * j + k % 2) * ((p - 1) / 2) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more k ih _ =>
    rw [U, show (k + 2) / 2 = k / 2 + 1 by omega, show (k + 2) % 2 = k % 2 by omega,
      sum_range_succ, ih, show 2 * (k / 2) + k % 2 = k by
    omega]
    omega

private instance fiveTranslatePrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private def residueSign (h : ℤ) : ℤ :=
  if h % 5 = 0 then 0 else if h % 5 = 1 ∨ h % 5 = 4 then 1 else -1

private lemma signFive (h : ℤ) : quadraticChar (ZMod 5) (h : ZMod 5) = residueSign h := by
  have e : (h : ZMod 5) = ((h % 5 : ℤ) : ZMod 5) := by
    rw [ZMod.intCast_eq_intCast_iff']
    simp
  rw [e]; unfold residueSign; have lo := Int.emod_nonneg h (by decide : (5 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos h (by decide : (0 : ℤ) < 5)
  interval_cases h % 5 <;> norm_num [quadraticChar, IsSquare] <;> decide +kernel

private def atFive (k : ℕ) (h : ℤ) : ℤ :=
  match k with
  | 0 => 1
  | n + 1 =>
    if h % 5 = 0 then
      (5 : ℤ) ^ n * 2 +
        (match n with
        | 0 => 1
        | j + 1 => if h % 25 = 0 then atFive j (h / 25) else 0)
    else if residueSign h = 1 then 2 * U 5 n else 5 ^ n

private lemma fiveEval (k : ℕ) (h : ℤ) : (C 5 k h : ℤ) = atFive k h := by
  induction k using Nat.strong_induction_on generalizing h with
  | ind k ih =>
    cases k with
    | zero => rw [modulusOne]; rfl
    | succ n =>
      by_cases v : h % 5 = 0
      · have z : (h : ZMod 5) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.dvd_of_emod_eq_zero v)
        cases n with
        |
          zero =>
          have e : C 5 1 h = C 5 1 0 :=
            changeCard
              (fun x => by
                change (IsSquare x ∧ IsSquare (x + (h : ZMod 5))) ↔ _; rw [z]
                simp)
          rw [e, unshifted (by decide : 5 ≠ 2), nonBase]; simp [atFive, v]
        | succ j =>
          rw [ramShift (by decide : 5 ≠ 2) j h z]
          simp only [atFive, v, ite_true, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          change _ + ((if (5 : ℤ) ^ 2 ∣ h then C 5 j (h / 5 ^ 2) else 0 : ℕ) : ℤ) = _ + _
          congr 1; change ((if (25 : ℤ) ∣ h then C 5 j (h / 25) else 0 : ℕ) : ℤ) = _
          by_cases d : (25 : ℤ) ∣ h
          · rw [ite_eq_left d, ite_eq_left (Int.emod_eq_zero_of_dvd d), ih j (by omega)]
          · rw [ite_eq_right d, ite_eq_right (fun z => d (Int.dvd_of_emod_eq_zero z))]
            rfl
      · have z : (h : ZMod 5) ≠ 0 := fun e =>
          v (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e))
        have e := unitShift (p := 5) (by decide) n h z
        rw [← Int.cast_neg, signFive, signFive, exactNon (by decide : 5 ≠ 2)] at e
        have sym : residueSign (-h) = residueSign h := by simp only [residueSign]; omega
        have sign : residueSign h = 1 ∨ residueSign h = -1 := by
          simp [residueSign, v]
          tauto
        rw [sym] at e; rw [atFive.eq_def]; simp only [v, ite_false]
        rcases sign with a | a <;> rw [a] at e ⊢ <;> norm_num at e ⊢ <;> linarith

/-- **Intersections of a prime-power square set with all its translates.**
Let $p$ be an odd prime, $k\ge0$ and $h$ an integer. Count the square classes $x$ modulo $p^k$, zero
included, for which $x+h$ is also a square modulo $p^k$. At exponent zero the count is one. For
$k=n+1$ there are $F=p^n(p-1)/2$ unit squares. Nonunit squares number one plus $(p-1)/2$ times the
sum of $p^j$ for $j=n-2,n-4,\ldots$ ending at the last nonnegative exponent.

For a unit shift, put $a=(h/p)$ and $b=(-h/p)$. The count is
$p^n(p-3-a-b)/4$ plus the nonunit count for each of $a,b$ equal to one.
For a shift divisible by $p$ all $F$ unit squares survive. At exponent one
there is one further class; at larger exponents there is no further class
unless $p^2$ divides the shift, in which case the additional count is the
one two exponents earlier at shift $h/p^2$. Modulo 625 the intersection
sizes $22,125,250,252,255,260,261$ occur respectively for
$250,250,100,10,10,4,1$ shifts.

Source: Joseph Lee and Abhinav Kumar, MIT 18.781, [lecture 11](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/06ed224cda693f979b64b07b2ff180b8_MIT18_781S12_lec11.pdf#page=4),
pp. 4–5, and [problem set 5](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/a9a510685e47567b37d5a35aac047b1d_MIT18_781S12_pset5.pdf#page=1), problems 3 and 9.
The lecture counts adjacent squares over a prime field. The full translation
recursion and the spectrum at 625 are derived here. -/
public theorem prime_power_square_set_translation_spectrum :
    let count (p k : ℕ) (h : ℤ) :=
      Nat.card { x : ZMod (p ^ k) // IsSquare x ∧ IsSquare (x + h) }
    (∀ p h, count p 0 h = 1) ∧
      (∀ (p : ℕ) [Fact p.Prime],
          p ≠ 2 →
            ∀ (n : ℕ) (h : ℤ),
              let χ := quadraticChar (ZMod p)
              let u := 1 + ∑ j ∈ range (n / 2), p ^ (2 * j + n % 2) * ((p - 1) / 2)
              ((h : ZMod p) ≠ 0 →
                  (4 : ℤ) * count p (n + 1) h =
                    p ^ n * ((p : ℤ) - 3 - χ (h : ZMod p) - χ (-(h : ZMod p))) +
                      4 * u *
                        ((if χ (h : ZMod p) = 1 then 1 else 0) +
                          (if χ (-(h : ZMod p)) = 1 then 1 else 0))) ∧
                ((h : ZMod p) = 0 →
                  count p (n + 1) h =
                    p ^ n * ((p - 1) / 2) +
                      (match n with
                      | 0 => 1
                      | j + 1 =>
                        if (p : ℤ) ^ 2 ∣ h then count p j (h / (p : ℤ) ^ 2) else 0))) ∧
        (∀ i : Fin 7,
          Nat.card
              { h : Fin 625 //
                count 5 4 (h.val : ℤ) =
                  (![22, 125, 250, 252, 255, 260, 261] : Fin 7 → ℕ) i } =
            (![250, 250, 100, 10, 10, 4, 1] : Fin 7 → ℕ) i) := by
  intro count; refine ⟨modulusOne, ?_, ?_⟩
  · intro p _ hp n h χ u; constructor
    · intro z; simpa only [count, χ, u, C, exactNon hp, unitSum] using unitShift hp n h z
    · intro z
      cases n with
      |
        zero =>
        have v : (h : R p 1) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z
        have e : C p 1 h = C p 1 0 := changeCard (fun x => by rw [v]; simp)
        change C p 1 h = p ^ 0 * ((p - 1) / 2) + 1
        rw [e, unshifted hp, nonBase, add_comm]
      | succ j => exact ramShift hp j h z
  · intro i; let size : Fin 7 → ℕ := ![22, 125, 250, 252, 255, 260, 261]
    rw [changeCard (P := fun h : Fin 625 => count 5 4 (h.val : ℤ) = size i) (Q := fun h =>
        atFive 4 (h.val : ℤ) = (size i : ℤ))
        (by intro h; rw [← fiveEval]; exact_mod_cast Iff.rfl)]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; fin_cases i <;> decide +kernel


end SquareTranslate
