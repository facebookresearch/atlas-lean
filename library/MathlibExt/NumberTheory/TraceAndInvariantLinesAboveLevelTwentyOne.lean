/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! # Trace and invariant-line counts in one congruence class at level twenty-one -/

namespace MetaMathlibExt
open Matrix Nat
private abbrev roots (n : ℕ) (a : ℤ) :=
  {x : ZMod n | x ^ 2 = (a : ZMod n)}

private lemma zeroLevel (a : ℤ) : (roots 1 a).ncard = 1 := by
  have e : roots 1 a = Set.univ := by
    ext x;
    simp [roots, Subsingleton.elim (x ^ 2) (a : ZMod 1)]
  rw [e, Set.ncard_univ, Nat.card_zmod]

private lemma rootLift {p : ℕ} (P : p.Prime) (odd : p ≠ 2) (A : ℤ) {u : ZMod p} (U : u ≠ 0)
    (H : u ^ 2 = (A : ZMod p)) (k : ℕ) :
    ∃ z : ℤ, (z : ZMod p) = u ∧ (z : ZMod (p ^ (k + 1))) ^ 2 = A := by
  let pr : Fact p.Prime := ⟨P⟩
  induction k with
  | zero =>
    refine ⟨(u.val : ℤ), by simp, ?_⟩; rw [Nat.zero_add, pow_one];
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using H
  | succ k ih =>
    obtain ⟨z, Z, J⟩ := ih; let n := p ^ (k + 1)
    obtain ⟨v, V⟩ : (n : ℤ) ∣ A - z ^ 2 := by
      apply Int.modEq_iff_dvd.mp;
      apply (ZMod.intCast_eq_intCast_iff ..).mp; simpa using J
    let D := (v : ZMod p) / (2 * u)
    have nz : (2 : ZMod p) ≠ 0 := by
      intro e; have h := (ZMod.natCast_eq_zero_iff 2 p).mp e;
      exact odd ((Nat.dvd_prime (by decide)).mp h |>.resolve_left P.ne_one)
    have de : 2 * u * (D.val : ZMod p) = v := by
      rw [ZMod.natCast_zmod_val]; dsimp [D];
      field_simp
    obtain ⟨t, T⟩ : (p : ℤ) ∣ v - 2 * z * D.val := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp; push_cast; rw [Z, de, sub_self]
    refine ⟨z + n * D.val, ?_, ?_⟩
    · have nn : (n : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff ..).mpr (dvd_pow_self _ (by omega))
      push_cast; rw [nn, zero_mul, add_zero, Z]
    · have W : (n : ℤ) * p ∣ A - (z + (n : ℤ) * D.val) ^ 2 := by
        obtain ⟨w, W⟩ : (p : ℤ) ∣ n := by
          exact_mod_cast (dvd_pow_self p (by omega : k + 1 ≠ 0))
        use t - w * D.val ^ 2; linear_combination V + (n : ℤ) * T - (n : ℤ) * D.val ^ 2 * W
      have W' : ((p ^ (k + 1 + 1) : ℕ) : ℤ) ∣ A - (z + (n : ℤ) * D.val) ^ 2 := by
        rw [pow_succ, Nat.cast_mul]; exact W
      simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
        (ZMod.intCast_eq_intCast_iff ..).mpr (Int.modEq_iff_dvd.mpr W')

open Classical in
private lemma unitCount {p : ℕ} (P : p.Prime) (odd : p ≠ 2) (a : ℤ) (A : (a : ZMod p) ≠ 0)
    (k : ℕ) : (roots (p ^ (k + 1)) a).ncard = if IsSquare (a : ZMod p) then 2 else 0 := by
  classical
  let pr : Fact p.Prime := ⟨P⟩; let nz : NeZero p := ⟨P.ne_zero⟩; let n := p ^ (k + 1)
  let j := ZMod.castHom (show p ∣ n from dvd_pow_self _ (by omega)) (ZMod p)
  have unit (x : ZMod n) (h : j x ≠ 0) : IsUnit x := by
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]; apply P.coprime_pow_of_not_dvd;
    intro D; apply h;
    rw [← ZMod.natCast_zmod_val x, map_natCast, (ZMod.natCast_eq_zero_iff ..).mpr D]
  split_ifs with H
  · obtain ⟨u, U⟩ := H; have U0 : u ≠ 0 := fun e ↦ A (by simp [U, e])
    obtain ⟨z, Z, T⟩ := rootLift P odd a U0 (by rw [U, pow_two]) k
    have nz2 : (2 : ZMod p) ≠ 0 := by
      intro eq;
      exact
        odd
          (((Nat.dvd_prime (by decide)).mp
                ((ZMod.natCast_eq_zero_iff 2 p).mp eq)).resolve_left
            P.ne_one)
    have ne : (z : ZMod n) ≠ -z := by
      intro V; have B := congrArg j V; simp only [map_intCast, map_neg, Z] at B
      exact (mul_ne_zero nz2 U0) (by linear_combination B)
    have eq : roots n a = {(z : ZMod n), (-(z : ZMod n))} := by
      ext x; change x ^ 2 = (a : ZMod n) ↔ _;
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
      · intro X; have h : (x - z) * (x + z) = 0 := by linear_combination X - T
        by_cases H0 : j (x - z) = 0
        · have E : j (x + z) ≠ 0 := by
            rw [map_add, map_intCast, Z];
            rw [map_sub, map_intCast, Z, sub_eq_zero] at H0; rw [H0]; intro W;
            exact (mul_ne_zero nz2 U0) (by linear_combination W)
          left; apply sub_eq_zero.mp;
          exact (unit _ E).mul_right_cancel (h.trans (zero_mul _).symm)
        · right; have W := (unit _ H0).mul_left_cancel (h.trans (mul_zero _).symm);
          linear_combination W
      · rintro (rfl | rfl) <;> simpa using T
    rw [eq, Set.ncard_pair ne]
  · rw [Set.ncard_eq_zero]; apply Set.eq_empty_iff_forall_notMem.mpr; intro x X; apply H;
    use j x; change x ^ 2 = (a : ZMod n) at X; rw [← sq]; simpa using (congrArg j X).symm

private lemma doubleStep (p d : ℕ) (P : p.Prime) (D : 0 < d) (A : ℤ) :
    (roots (p ^ 2 * d) ((p : ℤ) ^ 2 * A)).ncard = p * (roots d A).ncard := by
  classical
  let np : NeZero p := ⟨P.ne_zero⟩; let nd : NeZero d := ⟨D.ne'⟩; let n := p ^ 2 * d;
  let nn : NeZero n := ⟨(Nat.mul_pos (pow_pos P.pos _) D).ne'⟩
  let f (s : Fin p × roots d A) : ZMod n := ((p * (s.2.val.val + d * s.1.val) : ℕ) : ZMod n)
  have small (s : Fin p × roots d A) : p * (s.2.val.val + d * s.1.val) < n := by
    have h := s.2.val.val_lt; have L := Nat.mul_le_mul_left d s.1.isLt;
    rw [Nat.mul_succ] at L; have e : s.2.val.val + d * s.1.val < d * p := by omega
    exact (show p * (d * p) = n by dsimp [n]; ring) ▸ Nat.mul_lt_mul_of_pos_left e P.pos
  have val (s) : (f s).val = p * (s.2.val.val + d * s.1.val) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (small _)]
  have root (s) : f s ∈ roots n ((p : ℤ) ^ 2 * A) := by
    have h : (d : ℤ) ∣ A - (s.2.val.val : ℤ) ^ 2 :=
      Int.modEq_iff_dvd.mp
        ((ZMod.intCast_eq_intCast_iff ..).mp
          (by push_cast; rw [ZMod.natCast_zmod_val]; exact s.2.property))
    obtain ⟨u, U⟩ := h; change (f s) ^ 2 = (_ : ZMod n); dsimp [f]; push_cast
    have T : (n : ℤ) ∣ (p : ℤ) ^ 2 * A - ((p : ℤ) * (s.2.val.val + d * s.1.val)) ^ 2 :=
      ⟨u - 2 * s.2.val.val * s.1.val - (d : ℤ) * s.1.val ^ 2, by
        dsimp [n];
        linear_combination (p : ℤ) ^ 2 * U⟩
    simpa only [Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_natCast] using
      (ZMod.intCast_eq_intCast_iff ..).mpr (Int.modEq_iff_dvd.mpr T)
  let g (s : Fin p × roots d A) : roots n ((p : ℤ) ^ 2 * A) := ⟨f s, root s⟩
  have inj : Function.Injective g := by
    rintro ⟨i, x⟩ ⟨j, y⟩ H;
    have E := congrArg (fun z : roots n ((p : ℤ) ^ 2 * A) ↦ z.val.val) H;
    change (f _).val = (f _).val at E; rw [val, val] at E;
    have V := Nat.eq_of_mul_eq_mul_left P.pos E
    obtain X : x.val = y.val :=
      ZMod.val_injective d
        (by
          have T := congrArg (· % d) V;
          simpa [Nat.mod_eq_of_lt x.val.val_lt, Nat.mod_eq_of_lt y.val.val_lt] using T)
    apply
      Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left D (Nat.add_left_cancel (X ▸ V))))
        (Subtype.ext X)
  have onto : Function.Surjective g := by
    rintro ⟨x, X⟩;
    let modp : ZMod n →+* ZMod p :=
      ZMod.castHom (show p ∣ n from ⟨p * d, by dsimp [n]; ring⟩) (ZMod p)
    have pr : Fact p.Prime := ⟨P⟩; have E := congrArg modp X;
    change modp (x ^ 2) = modp (((p : ℤ) ^ 2 * A : ℤ) : ZMod n) at E;
    rw [map_pow, map_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self,
      zero_pow (by decide : 2 ≠ 0), zero_mul] at E
    have q0 : modp x = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp E;
    have div : p ∣ x.val :=
      (ZMod.natCast_eq_zero_iff ..).mp
        (by rw [← ZMod.natCast_zmod_val x] at q0; rw [map_natCast] at q0; exact q0)
    obtain ⟨y, Y⟩ := div; have I := x.val_lt;
    rw [Y, show n = p * (d * p) by dsimp [n]; ring] at I;
    have small := Nat.lt_of_mul_lt_mul_left I
    let z : ZMod d := y;
    have Z : z ∈ roots d A := by
      have K :=
        Int.modEq_iff_dvd.mp
          ((ZMod.intCast_eq_intCast_iff ((x.val : ℤ) ^ 2) ((p : ℤ) ^ 2 * A) n).mp
            (by
              push_cast; rw [ZMod.natCast_zmod_val];
              simpa only [roots, Set.mem_ofPred_eq, Int.cast_mul, Int.cast_pow,
                Int.cast_natCast] using X));
      obtain ⟨c, C⟩ := K; rw [Y] at C; dsimp only [n] at C; push_cast at C
      have U : A - (y : ℤ) ^ 2 = d * c := by
        apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast P.ne_zero : (p : ℤ) ≠ 0));
        linear_combination C
      have rel :=
        (ZMod.intCast_eq_intCast_iff ((y : ℤ) ^ 2) A d).mpr (Int.modEq_iff_dvd.mpr ⟨c, U⟩);
      simpa [z, roots] using rel
    refine
      ⟨(⟨y / d, (Nat.div_lt_iff_lt_mul D).mpr (by simpa [Nat.mul_comm] using small)⟩, ⟨z, Z⟩),
        Subtype.ext (ZMod.val_injective n ?_)⟩;
    change (f _).val = _; rw [val, Y]; change p * ((y : ZMod d).val + d * (y / d)) = p * y;
    rw [ZMod.val_natCast, Nat.mod_add_div]
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective g ⟨inj, onto⟩).symm,
    Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq]

private lemma recursion (p : ℕ) (P : p.Prime) (s n : ℕ) (a : ℤ) :
    (roots (p ^ (2 * s + n)) ((p : ℤ) ^ (2 * s) * a)).ncard =
      p ^ s * (roots (p ^ n) a).ncard := by
  induction s with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, one_mul];
    congr 3 <;>
      first
      | exact Nat.zero_add _
  | succ s
    ih =>
    have E :
      ∀ {R : Type} [CommMonoid R] (x : R), x ^ (2 * (s + 1) + n) = x ^ 2 * x ^ (2 * s + n) :=
      fun x ↦ by rw [← pow_add]; congr 1; omega
    have T : (p : ℤ) ^ (2 * (s + 1)) * a = (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * s) * a) := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    rw [E p, T, doubleStep p _ P (pow_pos P.pos _), ih, pow_succ]; ring

private lemma zero3 (k : ℕ) : (roots (3 ^ k) 0).ncard = 3 ^ (k / 2) := by
  obtain ⟨s, rfl | rfl⟩ : ∃ s, k = 2 * s ∨ k = 2 * s + 1 := ⟨k / 2, by omega⟩
  · simpa [zeroLevel] using recursion 3 (by decide) s 0 0
  · have Z : (roots 3 0).ncard = 1 := by
      have E : roots 3 0 = {0} := by ext x; change x ^ 2 = (0 : ℤ) ↔ _; simp
      rw [E, Set.ncard_singleton]
    have H := recursion 3 (by decide) s 1 0;
    simpa [Z, show (2 * s + 1) / 2 = s by omega] using H

private lemma odd3 {n : ℕ} (a : ℤ) (unit : (a : ZMod 3) ≠ 0) :
    (roots (3 ^ (n + 2)) (3 * a)).ncard = 0 := by
  apply (Set.ncard_eq_zero (by toFinite_tac)).mpr; apply Set.eq_empty_iff_forall_notMem.mpr;
  intro x h
  let j :=
    ZMod.castHom
      (show 9 ∣ 3 ^ (n + 2) by change 3 ^ 2 ∣ 3 ^ (n + 2); exact pow_dvd_pow 3 (by omega))
      (ZMod 9)
  have H := congrArg j h; change j (x ^ 2) = j _ at H;
  rw [map_pow, map_intCast, Int.cast_mul, Int.cast_ofNat] at H
  let map9 : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
  have bad : ∀ x a : ZMod 9, x ^ 2 = 3 * a → map9 a = 0 := by decide
  exact unit (by simpa only [map_intCast] using bad _ _ H)

open Classical in
private lemma count3 {k t : ℕ} (_K : 0 < k) (T : t % 21 = 20) :
    let v := min k ((t - 2).factorization 3);
    let u := (t - 2) / 3 ^ v;
    let a := (t : ℤ) ^ 2 - 4
    (roots (3 ^ k) a).ncard =
      if v = k then 3 ^ (k / 2) else if 2 ∣ v ∧ u % 3 = 1 then 2 * 3 ^ (v / 2) else 0 := by
  intro v u a; have t2 : 2 ≤ t := by omega
  have P : Nat.Prime 3 := by decide
  have nz : t - 2 ≠ 0 := by omega
  have D : 3 ^ v ∣ t - 2 := (P.pow_dvd_iff_le_factorization nz).mpr (min_le_right ..)
  have E : t - 2 = 3 ^ v * u := (Nat.mul_div_cancel' D).symm
  let b := (u : ℤ) * (t + 2);
  have eq : a = (3 : ℤ) ^ v * b := by
    have e := congrArg (Nat.cast : ℕ → ℤ) E;
    rw [Nat.cast_sub t2] at e; push_cast at e; dsimp [a, b];
    linear_combination (t + 2 : ℤ) * e
  by_cases full : v = k
  · rw [ite_eq_left full];
    have Z : ((a : ℤ) : ZMod (3 ^ k)) = 0 := by
      have W :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a (3 ^ k)).mpr
          (show ((3 ^ k : ℕ) : ℤ) ∣ a from ⟨b, by rw [eq, full]; push_cast; rfl⟩);
      exact W
    have E' : roots (3 ^ k) a = roots (3 ^ k) 0 := by
      ext x; change x ^ 2 = _ ↔ x ^ 2 = _;
      rw [Z, Int.cast_zero]
    rw [E', zero3]
  · rw [ite_eq_right full];
    have V : v = (t - 2).factorization 3 := min_eq_right (by dsimp [v] at full; omega)
    have nv : ¬3 ∣ u := by
      rw [show u = (t - 2) / 3 ^ (t - 2).factorization 3 from
          congrArg (fun n ↦ (t - 2) / 3 ^ n) V];
      exact Nat.not_dvd_ordCompl P nz
    have bv : (b : ZMod 3) = u := by
      dsimp [b]; push_cast;
      have h : (t : ZMod 3) = 2 :=
        (ZMod.natCast_eq_natCast_iff ..).mpr (by change t % 3 = 2 % 3; omega);
      rw [h, show (2 + 2 : ZMod 3) = 1 by decide, mul_one]
    have bu : (b : ZMod 3) ≠ 0 := bv ▸ fun h ↦ nv ((ZMod.natCast_eq_zero_iff ..).mp h)
    have vk : v < k := by have h := min_le_left k ((t - 2).factorization 3); omega
    obtain ⟨s, vs | vs⟩ : ∃ s, v = 2 * s ∨ v = 2 * s + 1 := ⟨v / 2, by omega⟩
    · obtain ⟨j, K'⟩ : ∃ j, k = 2 * s + (j + 1) := ⟨k - v - 1, by omega⟩;
      have R := recursion 3 P s (j + 1) b; simp only [Nat.cast_ofNat] at R;
      rw [eq, vs, K', R, unitCount P (by decide) b bu j, bv]
      have sqiff : IsSquare (u : ZMod 3) ↔ u % 3 = 1 := by
        have sq : ∀ x : ZMod 3, x ≠ 0 → (IsSquare x ↔ x = 1) := by
          intro x hx; constructor
          · rintro ⟨y, rfl⟩;
            fin_cases y <;>
              first
              | contradiction
              | rfl
          · rintro rfl; exact ⟨1, by decide⟩
        rw [sq _ (bv ▸ bu), ← Nat.cast_one (R := ZMod 3), ZMod.natCast_eq_natCast_iff]; rfl
      by_cases sq : u % 3 = 1
      · simp [sq, sqiff.mpr sq, mul_comm]
      · have ns : ¬IsSquare (u : ZMod 3) := fun h ↦ sq (sqiff.mp h)
        simp [sq, ns]
    · obtain ⟨j, K'⟩ : ∃ j, k = 2 * s + (j + 2) := ⟨k - v - 1, by omega⟩
      have R := recursion 3 P s (j + 2) (3 * b); simp only [Nat.cast_ofNat] at R;
      rw [eq, vs, K', pow_succ, mul_assoc, R, odd3 b bu, mul_zero, ite_eq_right (by omega)]

private lemma squareCRT {m n : ℕ} (C : m.Coprime n) (a : ℤ) :
    (roots (m * n) a).ncard = (roots m a).ncard * (roots n a).ncard := by
  let e := ZMod.chineseRemainder C
  have iso : roots (m * n) a ≃ roots m a × roots n a :=
    { toFun := fun x ↦
        (⟨(e x.val).1, by
            change (e x.val).1 ^ 2 = (a : ZMod m);
            have H := congrArg e x.property; rw [map_pow, map_intCast] at H;
            exact congrArg Prod.fst H⟩,
          ⟨(e x.val).2, by
            change (e x.val).2 ^ 2 = (a : ZMod n);
            have H := congrArg e x.property; rw [map_pow, map_intCast] at H;
            exact congrArg Prod.snd H⟩)
      invFun := fun (x, y) ↦
        ⟨e.symm (x, y), by
          apply e.injective; rw [map_pow, map_intCast, e.apply_symm_apply];
          exact Prod.ext x.property y.property⟩
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦
        Prod.ext (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply _)))
          (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply _))) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr iso,
    Nat.card_prod]

private lemma count7 {k t : ℕ} (K : 0 < k) (T : t % 21 = 20) :
    (roots (7 ^ k) ((t : ℤ) ^ 2 - 4)).ncard = 2 := by
  have h : (t : ZMod 7) = 6 :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (by change t % 7 = 6 % 7; omega)
  have E : (((t : ℤ) ^ 2 - 4 : ℤ) : ZMod 7) = 4 := by push_cast; rw [h]; decide
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero K.ne';
  rw [unitCount (by decide) (by decide) _ (E ▸ (by decide : (4 : ZMod 7) ≠ 0)),
    ite_eq_left (E ▸ (show IsSquare (4 : ZMod 7) from ⟨2, by decide⟩))]

private lemma lifts {a b : ℕ} (A : 0 < a) (B : 0 < b) (u : ZMod a) :
    ({x : ZMod (a * b) | ZMod.castHom (dvd_mul_right a b) (ZMod a) x = u}).ncard = b := by
  let na : NeZero a := ⟨A.ne'⟩; let nab : NeZero (a * b) := ⟨(Nat.mul_pos A B).ne'⟩
  let f (i : Fin b) : ZMod (a * b) := ((u.val + a * i.val : ℕ) : ZMod (a * b))
  have fv (i : Fin b) : (f i).val = u.val + a * i.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]; have h := u.val_lt;
    have t := Nat.mul_le_mul_left a (show i.val + 1 ≤ b from i.isLt); rw [Nat.mul_succ] at t;
    omega
  have inj : Function.Injective f := by
    intro i j H; have t := congrArg ZMod.val H;
    rw [fv, fv] at t; apply Fin.ext; exact Nat.eq_of_mul_eq_mul_left A (Nat.add_left_cancel t)
  have ran :
    Set.range f = {x : ZMod (a * b) | ZMod.castHom (dvd_mul_right a b) (ZMod a) x = u} := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; change ZMod.castHom _ _ ((u.val + a * i.val : ℕ) : ZMod (a * b)) = u;
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    · intro h; change ZMod.castHom _ _ x = u at h; have E := congrArg ZMod.val h;
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast] at E
      have bound : x.val / a < b :=
        (Nat.div_lt_iff_lt_mul A).mpr (by simpa only [mul_comm b a] using x.val_lt)
      refine ⟨⟨x.val / a, bound⟩, ZMod.val_injective _ ?_⟩; rw [fv, ← E];
      exact Nat.mod_add_div ..
  rw [← ran, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective f inj).symm,
    Nat.card_fin]

private abbrev vec (R : Type*) :=
  Fin 2 → R

private def line {R : Type*} [CommRing R] (x : R) : Submodule R (vec R) :=
  Submodule.span R {![x, 1]}

private def lines {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :=
  {L : Submodule R (vec R) |
    (∃ v : vec R, ∃ w : vec R, w 0 * v 0 + w 1 * v 1 = 1 ∧ L = Submodule.span R { v }) ∧
      ∀ v ∈ L, M *ᵥ v ∈ L}

private lemma lineMem {R : Type*} [CommRing R] (x : R) (v : vec R) :
    v ∈ line x ↔ v 0 = x * v 1 := by
  rw [line, Submodule.mem_span_singleton]; constructor
  · rintro ⟨a, rfl⟩; simp [mul_comm]
  · intro h; use v 1; ext i; fin_cases i <;> simp [h, mul_comm]

private lemma slopes {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (U : IsUnit (M 1 0)) :
    (lines M).ncard = {x : R | M 1 0 * x ^ 2 + (M 1 1 - M 0 0) * x - M 0 1 = 0}.ncard := by
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  have hy (v : vec R) : (M *ᵥ v) 1 = c * v 0 + d * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, d]
  have hx (v : vec R) : (M *ᵥ v) 0 = a * v 0 + b * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]
  have pol (x : R) : line x ∈ lines M ↔ c * x ^ 2 + (d - a) * x - b = 0 := by
    constructor
    · rintro ⟨_, H⟩; have V := H ![x, 1] ((lineMem ..).mpr (by simp));
      rw [lineMem, hx, hy] at V; simp at V; linear_combination -V
    · intro h; refine ⟨⟨![x, 1], ![0, 1], by simp, rfl⟩, ?_⟩; intro v V; rw [lineMem] at V ⊢;
      rw [hx, hy, V]; linear_combination -(v 1) * h
  have inj : Function.Injective (line (R := R)) := by
    intro x y e;
    have B : ![x, 1] ∈ line y := e ▸ (lineMem ..).mpr (by simp); simpa using (lineMem ..).mp B
  symm;
  apply Set.ncard_congr (fun x _ ↦ line x) (fun x h ↦ (pol x).mpr h) (fun _ _ _ _ e ↦ inj e)
  rintro L ⟨⟨v, w, W, rfl⟩, H⟩; have V := H v (Submodule.subset_span (Set.mem_singleton v));
  obtain ⟨r, E⟩ := Submodule.mem_span_singleton.mp V
  have e := congrFun E 1; change r * v 1 = (M *ᵥ v) 1 at e; rw [hy] at e
  obtain ⟨c', C⟩ := U.exists_right_inv; let x := c' * (r - d);
  have eq : v 0 = x * v 1 := by
    dsimp [x]; change c * c' = 1 at C;
    linear_combination -c' * e - (v 0) * C
  have prim : IsUnit (v 1) :=
    isUnit_iff_exists_inv.mpr ⟨w 0 * x + w 1, by rw [eq] at W; linear_combination W⟩
  have l : line x = Submodule.span R { v } := by
    have V : v = v 1 • ![x, 1] := by ext i; fin_cases i <;> simp [eq, mul_comm]
    rw [V, Submodule.span_singleton_smul_eq prim]; rfl
  exact ⟨x, (pol x).mp (l ▸ ⟨⟨v, w, W, rfl⟩, H⟩), l⟩

private lemma discriminant {R : Type*} [CommRing R] (a b c d : R) (D : a * d - b * c = 1)
    (U : IsUnit (2 * c)) :
    {x : R | c * x ^ 2 + (d - a) * x - b = 0}.ncard =
      {z : R | z ^ 2 = (a + d) ^ 2 - 4}.ncard := by
  obtain ⟨u, E⟩ := U; let f (x : R) := (u : R) * x + (d - a)
  have iff' (x : R) : (f x) ^ 2 = (a + d) ^ 2 - 4 ↔ c * x ^ 2 + (d - a) * x - b = 0 := by
    have C : (f x) ^ 2 - ((a + d) ^ 2 - 4) = 2 * (u : R) * (c * x ^ 2 + (d - a) * x - b) := by
      dsimp [f]; rw [E]; linear_combination -4 * D
    have two := isUnit_of_mul_isUnit_left (E ▸ u.isUnit : IsUnit (2 * c)); constructor
    · intro h; apply (two.mul u.isUnit).mul_left_cancel; rw [mul_zero, ← C, h, sub_self]
    · intro h; rw [h, mul_zero, sub_eq_zero] at C; exact C
  apply
    Set.ncard_congr (fun x _ ↦ f x) (fun _ h ↦ (iff' _).mpr h)
      (fun _ _ _ _ h ↦ u.isUnit.mul_left_cancel (add_right_cancel h))
  intro z Z; let x := (↑(u⁻¹) : R) * (z - (d - a));
  have V : f x = z := by dsimp [x, f]; rw [Units.mul_inv_cancel_left]; ring
  exact ⟨x, (iff' _).mp (V ▸ Z), V⟩

private abbrev lev (k : ℕ) :=
  21 ^ (k + 1)

private abbrev red (k : ℕ) :=
  ZMod.castHom (show 21 ∣ lev k from dvd_pow_self _ (by omega)) (ZMod 21)

private lemma unitC (k : ℕ) (c : ZMod (lev k)) (C : red k c = 4) : IsUnit c := by
  have e : c.val.Coprime 21 := by
    apply (ZMod.isUnit_iff_coprime ..).mp;
    have h : (c.val : ZMod 21) = 4 := by
      rw [← ZMod.natCast_zmod_val c] at C;
      rw [map_natCast] at C; exact C
    rw [h]; decide
  rw [← ZMod.natCast_zmod_val c]; exact (ZMod.isUnit_iff_coprime ..).mpr (e.pow_right _)

private abbrev fiber (k : ℕ) (t : ℕ) :=
  {M : Matrix.SpecialLinearGroup (Fin 2) (ZMod (lev k)) |
    M.val.map (red k) = !![18, 14; 4, 2] ∧
      Matrix.trace (M.val : Matrix (Fin 2) (Fin 2) _) = t}

private lemma fibers (k t : ℕ) (T : t % 21 = 20) : (fiber k t).ncard = 21 ^ (2 * k) := by
  let R := ZMod (lev k); let π := red k
  let A := {x : R | π x = 18}; let C := {x : R | π x = 4}
  let f (M : fiber k t) : A × C :=
    (⟨M.val 0 0, congrFun (congrFun M.property.1 0) 0⟩,
      ⟨M.val 1 0, congrFun (congrFun M.property.1 1) 0⟩)
  have trace (M : fiber k t) : M.val 0 0 + M.val 1 1 = t := by
    simpa [Matrix.trace, Fin.sum_univ_two] using M.property.2
  have det (M : fiber k t) : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact M.val.property
  have inj : Function.Injective f := by
    intro M N e; have a : M.val 0 0 = N.val 0 0 := congrArg (fun z : A × C ↦ z.1.val) e;
    have c : M.val 1 0 = N.val 1 0 := congrArg (fun z : A × C ↦ z.2.val) e
    have d : M.val 1 1 = N.val 1 1 := by linear_combination trace M - trace N - a
    have b : M.val 0 1 = N.val 0 1 := by
      apply (unitC k _ (f N).2.property).mul_right_cancel;
      have D := det M; rw [a, c, d] at D; linear_combination det N - D
    apply Subtype.ext; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> assumption
  have onto : Function.Surjective f := by
    rintro ⟨⟨a, A⟩, ⟨c, H⟩⟩; let u := (unitC k c H).unit; let d : R := t - a;
    let b : R := (a * d - 1) * (↑(u⁻¹) : R)
    have bc : b * c = a * d - 1 := by
      dsimp [b];
      rw [← (unitC k c H).unit_spec, mul_assoc, Units.inv_mul, mul_one]
    have tr : (t : ZMod 21) = 20 := (ZMod.natCast_eq_natCast_iff ..).mpr T
    have d' : π d = 2 := by dsimp [d]; rw [map_sub, map_natCast, tr, A]; decide
    have b' : π b = 14 := by
      have E := congrArg π bc; change π (b * c) = π (a * d - 1) at E;
      rw [map_mul π b c, map_sub, map_mul π a d, map_one, A, H, d'] at E;
      exact (by decide : ∀ x : ZMod 21, x * 4 = 18 * 2 - 1 → x = 14) _ E
    let M : Matrix.SpecialLinearGroup (Fin 2) R :=
      ⟨!![a, b; c, d], by rw [Matrix.det_fin_two]; change a * d - b * c = 1; rw [bc]; ring⟩
    have mat : M.val.map π = !![18, 14; 4, 2] := by
      ext i j;
      fin_cases i <;> fin_cases j <;>
        first
        | exact A
        | exact b'
        | exact H
        | exact d'
    exact
      ⟨⟨M, mat, by
          simp only [M, Matrix.trace, Fin.sum_univ_two]; change a + d = t; dsimp [d];
          ring⟩,
        rfl⟩
  have size (b : ZMod 21) : {x : R | π x = b}.ncard = 21 ^ k := by
    have aux (n : ℕ) (e : n = 21 * 21 ^ k) (h : 21 ∣ n) :
      {x : ZMod n | ZMod.castHom h (ZMod 21) x = b}.ncard = 21 ^ k := by
      subst n;
      exact lifts (by decide) (by positivity) b
    exact aux _ (_root_.pow_succ' ..) _
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f ⟨inj, onto⟩), Nat.card_prod,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, size, size, ← pow_add];
  congr 1; omega

private lemma lineCount (k t : ℕ) (T : t % 21 = 20) (M : fiber k t) :
    let v := min (k + 1) ((t - 2).factorization 3)
    (lines M.val.val).ncard =
      if v = k + 1 then 2 * 3 ^ ((k + 1) / 2)
      else if 2 ∣ v ∧ ((t - 2) / 3 ^ v) % 3 = 1 then 4 * 3 ^ (v / 2) else 0 := by
  intro v; have U := unitC k (M.val 1 0) (congrFun (congrFun M.property.1 1) 0)
  have two : IsUnit (2 : ZMod (lev k)) :=
    (ZMod.isUnit_iff_coprime 2 _).mpr ((by decide : Nat.Coprime 2 21).pow_right _)
  have det : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 :=
    (Matrix.det_fin_two _).symm.trans M.val.property
  have tr : M.val 0 0 + M.val 1 1 = t := by
    simpa [Matrix.trace, Fin.sum_univ_two] using M.property.2
  rw [slopes _ U, discriminant _ _ _ _ det (two.mul U), tr]
  let A := (t : ℤ) ^ 2 - 4;
  have E : {z : ZMod (lev k) | z ^ 2 = (t : ZMod (lev k)) ^ 2 - 4} = roots (lev k) A := by
    ext z; change _ ↔ z ^ 2 = ((t : ℤ) ^ 2 - 4 : ℤ); push_cast; rfl
  rw [E]; have F : lev k = 3 ^ (k + 1) * 7 ^ (k + 1) := by rw [← mul_pow]; rfl
  rw [F, squareCRT (((by decide : Nat.Coprime 3 7).pow_left _).pow_right _),
    count7 (by omega) T, count3 (by omega) T];
  change (if v = k + 1 then _ else if _ then _ else _) * 2 = _; split_ifs <;> ring

/-- **Trace fibers and invariant lines above the matrix with rows $(18,14)$, $(4,2)$ modulo $21$.**
For each trace $t≡20$ modulo $21$, exactly $21^{2(k-1)}$ determinant-one matrices modulo
$21^k$ reduce to the matrix with rows $(18,14)$ and $(4,2)$ and have trace $t$.
Fix one such matrix. An invariant free rank-one direct summand has a generator with
coordinates generating the unit ideal. The lower-left entry of the matrix reduces to $4$, so it is a
unit; invariance then makes the first coordinate of a generator a multiple of the second, so the
second is a unit too. Hence the summand has a unique generator of the form $(x,1)$.
Writing $v$ for the smaller of $k$ and the exponent of $3$ in $t-2$, the number of such
lines is $2·3^{⌊k/2⌋}$ if $v=k$, and $4·3^{v/2}$ if $v<k$ is even and the unit part of
$t-2$ is $1$ modulo $3$; otherwise it is zero. The integral lift with rows $(18,35)$ and
$(109,212)$ has two invariant lines modulo $21$ and none modulo $21^k$ for $k≥2$.

Source: K. Conrad, [*SL₂(ℤ)*](https://kconrad.math.uconn.edu/blurbs/grouptheory/SL%282%2CZ%29.pdf),
Example 3.3, p. 8, for the printed matrices. The trace and invariant-line counts are derived
here. -/
public theorem trace_fibers_and_invariant_lines_above_conrads_matrix_modulo_twenty_one
    (h : ℕ) :
    let n := 21 ^ (h + 1);
    let π := ZMod.castHom (show 21 ∣ n from dvd_pow_self _ (by omega)) (ZMod 21)
    let fiber (t : ℕ) :=
      {M : Matrix.SpecialLinearGroup (Fin 2) (ZMod n) |
        M.val.map π = !![18, 14; 4, 2] ∧ Matrix.trace (M.val : Matrix (Fin 2) (Fin 2) _) = t}
    let L (M : Matrix (Fin 2) (Fin 2) (ZMod n)) :=
      {W : Submodule (ZMod n) (Fin 2 → ZMod n) |
        (∃ v w : Fin 2 → ZMod n,
            w 0 * v 0 + w 1 * v 1 = 1 ∧ W = Submodule.span (ZMod n) { v }) ∧
          ∀ v ∈ W, M *ᵥ v ∈ W}
    (∀ t : ℕ,
        t % 21 = 20 →
          (fiber t).ncard = 21 ^ (2 * h) ∧
            ∀ M ∈ fiber t,
              let v := min (h + 1) ((t - 2).factorization 3)
              (L M.val).ncard =
                if v = h + 1 then 2 * 3 ^ ((h + 1) / 2)
                else if 2 ∣ v ∧ ((t - 2) / 3 ^ v) % 3 = 1 then 4 * 3 ^ (v / 2) else 0) ∧
      (L !![18, 35; 109, 212]).ncard = if h = 0 then 2 else 0 := by
  intro n π B L; refine ⟨fun t T ↦ ⟨fibers h t T, fun M H ↦ lineCount h t T ⟨M, H⟩⟩, ?_⟩
  let M : Matrix.SpecialLinearGroup (Fin 2) (ZMod n) :=
    ⟨!![18, 35; 109, 212], by
      rw [Matrix.det_fin_two];
      change 18 * 212 - 35 * 109 = (1 : ZMod n); norm_num1⟩
  have R : M.val.map π = !![18, 14; 4, 2] := by
    ext i j;
    fin_cases i <;> fin_cases j <;> change π _ = _ <;>
        norm_num [M, Matrix.map_apply, map_ofNat] <;>
      decide
  have T : M.val.trace = 230 := by
    simp only [Matrix.trace, Fin.sum_univ_two]; change (18 + 212 : ZMod n) = 230; norm_num1
  have E := lineCount h 230 (by decide) ⟨M, R, T⟩
  have V : (230 - 2 : ℕ).factorization 3 = 1 := by decide +kernel
  change (lines M.val).ncard = _; rw [E, V, show min (h + 1) 1 = 1 by omega];
  by_cases H : h = 0
  · subst h; decide
  · simp [H]

end MetaMathlibExt
