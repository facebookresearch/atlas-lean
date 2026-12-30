/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib

/-! # Factorizations supported at two and three in the minus-five ring -/
namespace MetaMathlibExt
namespace MinusFiveFactorCounts
noncomputable section
open QuadraticAlgebra Finset
private abbrev R :=
  QuadraticAlgebra ℤ (-5) 0

private local instance domainR : IsDomain R :=
  QuadraticAlgebra.Int.isDomain_iff.mpr
    (by
      rintro ⟨v, h⟩; rw [QuadraticAlgebra.discr_def] at h; norm_num at h;
      nlinarith [sq_nonneg v])

private def A : R :=
  ⟨1, 1⟩

private def B : R :=
  ⟨1, -1⟩

private def C : R :=
  ⟨2, -1⟩

private def D : R :=
  ⟨2, 1⟩

private def atom : Fin 6 → R :=
  ![2, 3, A, B, C, D]

private lemma normR (z : R) : z.norm = z.re ^ 2 + 5 * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

private lemma nonneg (z : R) : 0 ≤ z.norm := by rw [normR]; positivity

private lemma nunit (z : R) : IsUnit z ↔ z.norm = 1 := by
  rw [isUnit_iff_norm_isUnit, Int.isUnit_iff]; have N := nonneg z; omega

private lemma units (z : R) : IsUnit z ↔ z = 1 ∨ z = -1 := by
  rw [nunit, normR]; constructor
  · intro h;
    have b : z.im = 0 := by by_contra N; nlinarith [sq_pos_of_ne_zero N, sq_nonneg z.re]
    rw [b] at h;
    have a : z.re = 1 ∨ z.re = -1 := by
      have K : (z.re - 1) * (z.re + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp K with K | K <;> omega
    rcases a with a | a; · left; exact QuadraticAlgebra.ext a b
    right; exact QuadraticAlgebra.ext a b
  · rintro (rfl | rfl) <;> decide

private lemma assoc (x y : R) : Associated x y ↔ x = y ∨ x = -y := by
  constructor
  · rintro ⟨u, U⟩;
    rcases (units u.val).mp u.isUnit with E | E <;> rw [E] at U <;>
      simp only [mul_one, mul_neg] at U <;>
      first
      | exact Or.inl U
      | exact Or.inr (neg_eq_iff_eq_neg.mp U)
  · rintro (rfl | H); · rfl
    exact ⟨-1, by simp [H]⟩

private lemma minN (z : R) (Z : z ≠ 0) (I : ¬IsUnit z) : 4 ≤ z.norm := by
  rw [nunit] at I; rw [normR] at *; by_cases B : z.im = 0
  · have A : z.re ≠ 0 := fun h ↦ Z (QuadraticAlgebra.ext h B);
    simp only [B, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at I ⊢
    by_contra! S;
    have T : -1 ≤ z.re ∧ z.re ≤ 1 := by
      constructor <;> by_contra! T <;>
        first
        | nlinarith [mul_nonneg (show 0 ≤ -z.re - 2 by omega) (show 0 ≤ -z.re + 2 by omega)]
        | nlinarith [mul_nonneg (show 0 ≤ z.re - 2 by omega) (show 0 ≤ z.re + 2 by omega)]
    obtain ⟨L, H⟩ := T; interval_cases e : z.re <;> simp_all
  · nlinarith [sq_pos_of_ne_zero B, sq_nonneg z.re]

private lemma small (z : R) (Z : 1 < z.norm) (T : z.norm < 16) : Irreducible z := by
  refine ⟨fun I ↦ (nunit z).mp I |> (fun H ↦ by omega), ?_⟩; intro x y E; by_contra! h;
  rw [E, map_mul] at Z T; have X : x ≠ 0 := by rintro rfl; simp at Z
  have Y : y ≠ 0 := by rintro rfl; simp at Z
  have W := mul_le_mul (minN x X h.1) (minN y Y h.2) (by decide : 0 ≤ (4 : ℤ)) (nonneg x);
  omega

private lemma irre (i : Fin 6) : Irreducible (atom i) :=
  small _ ((by decide +kernel : ∀ j : Fin 6, 1 < (atom j).norm) i)
    ((by decide +kernel : ∀ j : Fin 6, (atom j).norm < 16) i)

private lemma distinct (i j : Fin 6) : Associated (atom i) (atom j) ↔ i = j := by
  rw [assoc];
  exact (by decide +kernel : ∀ a b : Fin 6, atom a = atom b ∨ atom a = -atom b ↔ a = b) i j

private lemma divide (q z : R) (P : q.norm ∣ (z * star q).re) (Q : q.norm ∣ (z * star q).im)
    (N : q.norm ≠ 0) : q ∣ z := by
  obtain ⟨a, A⟩ := P; obtain ⟨b, B⟩ := Q;
  have W : z * star q = (algebraMap ℤ R q.norm) * (⟨a, b⟩ : R) := by
    apply QuadraticAlgebra.ext
    · simpa using A
    · simpa using B
  use ⟨a, b⟩;
  apply mul_left_cancel₀ (show algebraMap ℤ R q.norm ≠ 0 from fun h ↦ N (congrArg re h))
  calc
    _ = q * (star q * z) := by rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]; ring
    _ = _ := by rw [mul_comm (star q) z, W]; ring

private def nrm (z : R) : ℕ :=
  z.norm.natAbs

private lemma nm (z : R) : (nrm z : ℤ) = z.norm :=
  Int.natAbs_of_nonneg (nonneg z)

private def NN (z : R) : ℕ :=
  nrm z

private lemma nprod (x y : R) : nrm (x * y) = nrm x * nrm y := by
  simp [nrm, map_mul, Int.natAbs_mul]

private lemma nPow (x : R) (k : ℕ) : nrm (x ^ k) = (nrm x) ^ k := by simp [nrm, map_pow]

private lemma smooth {n r s : ℕ} (H : n ∣ 2 ^ r * 3 ^ s) (T : 4 ≤ n) :
    4 ∣ n ∨ 6 ∣ n ∨ 9 ∣ n := by
  obtain ⟨a, b, U, V, E⟩ := (Nat.dvd_mul.mp H);
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp U;
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp V; subst n
  by_cases I : 2 ≤ i; · exact Or.inl (dvd_mul_of_dvd_left (pow_dvd_pow 2 I) _)
  by_cases J : 2 ≤ j; · exact Or.inr (Or.inr (dvd_mul_of_dvd_right (pow_dvd_pow 3 J) _))
  interval_cases i <;> interval_cases j <;> norm_num at *

private abbrev isdiv (m a b : ℤ) : Prop :=
  m ∣ a ∧ m ∣ b

private lemma residue (x y : ℤ)
    (H : 4 ∣ x ^ 2 + 5 * y ^ 2 ∨ 6 ∣ x ^ 2 + 5 * y ^ 2 ∨ 9 ∣ x ^ 2 + 5 * y ^ 2) :
    ∃ j : Fin 6,
      isdiv (atom j).norm ((⟨x, y⟩ : R) * star (atom j)).re
        ((⟨x, y⟩ : R) * star (atom j)).im := by
  let a := x % 36; let b := y % 36;
  have X : 0 ≤ a ∧ a < 36 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩;
  have Y : 0 ≤ b ∧ b < 36 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have E (m : ℤ) (d : m ∣ 36) : x ≡ a [ZMOD m] ∧ y ≡ b [ZMOD m] :=
    ⟨(Int.mod_modEq ..).symm.of_dvd d, (Int.mod_modEq ..).symm.of_dvd d⟩
  have N (m : ℤ) (d : m ∣ 36) : m ∣ x ^ 2 + 5 * y ^ 2 ↔ m ∣ a ^ 2 + 5 * b ^ 2 :=
    ((E m d).1.pow 2 |>.add ((E m d).2.pow 2 |>.mul_left 5)).dvd_iff
  have K :
    ∀ i j : Fin 36,
      4 ∣ (i.val : ℤ) ^ 2 + 5 * (j.val : ℤ) ^ 2 ∨
          6 ∣ (i.val : ℤ) ^ 2 + 5 * (j.val : ℤ) ^ 2 ∨
            9 ∣ (i.val : ℤ) ^ 2 + 5 * (j.val : ℤ) ^ 2 →
        ∃ l : Fin 6,
          isdiv (atom l).norm ((⟨i.val, j.val⟩ : R) * star (atom l)).re
            ((⟨i.val, j.val⟩ : R) * star (atom l)).im :=
    by decide +kernel
  let i : Fin 36 := ⟨a.toNat, by omega⟩; let j : Fin 36 := ⟨b.toNat, by omega⟩;
  rw [N 4 (by decide), N 6 (by decide), N 9 (by decide)] at H;
  obtain ⟨v, V⟩ :=
    K i j (by simpa only [i, j, Int.toNat_of_nonneg X.1, Int.toNat_of_nonneg Y.1] using H)
  let m := (atom v).norm;
  have D : m ∣ 36 := (by decide +kernel : ∀ l : Fin 6, (atom l).norm ∣ 36) v;
  have I : (i.val : ℤ) = a := by dsimp [i]; omega
  have J : (j.val : ℤ) = b := by dsimp [j]; omega
  refine ⟨v, ?_⟩; change isdiv m _ _ at V ⊢;
  simp only [isdiv, re_mul, im_mul, I, J, zero_mul, add_zero] at V ⊢;
  exact
    ⟨(((E m D).1.mul_right _).add (((E m D).2.mul_left _).mul_right _)).dvd_iff.mpr V.1,
      (((E m D).1.mul_right _).add ((E m D).2.mul_right _)).dvd_iff.mpr V.2⟩

private lemma exhaust (z : R) (Iz : Irreducible z) (r s : ℕ) (D : z ∣ 2 ^ r * 3 ^ s) :
    ∃ i : Fin 6, Associated z (atom i) := by
  obtain ⟨u, U⟩ := D;
  have N : nrm z ∣ 2 ^ (2 * r) * 3 ^ (2 * s) := by
    use nrm u; have H := congrArg nrm U;
    rw [nprod, nprod, nPow, nPow] at H;
    simpa [show nrm (2 : R) = 2 ^ 2 by decide, show nrm (3 : R) = 3 ^ 2 by decide,
      pow_mul] using H
  have B : 4 ≤ nrm z := by
    exact_mod_cast
      (show (4 : ℤ) ≤ (nrm z : ℤ) by rw [nm]; exact minN z Iz.ne_zero Iz.not_isUnit)
  have W := smooth N B;
  have J : (4 : ℤ) ∣ (nrm z : ℤ) ∨ (6 : ℤ) ∣ (nrm z : ℤ) ∨ (9 : ℤ) ∣ (nrm z : ℤ) := by
    exact_mod_cast W
  have H :
    4 ∣ z.re ^ 2 + 5 * z.im ^ 2 ∨ 6 ∣ z.re ^ 2 + 5 * z.im ^ 2 ∨ 9 ∣ z.re ^ 2 + 5 * z.im ^ 2 :=
    by simpa only [nm, normR] using J
  obtain ⟨i, Y⟩ := residue z.re z.im H;
  exact
    ⟨i,
      ((irre i).associated_of_dvd Iz
          (divide _ _ Y.1 Y.2
            (by have := (by decide +kernel : ∀ i : Fin 6, 0 < (atom i).norm) i; omega))).symm⟩

private abbrev V :=
  Fin 6 → ℕ

private def value (x : V) : R :=
  2 ^ x 0 * 3 ^ x 1 * A ^ x 2 * B ^ x 3 * C ^ x 4 * D ^ x 5

private lemma valProd (x : V) : value x = ∏ i, (atom i) ^ (x i) := by
  simp [value, atom, Fin.prod_univ_succ]; ring

private def w2 (x : V) : ℕ :=
  2 * x 0 + x 2 + x 3

private def w3 (x : V) : ℕ :=
  2 * x 1 + x 2 + x 3 + 2 * x 4 + 2 * x 5

private lemma size (x : V) : nrm (value x) = 2 ^ w2 x * 3 ^ w3 x := by
  simp only [value, w2, w3, nprod, nPow, show nrm (2 : R) = 4 by decide,
    show nrm (3 : R) = 9 by decide, show nrm A = 6 by decide, show nrm B = 6 by decide,
    show nrm C = 9 by decide, show nrm D = 9 by decide, pow_add, pow_mul, mul_pow,
    show (6 : ℕ) = 2 * 3 by decide];
  ring

private lemma expEq (a b c d : ℕ) (E : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d) : a = c ∧ b = d := by
  have T := congrArg Nat.factorization E;
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity), Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization_pow, Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization_pow] at T
  exact
    ⟨by simpa using congrArg (fun f : ℕ →₀ ℕ ↦ f 2) T, by
      simpa using congrArg (fun f : ℕ →₀ ℕ ↦ f 3) T⟩

private lemma clearV (x : V) :
    (2 : R) ^ (x 4 + x 5) * value x =
      (-1 : R) ^ (x 4 + x 5) * 2 ^ x 0 * 3 ^ x 1 *
        (A ^ (x 2 + 2 * x 4) * B ^ (x 3 + 2 * x 5)) := by
  have c0 : (2 : R) * C = -A ^ 2 := by decide
  have d0 : (2 : R) * D = -B ^ 2 := by decide
  simp only [value, pow_add, pow_mul];
  calc
    _ = 2 ^ x 0 * 3 ^ x 1 * A ^ x 2 * B ^ x 3 * ((2 : R) * C) ^ x 4 * ((2 : R) * D) ^ x 5 :=
      by rw [mul_pow, mul_pow]; ring
    _ = _ := by
      rw [c0, d0, ← neg_one_mul (A ^ 2), ← neg_one_mul (B ^ 2), mul_pow, mul_pow];
      ring

private lemma balance (x : V) : star (value x) = value x ↔ x 2 + 2 * x 4 = x 3 + 2 * x 5 := by
  let i := x 2 + 2 * x 4; let j := x 3 + 2 * x 5; let h : R := 2 ^ (x 4 + x 5);
  let s : R := (-1) ^ (x 4 + x 5) * 2 ^ x 0 * 3 ^ x 1
  have s0 : s ≠ 0 := by
    dsimp [s];
    apply mul_ne_zero <;>
      repeat
        first
        | apply mul_ne_zero
        | apply pow_ne_zero
        | decide
  have h0 : h ≠ 0 := pow_ne_zero _ (by decide);
  have H : h * value x = s * (A ^ i * B ^ j) := clearV x
  have S : star s = s := by simp [s, mul_comm, mul_left_comm]
  have hS : star h = h := by simp [h]
  have ab : star A = B := by decide
  have ba : star B = A := by decide
  have T : h * star (value x) = s * (A ^ j * B ^ i) := by
    have K := congrArg star H;
    simpa only [star_mul, star_pow, hS, S, ab, ba, mul_comm (star (value x)),
      mul_comm _ s] using K
  have I : star (value x) = value x ↔ A ^ j * B ^ i = A ^ i * B ^ j := by
    rw [← mul_right_inj' h0, T, H, mul_right_inj' s0]
  rw [I]; have ab0 : A * B ≠ 0 := by decide
  have sep (a b : ℕ) (L : a < b) (E : A ^ a * B ^ b = A ^ b * B ^ a) : False := by
    obtain ⟨k, K⟩ := Nat.exists_eq_add_of_lt L;
    rw [K, pow_succ, pow_succ, pow_add, pow_add] at E
    have E' : (A * B) ^ a * B ^ (k + 1) = (A * B) ^ a * A ^ (k + 1) := by
      simpa only [mul_pow, pow_succ, mul_assoc, mul_left_comm, mul_comm] using E
    let f : R →+* ZMod 3 :=
      (QuadraticAlgebra.lift (R := ℤ) (A := ZMod 3) (a := -5) (b := 0)
          ⟨1, by decide⟩).toRingHom;
    have e := congrArg f (mul_left_cancel₀ (pow_ne_zero a ab0) E');
    rw [map_pow, map_pow, show f B = 0 by decide, show f A = 2 by decide,
      zero_pow (by omega : k + 1 ≠ 0)] at e;
    exact (pow_ne_zero _ (by decide : (2 : ZMod 3) ≠ 0)) e.symm
  constructor
  · intro E; rcases lt_trichotomy i j with H | H | H
    · exact (sep _ _ H E.symm).elim
    · exact H
    · exact (sep _ _ H E).elim
  intro H; change i = j at H; rw [H]

private lemma actual (x : V) (r s : ℕ) :
    Associated (value x) ((2 : R) ^ r * 3 ^ s) ↔
      w2 x = 2 * r ∧ w3 x = 2 * s ∧ x 2 + 2 * x 4 = x 3 + 2 * x 5 := by
  let t : R := 2 ^ r * 3 ^ s; have T : star t = t := by simp [t]
  have normT : nrm t = 2 ^ (2 * r) * 3 ^ (2 * s) := by
    rw [nprod, nPow, nPow];
    simp only [pow_mul]; rfl
  constructor
  · intro H;
    have S : star (value x) = value x := by
      rcases (assoc _ _).mp H with E | E <;> rw [E] <;> simp [T, t]
    have K : nrm (value x) = nrm t := by
      change Associated (value x) t at H; rcases (assoc _ _).mp H with E | E
      · rw [E]
      · rw [E]; unfold nrm; rw [show (-t).norm = t.norm by rw [normR, normR]; simp]
    have E := expEq _ _ _ _ ((size x).symm.trans (K.trans normT));
    exact ⟨E.1, E.2, (balance x).mp S⟩
  · rintro ⟨D, E, B⟩; have U := congrArg im ((balance x).mpr B); simp only [im_star] at U;
    have I : (value x).im = 0 := by omega
    have T0 : t.im = 0 := by
      change ((2 : R) ^ r * 3 ^ s).im = 0;
      rw [show (2 : R) = algebraMap ℤ R 2 by simp [map_ofNat],
        show (3 : R) = algebraMap ℤ R 3 by simp [map_ofNat], ← map_pow, ← map_pow, ← map_mul];
      rfl
    have Z :=
      congrArg (fun n : ℕ ↦ (n : ℤ))
        ((size x).trans (by rw [D, E, normT] : 2 ^ w2 x * 3 ^ w3 x = nrm t));
    rw [nm, nm, normR, normR, I, T0] at Z;
    have P : ((value x).re - t.re) * ((value x).re + t.re) = 0 := by linear_combination Z
    apply (assoc _ _).mpr; rcases mul_eq_zero.mp P with P | P;
    · left; exact QuadraticAlgebra.ext (sub_eq_zero.mp P) (I.trans T0.symm)
    right; apply QuadraticAlgebra.ext; · exact eq_neg_of_add_eq_zero_left P
    change (value x).im = (-t).im; rw [im_neg, T0, I, neg_zero]

private def params (r s : ℕ) :=
  { q : ℕ × ℕ × ℕ // q.1 + 2 * q.2.1 ≤ s ∧ q.1 + 2 * q.2.2 ≤ s ∧ s ≤ r + q.1 + q.2.1 + q.2.2 }

private def mult (r s k i j : ℕ) : V :=
  ![r + k + i + j - s, k, s - k - 2 * i, s - k - 2 * j, i, j]

private lemma fiber (r s : ℕ) (x : V) :
    Associated (value x) ((2 : R) ^ r * 3 ^ s) ↔
      ∃ q : params r s, x = mult r s q.val.1 q.val.2.1 q.val.2.2 := by
  rw [actual]; dsimp [w2, w3]; constructor
  · rintro ⟨U, W, H⟩; refine ⟨⟨(x 1, x 4, x 5), by dsimp; omega⟩, ?_⟩; funext k;
    fin_cases k <;> simp [mult] <;> omega
  · rintro ⟨⟨⟨k, i, j⟩, H⟩, rfl⟩; dsimp at H; simp [mult]; omega

private def eqParams (r s : ℕ) :
    params r s ≃ { x : V // Associated (value x) ((2 : R) ^ r * 3 ^ s) }
    where
  toFun q := ⟨mult r s q.val.1 q.val.2.1 q.val.2.2, (fiber ..).mpr ⟨q, rfl⟩⟩
  invFun
    x :=
    ⟨(x.val 1, x.val 4, x.val 5), by
      obtain ⟨q, Q⟩ := (fiber ..).mp x.prop; rw [Q];
      exact q.prop⟩
  left_inv q := rfl
  right_inv
    x := by
    obtain ⟨q, Q⟩ := (fiber ..).mp x.prop; apply Subtype.ext;
    change mult r s (x.val 1) (x.val 4) (x.val 5) = x.val; rw [Q]; rfl

private lemma count (r s : ℕ) (H : s ≤ r) :
    Nat.card (params r s) = ∑ k ∈ range (s + 1), (1 + (s - k) / 2) ^ 2 := by
  let E :
    params r s ≃ Σ k : Fin (s + 1), Fin ((s - k.val) / 2 + 1) × Fin ((s - k.val) / 2 + 1) :=
    ⟨fun x ↦
      ⟨⟨x.val.1, by have := x.prop; omega⟩,
        ⟨x.val.2.1, by change _ < (s - x.val.1) / 2 + 1; have := x.prop; omega⟩,
        ⟨x.val.2.2, by change _ < (s - x.val.1) / 2 + 1; have := x.prop; omega⟩⟩,
      fun x ↦
      ⟨(x.1.val, x.2.1.val, x.2.2.val), by
        dsimp; have := x.1.isLt; have := x.2.1.isLt;
        have := x.2.2.isLt; omega⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr E, Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]; apply sum_congr rfl;
  intro i _; rw [Nat.card_prod, Nat.card_fin, sq, add_comm]

end
end MinusFiveFactorCounts
open MinusFiveFactorCounts Finset

/-- **Factorizations supported at two and three in the minus-five ring.**

Write $w=\sqrt{-5}$. Up to associates, the irreducibles that can divide $2^r3^s$ are
among $2,3,1+w,1-w,2-w,2+w$. In this order their exponent vectors are in bijection
with triples $(k,i,j)$ satisfying $k+2i\le s$, $k+2j\le s$, and $s\le r+k+i+j$.
The exponents are $r+k+i+j-s,k,s-k-2i,s-k-2j,i,j$ and have sum $r+s$.
When $r\ge s$ the number is the sum of $(1+\lfloor(s-k)/2\rfloor)^2$ for $0\le k\le s$.

Source: Paul Pollack, [Arithmetic Beyond Z](https://www.pollack-math.net/Ross2026/ABZ.pdf#page=125),
Ross Program 2026, slides 38–39, 125–129 and 165–169, gives the ideal products over
two and three and explains equality of lengths. The full enumeration is derived here. -/
public theorem factorizations_supported_at_two_and_three_in_the_minus_five_ring (r s : ℕ) :
    let O := QuadraticAlgebra ℤ (-5) 0;
    let w : O := QuadraticAlgebra.omega;
    let v : Fin 6 → O := ![2, 3, 1 + w, 1 - w, 2 - w, 2 + w];
    let F (x : Fin 6 → ℕ) := Associated (∏ i, (v i) ^ (x i)) ((2 : O) ^ r * 3 ^ s)
    let Q :=
      (fun q : ℕ × ℕ × ℕ ↦
        q.1 + 2 * q.2.1 ≤ s ∧ q.1 + 2 * q.2.2 ≤ s ∧ s ≤ r + q.1 + q.2.1 + q.2.2)
    (∀ i, Irreducible (v i)) ∧
      (∀ i j, Associated (v i) (v j) ↔ i = j) ∧
        (∀ z : O, Irreducible z → z ∣ 2 ^ r * 3 ^ s → ∃ i, Associated z (v i)) ∧
          (∀ x : Fin 6 → ℕ,
              F x ↔
                ∃ k i j : ℕ,
                  Q (k, i, j) ∧
                    x = ![r + k + i + j - s, k, s - k - 2 * i, s - k - 2 * j, i, j]) ∧
            (∀ x, F x → (∑ i, x i) = r + s) ∧
              Nat.card { x // F x } = Nat.card { q // Q q } ∧
                (s ≤ r →
                  Nat.card { x // F x } = ∑ k ∈ range (s + 1), (1 + (s - k) / 2) ^ 2) := by
  intro O w v F Q; have V : v = atom := by decide +kernel
  have E (x : MinusFiveFactorCounts.V) : F x ↔ Associated (value x) ((2 : R) ^ r * 3 ^ s) :=
    by change Associated (∏ i, (v i) ^ (x i)) _ ↔ _; rw [V, valProd]
  have K : Nat.card { x // F x } = Nat.card (params r s) :=
    (Nat.card_congr
          ((Equiv.refl _).subtypeEquiv (q := fun x : MinusFiveFactorCounts.V ↦
            Associated (value x) ((2 : R) ^ r * 3 ^ s)) E)).trans
      (Nat.card_congr (eqParams r s)).symm
  refine
    ⟨V ▸ irre, V ▸ distinct, fun z I D ↦ V ▸ exhaust z I r s D, ?_, ?_, K, fun H ↦
      K.trans (count r s H)⟩
  · intro x; rw [E, fiber]; constructor
    · rintro ⟨⟨⟨k, i, j⟩, H⟩, T⟩; exact ⟨k, i, j, H, T⟩
    · rintro ⟨k, i, j, H, T⟩; exact ⟨⟨(k, i, j), H⟩, T⟩
  · intro x h; obtain ⟨⟨⟨k, i, j⟩, H⟩, rfl⟩ := (fiber ..).mp ((E x).mp h); dsimp at H;
    simp [mult, Fin.sum_univ_succ]; omega

end MetaMathlibExt
