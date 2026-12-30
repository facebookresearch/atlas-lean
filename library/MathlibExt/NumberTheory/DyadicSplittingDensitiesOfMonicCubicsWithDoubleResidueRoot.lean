/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.CubicDiscriminant
public import MathlibExt.NumberTheory.Padics.SquareClasses
import Mathlib.Tactic

/-! # Dyadic cubics with a double residue root -/
namespace MetaMathlibExt
namespace DyadicCensus
private abbrev R :=
  ℤ_[2]

private abbrev k :=
  ZMod 2

private abbrev T (A : Type) :=
  A × A × A

private def factors {A : Type} [CommRing A] (z : T A) : T A :=
  (z.2.1 - z.1, z.2.2 - z.1 * z.2.1, -z.1 * z.2.2)

private def F {A : Type} [CommRing A] (w : T A) (x : A) :=
  x ^ 3 + w.1 * x ^ 2 + w.2.1 * x + w.2.2

private def box {A : Type} [CommRing A] (r : A →+* k) : Set (T A) :=
  {z | r z.1 = 1 ∧ r z.2.1 = 0 ∧ r z.2.2 = 0}

private lemma maps {A : Type} [CommRing A] (r : A →+* k) :
    Set.MapsTo factors (box r) (box r) := by
  rintro x ⟨h, i, j⟩; change _ = 1 ∧ _ = 0 ∧ _ = 0;
  simp [factors, h, i, j, show (-1 : k) = 1 by decide]

private lemma eqF {A : Type} [CommRing A] (z : T A) (x : A) :
    F (factors z) x = (x - z.1) * (x ^ 2 + z.2.1 * x + z.2.2) := by dsimp [F, factors]; ring

private lemma unique {A : Type} [CommRing A] (r : A →+* k)
    (unit : ∀ z : A, r z = 1 → IsUnit z) : Set.InjOn factors (box r) := by
  intro x X y Y E; have M := maps r X; obtain ⟨U, V, W⟩ := M; obtain ⟨s, t, v⟩ := X;
  obtain ⟨s', t', v'⟩ := Y
  let u := x.1; let z := y.1; let w := factors x; have xu : F w u = 0 := by simp [w, eqF, u]
  have yz : F w z = 0 := by simp [w, E, eqF, z]
  let D := u ^ 2 + u * z + z ^ 2 + w.1 * (u + z) + w.2.1;
  have d : r D = 1 := by
    simp only [map_add, map_pow, s, one_pow, map_mul, s', mul_one, U, one_mul, V, add_zero, D, u,
      z, w]; decide
  have h : (u - z) * D = 0 := by dsimp [D]; dsimp [F] at xu yz; linear_combination xu - yz
  have A : x.1 = y.1 :=
    sub_eq_zero.mp ((unit D d).mul_left_inj.mp (by simpa only [zero_mul] using h));
  have B := congrArg Prod.fst E; have C := congrArg (fun p : T _ ↦ p.2.1) E;
  dsimp [factors] at B C; rw [A] at B C; have b := sub_left_inj.mp B; rw [b] at C;
  exact Prod.ext A (Prod.ext b (sub_left_inj.mp C))

private abbrev K (n : ℕ) :=
  ZMod (2 ^ (n + 2))

private abbrev red (n : ℕ) : K n →+* k :=
  ZMod.castHom (dvd_pow_self _ (by omega)) _

private lemma parity (n : ℕ) (x : K n) : (red n x).val = x.val % 2 := by
  nth_rw 1 [← ZMod.natCast_zmod_val x]; rw [map_natCast, ZMod.val_natCast]

private lemma finiteBij (n : ℕ) : Set.BijOn factors (box (red n)) (box (red n)) := by
  have I :=
    unique (red n)
      (fun x H ↦ by
        rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime];
        apply Nat.Coprime.pow_right; apply Nat.Coprime.symm;
        apply Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2) |>.mpr;
        rw [Nat.dvd_iff_mod_eq_zero, ← parity, H]; decide)
  let f : box (red n) → box (red n) := fun x ↦ ⟨factors x.val, maps _ x.prop⟩;
  have S :=
    Finite.surjective_of_injective (f := f)
      (fun x y H ↦ Subtype.ext (I x.prop y.prop (congrArg Subtype.val H)));
  exact
    ⟨maps _, I, fun y Y ↦ by
      obtain ⟨v, V⟩ := S ⟨y, Y⟩;
      exact ⟨v.val, v.prop, congrArg Subtype.val V⟩⟩

private noncomputable abbrev ρ :=
  PadicInt.toZMod (p := 2)

private lemma rUnit (z : R) (h : ρ z = 1) : IsUnit z := by
  by_contra F; have Z : z ∈ RingHom.ker ρ := by rw [PadicInt.ker_toZMod]; exact F
  exact zero_ne_one (Z.symm.trans h)

private lemma rZero (z : R) : ρ z = 0 ↔ (2 : R) ∣ z := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton];
  rfl

private lemma integralBij : Set.BijOn factors (box ρ) (box ρ) := by
  refine ⟨maps _, unique ρ rUnit, ?_⟩; intro w W; obtain ⟨h, i, j⟩ := W
  let f : Polynomial R :=
    Polynomial.X ^ 3 + Polynomial.C w.1 * Polynomial.X ^ 2 +
        Polynomial.C w.2.1 * Polynomial.X +
      Polynomial.C w.2.2
  have ev (a : R) : f.aeval a = F w a := by simp [F, f]
  have H : ρ (F w 1) = 0 := by
    simp only [F, one_pow, mul_one, map_add, map_one, h, i, add_zero, j]; decide
  have D : ‖f.derivative.aeval (1 : R)‖ = 1 := by
    apply PadicInt.isUnit_iff.mp; apply rUnit;
    simp only [Polynomial.derivative_pow, Nat.cast_ofNat, map_ofNat,
      Nat.add_one_sub_one, Polynomial.derivative_X, mul_one, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, pow_one, zero_add, add_zero,
      Polynomial.coe_aeval_eq_eval, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, Polynomial.eval_C,
      map_add, map_mul, h, one_mul, i, f]; decide
  obtain ⟨a, A, B, _, _⟩ :=
    hensels_lemma (a := (1 : R)) (F := f)
      (by rw [ev, D, one_pow]; exact (PadicInt.norm_lt_one_iff_dvd _).mpr ((rZero _).mp H))
  have odd : ρ a = 1 := by
    rw [← sub_eq_zero, ← map_one ρ, ← map_sub, rZero];
    apply (PadicInt.norm_lt_one_iff_dvd _).mp; simpa only [D] using B
  let b := w.1 + a; let c := w.2.1 + a * b; have b0 : ρ b = 0 := by
    simp only [map_add, h, odd, b]; decide
  use (a, b, c); refine ⟨⟨odd, b0, by simp [c, i, odd, b0]⟩, ?_⟩; rw [ev] at A;
  dsimp [F] at A; apply Prod.ext; · change b - a = _; simp [b]
  apply Prod.ext; · change c - a * b = _; simp [c]
  change -a * c = _; dsimp [c, b]; linear_combination -A

private def D {A : Type} [CommRing A] (v c : A) :=
  v ^ 2 - c

private lemma disc {A : Type} [CommRing A] (a b c : A) :
    (⟨1, 2 * b - a, c - a * (2 * b), -a * c⟩ : Cubic A).discr =
      4 * (D b c) * (a ^ 2 + 2 * b * a + c) ^ 2 :=
  by dsimp [Cubic.discr, D]; ring

private def param (n : ℕ) (z : T (K n)) : K n :=
  ((z.2.1.val / 2 : ℕ) : K n) ^ 2 - z.2.2

private lemma finD (n : ℕ) (D' : K n) :
    Nat.card { z : T (K n) // z ∈ box (red n) ∧ param n z = D' } = 2 ^ (2 * n + 1) := by
  have m : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
  let s := D'.val % 2; have S : s < 2 := Nat.mod_lt _ (by decide)
  let X := Fin (2 * 2 ^ n) × Fin (2 ^ n)
  let v (i : X) : T (K n) :=
    let u := (2 * i.2.val + s);
    (↑(2 * i.1.val + 1 : ℕ), ↑(2 * u : ℕ), (u : K n) ^ 2 - D')
  have char (z : K n) (b : k) : red n z = b ↔ z.val % 2 = b.val := by
    rw [← parity];
    exact (ZMod.val_injective _).eq_iff.symm
  have V (i : X) : v i ∈ box (red n) ∧ param n (v i) = D' := by
    have A : 2 * i.1.val + 1 < 2 ^ (n + 2) := by rw [m]; have := i.1.isLt; omega
    have B : 2 * (2 * i.2.val + s) < 2 ^ (n + 2) := by rw [m]; have := i.2.isLt; omega
    have U : red n (((2 * i.2.val + s : ℕ) : K n)) = (D'.val : k) := by
      rw [map_natCast, ZMod.natCast_eq_natCast_iff']; dsimp [s]; omega
    have C : red n D' = (D'.val : k) := by
      nth_rw 1 [← ZMod.natCast_zmod_val D'];
      rw [map_natCast]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · apply (char _ _).mpr; change (↑(2 * (i.1 : ℕ) + 1) : K n).val % 2 = 1;
      rw [ZMod.val_cast_of_lt A]; omega
    · apply (char _ _).mpr; change (↑(2 * (2 * (i.2 : ℕ) + s)) : K n).val % 2 = 0;
      rw [ZMod.val_cast_of_lt B]; omega
    · change red n (_ ^ 2 - D') = 0; rw [map_sub, map_pow, U, C];
      exact (by decide : ∀ y : k, y ^ 2 - y = 0) _
    · dsimp only [param, v];
      rw [ZMod.val_cast_of_lt B, Nat.mul_div_cancel_left _ (by decide)]; ring
  let h (i : X) : { z : T (K n) // z ∈ box (red n) ∧ param n z = D' } := ⟨v i, V i⟩
  let k' (z : { z : T (K n) // z ∈ box (red n) ∧ param n z = D' }) : X :=
    (⟨z.val.1.val / 2, by have H := ZMod.val_lt z.val.1; change _ < 2 ^ (n + 2) at H; omega⟩,
      ⟨z.val.2.1.val / 4, by
        have H := ZMod.val_lt z.val.2.1; change _ < 2 ^ (n + 2) at H;
        omega⟩)
  have left : Function.LeftInverse k' h := by
    intro i; have A : 2 * i.1.val + 1 < 2 ^ (n + 2) := by rw [m]; have := i.1.isLt; omega
    have B : 2 * (2 * i.2.val + s) < 2 ^ (n + 2) := by rw [m]; have := i.2.isLt; omega
    apply Prod.ext <;> apply Fin.ext <;> dsimp [k', h, v] <;>
        rw [ZMod.val_cast_of_lt
            (by
              first
              | exact A
              | exact B)] <;>
      omega
  have right : Function.RightInverse k' h := by
    intro z; rcases z with ⟨⟨a, b, c⟩, ⟨⟨A, B, C⟩, E⟩⟩;
    have a1 : a.val % 2 = 1 := (char _ _).mp A; have b0 : b.val % 2 = 0 := (char _ _).mp B;
    change ((b.val / 2 : ℕ) : K n) ^ 2 - c = D' at E
    have bt : (b.val / 2) % 2 = s := by
      have H := congrArg (red n) E; rw [map_sub, map_pow, map_natCast, C, sub_zero] at H;
      have I : ∀ y : k, y ^ 2 = y := by decide
      rw [I] at H; simpa only [ZMod.val_natCast, parity] using congrArg ZMod.val H
    apply Subtype.ext; apply Prod.ext
    · change ((2 * (a.val / 2) + 1 : ℕ) : K n) = a;
      rw [show 2 * (a.val / 2) + 1 = a.val by omega, ZMod.natCast_zmod_val]
    · apply Prod.ext
      · change ((2 * (2 * (b.val / 4) + s) : ℕ) : K n) = b;
        rw [show 2 * (2 * (b.val / 4) + s) = b.val by omega, ZMod.natCast_zmod_val]
      · change ((2 * (b.val / 4) + s : ℕ) : K n) ^ 2 - D' = c;
        rw [show 2 * (b.val / 4) + s = b.val / 2 by omega, ← E]; ring
  rw [← Nat.card_congr (show X ≃ _ from ⟨h, k', left, right⟩), Nat.card_prod, Nat.card_fin,
    Nat.card_fin, show 2 * n + 1 = n + n + 1 by omega, pow_succ, pow_add];
  ring

private abbrev good (n d x : ℕ) : Prop :=
  ∃ i : Fin (n + 1), ∃ j : Fin (4 ^ (n - i.val)), x = 4 ^ i.val * (8 * j.val + d)

private lemma ngood (n d : ℕ) (D : d = 1 ∨ d = 5) :
    Nat.card { x : K (2 * n + 1) // good n d x.val } * 3 = 4 ^ (n + 1) - 1 := by
  let I := (i : Fin (n + 1)) × Fin (4 ^ (n - i.val));
  let val (z : I) := 4 ^ z.1.val * (8 * z.2.val + d)
  have M : 2 ^ (2 * n + 1 + 2) = 8 * 4 ^ n := by
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by omega, pow_add, pow_mul]; ring
  have lt (z : I) : val z < 2 ^ (2 * n + 1 + 2) := by
    have lt' : 8 * z.2.val + d < 8 * 4 ^ (n - z.1.val) := by
      have H := z.2.isLt;
      rcases D with rfl | rfl <;> omega
    rw [M];
    have E : 4 ^ z.1.val * 4 ^ (n - z.1.val) = 4 ^ n := by
      rw [← pow_add]; congr 1;
      have H := z.1.isLt; omega
    dsimp [val];
    calc
      _ < 4 ^ z.1.val * (8 * 4 ^ (n - z.1.val)) :=
        Nat.mul_lt_mul_of_pos_left lt' (by positivity)
      _ = 8 * 4 ^ n := by rw [← E]; ring
  let f (z : I) : { x : K (2 * n + 1) // good n d x.val } :=
    ⟨↑(val z), ⟨z.1, z.2, ZMod.val_cast_of_lt (lt z)⟩⟩
  have unique' (i j u v : ℕ) (eq : 4 ^ i * (8 * u + d) = 4 ^ j * (8 * v + d)) : i = j := by
    wlog H : i ≤ j generalizing i j u v
    · exact (this j i v u eq.symm (by omega)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le H; rw [pow_add, mul_assoc] at eq;
    have T := Nat.eq_of_mul_eq_mul_left (show 0 < 4 ^ i by positivity) eq
    cases k with
    | zero => omega
    | succ k => rw [pow_succ', mul_assoc] at T; rcases D with rfl | rfl <;> omega
  have inj : Function.Injective f := by
    rintro ⟨i, u⟩ ⟨j, v⟩ E;
    have h := congrArg (fun z ↦ ZMod.val z.val) E;
    change (↑(val ⟨i, u⟩) : K _).val = (↑(val ⟨j, v⟩) : K _).val at h;
    rw [ZMod.val_cast_of_lt (lt _), ZMod.val_cast_of_lt (lt _)] at h;
    obtain rfl : i = j := Fin.ext (unique' _ _ _ _ h);
    have H := Nat.eq_of_mul_eq_mul_left (show 0 < 4 ^ i.val by positivity) h;
    change 8 * u.val + d = 8 * v.val + d at H; have U : u = v := Fin.ext (by omega); rw [U]
  have sur : Function.Surjective f := by
    rintro ⟨a, i, j, h⟩; use ⟨i, j⟩; apply Subtype.ext;
    change (↑(val ⟨i, j⟩) : K _) = a;
    rw [show val ⟨i, j⟩ = a.val from h.symm, ZMod.natCast_zmod_val]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩), Nat.card_eq_fintype_card,
    Fintype.card_sigma];
  simp only [Fintype.card_fin];
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 4 ^ (n - i)) (n + 1), Finset.sum_flip];
  exact geom_sum_mul_of_one_le (by decide : 1 ≤ (4 : ℕ)) (n + 1)

private lemma mean (n d : ℕ) (D : d = 1 ∨ d = 5) :
    (Nat.card { x : K (2 * n + 1) // good n d x.val } : ℝ) / (2 : ℝ) ^ (2 * n + 3) =
      1 / 6 - (1 / 24) * (1 / 4 : ℝ) ^ n := by
  have H := ngood n d D; have P : 1 ≤ 4 ^ (n + 1) := Nat.one_le_pow _ _ (by decide);
  have E :
    ((Nat.card { x : K (2 * n + 1) // good n d x.val } : ℝ) * 3) = (4 : ℝ) ^ (n + 1) - 1 := by
    exact_mod_cast (Nat.eq_sub_of_add_eq (show Nat.card _ * 3 + 1 = 4 ^ (n + 1) by omega))
  have B : (2 : ℝ) ^ (2 * n + 3) = 8 * (4 : ℝ) ^ n := by rw [pow_add, pow_mul]; norm_num; ring
  rw [B, one_div_pow]; rw [pow_succ (4 : ℝ) n] at E; field_simp; nlinarith

private lemma lim (d : ℕ) (D : d = 1 ∨ d = 5) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card { x : K (2 * n + 1) // good n d x.val } : ℝ) / (2 : ℝ) ^ (2 * n + 3))
      Filter.atTop (nhds (1 / 6 : ℝ)) :=
  by
  simp_rw [mean _ _ D];
  convert
      tendsto_const_nhds.sub
        (Filter.Tendsto.const_mul (1 / 24 : ℝ)
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
            (by norm_num : ‖(1 / 4 : ℝ)‖ < 1))) using
      1
  norm_num

private noncomputable abbrev π (n : ℕ) :=
  PadicInt.toZModPow (p := 2) n

private lemma divKer (n : ℕ) (x : R) : π n x = 0 ↔ (2 : R) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; rfl

private lemma unit8 (u : Rˣ) : IsUnit (π 3 u.val) :=
  u.isUnit.map _

private lemma v8cases (u : Rˣ) :
    π 3 u.val = 1 ∨ π 3 u.val = 3 ∨ π 3 u.val = 5 ∨ π 3 u.val = 7 := by
  have I := unit8 u;
  obtain ⟨v, V⟩ := I; rw [← V];
  exact (by decide +kernel : ∀ v : (ZMod 8)ˣ, v.val = 1 ∨ v.val = 3 ∨ v.val = 5 ∨ v.val = 7) v

private lemma rootSquare (s : R) (c : R) (h : D s c ≠ 0) :
    (∃ x : ℚ_[2], x ^ 2 + 2 * (s : ℚ_[2]) * x + (c : ℚ_[2]) = 0) ↔
      Even (D s c).valuation ∧ π 3 (PadicInt.unitCoeff h).val = 1 := by
  let d := D s c;
  have S :
    (∃ x : ℚ_[2], x ^ 2 + 2 * (s : ℚ_[2]) * x + (c : ℚ_[2]) = 0) ↔ IsSquare (d : ℚ_[2]) := by
    change _ ↔ ∃ r : ℚ_[2], (d : ℚ_[2]) = r * r;
    change _ ↔ ∃ r : ℚ_[2], (s : ℚ_[2]) ^ 2 - (c : ℚ_[2]) = r * r; constructor
    · rintro ⟨x, H⟩; use x + s; linear_combination -H
    · rintro ⟨r, H⟩; use r - s; linear_combination -H
  rw [S]; have U := congrArg ((↑) : R → ℚ_[2]) (PadicInt.unitCoeff_spec h);
  simp only [PadicInt.coe_mul, PadicInt.coe_pow] at U
  rw [show (d : ℚ_[2]) = (2 : ℚ_[2]) ^ (d.valuation : ℤ) * (PadicInt.unitCoeff h : R) by
      rw [zpow_natCast, mul_comm]; exact U,
    Padic.isSquare_two_zpow_mul_iff];
  norm_cast

private lemma unram {u : Rˣ} (H : π 3 u.val = 5) : ∃ k : R, ρ k = 1 ∧ u.val = 1 + 4 * k := by
  have A : π 3 (u.val - 5) = 0 := by rw [map_sub, H, map_ofNat, sub_self]
  obtain ⟨t, T⟩ := (divKer 3 _).mp A; use 1 + 2 * t; constructor;
  · simp [map_ofNat, show (2 : k) = 0 by decide]
  linear_combination T

private lemma other {u : Rˣ} (H : π 3 u.val = 3 ∨ π 3 u.val = 7) :
    ∃ k : R, ρ k = 1 ∧ 1 - u.val = 2 * k := by
  rcases H with H | H
  · have Z : π 3 (u.val - 3) = 0 := by rw [map_sub, H, map_ofNat, sub_self]
    obtain ⟨t, T⟩ := (divKer 3 _).mp Z; use -1 - 4 * t; constructor;
    · simp only [map_sub, map_neg, map_one, map_mul, map_ofNat];
      exact (by decide : ∀ x : k, -1 - 4 * x = 1) _
    linear_combination -T
  · have Z : π 3 (u.val - 7) = 0 := by rw [map_sub, H, map_ofNat, sub_self]
    obtain ⟨t, T⟩ := (divKer 3 _).mp Z; use -3 - 4 * t; constructor;
    · simp only [map_sub, map_neg, map_mul, map_ofNat];
      exact (by decide : ∀ x : k, -3 - 4 * x = 1) _
    linear_combination -T

private lemma quadCases (s c : R) (h : D s c ≠ 0) :
    let n := (D s c).valuation;
    let u := PadicInt.unitCoeff h;
    let q (x : R) := x ^ 2 + 2 * s * x + c
    (∀ j,
        n = 2 * j →
          π 3 u.val = 5 →
            ∃ t : R,
              ρ t = 1 ∧
                ∀ z : R, q (2 ^ j * (1 + 2 * z) - s) = 4 ^ (j + 1) * (z ^ 2 + z - t)) ∧
      (∀ j,
          n = 2 * j →
            π 3 u.val ≠ 1 →
              π 3 u.val ≠ 5 →
                ∃ t : R,
                  ρ t = 1 ∧
                    ∀ z : R, q (2 ^ j * (1 + z) - s) = 4 ^ j * (z ^ 2 + 2 * z + 2 * t)) ∧
        (∀ j,
          n = 2 * j + 1 →
            ρ u.val = 1 ∧ ∀ z : R, q (2 ^ j * z - s) = 4 ^ j * (z ^ 2 - 2 * u.val)) := by
  let u := PadicInt.unitCoeff h; let n := (D s c).valuation
  have J : s ^ 2 - c = u.val * (2 : R) ^ n := by
    change D s c = (PadicInt.unitCoeff h).val * (2 : R) ^ (D s c).valuation;
    simpa only [Nat.cast_ofNat] using PadicInt.unitCoeff_spec h
  have P (j : ℕ) : (2 : R) ^ (2 * j) = (4 : R) ^ j := by rw [pow_mul]; norm_num
  have Q (j : ℕ) : ((2 : R) ^ j) ^ 2 = (4 : R) ^ j := by rw [← pow_mul, mul_comm, P]
  have base (x : R) : (x - s) ^ 2 + 2 * s * (x - s) + c = x ^ 2 - (s ^ 2 - c) := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro j N H; change n = 2 * j at N; obtain ⟨t, T, U⟩ := unram (u := u) H; use t, T;
    intro z; dsimp only; rw [base, J, N, P, mul_pow, Q, pow_succ (4 : R) j, U]; ring
  · intro j N H G; change n = 2 * j at N; have H' := v8cases u;
    obtain ⟨t, T, U⟩ :=
      other (u := u) (H'.resolve_left H |>.imp_right (fun H' ↦ H'.resolve_left G));
    use t, T; intro z; dsimp only; rw [base, J, N, P, mul_pow, Q];
    linear_combination (4 : R) ^ j * U
  · intro j N; change n = 2 * j + 1 at N; constructor
    · have H : ρ (PadicInt.unitCoeff h).val ≠ 0 :=
        ((PadicInt.unitCoeff h).isUnit.map ρ).ne_zero;
      exact (by decide : ∀ x : k, x ≠ 0 → x = 1) _ H
    · intro z; dsimp only; rw [base, J, N, pow_succ (2 : R) (2 * j), P, mul_pow, Q];
      change _ = 4 ^ j * (z ^ 2 - 2 * u.val); ring

private noncomputable def pull (n : ℕ) (w : box (red n)) : K n :=
  param n (((finiteBij n).equiv factors).symm w).val

private lemma pullFiber (n : ℕ) (b : K n) :
    Nat.card { w : box (red n) // pull n w = b } = 2 ^ (2 * n + 1) := by
  let e : box (red n) ≃ box (red n) := (finiteBij n).equiv factors
  have g :
    { w : box (red n) // pull n w = b } ≃
      { z : T (K n) // z ∈ box (red n) ∧ param n z = b } :=
    (e.symm.subtypeEquiv (p := fun w ↦ pull n w = b) (q := fun z ↦ param n z.val = b)
          (fun _ ↦ Iff.rfl)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun z ↦ z ∈ box (red n))
        (fun z ↦ param n z = b))
  exact (Nat.card_congr g).trans (finD n b)

private lemma count (n : ℕ) (P : K n → Prop) :
    Nat.card { w : box (red n) // P (pull n w) } =
      Nat.card { b : K n // P b } * 2 ^ (2 * n + 1) := by
  classical
  let g : { w : box (red n) // P (pull n w) } → { b : K n // P b } := fun x ↦
    ⟨pull n x.val, x.prop⟩
  have c (b : { b : K n // P b }) : Nat.card { x // g x = b } = 2 ^ (2 * n + 1) := by
    let e : { x // g x = b } ≃ { w : box (red n) // pull n w = b.val } :=
      ⟨fun x ↦ ⟨x.val.val, congrArg Subtype.val x.prop⟩, fun w ↦
        ⟨⟨w.val, by rw [w.prop]; exact b.prop⟩, Subtype.ext w.prop⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (Nat.card_congr e).trans (pullFiber n _)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma];
  simp only [c, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

private lemma ratio (n : ℕ) (P : K n → Prop) :
    (Nat.card { w : box (red n) // P (pull n w) } : ℝ) / Nat.card (box (red n)) =
      (Nat.card { b : K n // P b } : ℝ) / (2 : ℝ) ^ (n + 2) :=
  by
  have h := count n (fun _ ↦ True); simp only [Nat.card_subtype_true, Nat.card_zmod] at h;
  rw [count, h]; push_cast [K]; field_simp

private lemma unresolved (n : ℕ) :
    Nat.card { b : K (2 * n + 1) // 2 ^ (2 * n + 1) ∣ b.val } = 4 := by
  let s := 2 ^ (2 * n + 1);
  have eq : 2 ^ (2 * n + 1 + 2) = s * 4 := by dsimp [s]; rw [pow_add]; norm_num
  let g (i : Fin 4) : { b : K (2 * n + 1) // s ∣ b.val } :=
    ⟨((s * i.val : ℕ) : K _), by
      rw [ZMod.val_cast_of_lt
          (by rw [eq]; exact Nat.mul_lt_mul_of_pos_left i.isLt (by positivity))];
      exact dvd_mul_right ..⟩
  have H (i : Fin 4) : (g i).val.val = s * i.val :=
    ZMod.val_cast_of_lt (by rw [eq]; exact Nat.mul_lt_mul_of_pos_left i.isLt (by positivity))
  have bij : Function.Bijective g := by
    constructor
    · intro i j e; apply Fin.ext; apply Nat.eq_of_mul_eq_mul_left (show 0 < s by positivity);
      rw [← H i, ← H j, e]
    · rintro ⟨x, h⟩; obtain ⟨q, h⟩ := h; have B := ZMod.val_lt x;
      change _ < 2 ^ (2 * n + 1 + 2) at B;
      have J : q < 4 := by apply Nat.lt_of_mul_lt_mul_left (a := s); rw [← h, ← eq]; exact B
      use ⟨q, J⟩; apply Subtype.ext; apply ZMod.val_injective _; rw [H]; exact h.symm
  rw [← Nat.card_congr (Equiv.ofBijective g bij), Nat.card_fin]

private lemma lostlimit :
    Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) / (2 : ℝ) ^ (2 * n + 3)) Filter.atTop (nhds 0) := by
  have E (n : ℕ) : (4 : ℝ) / (2 : ℝ) ^ (2 * n + 3) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by
    rw [pow_add, pow_mul, one_div_pow]; norm_num; ring
  simp_rw [E];
  simpa using
    Filter.Tendsto.const_mul (1 / 2 : ℝ)
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1))

private lemma compat (n : ℕ) (v c : R) :
    param n ((0 : K n), π (n + 2) (2 * v), π (n + 2) c) = π (n + 2) (D v c) := by
  let z := π (n + 2) v; let m := 2 ^ (n + 1);
  have m2 : 2 ^ (n + 2) = 2 * m := by dsimp [m]; ring
  have e : π (n + 2) (2 * v) = ((2 * z.val : ℕ) : K n) := by
    push_cast;
    rw [map_mul, map_ofNat, ZMod.natCast_zmod_val]
  have va : (π (n + 2) (2 * v)).val / 2 = z.val % m := by
    rw [e, ZMod.val_natCast];
    generalize z.val = a;
    rw [m2, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by decide)]
  have zero : ((2 * m : ℕ) : K n) = 0 := by rw [← m2]; exact ZMod.natCast_self _
  have z2 : ((z.val % m : ℕ) : K n) ^ 2 = z ^ 2 := by
    let j := z.val / m; let r := z.val % m;
    have E : (r : K n) + (m : K n) * (j : K n) = z := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
    have m' : (m : K n) = 2 * (2 ^ n : K n) := by dsimp [m]; push_cast; ring
    have H : (2 : K n) * (m : K n) = 0 := by simpa using zero
    change (r : K n) ^ 2 = z ^ 2; rw [← E];
    linear_combination
      -((r : K n) * (j : K n) + (2 ^ n : K n) * (j : K n) ^ 2) * H -
        ((m : K n) * (j : K n) ^ 2) * m'
  dsimp only [param, D]; rw [va, z2, map_sub, map_pow]

private lemma compatibleResidue (n : ℕ) (v c : R) :
    param n ((0 : K n), π (n + 2) (2 * v), π (n + 2) c) = π (n + 2) (v ^ 2 - c) :=
  compat ..

private lemma matchGood (n d : ℕ) (D : d = 1 ∨ d = 5) (x : R) :
    good n d ((π (2 * n + 3) x).val) ↔
      ∃ i : Fin (n + 1), ∃ u : R, x = 4 ^ i.val * ((d : R) + 8 * u) := by
  let m := 2 ^ (2 * n + 3);
  have eq (i : Fin (n + 1)) : m = 4 ^ i.val * (8 * 4 ^ (n - i.val)) := by
    dsimp [m]; rw [pow_add, pow_mul]; change 4 ^ n * 8 = 4 ^ i.val * (8 * 4 ^ (n - i.val));
    rw [mul_left_comm, ← pow_add]; have h : i.val + (n - i.val) = n := by omega
    rw [h]; ring
  let a := (π (2 * n + 3) x).val;
  have ea : π (2 * n + 3) x = π (2 * n + 3) (a : R) := by
    rw [map_natCast];
    exact (ZMod.natCast_zmod_val _).symm
  have Dv : (2 : R) ^ (2 * n + 3) ∣ x - (a : R) := by
    apply (divKer ..).mp;
    rw [map_sub, ea, sub_self]
  obtain ⟨b, B⟩ := Dv
  constructor
  · rintro ⟨i, j, H⟩; use i, (j.val : R) + (4 : R) ^ (n - i.val) * b; change a = _ at H;
    have J := congrArg (fun t : ℕ ↦ (t : R)) H;
    have M := congrArg (fun t : ℕ ↦ (t : R)) (eq i); dsimp [m] at M; push_cast at M J;
    linear_combination B + J + b * M
  · rintro ⟨i, u, U⟩;
    let j : Fin (4 ^ (n - i.val)) :=
      ⟨(π (2 * (n - i.val)) u).val, by
        have h := ZMod.val_lt (π (2 * (n - i.val)) u);
        simpa [pow_mul] using h⟩
    have E : π (2 * (n - i.val)) (u - (j.val : R)) = 0 := by
      rw [map_sub, map_natCast];
      simp [j]
    obtain ⟨t, T⟩ := (divKer ..).mp E
    use i, j; let w := 4 ^ i.val * (8 * j.val + d);
    have W : w < m := by
      rw [eq i]; apply Nat.mul_lt_mul_of_pos_left _ (by positivity);
      have J := j.isLt; rcases D with rfl | rfl <;> omega
    have V : x - (w : R) ∈ RingHom.ker (π (2 * n + 3)) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; use t;
      have M := congrArg (fun t : ℕ ↦ (t : R)) (eq i); dsimp [m] at M; push_cast at M;
      norm_num only [Nat.cast_ofNat]; rw [U, M]; dsimp [w]; push_cast; rw [pow_mul] at T;
      linear_combination (4 : R) ^ i.val * 8 * T
    have J : π (2 * n + 3) x = π (2 * n + 3) (w : R) := by
      change π _ (x - (w : R)) = 0 at V;
      rwa [map_sub, sub_eq_zero] at V
    rw [J, map_natCast, ZMod.val_cast_of_lt W]

private noncomputable def prob (n : ℕ) (P : K (2 * n + 1) → Prop) : ℝ :=
  (Nat.card { w : box (red (2 * n + 1)) // P (pull (2 * n + 1) w) } : ℝ) /
    Nat.card (box (red (2 * n + 1)))

private lemma pfreq (d : ℕ) (D : d = 1 ∨ d = 5) :
    Filter.Tendsto (fun n ↦ prob n (fun b ↦ good n d b.val)) Filter.atTop
      (nhds (1 / 6 : ℝ)) :=
  by apply (lim d D).congr; intro n; exact (ratio (2 * n + 1) (fun b ↦ good n d b.val)).symm

private lemma prem :
    Filter.Tendsto (fun n ↦ prob n (fun b ↦ 2 ^ (2 * n + 1) ∣ b.val)) Filter.atTop
      (nhds (0 : ℝ)) :=
  by
  apply lostlimit.congr; intro n;
  have E := ratio (2 * n + 1) (fun b ↦ 2 ^ (2 * n + 1) ∣ b.val); rw [unresolved] at E;
  exact E.symm

end DyadicCensus
open DyadicCensus

/-- **The odd root and the quadratic factor in a dyadic cubic.**

Let a monic cubic over the 2-adic integers reduce to $X^2(X-1)$ modulo two. It has unique
coordinates $(a,b,c)$ such that it is $(X-a)(X^2+bX+c)$ with $a$ odd and $b,c$ even.
Write $b=2s$ and $D=s^2-c$. Its discriminant is $4D$ times the square of an odd unit.
If $D=0$ the quadratic has a double root. Otherwise write $D=2^n u$ with $u$ a unit.
It splits over the dyadic field exactly when $n$ is even and $u$ is one modulo eight.
For even $n$ and $u$ five modulo eight, an affine change gives a monic quadratic reducing
to the irreducible separable polynomial $X^2+X+1$, hence an unramified quadratic factor.
The two remaining forms are Eisenstein at two and give ramified quadratic factors.
The changes of variable have nonzero slope and hence preserve the field of a root.

Source: Keith Conrad, [Hensel’s Lemma](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf#page=3),
Examples 2.6, 2.7 and 4.4 treat two individual cubics. The classification for the entire
residue class and the changes of variable are derived here. -/
public theorem dyadic_cubic_coordinates_and_quadratic_types :
    let r := PadicInt.toZMod (p := 2);
    let B := {z : ℤ_[2] × ℤ_[2] × ℤ_[2] | r z.1 = 1 ∧ r z.2.1 = 0 ∧ r z.2.2 = 0}
    let f (z : ℤ_[2] × ℤ_[2] × ℤ_[2]) := (z.2.1 - z.1, z.2.2 - z.1 * z.2.1, -z.1 * z.2.2)
    Set.BijOn f B B ∧
      ∀ (a s c : ℤ_[2]),
        r a = 1 →
          r c = 0 →
            let D := s ^ 2 - c;
            let q (x : ℤ_[2]) := x ^ 2 + 2 * s * x + c
            ((⟨1, 2 * s - a, c - a * (2 * s), -a * c⟩ : Cubic ℤ_[2]).discr =
                  4 * D * (a ^ 2 + 2 * s * a + c) ^ 2 ∧
                IsUnit (a ^ 2 + 2 * s * a + c)) ∧
              (D = 0 → ∀ x : ℤ_[2], q x = (x + s) ^ 2) ∧
                ∀ h : D ≠ 0,
                  let n := D.valuation;
                  let u := PadicInt.unitCoeff h
                  ((∃ x : ℚ_[2], x ^ 2 + 2 * (s : ℚ_[2]) * x + (c : ℚ_[2]) = 0) ↔
                      Even n ∧ PadicInt.toZModPow 3 u.val = 1) ∧
                    (∀ j,
                        n = 2 * j →
                          PadicInt.toZModPow 3 u.val = 5 →
                            ∃ t : ℤ_[2],
                              r t = 1 ∧
                                ∀ z : ℤ_[2],
                                  q (2 ^ j * (1 + 2 * z) - s) =
                                    4 ^ (j + 1) * (z ^ 2 + z - t)) ∧
                      (∀ j,
                          n = 2 * j →
                            PadicInt.toZModPow 3 u.val ≠ 1 →
                              PadicInt.toZModPow 3 u.val ≠ 5 →
                                ∃ t : ℤ_[2],
                                  r t = 1 ∧
                                    ∀ z : ℤ_[2],
                                      q (2 ^ j * (1 + z) - s) =
                                        4 ^ j * (z ^ 2 + 2 * z + 2 * t)) ∧
                        (∀ j,
                          n = 2 * j + 1 →
                            r u.val = 1 ∧
                              ∀ z : ℤ_[2], q (2 ^ j * z - s) = 4 ^ j * (z ^ 2 - 2 * u.val)) := by
  refine
    ⟨integralBij, fun a s c A C ↦
      ⟨⟨disc .., ?_⟩, ?_, fun h ↦ ⟨rootSquare s c h, quadCases s c h⟩⟩⟩
  · apply rUnit; simp [map_ofNat, A, C, show (2 : k) = 0 by decide]
  · intro h x; change s ^ 2 - c = 0 at h; linear_combination -h

/-- **Discriminant parameters and splitting densities for dyadic cubics.**

Give equal weight to all monic cubic coefficient triples reducing to $X^2(X-1)$ modulo two.
At precision $2^k$, $k\ge2$, each value of the discriminant parameter $D=(b/2)^2-c$ of
the quadratic factor occurs exactly $2^{2k-3}$ times. Its value agrees with reduction of
the integral parameter, independently of the choice of half of $b$.
At odd precision $k=2n+3$ count the values $4^i(8j+d)$ with $0\le i\le n$ for $d=1,5$.
They detect complete splitting and an unramified quadratic factor, respectively.
Their conditional proportions both tend to $1/6$. Values not yet decided are confined to
multiples of $2^{2n+1}$, of proportion tending to zero. Thus the limiting proportion for a
ramified quadratic factor is $2/3$, and the double-root locus has limiting proportion zero.

Source: Keith Conrad, [Hensel’s Lemma](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf#page=3),
Examples 2.6 and 2.7. The uniform finite counts and limits for the whole class are derived. -/
public theorem dyadic_double_root_cubic_discriminant_densities :
    let K (n : ℕ) := ZMod (2 ^ (n + 2));
    let B (n : ℕ) :=
      {z : K n × K n × K n |
        let r := ZMod.castHom (dvd_pow_self 2 (by omega : n + 2 ≠ 0)) (ZMod 2);
        r z.1 = 1 ∧ r z.2.1 = 0 ∧ r z.2.2 = 0}
    let f {n : ℕ} (z : K n × K n × K n) := (z.2.1 - z.1, z.2.2 - z.1 * z.2.1, -z.1 * z.2.2)
    (∀ (n : ℕ), Set.BijOn (f (n := n)) (B n) (B n)) ∧
      (∀ (n : ℕ) (v c : ℤ_[2]),
          let r := PadicInt.toZModPow (p := 2) (n + 2);
          ((↑((r (2 * v)).val / 2) : K n) ^ 2 - r c) = r (v ^ 2 - c)) ∧
        ∃ D : (n : ℕ) → B n → K n,
          (∀ (n : ℕ) (z : B n) (w : B n),
              w.val = f z.val → D n w = ((↑(z.val.2.1.val / 2) : K n) ^ 2 - z.val.2.2)) ∧
            (∀ (n : ℕ) (b : K n), Nat.card { w : B n // D n w = b } = 2 ^ (2 * n + 1)) ∧
              let good (n d a : ℕ) : Prop :=
                ∃ i : Fin (n + 1),
                  ∃ j : Fin (4 ^ (n - i.val)), a = 4 ^ i.val * (8 * j.val + d)
              let prob (n : ℕ) (P : K (2 * n + 1) → Prop) : ℝ :=
                (Nat.card { w : B (2 * n + 1) // P (D (2 * n + 1) w) } : ℝ) /
                  Nat.card (B (2 * n + 1))
              let freq (d n : ℕ) := prob n (fun a ↦ good n d a.val)
              (∀ (n d : ℕ),
                  d = 1 ∨ d = 5 →
                    ∀ x : ℤ_[2],
                      good n d ((PadicInt.toZModPow (2 * n + 3) x).val) ↔
                        ∃ i : Fin (n + 1),
                          ∃ t : ℤ_[2], x = 4 ^ i.val * ((d : ℤ_[2]) + 8 * t)) ∧
                Filter.Tendsto (freq 1) Filter.atTop (nhds (1 / 6 : ℝ)) ∧
                  Filter.Tendsto (freq 5) Filter.atTop (nhds (1 / 6 : ℝ)) ∧
                    Filter.Tendsto (fun n ↦ 1 - freq 1 n - freq 5 n) Filter.atTop
                        (nhds (2 / 3 : ℝ)) ∧
                      Filter.Tendsto (fun n ↦ prob n (fun a ↦ 2 ^ (2 * n + 1) ∣ a.val))
                        Filter.atTop (nhds 0) := by
  refine ⟨finiteBij, compatibleResidue, ⟨pull, ?_, pullFiber, matchGood, ?_, ?_, ?_, ?_⟩⟩
  · intro n z w H; have E : w = (finiteBij n).equiv factors z := Subtype.ext H; rw [E];
    change
      param n (((finiteBij n).equiv factors).symm (((finiteBij n).equiv factors) z)).val = _;
    exact
      congrArg (fun t : box (red n) ↦ param n t.val)
        (((finiteBij n).equiv factors).symm_apply_apply z)
  · exact pfreq 1 (Or.inl rfl)
  · exact pfreq 5 (Or.inr rfl)
  · have H :=
      (tendsto_const_nhds (x := (1 : ℝ)) (f := Filter.atTop (α := ℕ))).sub
          (pfreq 1 (Or.inl rfl)) |>.sub
        (pfreq 5 (Or.inr rfl));
    norm_num at H; exact H
  · exact prem

end MetaMathlibExt
