/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import MathlibExt.NumberTheory.NumberField.QuadraticPrimeDecomposition
import Mathlib.Tactic

/-! # The representation numbers of the principal form of discriminant minus 56 -/

namespace MetaMathlibExt
namespace MinusFourteenCounts
open NumberField Ideal
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] (s : 𝓞 K) (b : Module.Basis (Fin 2) ℤ (𝓞 K))
  (B : ∀ i, b i = ![1, s] i) (S : s * s = -14)
private abbrev elt (x y : ℤ) :=
  (x : 𝓞 K) + y * s

omit [NumberField K] in
include B in
private lemma rep (x y : ℤ) : b.repr (elt s x y) 0 = x ∧ b.repr (elt s x y) 1 = y := by
  have E : elt s x y = x • b 0 + y • b 1 := by rw [B, B]; simp [elt, zsmul_eq_mul]
  rw [E];
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply];
  simp

omit [NumberField K] in
include B in
private lemma coord (z : 𝓞 K) : elt s (b.repr z 0) (b.repr z 1) = z := by
  conv_rhs => rw [← b.sum_repr z, Fin.sum_univ_two, B, B]
  simp [elt, zsmul_eq_mul]

omit [NumberField K] in
include S in
private lemma prod (x y u v : ℤ) :
    elt s x y * elt s u v = elt s (x * u - 14 * y * v) (x * v + y * u) := by
  simp only [elt, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_add];
  linear_combination (y : 𝓞 K) * (v : 𝓞 K) * S

omit [NumberField K] in
include B S in
private lemma norm (x y : ℤ) : Algebra.norm ℤ (elt s x y) = x ^ 2 + 14 * y ^ 2 := by
  have E : Algebra.leftMulMatrix b (elt s x y) = !![x, -14 * y; y, x] := by
    apply Matrix.ext; intro i j; rw [Algebra.leftMulMatrix_eq_repr_mul]; fin_cases j
    · change b.repr (elt s x y * b 0) i = _; rw [show b 0 = 1 from B 0, mul_one]; fin_cases i;
      · exact (rep s b B x y).1
      · exact (rep s b B x y).2
    · change b.repr (elt s x y * b 1) i = _;
      rw [show b 1 = elt s 0 1 by rw [B]; simp [elt], prod s S];
      simp only [mul_zero, mul_one, zero_sub, add_zero]; fin_cases i;
      · simpa using (rep s b B (-(14 * y)) x).1
      · exact (rep s b B _ _).2
  rw [Algebra.norm_eq_matrix_det b, E, Matrix.det_fin_two]; change x * x - (-14 * y) * y = _;
  ring

include B S in
private def eval (p : ℕ) (r : ℤ) (H : (r : ZMod p) ^ 2 = -14) : 𝓞 K →+* ZMod p
    where
  toFun z := (b.repr z 0 : ZMod p) + (b.repr z 1 : ZMod p) * r
  map_zero' := by simp
  map_one' := by
    have E := rep s b B 1 0
    simp only [elt, Int.cast_one, Int.cast_zero, zero_mul, add_zero] at E
    rw [E.1, E.2]; simp
  map_add' := by intro x y; simp; ring
  map_mul' := by
    intro z w; generalize ha : b.repr z 0 = a; generalize hc : b.repr z 1 = c;
    generalize hd : b.repr w 0 = d; generalize he : b.repr w 1 = e
    have Z : z = elt s a c := by rw [← ha, ← hc, coord s b B]
    have W : w = elt s d e := by rw [← hd, ← he, coord s b B]
    rw [Z, W, prod s S, (rep s b B _ _).1, (rep s b B _ _).2]; push_cast;
    linear_combination -((c : ZMod p) * e) * H

private abbrev idl (p : ℕ) (r : ℤ) :=
  Ideal.span ({(p : 𝓞 K), s - r} : Set (𝓞 K))

include B S in
private lemma quotient (p : ℕ) [NeZero p] (r : ℤ) (H : (r : ZMod p) ^ 2 = -14) :
    Ideal.absNorm (idl s p r) = p ∧
      ∀ x y : ℤ, elt s x y ∈ idl s p r ↔ ((x : ZMod p) + y * r = 0) := by
  let f := eval s b B S p r H
  have E (x y : ℤ) : f (elt s x y) = (x : ZMod p) + y * r := by
    change ((_ : ℤ) : ZMod p) + _ * _ = _; rw [(rep s b B _ _).1, (rep s b B _ _).2]
  have h : idl s p r = RingHom.ker f := by
    apply le_antisymm
    · apply span_le.mpr; rintro z (rfl | j)
      · change f _ = 0; rw [map_natCast, ZMod.natCast_self]
      · obtain rfl := Set.mem_singleton_iff.mp j; change f (s - r) = 0;
        rw [show s - (r : 𝓞 K) = elt s (-r) 1 by simp [elt]; ring, E]; push_cast; ring
    · intro z Z; let x := b.repr z 0; let y := b.repr z 1;
      have Y : elt s x y = z := coord s b B z; change f z = 0 at Z; rw [← Y, E] at Z
      have D : (p : ℤ) ∣ x + y * r :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact Z);
      obtain ⟨c, C⟩ := D
      have V : z = (c : 𝓞 K) * p + y * (s - r) := by
        rw [← Y]; dsimp only [elt];
        have T := congrArg (Int.castRingHom (𝓞 K)) C;
        simp only [Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_natCast] at T;
        linear_combination T
      rw [V];
      exact
        (idl s p r).add_mem ((idl s p r).mul_mem_left _ (subset_span (by simp)))
          ((idl s p r).mul_mem_left _ (subset_span (by simp)))
  have F : Function.Surjective f := by
    intro x; use (x.val : 𝓞 K);
    rw [map_natCast, ZMod.natCast_zmod_val]
  refine ⟨?_, ?_⟩
  · rw [h, Ideal.absNorm_apply];
    exact
      (Nat.card_congr (RingHom.quotientKerEquivOfSurjective F).toEquiv).trans
        (by rw [Nat.card_eq_fintype_card, ZMod.card])
  · intro x y; rw [h]; exact (congrArg (· = 0) (E x y)).to_iff

private lemma equalOfNorm {I J : Ideal (𝓞 K)} (H : I ≤ J)
    (N : Ideal.absNorm I = Ideal.absNorm J) (M : Ideal.absNorm J ≠ 0) : I = J := by
  obtain ⟨D, E⟩ := Ideal.dvd_iff_le.mpr H; rw [E, map_mul] at N;
  have U : Ideal.absNorm D = 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero M) (by simpa using N);
  rw [Ideal.absNorm_eq_one_iff.mp U, mul_top] at E; exact E

private lemma primes {I : Ideal (𝓞 K)} {p : ℕ} (H : Ideal.absNorm I = p) (P : p.Prime) :
    Prime I :=
  (Ideal.irreducible_of_irreducible_absNorm (H ▸ (Nat.prime_iff.mp P).irreducible)).prime

open Classical in
private noncomputable def cls (I : Ideal (𝓞 K)) : ClassGroup (𝓞 K) :=
  if h : I = 0 then 1 else ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩

private lemma clmul {I J : Ideal (𝓞 K)} (h : I ≠ 0) (k : J ≠ 0) :
    cls (I * J) = cls I * cls J := by
  classical
    simp only [cls, dite_eq_right h, dite_eq_right k, dite_eq_right (mul_ne_zero h k)];
  exact
    map_mul (ClassGroup.mk0 (R := 𝓞 K))
      (⟨I, mem_nonZeroDivisors_of_ne_zero h⟩ : (Ideal (𝓞 K))⁰)
      ⟨J, mem_nonZeroDivisors_of_ne_zero k⟩

private lemma clpow {I : Ideal (𝓞 K)} (h : I ≠ 0) (n : ℕ) : cls (I ^ n) = cls I ^ n := by
  classical simp only [cls, dite_eq_right h, dite_eq_right (pow_ne_zero n h)];
  exact map_pow ClassGroup.mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero h⟩ n

private lemma clprincipal (I : Ideal (𝓞 K)) : cls I = 1 ↔ I.IsPrincipal := by
  classical
  by_cases h : I = 0
  · subst I; simp only [cls, dite_eq_left, true_iff, Submodule.zero_eq_bot]; infer_instance
  · simp only [cls, dite_eq_right h]; exact ClassGroup.mk0_eq_one_iff _

private lemma clspan (x : 𝓞 K) : cls (Ideal.span { x }) = 1 :=
  (clprincipal _).mpr ⟨x, rfl⟩

include B S in
private lemma smallGen {I : Ideal (𝓞 K)} (H : I.IsPrincipal) (N : Ideal.absNorm I < 14) :
    ∃ x : ℤ, I = Ideal.span {(x : 𝓞 K)} ∧ (Ideal.absNorm I : ℤ) = x ^ 2 := by
  obtain ⟨z, Z⟩ := H; change I = Ideal.span { z } at Z; let x := b.repr z 0;
  let y := b.repr z 1
  have E : elt s x y = z := coord s b B z;
  have Q : (Ideal.absNorm I : ℤ) = x ^ 2 + 14 * y ^ 2 := by
    rw [Z, Ideal.absNorm_span_singleton, ← E, norm s b B S, Int.natCast_natAbs,
      abs_of_nonneg (by positivity)]
  have Y : y = 0 := by
    by_contra h; have H : (Ideal.absNorm I : ℤ) < 14 := by exact_mod_cast N
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg x]
  use x; rw [← E, Y] at Z; rw [Y] at Q; simpa [elt] using And.intro Z Q

private abbrev gen {R : Type*} [CommRing R] (x : R) :=
  Ideal.span { x }

include B S in
private lemma twoUnits (u : (𝓞 K)ˣ) : u.val = 1 ∨ u.val = -1 := by
  have N : Ideal.absNorm (gen u.val) = 1 := by
    rw [Ideal.absNorm_eq_one_iff];
    exact Ideal.span_singleton_eq_top.mpr u.isUnit
  let x := b.repr u.val 0; let y := b.repr u.val 1;
  have E : elt s x y = u.val := coord s b B _
  change Ideal.absNorm (Ideal.span {_}) = 1 at N;
  rw [Ideal.absNorm_span_singleton, ← E, norm s b B S] at N
  have X : x ^ 2 + 14 * y ^ 2 = 1 := by
    have J := congrArg (fun n : ℕ ↦ (n : ℤ)) N;
    simpa [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + 14 * y ^ 2)] using J
  have Y : y = 0 := by by_contra h; nlinarith [sq_pos_of_ne_zero h, sq_nonneg x]
  rw [Y] at E X; have M : (x - 1) * (x + 1) = 0 := by nlinarith
  have J : x = 1 ∨ x = -1 := by rcases mul_eq_zero.mp M with M | M <;> omega
  rcases J with J | J <;> rw [← E, J] <;> simp [elt]

include B S in
private lemma elements (n : ℕ) (N : n ≠ 0) (H : Ideal (𝓞 K) → Prop) :
    Nat.card { p : ℤ × ℤ // p.1 ^ 2 + 14 * p.2 ^ 2 = n ∧ H (gen (elt s p.1 p.2)) } =
      2 * Nat.card { I : Ideal (𝓞 K) // Ideal.absNorm I = n ∧ cls I = 1 ∧ H I } := by
  classical
  let Y := { I : Ideal (𝓞 K) // Ideal.absNorm I = n ∧ cls I = 1 ∧ H I };
  let X := { p : ℤ × ℤ // p.1 ^ 2 + 14 * p.2 ^ 2 = n ∧ H (gen (elt s p.1 p.2)) }
  have ex (I : Y) : ∃ z : 𝓞 K, gen z = I.val := by
    obtain ⟨z, E⟩ := (clprincipal I.val).mp I.prop.2.1; exact ⟨z, E.symm⟩
  let z (I : Y) := Classical.choose (ex I);
  have Z (I : Y) : gen (z I) = I.val := Classical.choose_spec (ex I)
  let w (p : Bool × Y) := if p.1 then -(z p.2) else z p.2;
  have W (p : Bool × Y) : gen (w p) = p.2.val := by
    rcases p with ⟨g, I⟩;
    cases g <;> simpa [w, gen] using Z I
  have nr (x y : ℤ) : (Ideal.absNorm (gen (elt s x y)) : ℤ) = x ^ 2 + 14 * y ^ 2 := by
    rw [Ideal.absNorm_span_singleton, norm s b B S, Int.natCast_natAbs,
      abs_of_nonneg (by positivity)]
  let f (p : Bool × Y) : X :=
    ⟨(b.repr (w p) 0, b.repr (w p) 1), by rw [← nr, coord s b B, W, p.2.prop.1], by
      rw [coord s b B, W]; exact p.2.prop.2.2⟩
  have inj : Function.Injective f := by
    rintro ⟨g, I⟩ ⟨h, J⟩ E; have X := congrArg (fun p : X ↦ elt s p.val.1 p.val.2) E;
    change elt s _ _ = elt s _ _ at X; rw [coord s b B, coord s b B] at X
    have ij : I = J :=
      Subtype.ext ((W (g, I)).symm.trans ((congrArg gen X).trans (W (h, J))));
    subst J; congr 1
    have non : z I ≠ 0 := by
      intro h; have T := I.prop.1; rw [← Z, h] at T;
      simp [gen, N.symm] at T
    cases g <;> cases h <;>
      first
      | rfl
      | dsimp [w] at X;
        exact
          False.elim
            (non
              (by
                first
                | exact neg_eq_self.mp X
                | exact neg_eq_self.mp X.symm))
  have sur : Function.Surjective f := by
    rintro ⟨⟨a, d⟩, N, W⟩;
    let I : Y := ⟨gen (elt s a d), by exact_mod_cast ((nr a d).trans N), clspan _, W⟩
    obtain ⟨u, U⟩ := Ideal.span_singleton_eq_span_singleton.mp (Z I);
    have E : z I * (u : 𝓞 K) = elt s a d := U
    have sign : ∃ g : Bool, w (g, I) = elt s a d := by
      rcases twoUnits s b B S u with H | H; · exact ⟨false, by simpa [w, H] using E⟩
      · exact ⟨true, by simpa [w, H] using E⟩
    obtain ⟨g, G⟩ := sign; use (g, I); apply Subtype.ext; change (b.repr _ 0, b.repr _ 1) = _;
    rw [G, (rep s b B _ _).1, (rep s b B _ _).2]
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩).symm, Nat.card_prod]; simp [Y]

private abbrev A :=
  idl s 2 0

private abbrev P :=
  idl s 3 (-1)

private abbrev Q :=
  idl s 3 1

private abbrev V :=
  idl s 7 0

private lemma degree (b : Module.Basis (Fin 2) ℤ (𝓞 K)) : Module.finrank ℚ K = 2 := by
  rw [← NumberField.RingOfIntegers.rank K, Module.finrank_eq_card_basis b]; rfl

private lemma natNorm (b : Module.Basis (Fin 2) ℤ (𝓞 K)) (n : ℕ) :
    absNorm (gen (n : 𝓞 K)) = n ^ 2 := by
  rw [gen, absNorm_span_natCast, Module.finrank_eq_card_basis b]; rfl

include B S in
private lemma rels :
    absNorm (A s) = 2 ∧
      absNorm (P s) = 3 ∧
        absNorm (Q s) = 3 ∧
          absNorm (V s) = 7 ∧
            P s ≠ Q s ∧
              A s ^ 2 = gen 2 ∧
                P s * Q s = gen 3 ∧
                  V s ^ 2 = gen 7 ∧ A s * V s = gen s ∧ A s * P s ^ 2 = gen (elt s 2 (-1)) := by
  have a := quotient s b B S 2 0 (by decide); have p := quotient s b B S 3 (-1) (by decide);
  have q := quotient s b B S 3 1 (by decide); have v := quotient s b B S 7 0 (by decide)
  have T : s ^ 2 = -14 := by rw [pow_two, S]
  have d : P s ≠ Q s := by
    intro h; have H : elt s 1 1 ∈ P s := (p.2 1 1).mpr (by decide);
    rw [h] at H; exact (by decide : ¬((1 : ZMod 3) + 1 * 1 = 0)) ((q.2 1 1).mp H)
  have ns : absNorm (gen s) = 14 := by
    rw [show s = elt s 0 1 by simp [elt], gen, absNorm_span_singleton, norm s b B S]; decide
  have ne : absNorm (gen (elt s 2 (-1))) = 18 := by
    rw [gen, absNorm_span_singleton, norm s b B S]; decide
  have norm2 : absNorm (gen (2 : 𝓞 K)) = 2 ^ 2 := by simpa using natNorm b 2
  have norm3 : absNorm (gen (3 : 𝓞 K)) = 3 ^ 2 := by simpa using natNorm b 3
  have norm7 : absNorm (gen (7 : 𝓞 K)) = 7 ^ 2 := by simpa using natNorm b 7
  refine ⟨a.1, p.1, q.1, v.1, d, ?_, ?_, ?_, ?_, ?_⟩
  · apply
      equalOfNorm _ (by rw [map_pow, a.1, norm2])
        (by rw [norm2]; decide)
    rw [pow_two]; change (Ideal.span _) * (Ideal.span _) ≤ Ideal.span {_};
    rw [span_mul_span, span_le]; rintro _ ⟨x, X, y, Y, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at X Y;
    rcases X with rfl | rfl <;> rcases Y with rfl | rfl <;> apply Ideal.mem_span_singleton.mpr
    · exact ⟨2, by ring⟩
    · exact ⟨s, by ring⟩
    · exact ⟨s, by ring⟩
    · exact ⟨-7, by linear_combination (1) * T⟩
  · apply
      equalOfNorm _ (by rw [map_mul, p.1, q.1, norm3]; decide)
        (by rw [norm3]; decide)
    change (Ideal.span _) * (Ideal.span _) ≤ Ideal.span {_}; rw [span_mul_span, span_le];
    rintro _ ⟨x, X, y, Y, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at X Y;
    rcases X with rfl | rfl <;> rcases Y with rfl | rfl <;> apply Ideal.mem_span_singleton.mpr
    · exact ⟨3, by ring⟩
    · exact ⟨-1 + s, by ring⟩
    · exact ⟨1 + s, by ring⟩
    · exact ⟨-5, by linear_combination (1) * T⟩
  · apply
      equalOfNorm _ (by rw [map_pow, v.1, norm7])
        (by rw [norm7]; decide)
    rw [pow_two]; change (Ideal.span _) * (Ideal.span _) ≤ Ideal.span {_};
    rw [span_mul_span, span_le]; rintro _ ⟨x, X, y, Y, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at X Y;
    rcases X with rfl | rfl <;> rcases Y with rfl | rfl <;> apply Ideal.mem_span_singleton.mpr
    · exact ⟨7, by ring⟩
    · exact ⟨s, by ring⟩
    · exact ⟨s, by ring⟩
    · exact ⟨-2, by linear_combination (1) * T⟩
  · apply
      equalOfNorm _ (by rw [map_mul, a.1, v.1, ns])
        (by rw [ns]; decide)
    change (Ideal.span _) * (Ideal.span _) ≤ Ideal.span {_}; rw [span_mul_span, span_le];
    rintro _ ⟨x, X, y, Y, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at X Y;
    rcases X with rfl | rfl <;> rcases Y with rfl | rfl <;> apply Ideal.mem_span_singleton.mpr
    · exact ⟨-s, by linear_combination (1) * T⟩
    · exact ⟨2, by ring⟩
    · exact ⟨7, by ring⟩
    · exact ⟨s, by ring⟩
  · apply
      equalOfNorm _ (by rw [map_mul, map_pow, a.1, p.1, ne]; decide)
        (by rw [ne]; decide)
    rw [pow_two, ← mul_assoc];
    change (Ideal.span _ * Ideal.span _) * Ideal.span _ ≤ Ideal.span {_};
    rw [span_mul_span, span_mul_span, span_le]; rintro _ ⟨_, ⟨x, X, y, Y, rfl⟩, z, Z, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at X Y Z;
    rcases X with rfl | rfl <;> rcases Y with rfl | rfl <;> rcases Z with rfl | rfl <;>
      apply Ideal.mem_span_singleton.mpr
    · exact ⟨2 + s, by linear_combination (1) * T⟩
    · exact ⟨-4 + s, by linear_combination (1) * T⟩
    · exact ⟨-4 + s, by linear_combination (1) * T⟩
    · exact ⟨-6 + -s, by linear_combination (1) * T⟩
    · exact ⟨-7 + s, by linear_combination (1) * T⟩
    · exact ⟨-7 + -2 * s, by linear_combination (1) * T⟩
    · exact ⟨-7 + -2 * s, by linear_combination (1) * T⟩
    · exact ⟨7 + -3 * s, by linear_combination (-1 + s) * T⟩

private lemma nzNorm {I : Ideal (𝓞 K)} {n : ℕ} (H : absNorm I = n) (N : n ≠ 0) : I ≠ 0 :=
  fun e ↦ N (H.symm.trans (e ▸ map_zero _))

private lemma norm_mem_ideal (I : Ideal (𝓞 K)) (n : ℕ) (H : absNorm I = n) :
    I ∣ gen (n : 𝓞 K) := by
  apply Ideal.dvd_iff_le.mpr; apply Ideal.span_le.mpr; rintro _ ⟨⟩;
  rw [← H]; exact I.absNorm_mem

include b S in
private lemma cardCl : Nat.card (ClassGroup (𝓞 K)) = 4 := by
  let hK := degree b
  have t : (s : K) ^ 2 = ((-14 : ℤ) : K) := by
    simpa only [pow_two, Int.cast_neg, Int.cast_ofNat, map_mul, map_neg, map_ofNat] using
      congrArg (algebraMap (𝓞 K) K) S
  have sf : Squarefree (-14 : ℤ) := by rw [← Int.squarefree_natAbs]; decide +kernel
  have D : discr K = -56 := by rw [discr_eq_of_sq_eq hK t sf (by decide)]; decide
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ));
  let c : ℂ := Complex.I * (Real.sqrt 56 : ℂ)
  have C : c ^ 2 = (-56 : ℂ) := by
    rw [show c ^ 2 = Complex.I ^ 2 * (Real.sqrt 56 : ℂ) ^ 2 by simp only [c, mul_pow],
      Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)];
    norm_num
  obtain ⟨z, Z⟩ := exists_sq_eq_discr hK
  have zz : (σ z) ^ 2 = c ^ 2 := by rw [← map_pow, Z, D, C]; norm_num [map_ofNat]
  obtain ⟨δ, H, T⟩ : ∃ δ : K, δ ^ 2 = (discr K : K) ∧ σ δ = c := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ zz with e | e
    · exact ⟨z, Z, e⟩
    · exact ⟨-z, by simpa using Z, by rw [map_neg, e, neg_neg]⟩
  have F :=
    natCard_classGroup_integralClosure_eq_gaussClassNumber (show discr K < 0 by omega) σ H
      (by simpa [D, c] using T) (mem_integralClosure_iff_of_sq_eq_discr hK H);
  rw [D] at F; exact F.trans (by decide +kernel)

include B S in
private lemma classFacts :
    let g := cls (P s);
    orderOf g = 4 ∧
      cls (A s) = g ^ 2 ∧
        cls (V s) = g ^ 2 ∧ ∀ c : ClassGroup (𝓞 K), ∃ i : Fin 4, c = g ^ i.val := by
  classical
  intro g; obtain ⟨NA, NP, NQ, NV, _, AA, _, _, AV, AP⟩ := rels s b B S
  have a0 := nzNorm NA (by decide); have v0 := nzNorm NV (by decide);
  have p0 := nzNorm NP (by decide)
  have A2 : cls (A s) ^ 2 = 1 := by rw [← clpow a0, AA, clspan]
  have notA : cls (A s) ≠ 1 := by
    intro q;
    obtain ⟨x, _, X⟩ :=
      smallGen s b B S ((clprincipal _).mp q) (by omega : absNorm (A s) < 14);
    rw [NA] at X
    exact
      (by decide +kernel : ¬IsSquare (2 : ℤ))
        ⟨x, by simpa only [pow_two, Nat.cast_ofNat] using X⟩
  have ap : cls (A s) * g ^ 2 = 1 := by
    rw [← clpow p0, ← clmul a0 (pow_ne_zero _ p0), AP, clspan]
  have ag : cls (A s) = g ^ 2 := by
    calc
      _ = cls (A s) * (cls (A s) * g ^ 2) := by rw [ap, mul_one]
      _ = g ^ 2 := by rw [← mul_assoc, ← pow_two, A2, one_mul]
  have VG : cls (V s) = g ^ 2 := by
    have h := congrArg cls AV;
    rw [clmul a0 v0, clspan, ag] at h;
    calc
      _ = 1 * cls (V s) := (one_mul _).symm
      _ = (g ^ 2 * g ^ 2) * cls (V s) := by rw [← ag, ← pow_two, A2]
      _ = g ^ 2 := by rw [mul_assoc, h, mul_one]
  have four : g ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, ← ag, A2]
  have order : orderOf g = 4 := by
    have D := orderOf_dvd_of_pow_eq_one four
    have H : ¬orderOf g ∣ 2 := fun h ↦ notA (ag.trans (orderOf_dvd_iff_pow_eq_one.mp h))
    have bound : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) D
    interval_cases o : orderOf g <;> simp_all
  let f : Fin 4 → ClassGroup (𝓞 K) := fun i ↦ g ^ i.val
  have inj : Function.Injective f := by
    intro i j e; change g ^ i.val = g ^ j.val at e; have E := pow_inj_mod.mp e
    apply Fin.ext;
    simpa only [order, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using E
  have hcard := cardCl s b S
  have : Finite (ClassGroup (𝓞 K)) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (ClassGroup (𝓞 K))
  have card : Fintype.card (Fin 4) = Fintype.card (ClassGroup (𝓞 K)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, cardCl s b S]
  have sur : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, card⟩).2
  exact ⟨order, ag, VG, fun c ↦ by obtain ⟨i, h⟩ := sur c; exact ⟨i, h.symm⟩⟩

private abbrev fiber (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  { I : Ideal (𝓞 K) // absNorm I = n }

private noncomputable instance fiberFintype (n : ℕ) : Fintype (fiber K n) :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).fintype

private abbrev W (K : Type*) [Field K] [NumberField K] :=
  MonoidAlgebra ℕ (ClassGroup (𝓞 K))

private noncomputable abbrev tag (v : ClassGroup (𝓞 K)) : W K :=
  MonoidAlgebra.single v 1

private noncomputable def weight (K : Type*) [Field K] [NumberField K] (n : ℕ) : W K :=
  ∑ x : fiber K n, tag (cls x.val)

private lemma tag_mul (v w : ClassGroup (𝓞 K)) : tag v * tag w = tag (v * w) := by
  rw [tag, tag, MonoidAlgebra.single_mul_single, one_mul]

private lemma primeTo {I J : Ideal (𝓞 K)} (H : (absNorm I).Coprime (absNorm J)) :
    IsRelPrime I J := by
  intro d x y; apply Ideal.isUnit_iff.mpr; apply Ideal.absNorm_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_one (H ▸ Nat.dvd_gcd (map_dvd absNorm x) (map_dvd absNorm y))

private def mulFib (n m : ℕ) (z : fiber K n × fiber K m) : fiber K (n * m) :=
  ⟨z.1.val * z.2.val, by rw [map_mul, z.1.prop, z.2.prop]⟩

private lemma bijMul (b : Module.Basis (Fin 2) ℤ (𝓞 K)) (n m : ℕ) (N : n ≠ 0)
    (C : n.Coprime m) : Function.Bijective (mulFib (K := K) n m) := by
  constructor
  · rintro ⟨a, b'⟩ ⟨c, d⟩ h;
    have eq : a.val * b'.val = c.val * d.val := congrArg Subtype.val h
    have sep (i : fiber K n) (j : fiber K m) : IsRelPrime i.val j.val :=
      primeTo (by rw [i.prop, j.prop]; exact C)
    have A : a.val ∣ c.val := (sep a d).dvd_of_dvd_mul_right (eq ▸ dvd_mul_right a.val b'.val)
    have B : c.val ∣ a.val :=
      (sep c b').dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_right c.val d.val)
    have ac : a = c := Subtype.ext (associated_iff_eq.mp (associated_of_dvd_dvd A B)); subst c
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (nzNorm a.prop N) eq))
  · rintro ⟨I, H⟩; have div := norm_mem_ideal I _ H;
    change I ∣ Ideal.span {((n * m : ℕ) : 𝓞 K)} at div;
    rw [Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton] at div
    obtain ⟨i, j, di, dj, E⟩ := exists_dvd_and_dvd_of_dvd_mul div
    have I1 : absNorm i ∣ n ^ 2 := (natNorm b n) ▸ map_dvd absNorm di
    have J1 : absNorm j ∣ m ^ 2 := (natNorm b m) ▸ map_dvd absNorm dj
    have F : absNorm i * absNorm j = n * m := by rw [← map_mul, ← E, H]
    have ic : (absNorm i).Coprime m := Nat.Coprime.coprime_dvd_left I1 (C.pow_left 2)
    have jc : n.Coprime (absNorm j) := Nat.Coprime.coprime_dvd_right J1 (C.pow_right 2)
    have ni : absNorm i = n :=
      Nat.dvd_antisymm (ic.dvd_of_dvd_mul_right (F ▸ dvd_mul_right _ _))
        (jc.dvd_of_dvd_mul_right (F.symm ▸ dvd_mul_right _ _))
    have mj : absNorm j = m := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero N) (ni ▸ F)
    exact ⟨(⟨i, ni⟩, ⟨j, mj⟩), Subtype.ext E.symm⟩

private lemma weightMul (b : Module.Basis (Fin 2) ℤ (𝓞 K)) (n m : ℕ) (N : n ≠ 0) (M : m ≠ 0)
    (C : n.Coprime m) : weight K (n * m) = weight K n * weight K m := by
  classical
  let e := Equiv.ofBijective _ (bijMul b n m N C)
  calc
    _ = ∑ z : fiber K n × fiber K m, tag (cls z.1.val) * tag (cls z.2.val) := by
      symm;
      apply Fintype.sum_equiv e; intro z; change _ = tag (cls (z.1.val * z.2.val));
      rw [tag_mul, clmul (nzNorm z.1.prop N) (nzNorm z.2.prop M)]
    _ = _ := by
      rw [Fintype.sum_prod_type];
      simp only [weight, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]

private lemma weightOne : weight K 1 = 1 := by
  classical
  let e : Unit ≃ fiber K 1 :=
    Equiv.ofBijective (fun _ ↦ ⟨⊤, by simp⟩)
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦
        ⟨(), Subtype.ext (Ideal.absNorm_eq_one_iff.mp x.prop).symm⟩⟩
  have C : cls (⊤ : Ideal (𝓞 K)) = 1 := (clprincipal _).mpr inferInstance
  calc
    _ = ∑ i : Unit, tag (cls (e i).val) := (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
    _ = 1 := by
      simp only [Fintype.sum_unique]; change tag (cls (⊤ : Ideal (𝓞 K))) = 1;
      rw [C]; rfl

private abbrev f0 (n : ℕ) :=
  ∃ x y : ℤ, x ^ 2 + 14 * y ^ 2 = n

private abbrev f2 (n : ℕ) :=
  ∃ x y : ℤ, 2 * x ^ 2 + 7 * y ^ 2 = n

private abbrev f1 (n : ℕ) :=
  ∃ x y : ℤ, 3 * x ^ 2 + 2 * x * y + 5 * y ^ 2 = n

include B S in
private lemma normgen (x y : ℤ) : (absNorm (gen (elt s x y)) : ℤ) = x ^ 2 + 14 * y ^ 2 := by
  rw [gen, absNorm_span_singleton, norm s b B S, Int.natCast_natAbs,
    abs_of_nonneg (by positivity)]

include B S in
private lemma formCriterion (d : ℕ) [NeZero d] (r : ℤ) (hr : (r : ZMod d) ^ 2 = -14) (n : ℕ)
    (N : n ≠ 0) :
    (∃ I : fiber K n, cls (idl s d r) * cls I.val = 1) ↔
      ∃ x y : ℤ, ((d : ℤ) * x - r * y) ^ 2 + 14 * y ^ 2 = (d : ℤ) * n := by
  obtain ⟨NJ, test⟩ := quotient s b B S d r hr
  let J := idl s d r; have J0 : J ≠ 0 := nzNorm NJ (NeZero.ne d)
  constructor
  · rintro ⟨I, h⟩; have i0 := nzNorm I.prop N
    obtain ⟨z, Z⟩ := (clprincipal (J * I.val)).mp ((clmul J0 i0).trans h);
    change J * I.val = gen z at Z
    let x := b.repr z 0; let y := b.repr z 1; have E : elt s x y = z := coord s b B z
    have zm : elt s x y ∈ J := by
      rw [E]; apply Ideal.mul_le_left (I := J) (J := I.val);
      rw [Z]; exact Ideal.mem_span_singleton_self z
    have D : (d : ℤ) ∣ x + r * y :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by push_cast; simpa only [mul_comm] using (test x y).mp zm)
    obtain ⟨q, Q⟩ := D; use q, y
    have nf : absNorm (gen (elt s x y)) = d * n := by rw [E, ← Z, map_mul, NJ, I.prop]
    have T := normgen s b B S x y; rw [nf, Nat.cast_mul] at T;
    rw [show (d : ℤ) * q - r * y = x by linarith]; exact T.symm
  · rintro ⟨q, y, h⟩; let x : ℤ := d * q - r * y
    have zm : elt s x y ∈ J :=
      (test x y).mpr (by dsimp [x]; push_cast; rw [ZMod.natCast_self]; ring)
    obtain ⟨I, E⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem ..).mpr zm);
    change gen (elt s x y) = J * I at E
    have nf : absNorm (gen (elt s x y)) = d * n := by
      exact_mod_cast (normgen s b B S x y).trans h
    rw [E, map_mul, NJ] at nf;
    have ni := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne d)) nf
    exact ⟨⟨I, ni⟩, by rw [← clmul J0 (nzNorm ni N), ← E, clspan]⟩

include B S in
private lemma represented (n : ℕ) (N : n ≠ 0) :
    let g := cls (P s)
    (f0 n ↔ ∃ I : fiber K n, cls I.val = 1) ∧
      (f2 n ↔ ∃ I : fiber K n, g ^ 2 * cls I.val = 1) ∧
        (f1 n ↔ ∃ I : fiber K n, g * cls I.val = 1) := by
  intro g
  have J : idl s 1 0 = ⊤ := absNorm_eq_one_iff.mp (quotient s b B S 1 0 (by decide)).1
  have T : cls (⊤ : Ideal (𝓞 K)) = 1 := (clprincipal _).mpr inferInstance
  have F := formCriterion s b B S 1 0 (by decide) n N; rw [J, T] at F;
  simp only [one_mul, Nat.cast_one, zero_mul, sub_zero] at F
  refine ⟨F.symm, ?_, ?_⟩
  · have F := formCriterion s b B S 2 0 (by decide) n N;
    change (∃ I : fiber K n, cls (A s) * cls I.val = 1) ↔ _ at F;
    rw [(classFacts s b B S).2.1] at F; rw [F];
    constructor <;> rintro ⟨x, y, H⟩ <;> refine ⟨x, y, ?_⟩ <;> norm_num at H ⊢ <;> nlinarith
  · have F := formCriterion s b B S 3 (-1) (by decide) n N;
    rw [show g = cls (idl s 3 (-1)) from rfl, F];
    constructor <;> rintro ⟨x, y, H⟩ <;> refine ⟨x, y, ?_⟩ <;> norm_num at H ⊢ <;> nlinarith

open UniqueFactorizationMonoid
private lemma overNorm {p e : ℕ} (I : fiber K (p ^ e)) : I.val ∣ (gen (p : 𝓞 K)) ^ e := by
  have H := norm_mem_ideal I.val _ I.prop;
  simpa only [gen, Nat.cast_pow, Ideal.span_singleton_pow] using H

private lemma ramWeight {p : ℕ} (hp : p.Prime) (J : Ideal (𝓞 K)) (N : absNorm J = p)
    (E : gen (p : 𝓞 K) = J ^ 2) (e : ℕ) : weight K (p ^ e) = tag ((cls J) ^ e) := by
  classical
  have all (I : fiber K (p ^ e)) : I.val = J ^ e := by
    have D := overNorm I; rw [E, ← pow_mul] at D;
    obtain ⟨t, _, T⟩ := (dvd_prime_pow (primes N hp) _).mp D
    have T' := associated_iff_eq.mp T; have h := I.prop; rw [T', map_pow, N] at h;
    rw [T', (Nat.pow_right_injective hp.one_lt h)]
  let f : Unit → fiber K (p ^ e) := fun _ ↦ ⟨J ^ e, by rw [map_pow, N]⟩
  let h :=
    Equiv.ofBijective f
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun i ↦ ⟨(), Subtype.ext (all i).symm⟩⟩
  calc
    _ = ∑ i : Unit, tag (cls (h i).val) := (Fintype.sum_equiv h _ _ (fun _ ↦ rfl)).symm
    _ = _ := by
      rw [Fintype.sum_unique]; change tag (cls (J ^ e)) = _;
      rw [clpow (nzNorm N hp.ne_zero)]

private lemma inertWeight {p : ℕ} (hp : p.Prime) (b : Module.Basis (Fin 2) ℤ (𝓞 K))
    (H : Prime (gen (p : 𝓞 K))) (e : ℕ) : weight K (p ^ e) = if Even e then 1 else 0 := by
  classical
  let J := gen (p : 𝓞 K); have N : absNorm J = p ^ 2 := natNorm b p
  have all (I : fiber K (p ^ e)) : ∃ t, I.val = J ^ t ∧ 2 * t = e := by
    obtain ⟨t, _, T⟩ := (dvd_prime_pow H e).mp (overNorm I); have E := associated_iff_eq.mp T;
    refine ⟨t, E, ?_⟩; have h := I.prop; rw [E, map_pow, N, ← pow_mul] at h;
    exact Nat.pow_right_injective hp.one_lt h
  split_ifs with ev
  · obtain ⟨j, rfl⟩ := ev;
    let f : Unit → fiber K (p ^ (j + j)) := fun _ ↦
      ⟨J ^ j, by rw [map_pow, N, ← pow_mul, two_mul]⟩
    have u : Function.Surjective f := by
      intro i; obtain ⟨t, T, E⟩ := all i
      have h : t = j := by omega
      exact ⟨(), Subtype.ext ((h ▸ T).symm)⟩
    let q := Equiv.ofBijective f ⟨fun _ _ _ ↦ Subsingleton.elim _ _, u⟩
    calc
      _ = ∑ i : Unit, tag (cls (q i).val) := (Fintype.sum_equiv q _ _ (fun _ ↦ rfl)).symm
      _ = 1 := by
        rw [Fintype.sum_unique]; change tag (cls (J ^ j)) = 1;
        rw [clpow H.ne_zero, clspan, one_pow]; rfl
  · have : IsEmpty (fiber K (p ^ e)) :=
      ⟨fun i ↦ by obtain ⟨t, _, T⟩ := all i; exact ev ⟨t, by omega⟩⟩;
    simp [weight]

private noncomputable def sumW (g : ClassGroup (𝓞 K)) (e : ℕ) : W K :=
  ∑ i : Fin (e + 1), tag (g ^ i.val * (g⁻¹) ^ (e - i.val))

private lemma splitWeight {p : ℕ} (hp : p.Prime) {J L : Ideal (𝓞 K)} (D : J ≠ L)
    (N : absNorm J = p) (M : absNorm L = p) (E : gen (p : 𝓞 K) = J * L) (e : ℕ) :
    weight K (p ^ e) = sumW (cls J) e := by
  classical
  have j := primes N hp; have l := primes M hp;
  let f : Fin (e + 1) → fiber K (p ^ e) := fun i ↦
    ⟨J ^ i.val * L ^ (e - i.val), by
      rw [map_mul, map_pow, map_pow, N, M, ← pow_add]; congr 1;
      have := i.isLt; omega⟩
  have sur : Function.Surjective f := by
    intro I; have d := overNorm I; rw [E, mul_pow] at d;
    obtain ⟨X, Y, dx, dy, H⟩ := exists_dvd_and_dvd_of_dvd_mul d
    obtain ⟨i, hi, A⟩ := (dvd_prime_pow j _).mp dx;
    obtain ⟨t, ht, B⟩ := (dvd_prime_pow l _).mp dy;
    rw [associated_iff_eq.mp A, associated_iff_eq.mp B] at H
    have h := I.prop; rw [H, map_mul, map_pow, map_pow, N, M, ← pow_add] at h;
    have eq := Nat.pow_right_injective hp.one_lt h
    exact
      ⟨⟨i, by omega⟩,
        Subtype.ext (by change J ^ i * L ^ (e - i) = _; rw [H, show e - i = t by omega])⟩
  have counts (i : Fin (e + 1)) : (normalizedFactors (f i).val).count J = i.val := by
    change (normalizedFactors (J ^ i.val * L ^ (e - i.val))).count J = i.val
    simp [normalizedFactors_mul (pow_ne_zero _ j.ne_zero) (pow_ne_zero _ l.ne_zero),
      normalizedFactors_pow, normalizedFactors_irreducible j.irreducible,
      normalizedFactors_irreducible l.irreducible, D]
  have inj : Function.Injective f := fun i k Q ↦
    Fin.ext
      ((counts i).symm.trans
        ((congrArg (fun I : fiber K (p ^ e) ↦ (normalizedFactors I.val).count J) Q).trans
          (counts k)))
  have inv : cls L = (cls J)⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr;
    rw [mul_comm, ← clmul j.ne_zero l.ne_zero, ← E, clspan]
  let q := Equiv.ofBijective f ⟨inj, sur⟩; symm; apply Fintype.sum_equiv q; intro i;
  change _ = tag (cls (J ^ i.val * L ^ (e - i.val)));
  rw [clmul (pow_ne_zero _ j.ne_zero) (pow_ne_zero _ l.ne_zero), clpow j.ne_zero,
    clpow l.ne_zero, inv]

open Classical in
private noncomputable def localW (g : ClassGroup (𝓞 K)) (p e : ℕ) : W K :=
  if p = 2 ∨ p = 7 then tag (g ^ (2 * e))
  else
    if f0 p then sumW 1 e
    else if f2 p then sumW (g ^ 2) e else if f1 p then sumW g e else if Even e then 1 else 0

private lemma symmW (v : ClassGroup (𝓞 K)) (e : ℕ) : sumW v⁻¹ e = sumW v e := by
  classical
  apply Fintype.sum_equiv (Fin.revPerm : Fin (e + 1) ≃ _); intro i
  have eq : (Fin.rev i).val = e - i.val := by simp [Fin.rev]
  change
    tag ((v⁻¹) ^ i.val * ((v⁻¹)⁻¹) ^ (e - i.val)) =
      tag (v ^ (Fin.rev i).val * (v⁻¹) ^ (e - (Fin.rev i).val))
  rw [eq, inv_inv, show e - (e - i.val) = i.val by have := i.isLt; omega, mul_comm]

private lemma cls_split {p : ℕ} (hp : p.Prime) {J L : Ideal (𝓞 K)}
    (N : absNorm J = p) (M : absNorm L = p) (E : gen (p : 𝓞 K) = J * L) (I : fiber K p) :
    I.val = J ∨ I.val = L := by
  have h := norm_mem_ideal I.val p I.prop; rw [E] at h
  rcases (primes I.prop hp).dvd_or_dvd h with h | h
  · left;
    exact
      (equalOfNorm (dvd_iff_le.mp h) (N.trans I.prop.symm)
          (by rw [I.prop]; exact hp.ne_zero)).symm
  · right;
    exact
      (equalOfNorm (dvd_iff_le.mp h) (M.trans I.prop.symm)
          (by rw [I.prop]; exact hp.ne_zero)).symm

include B S in
private lemma signedSplit {p : ℕ} (hp : p.Prime) {J L : Ideal (𝓞 K)}
    (N : absNorm J = p) (M : absNorm L = p) (E : gen (p : 𝓞 K) = J * L) :
    let g := cls (P s);
    let j := cls J;
    (f0 p ↔ j = 1) ∧ (f2 p ↔ j = g ^ 2) ∧ (f1 p ↔ j = g ∨ j = g⁻¹) := by
  classical
  intro g j; obtain ⟨ord, A, V, all⟩ := classFacts s b B S;
  have G : g ^ 4 = 1 := by rw [← ord, pow_orderOf_eq_one]
  have gr : (g ^ 2)⁻¹ = g ^ 2 := by apply inv_eq_iff_mul_eq_one.mpr; rw [← pow_add]; exact G
  have inv : cls L = (cls J)⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr;
    rw [mul_comm, ← clmul (nzNorm N hp.ne_zero) (nzNorm M hp.ne_zero), ← E, clspan]
  have choices (F : ClassGroup (𝓞 K) → Prop) :
    (∃ I : fiber K p, F (cls I.val)) ↔ F j ∨ F j⁻¹ := by
    constructor
    · rintro ⟨I, h⟩; rcases cls_split hp N M E I with d | d <;> rw [d] at h
      · exact Or.inl h
      · exact Or.inr (inv ▸ h)
    · rintro (h | h)
      · exact ⟨⟨J, N⟩, h⟩
      · exact ⟨⟨L, M⟩, inv.symm ▸ h⟩
  obtain ⟨a, b, c⟩ := represented s b B S p hp.ne_zero
  rw [a, b, c, choices (· = 1), choices (fun x ↦ g ^ 2 * x = 1), choices (fun x ↦ g * x = 1)]
  simp only [inv_eq_one, or_self, true_and, ← eq_inv_iff_mul_eq_one, inv_inv];
  constructor
  · constructor
    · rintro (h | h)
      · exact inv_inj.mp (h.symm.trans gr.symm)
      · exact h.symm
    · intro h; exact Or.inr h.symm
  · constructor
    · rintro (h | h)
      · exact Or.inr (inv_eq_iff_eq_inv.mp h.symm)
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl (by rw [h, inv_inv])

include B S in
private lemma primeWeight {p : ℕ} (hp : p.Prime) (e : ℕ) :
    weight K (p ^ e) = localW (cls (P s)) p e := by
  classical
  let g := cls (P s); obtain ⟨ord, A, V, all⟩ := classFacts s b B S;
  obtain ⟨NA, NP, NQ, NV, _, AA, PQ, VV, _, _⟩ := rels s b B S
  by_cases H : p = 2 ∨ p = 7
  · rw [localW, ite_eq_left H]; rcases H with rfl | rfl
    · rw [ramWeight Nat.prime_two _ NA AA.symm, A, pow_mul]
    · rw [ramWeight (by decide : Nat.Prime 7) _ NV VV.symm, V, pow_mul]
  · have h2 : p ≠ 2 := fun h ↦ H (Or.inl h); have h7 : p ≠ 7 := fun h ↦ H (Or.inr h)
    have fact : Fact p.Prime := ⟨hp⟩
    have cop : ¬p ∣ 56 := by
      rw [show 56 = 2 ^ 3 * 7 by decide]; intro d; rcases hp.dvd_mul.mp d with d | d
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d))
      · exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp d)
    have nz : (((-56 : ℤ) : ZMod p)) ≠ 0 := by
      intro h;
      have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (-56) p).mp h;
      exact cop (by exact_mod_cast Int.dvd_natAbs.mpr d)
    have sign : kroneckerSym (-56) p = 1 ∨ kroneckerSym (-56) p = -1 := by
      rw [kroneckerSym_prime _ _ hp, kroneckerAtPrime, ite_eq_right h2, dite_eq_left hp];
      exact legendreSym.eq_one_or_neg_one p nz
    have mono : Algebra.adjoin ℤ { s } = ⊤ := by
      apply Algebra.eq_top_iff.mpr; intro z;
      rw [← coord s b B z];
      exact
        Subalgebra.add_mem _ (Subalgebra.intCast_mem ..)
          (Subalgebra.mul_mem _ (Subalgebra.intCast_mem ..)
            (Algebra.subset_adjoin (Set.mem_singleton _)))
    have root : s ^ 2 + (0 : ℤ) • s + (14 : ℤ) • 1 = 0 := by simp [pow_two, S, zsmul_eq_mul]
    have disc : (0 : ℤ) ^ 2 - 4 * 14 = -56 := by decide
    rw [localW, ite_eq_right H]
    rcases sign with plus | minus
    · obtain ⟨J, L, D, _, _, E, N, M, _⟩ :=
        quadraticPrimeDecomposition_split (degree b) mono root hp (disc.symm ▸ plus)
      have F := signedSplit s b B S hp N M E; rw [splitWeight hp D N M E]
      by_cases c0 : f0 p
      · rw [ite_eq_left c0, F.1.mp c0]
      rw [ite_eq_right c0]; by_cases c2 : f2 p
      · rw [ite_eq_left c2, F.2.1.mp c2]
      rw [ite_eq_right c2];
      have c1 : f1 p := by
        obtain ⟨i, I⟩ := all (cls J); fin_cases i
        · exact (c0 (F.1.mpr (by simpa using I))).elim
        · exact F.2.2.mpr (Or.inl (by simpa using I))
        · exact (c2 (F.2.1.mpr I)).elim
        · apply F.2.2.mpr; right; apply eq_inv_iff_mul_eq_one.mpr; rw [I, ← pow_succ];
          exact orderOf_dvd_iff_pow_eq_one.mp (by rw [ord])
      rw [ite_eq_left c1]; rcases F.2.2.mp c1 with v | v
      · rw [v]
      · rw [v, symmW]
    · obtain ⟨I, N⟩ :=
        quadraticPrimeDecomposition_inert (degree b) mono root hp (disc.symm ▸ minus)
      have prime := Ideal.prime_of_isPrime (nzNorm N (pow_ne_zero 2 hp.ne_zero)) I
      have empty : ¬Nonempty (fiber K p) := by
        rintro ⟨J⟩; have D := (norm_mem_ideal J.val p J.prop);
        have F := prime.irreducible.isUnit_or_isUnit
        obtain ⟨T, E⟩ := D; rcases F E with h | h
        · have v := Ideal.absNorm_eq_one_iff.mpr (Ideal.isUnit_iff.mp h);
          exact hp.ne_one (J.prop.symm.trans v)
        · have v := Ideal.absNorm_eq_one_iff.mpr (Ideal.isUnit_iff.mp h);
          change absNorm (gen (p : 𝓞 K)) = p ^ 2 at N;
          rw [E, map_mul, J.prop, v, mul_one, pow_two] at N; nlinarith [hp.two_le]
      obtain ⟨F, G, H⟩ := represented s b B S p hp.ne_zero
      have a : ¬f0 p := fun h ↦ empty ⟨(F.mp h).choose⟩;
      have b' : ¬f2 p := fun h ↦ empty ⟨(G.mp h).choose⟩;
      have c : ¬f1 p := fun h ↦ empty ⟨(H.mp h).choose⟩
      rw [ite_eq_right a, ite_eq_right b', ite_eq_right c]; exact inertWeight hp b prime e

include B S in
private lemma euler (n : ℕ) (N : n ≠ 0) :
    weight K n = ∏ p ∈ n.primeFactors, localW (cls (P s)) p (n.factorization p) := by
  classical
  have E (t : Finset ℕ) (H : ∀ p ∈ t, p.Prime) :
    weight K (∏ p ∈ t, p ^ n.factorization p) =
      ∏ p ∈ t, localW (cls (P s)) p (n.factorization p) := by
    induction t using Finset.induction_on with
    | empty => simp [weightOne]
    | @insert p t ht ih =>
      have hp := H p (Finset.mem_insert_self ..);
      have T : ∀ q ∈ t, q.Prime := fun q h ↦ H _ (Finset.mem_insert_of_mem h)
      have cop : (p ^ n.factorization p).Coprime (∏ q ∈ t, q ^ n.factorization q) :=
        Nat.Coprime.prod_right
          (fun q h ↦
            ((hp.coprime_iff_not_dvd.mpr
                      (fun d ↦
                        ht
                          (((Nat.prime_dvd_prime_iff_eq hp (T q h)).mp d).symm ▸ h))).pow_left
                  _).pow_right
              _)
      have non : (∏ q ∈ t, q ^ n.factorization q) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun q h ↦ pow_ne_zero _ (T _ h).ne_zero)
      rw [Finset.prod_insert ht, Finset.prod_insert ht,
        weightMul b _ _ (pow_ne_zero _ hp.ne_zero) non cop, primeWeight s b B S hp, ih T]
  exact
    (congrArg (weight K) (Nat.prod_primeFactors_pow_factorization N)).trans
      (E _ (fun _ h ↦ Nat.prime_of_mem_primeFactors h))

private lemma coeff (n : ℕ) (c : ClassGroup (𝓞 K)) :
    (weight K n).coeff c = Nat.card { I : Ideal (𝓞 K) // absNorm I = n ∧ cls I = c } := by
  classical
  let e :
    { i : fiber K n // cls i.val = c } ≃ { I : Ideal (𝓞 K) // absNorm I = n ∧ cls I = c } :=
    { toFun := fun i ↦ ⟨i.1.val, i.1.prop, i.2⟩, invFun := fun i ↦ ⟨⟨i.val, i.2.1⟩, i.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter];
  simp [weight, tag, MonoidAlgebra.coeff_sum, Finset.sum_apply];
  simp only [Finset.card_filter, Finsupp.single_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [eq_comm (a := c)]

include B S in
private lemma pairCount (n : ℕ) (N : n ≠ 0) :
    Nat.card { z : ℤ × ℤ // z.1 ^ 2 + 14 * z.2 ^ 2 = n } = 2 * (weight K n).coeff 1 := by
  rw [coeff]; simpa using elements s b B S n N (fun _ ↦ True)

end MinusFourteenCounts
open NumberField MinusFourteenCounts
open scoped nonZeroDivisors
open Classical in
/-- **Counting representations of a positive integer by the form of discriminant minus 56.**

For $N>0$, the number of signed representations $N=x^2+14y^2$ is twice the identity
coefficient in a product over the prime powers in $N$. The group is cyclic of order four,
generated by the class $g$ of $(3,1+\sqrt{-14})$. At 2 and 7 use $g^{2e}$ for exponent
$e$. At any other prime use the sum of $h^i h^{-(e-i)}$ for $0\le i\le e$, where $h$ is $1$,
$g^2$ or $g$ for the first of $x^2+14y^2$, $2x^2+7y^2$, $3x^2+2xy+5y^2$ (in that order) that
represents the prime. At a prime other than 2 and 7 that none of these three forms represents,
use one for even $e$ and zero for odd $e$. The coefficient of each class counts the integral
ideals of norm $N$ in that class, including ideals that are not principal.

Source: Keith Conrad, [Factoring in Quadratic Fields](https://kconrad.math.uconn.edu/blurbs/gradnumthy/quadraticgrad.pdf#page=23),
Examples 4.23, 4.28 and 9.1–9.4, studies the prime ideals in this field. The product and
the representation counts for all positive integers are derived from ideal factorization. -/
public theorem representation_counts_discriminant_minus_fifty_six {K : Type*} [Field K]
    [NumberField K] (s : 𝓞 K) (b : Module.Basis (Fin 2) ℤ (𝓞 K)) (B : ∀ i, b i = ![1, s] i)
    (S : s * s = -14) (n : ℕ) (N : n ≠ 0) :
    let cl (I : Ideal (𝓞 K)) : ClassGroup (𝓞 K) :=
      if h : I = 0 then 1 else ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩
    let g := cl (Ideal.span ({3, s + 1} : Set (𝓞 K)))
    let tag (h : ClassGroup (𝓞 K)) := MonoidAlgebra.single (R := ℕ) h 1
    let sum (h : ClassGroup (𝓞 K)) (e : ℕ) :=
      ∑ i : Fin (e + 1), tag (h ^ i.val * (h⁻¹) ^ (e - i.val))
    let w (p e : ℕ) : MonoidAlgebra ℕ (ClassGroup (𝓞 K)) :=
      if p = 2 ∨ p = 7 then tag (g ^ (2 * e))
      else
        if (∃ x y : ℤ, x ^ 2 + 14 * y ^ 2 = p) then sum 1 e
        else
          if (∃ x y : ℤ, 2 * x ^ 2 + 7 * y ^ 2 = p) then sum (g ^ 2) e
          else
            if (∃ x y : ℤ, 3 * x ^ 2 + 2 * x * y + 5 * y ^ 2 = p) then sum g e
            else if Even e then 1 else 0
    let v := ∏ p ∈ n.primeFactors, w p (n.factorization p)
    orderOf g = 4 ∧
      (∀ c : ClassGroup (𝓞 K), ∃ i : Fin 4, c = g ^ i.val) ∧
        (∀ c : ClassGroup (𝓞 K),
            Nat.card { I : Ideal (𝓞 K) // Ideal.absNorm I = n ∧ cl I = c } = v.coeff c) ∧
          Nat.card { z : ℤ × ℤ // z.1 ^ 2 + 14 * z.2 ^ 2 = n } = 2 * v.coeff 1 := by
  intro cl g tag sum w v
  have G : g = cls (P s) := by change cls (Ideal.span _) = cls (idl s 3 (-1)); simp [idl]
  have V : v = weight K n := by rw [euler s b B S n N]; dsimp only [v, w]; rw [G]; rfl
  obtain ⟨ord, _, _, all⟩ := classFacts s b B S
  rw [V, G]; exact ⟨ord, all, fun c ↦ (coeff n c).symm, pairCount s b B S n N⟩

end MetaMathlibExt
