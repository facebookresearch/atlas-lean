/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Classify primitive Gaussian generators in the Hamilton order of discriminant sixty-four -/

namespace MetaMathlibExt
open Finset
open scoped Quaternion
set_option maxRecDepth 32768
private def quat (a x y z : ℤ) : Quaternion ℤ :=
  ⟨a, 2 * x, 2 * y, 4 * z⟩

private def inside (q : Quaternion ℤ) : Prop :=
  ∃ a x y z : ℤ, q = quat a x y z

private def nn (a x y z : ℤ) : ℤ :=
  a ^ 2 + 4 * x ^ 2 + 4 * y ^ 2 + 16 * z ^ 2

private def sat (x y z : ℤ) : Prop :=
  ∀ (d : ℕ) (m : ℤ), 0 < d → (d : ℤ) ∣ m * x → (d : ℤ) ∣ m * y → (d : ℤ) ∣ m * z → (d : ℤ) ∣ m

private def prim (x y z : ℤ) : ℕ :=
  Int.gcd (Int.gcd x y : ℤ) z

private def sol (f : ℕ) (x y z : ℤ) : Prop :=
  quat 0 x y z * quat 0 x y z = quat (-((f : ℤ) ^ 2)) 0 0 0 ∧ sat x y z

private def w (a : ℕ) : ℕ :=
  if a = 0 then 1 else 2

private def cand (f a b : ℕ) : ℕ :=
  (Nat.sqrt (f ^ 2 - 4 * a ^ 2 - 4 * b ^ 2)) / 4

private def hit (f a b : ℕ) : Bool :=
  let c := cand f a b;
  decide (4 * a ^ 2 + 4 * b ^ 2 + 16 * c ^ 2 = f ^ 2 ∧ Nat.gcd (Nat.gcd a b) c = 1)

private def tally (f : ℕ) : ℕ :=
  ((List.range (f / 2 + 1)).map
      (fun a ↦
        ((List.range (f / 2 + 1)).map
            (fun b ↦ if hit f a b then w a * w b * w (cand f a b) else 0)).sum)).sum

private def basis (i : Fin 4) : Quaternion ℤ :=
  ![quat 1 0 0 0, quat 0 1 0 0, quat 0 0 1 0, quat 0 0 0 1] i

private def gram : Matrix (Fin 4) (Fin 4) ℤ := fun i j ↦ 2 * (basis i * basis j).re

private theorem mulC (a x y z b u v t : ℤ) :
    quat a x y z * quat b u v t =
      quat (a * b - 4 * x * u - 4 * y * v - 16 * z * t)
        (a * u + b * x + 4 * y * t - 4 * z * v) (a * v + b * y + 4 * z * u - 4 * x * t)
        (a * t + b * z + x * v - y * u) := by
  apply Quaternion.ext <;>
      dsimp [quat, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
    ring

private theorem squareC (f : ℕ) (x y z : ℤ) :
    (quat 0 x y z * quat 0 x y z = quat (-((f : ℤ) ^ 2)) 0 0 0) ↔ nn 0 x y z = (f : ℤ) ^ 2 := by
  rw [mulC]; constructor
  · intro h; have e := congrArg QuaternionAlgebra.re h; change _ = -((f : ℤ) ^ 2) at e;
    unfold nn; dsimp [quat] at e; linear_combination -e
  · intro h; unfold nn at h;
    apply Quaternion.ext <;> dsimp [quat] <;>
      first
      | linear_combination -h
      | ring

private theorem satC (x y z : ℤ) : sat x y z ↔ prim x y z = 1 := by
  let g : ℕ := Int.gcd x y; let h : ℕ := Int.gcd (g : ℤ) z
  have hx : (g : ℤ) ∣ x := Int.gcd_dvd_left _ _;
  have hy : (g : ℤ) ∣ y := Int.gcd_dvd_right _ _;
  have hg : (h : ℤ) ∣ (g : ℤ) := Int.gcd_dvd_left _ _;
  have hz : (h : ℤ) ∣ z := Int.gcd_dvd_right _ _
  constructor
  · intro s; by_cases h0 : h = 0
    · have hh : (g : ℤ) = 0 ∧ z = 0 := Int.gcd_eq_zero_iff.mp h0;
      have gg : g = 0 := by exact_mod_cast hh.1
      have e : x = 0 ∧ y = 0 := Int.gcd_eq_zero_iff.mp gg;
      have bad := s 2 1 (by
      decide) (by simp [e.1]) (by simp [e.2]) (by simp [hh.2])
      norm_num at bad
    · have v :=
        s h 1 (by omega) (by simpa using dvd_trans hg hx) (by simpa using dvd_trans hg hy)
          (by
      simpa using hz)
      change h = 1; have lt := Int.le_of_dvd (by decide : (0 : ℤ) < 1) v; omega
  · intro one d m _ dx dy dz;
    have id : (1 : ℤ) = (g : ℤ) * Int.gcdA (g : ℤ) z + z * Int.gcdB (g : ℤ) z := by
      rw [← Int.gcd_eq_gcd_ab]; change 1 = (h : ℤ); change h = 1 at one;
      exact_mod_cast one.symm
    obtain ⟨i, hi⟩ := dx; obtain ⟨j, hj⟩ := dy; obtain ⟨l, hl⟩ := dz
    have e : (g : ℤ) = x * Int.gcdA x y + y * Int.gcdB x y := Int.gcd_eq_gcd_ab _ _
    refine
      ⟨(i * Int.gcdA x y + j * Int.gcdB x y) * Int.gcdA (g : ℤ) z + l * Int.gcdB (g : ℤ) z,
        ?_⟩
    linear_combination
      m * id + (m * e + (Int.gcdA x y) * hi + (Int.gcdB x y) * hj) * Int.gcdA (g : ℤ) z +
        (Int.gcdB (g : ℤ) z) * hl

private theorem realC (a x y z : ℤ) : 0 ≤ nn a x y z := by unfold nn; positivity

private theorem unitsC (a x y z : ℤ) :
    (∃ b u v t : ℤ, quat a x y z * quat b u v t = 1) ↔
      (a = 1 ∨ a = -1) ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  constructor
  · rintro ⟨b, u, v, t, h⟩; rw [mulC] at h; have r := congrArg QuaternionAlgebra.re h;
    have s := congrArg QuaternionAlgebra.imI h; have t0 := congrArg QuaternionAlgebra.imJ h;
    have w := congrArg QuaternionAlgebra.imK h
    change a * b - 4 * x * u - 4 * y * v - 16 * z * t = 1 at r;
    change 2 * (a * u + b * x + 4 * y * t - 4 * z * v) = 0 at s;
    change 2 * (a * v + b * y + 4 * z * u - 4 * x * t) = 0 at t0;
    change 4 * (a * t + b * z + x * v - y * u) = 0 at w
    have hprod : nn a x y z * nn b u v t = 1 := by
      unfold nn
      linear_combination
        (a * b - 4 * x * u - 4 * y * v - 16 * z * t + 1) * r +
              (2 * (a * u + b * x + 4 * y * t - 4 * z * v)) * s +
            (2 * (a * v + b * y + 4 * z * u - 4 * x * t)) * t0 +
          (4 * (a * t + b * z + x * v - y * u)) * w
    have dv : nn a x y z ∣ 1 := ⟨nn b u v t, hprod.symm⟩;
    have le := Int.le_of_dvd (by
    decide : (0 : ℤ) < 1) dv
    have ne : nn a x y z ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; omega
    have non := realC a x y z; unfold nn at le ne non
    have xx : x = 0 := by nlinarith [sq_nonneg a, sq_nonneg y, sq_nonneg z]
    have yy : y = 0 := by nlinarith [sq_nonneg a, sq_nonneg x, sq_nonneg z]
    have zz : z = 0 := by nlinarith [sq_nonneg a, sq_nonneg x, sq_nonneg y]
    refine ⟨?_, xx, yy, zz⟩; rw [xx, yy, zz] at le ne; norm_num at le ne;
    have lim := abs_le.mp le; omega
  · rintro ⟨ha, rfl, rfl, rfl⟩; rcases ha with rfl | rfl
    · exact ⟨1, 0, 0, 0, by rfl⟩
    · exact ⟨-1, 0, 0, 0, by rfl⟩

private theorem solC (f : ℕ) (x y z : ℤ) :
    sol f x y z ↔
      4 * x.natAbs ^ 2 + 4 * y.natAbs ^ 2 + 16 * z.natAbs ^ 2 = f ^ 2 ∧
        Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 := by
  unfold sol; rw [squareC, satC];
  have h : nn 0 x y z = ((4 * x.natAbs ^ 2 + 4 * y.natAbs ^ 2 + 16 * z.natAbs ^ 2 : ℕ) : ℤ) :=
    by unfold nn; push_cast; simp [sq_abs]
  rw [h]; simp only [prim, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast];
  constructor <;> rintro ⟨e, hg⟩ <;> refine ⟨?_, hg⟩ <;> exact_mod_cast e

private theorem closedC (f a b c : ℕ) (eq : 4 * a ^ 2 + 4 * b ^ 2 + 16 * c ^ 2 = f ^ 2) :
    a ≤ f / 2 ∧ b ≤ f / 2 ∧ c = cand f a b := by
  have h : f ^ 2 - 4 * a ^ 2 - 4 * b ^ 2 = (4 * c) * (4 * c) := by
    have z : (4 * c) * (4 * c) = 16 * c ^ 2 := by ring
    omega
  refine ⟨?_, ?_, ?_⟩
  · have lt : 2 * a ≤ f := by nlinarith [Nat.zero_le (b ^ 2), Nat.zero_le (c ^ 2)]
    omega
  · have lt : 2 * b ≤ f := by nlinarith [Nat.zero_le (a ^ 2), Nat.zero_le (c ^ 2)]
    omega
  · unfold cand; rw [h, Nat.sqrt_eq]; omega

private theorem rule (f : ℕ) (x y z : ℤ) :
    sol f x y z ↔
      x.natAbs ≤ f / 2 ∧
        y.natAbs ≤ f / 2 ∧
          z.natAbs = cand f x.natAbs y.natAbs ∧ hit f x.natAbs y.natAbs = true := by
  rw [solC]; constructor
  · rintro ⟨q, hg⟩; have hc := closedC _ _ _ _ q; refine ⟨hc.1, hc.2.1, hc.2.2, ?_⟩;
    unfold hit; rw [← hc.2.2]; exact decide_eq_true ⟨q, hg⟩
  · rintro ⟨_, _, he, hitC⟩; unfold hit at hitC; dsimp only at hitC; rw [← he] at hitC;
    exact of_decide_eq_true hitC

private def vals : Array ℕ :=
  #[0, 4, 0, 2, 0, 16, 0, 0, 0, 16, 0, 8, 0, 32, 0, 0, 0, 48, 0, 8, 0, 48, 0, 0, 0, 48, 0, 16,
    0, 64, 0, 0, 0, 64, 0, 24, 0, 80, 0, 0, 0, 128, 0, 24, 0, 96, 0, 0, 0, 80, 0, 24, 0, 144,
    0, 0, 0, 112, 0, 32, 0, 128, 0, 0]

private def counted (n : ℕ) : Prop :=
  tally (n + 1) = vals[n]!

private theorem certC0 : ∀ t : Fin 2, counted (0 + t.val) := by unfold counted; decide +kernel

private theorem certC1 : ∀ t : Fin 2, counted (2 + t.val) := by unfold counted; decide +kernel

private theorem certC2 : ∀ t : Fin 2, counted (4 + t.val) := by unfold counted; decide +kernel

private theorem certC3 : ∀ t : Fin 2, counted (6 + t.val) := by unfold counted; decide +kernel

private theorem certC4 : ∀ t : Fin 2, counted (8 + t.val) := by unfold counted; decide +kernel

private theorem certC5 : ∀ t : Fin 2, counted (10 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC6 : ∀ t : Fin 2, counted (12 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC7 : ∀ t : Fin 2, counted (14 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC8 : ∀ t : Fin 2, counted (16 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC9 : ∀ t : Fin 2, counted (18 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC10 : ∀ t : Fin 2, counted (20 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC11 : ∀ t : Fin 2, counted (22 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC12 : ∀ t : Fin 2, counted (24 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC13 : ∀ t : Fin 2, counted (26 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC14 : ∀ t : Fin 2, counted (28 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC15 : ∀ t : Fin 2, counted (30 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC16 : ∀ t : Fin 2, counted (32 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC17 : ∀ t : Fin 2, counted (34 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC18 : ∀ t : Fin 2, counted (36 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC19 : ∀ t : Fin 2, counted (38 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC20 : ∀ t : Fin 2, counted (40 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC21 : ∀ t : Fin 2, counted (42 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC22 : ∀ t : Fin 2, counted (44 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC23 : ∀ t : Fin 2, counted (46 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC24 : ∀ t : Fin 2, counted (48 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC25 : ∀ t : Fin 2, counted (50 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC26 : ∀ t : Fin 2, counted (52 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC27 : ∀ t : Fin 2, counted (54 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC28 : ∀ t : Fin 2, counted (56 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC29 : ∀ t : Fin 2, counted (58 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC30 : ∀ t : Fin 2, counted (60 + t.val) := by
  unfold counted
  decide +kernel

private theorem certC31 : ∀ t : Fin 2, counted (62 + t.val) := by
  unfold counted
  decide +kernel

private theorem cert (n : ℕ) (hn : n ≤ 63) : counted n := by
  let b : Fin 32 := ⟨n / 2, by omega⟩; let t : Fin 2 := Fin.ofNat 2 n;
  have h : ∀ b : Fin 32, counted (2 * b.val + t.val) := by
    intro b; fin_cases b
    · exact certC0 t
    · exact certC1 t
    · exact certC2 t
    · exact certC3 t
    · exact certC4 t
    · exact certC5 t
    · exact certC6 t
    · exact certC7 t
    · exact certC8 t
    · exact certC9 t
    · exact certC10 t
    · exact certC11 t
    · exact certC12 t
    · exact certC13 t
    · exact certC14 t
    · exact certC15 t
    · exact certC16 t
    · exact certC17 t
    · exact certC18 t
    · exact certC19 t
    · exact certC20 t
    · exact certC21 t
    · exact certC22 t
    · exact certC23 t
    · exact certC24 t
    · exact certC25 t
    · exact certC26 t
    · exact certC27 t
    · exact certC28 t
    · exact certC29 t
    · exact certC30 t
    · exact certC31 t
  have e : 2 * b.val + t.val = n := by change 2 * (n / 2) + n % 2 = n; omega
  exact e ▸ h b

private theorem measure (i : Fin 64) : tally (i.val + 1) = vals[i.val]! :=
  cert i.val (by omega)

private theorem weightC (n : ℕ) : ({x : ℤ | x.natAbs = n}.ncard) = w n := by
  have eq : {x : ℤ | x.natAbs = n} = {(n : ℤ), -(n : ℤ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Int.natAbs_eq_iff]
  rw [eq]; by_cases h : n = 0
  · subst n; simp [w]
  · have ne : (n : ℤ) ≠ -(n : ℤ) := by omega
    simp [Set.ncard_pair ne, w, h]

private def emb (x y z : ℤ) : ℍ[ℚ] := ⟨0, 2 * x, 2 * y, 4 * z⟩

private def ordQ : Set ℍ[ℚ] := {q | ∃ a x y z : ℤ, q = ⟨a, 2 * x, 2 * y, 4 * z⟩}

private def opt (f : ℕ) (α : ℍ[ℚ]) : Prop :=
  α ∈ ordQ ∧ α * α = -((f : ℍ[ℚ]) ^ 2) ∧
    ∀ r s : ℚ, (r : ℍ[ℚ]) + s • α ∈ ordQ → (∃ m : ℤ, r = m) ∧ ∃ n : ℤ, s = n

-- Optimality of `emb x y z` amounts to the divisibility condition `sat`.
private theorem optSat (x y z : ℤ) :
    (∀ r s : ℚ, (r : ℍ[ℚ]) + s • emb x y z ∈ ordQ → (∃ m : ℤ, r = m) ∧ ∃ n : ℤ, s = n) ↔
      sat x y z := by
  constructor
  · intro H d m hd ⟨kx, hx⟩ ⟨ky, hy⟩ ⟨kz, hz⟩
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have mem : ((0 : ℚ) : ℍ[ℚ]) + ((m : ℚ) / d) • emb x y z ∈ ordQ := by
      refine ⟨0, kx, ky, kz, ?_⟩
      have ex : (m : ℚ) * x = d * kx := by exact_mod_cast hx
      have ey : (m : ℚ) * y = d * ky := by exact_mod_cast hy
      have ez : (m : ℚ) * z = d * kz := by exact_mod_cast hz
      apply Quaternion.ext <;> simp [emb]
      · field_simp; linear_combination ex
      · field_simp; linear_combination ey
      · field_simp; linear_combination ez
    obtain ⟨n, hn⟩ := (H _ _ mem).2
    refine ⟨n, ?_⟩
    have : (m : ℚ) = d * n := by rw [← hn]; field_simp
    exact_mod_cast this
  · intro S r s ⟨a, X, Y, Z, h⟩
    have hr := congrArg QuaternionAlgebra.re h
    have hI := congrArg QuaternionAlgebra.imI h
    have hJ := congrArg QuaternionAlgebra.imJ h
    have hK := congrArg QuaternionAlgebra.imK h
    simp only [emb, QuaternionAlgebra.smul_mk, smul_eq_mul, mul_zero, QuaternionAlgebra.re_add,
      Quaternion.re_ratCast, Rat.cast_eq_id, id_eq, add_zero, QuaternionAlgebra.imI_add,
      Quaternion.imI_ratCast, zero_add, QuaternionAlgebra.imJ_add, Quaternion.imJ_ratCast,
      QuaternionAlgebra.imK_add, Quaternion.imK_ratCast] at hr hI hJ hK
    refine ⟨⟨a, hr⟩, ?_⟩
    have ex : (s.num : ℚ) * x = s.den * X := by
      rw [← Rat.num_div_den s] at hI; field_simp at hI; linarith
    have ey : (s.num : ℚ) * y = s.den * Y := by
      rw [← Rat.num_div_den s] at hJ; field_simp at hJ; linarith
    have ez : (s.num : ℚ) * z = s.den * Z := by
      rw [← Rat.num_div_den s] at hK; field_simp at hK; linarith
    have dv := S s.den s.num s.den_pos ⟨X, by exact_mod_cast ex⟩ ⟨Y, by exact_mod_cast ey⟩
      ⟨Z, by exact_mod_cast ez⟩
    have one : s.den = 1 := by
      have cop := s.reduced
      have : s.den ∣ s.num.natAbs := by
        rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs]; exact (dvd_abs _ _).mpr dv
      exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm cop) this
    exact ⟨s.num, by rw [← Rat.num_div_den s, one]; simp⟩

private theorem optC (f : ℕ) (hf : 0 < f) (α : ℍ[ℚ]) :
    opt f α ↔ ∃ x y z : ℤ, α = emb x y z ∧
      4 * x ^ 2 + 4 * y ^ 2 + 16 * z ^ 2 = (f : ℤ) ^ 2 ∧ sat x y z := by
  constructor
  · rintro ⟨⟨a, x, y, z, rfl⟩, sq, H⟩
    have hr := congrArg QuaternionAlgebra.re sq
    have hI := congrArg QuaternionAlgebra.imI sq
    have hJ := congrArg QuaternionAlgebra.imJ sq
    have hK := congrArg QuaternionAlgebra.imK sq
    simp only [QuaternionAlgebra.mk_mul_mk, neg_mul, one_mul, mul_neg, mul_one, neg_zero,
      zero_mul, add_zero, neg_neg, sub_neg_eq_add, pow_two, QuaternionAlgebra.re_neg,
      Quaternion.re_mul, QuaternionAlgebra.re_natCast, QuaternionAlgebra.imI_natCast, mul_zero,
      sub_zero, QuaternionAlgebra.imJ_natCast, QuaternionAlgebra.imK_natCast,
      QuaternionAlgebra.imI_neg, Quaternion.imI_mul, sub_self, QuaternionAlgebra.imJ_neg,
      Quaternion.imJ_mul, QuaternionAlgebra.imK_neg, Quaternion.imK_mul] at hr hI hJ hK
    have fpos : (0 : ℚ) < f := by exact_mod_cast hf
    have a0 : (a : ℚ) = 0 := by
      by_contra ha
      have x0 : (x : ℚ) = 0 := by
        have : (a : ℚ) * (4 * x) = 0 := by linear_combination hI
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h ha
        · linarith
      have y0 : (y : ℚ) = 0 := by
        have : (a : ℚ) * (4 * y) = 0 := by linear_combination hJ
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h ha
        · linarith
      have z0 : (z : ℚ) = 0 := by
        have : (a : ℚ) * (8 * z) = 0 := by linear_combination hK
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h ha
        · linarith
      rw [x0, y0, z0] at hr
      nlinarith [mul_pos fpos fpos, mul_self_nonneg (a : ℚ)]
    have a0' : a = 0 := by exact_mod_cast a0
    subst a0'
    have e : ((4 * x ^ 2 + 4 * y ^ 2 + 16 * z ^ 2 : ℤ) : ℚ) = ((f : ℤ) ^ 2 : ℤ) := by
      push_cast; linear_combination -hr
    have eα : (⟨((0 : ℤ) : ℚ), 2 * x, 2 * y, 4 * z⟩ : ℍ[ℚ]) = emb x y z := by
      apply Quaternion.ext <;> simp [emb]
    rw [eα] at H
    exact ⟨x, y, z, eα, by exact_mod_cast e, (optSat x y z).mp H⟩
  · rintro ⟨x, y, z, rfl, e, s⟩
    refine ⟨⟨0, x, y, z, by apply Quaternion.ext <;> simp [emb]⟩, ?_, (optSat x y z).mpr s⟩
    have eQ : (4 * x ^ 2 + 4 * y ^ 2 + 16 * z ^ 2 : ℚ) = (f : ℚ) ^ 2 := by exact_mod_cast e
    apply Quaternion.ext <;>
      simp only [emb, pow_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
        QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg, QuaternionAlgebra.re_natCast,
        QuaternionAlgebra.imI_natCast, QuaternionAlgebra.imJ_natCast,
        QuaternionAlgebra.imK_natCast] <;>
      first
      | ring1
      | linear_combination -eQ

private def fib (n : ℕ) : Finset ℤ := {(n : ℤ), -(n : ℤ)}

private theorem mem_fib (n : ℕ) (x : ℤ) : x ∈ fib n ↔ x.natAbs = n := by
  simp [fib, Int.natAbs_eq_iff]

private theorem card_fib (n : ℕ) : (fib n).card = w n := by
  by_cases h : n = 0
  · subst h; simp [fib, w]
  · have ne : (n : ℤ) ≠ -(n : ℤ) := by omega
    simp [fib, w, h, Finset.card_pair ne]

private def cells (f : ℕ) : Finset (ℕ × ℕ) :=
  (range (f / 2 + 1) ×ˢ range (f / 2 + 1)).filter (fun ab ↦ hit f ab.1 ab.2)

private def sols (f : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (cells f).biUnion (fun ab ↦ fib ab.1 ×ˢ fib ab.2 ×ˢ fib (cand f ab.1 ab.2))

private theorem mem_sols (f : ℕ) (x y z : ℤ) : (x, y, z) ∈ sols f ↔ sol f x y z := by
  rw [rule]; simp only [sols, cells, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, mem_fib, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hh⟩, hx, hy, hz⟩; subst hx hy
    exact ⟨by omega, by omega, hz, hh⟩
  · rintro ⟨hx, hy, hz, hh⟩
    exact ⟨x.natAbs, y.natAbs, ⟨⟨by omega, by omega⟩, hh⟩, rfl, rfl, hz⟩

private theorem list_sum_range (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  rw [Finset.sum_range, ← List.sum_ofFn]; congr 1
  apply List.ext_get <;> simp

private theorem card_sols (f : ℕ) : (sols f).card = tally f := by
  rw [sols, Finset.card_biUnion]
  · simp only [Finset.card_product, card_fib]
    rw [cells, Finset.sum_filter, Finset.sum_product, tally, list_sum_range]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    rw [list_sum_range]
    refine Finset.sum_congr rfl (fun b _ ↦ ?_)
    simp only [mul_assoc]
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ ne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨x, y, z⟩ h1 h2
    simp only [Finset.mem_product, mem_fib] at h1 h2
    exact ne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.1.symm.trans h2.2.1))

private theorem countC (f : ℕ) (hf : 0 < f) : {α : ℍ[ℚ] | opt f α}.encard = tally f := by
  have e : {α : ℍ[ℚ] | opt f α} =
      (fun p : ℤ × ℤ × ℤ ↦ emb p.1 p.2.1 p.2.2) '' (sols f : Set (ℤ × ℤ × ℤ)) := by
    ext α; simp only [Set.mem_ofPred_eq, optC f hf, Set.mem_image, Finset.mem_coe, Prod.exists]
    constructor
    · rintro ⟨x, y, z, rfl, h⟩
      refine ⟨x, y, z, (mem_sols f x y z).mpr ?_, rfl⟩
      unfold sol; rw [squareC]; unfold nn; simpa using h
    · rintro ⟨x, y, z, h, rfl⟩
      rw [mem_sols] at h; unfold sol at h; rw [squareC] at h; unfold nn at h
      exact ⟨x, y, z, rfl, by simpa using h⟩
  have inj : Function.Injective (fun p : ℤ × ℤ × ℤ ↦ emb p.1 p.2.1 p.2.2) := by
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
    have hI := congrArg QuaternionAlgebra.imI h
    have hJ := congrArg QuaternionAlgebra.imJ h
    have hK := congrArg QuaternionAlgebra.imK h
    simp only [emb, mul_eq_mul_left_iff, Int.cast_inj, OfNat.ofNat_ne_zero, or_false] at hI hJ hK
    simp [hI, hJ, hK]
  rw [e, inj.encard_image, Set.encard_coe_eq_coe_finsetCard, card_sols]

-- Why the coordinate test describes optimality: an element of $\mathbb Q+\mathbb Q\alpha$ lies
-- in $O$ precisely when its real coefficient is integral and its coefficient $m/d$ of $\alpha$
-- satisfies $d\mid mx,my,mz$; primitivity then forces $d\mid m$ (see `optSat`).

/-- **Classify primitive Gaussian generators in the Hamilton order of reduced discriminant
sixty-four**

In Hamilton's quaternion algebra take $O=\mathbb Z+2\mathbb Zi+2\mathbb Zj+4\mathbb Zij$, the
quaternions $a+2xi+2yj+4zij$ with $a,x,y,z\in\mathbb Z$. Among integral quaternions, $O$
contains $1$ and is closed under subtraction and multiplication. The matrix
$(2\operatorname{re}(e_re_s))_{r,s}$ of the basis $e=(1,2i,2j,4ij)$ has determinant $-4096$, so
the reduced discriminant is $64$. An element $a+2xi+2yj+4zij$ of $O$ has a right inverse in
$O$ exactly when $x=y=z=0$ and $a=\pm1$.

For a natural number $f$, call $\alpha$ in the rational quaternions an optimal Gaussian
generator of conductor $f$ when $\alpha\in O$, $\alpha^2=-f^2$, and every $r+s\alpha$ with
$r,s\in\mathbb Q$ that lies in $O$ has $r,s\in\mathbb Z$. For $f>0$, $\alpha$ is such a
generator exactly when $\alpha=2xi+2yj+4zij$ with $x,y,z\in\mathbb Z$,
$4x^2+4y^2+16z^2=f^2$ and $\gcd(x,y,z)=1$.

For $1\le f\le 64$, the number of optimal Gaussian generators of conductor $f$ is positive
exactly when $f$ is even and not divisible by eight, it is at most $144$, and it equals $144$
only at $f=54$. The counts for $f=1,\ldots,64$ add up to $1246$; at odd $f$ they are $0$, and
at even $f$ in increasing order they are
$4,2,16,0,16,8,32,0,48,8,48,0,48,16,64,0,64,24,80,0,128,24,96,0,80,24,144,0,112,32,128,0$.

Source: John Voight, [*Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf#page=787)
author edition v1.0.7u (5 August 2026), the order and discriminant computation is posed as an
exercise in §41, Exercise 41.9(a), p. 767; §30.3 for optimal embeddings. The unit group,
primitiveness criterion and bounded conductor counts are further computations, not claims made
by the exercise. -/
public theorem
  primitive_gaussian_generators_in_the_hamilton_order_of_reduced_discriminant_sixty_four :
    let quat (a x y z : ℤ) : Quaternion ℤ := ⟨a, 2 * x, 2 * y, 4 * z⟩
    let inside (q : Quaternion ℤ) : Prop := ∃ a x y z : ℤ, q = quat a x y z
    let basis (i : Fin 4) : Quaternion ℤ :=
      ![quat 1 0 0 0, quat 0 1 0 0, quat 0 0 1 0, quat 0 0 0 1] i
    let gram : Matrix (Fin 4) (Fin 4) ℤ := fun i j ↦ 2 * (basis i * basis j).re
    let O : Set ℍ[ℚ] := {q | ∃ a x y z : ℤ, q = ⟨a, 2 * x, 2 * y, 4 * z⟩}
    let IsOptimalGenerator (f : ℕ) (α : ℍ[ℚ]) : Prop :=
      α ∈ O ∧ α * α = -((f : ℍ[ℚ]) ^ 2) ∧
        ∀ r s : ℚ, (r : ℍ[ℚ]) + s • α ∈ O → (∃ m : ℤ, r = m) ∧ ∃ n : ℤ, s = n
    let count (f : ℕ) : ℕ∞ := {α : ℍ[ℚ] | IsOptimalGenerator f α}.encard
    inside 1 ∧
      (∀ a b : Quaternion ℤ, inside a → inside b → inside (a - b) ∧ inside (a * b)) ∧
        gram.det = -4096 ∧
          (∀ a x y z : ℤ,
              (∃ b u v t : ℤ, quat a x y z * quat b u v t = 1) ↔
                (a = 1 ∨ a = -1) ∧ x = 0 ∧ y = 0 ∧ z = 0) ∧
            (∀ f : ℕ, 0 < f → ∀ α : ℍ[ℚ], IsOptimalGenerator f α ↔
              ∃ x y z : ℤ, α = ⟨0, 2 * x, 2 * y, 4 * z⟩ ∧
                4 * x ^ 2 + 4 * y ^ 2 + 16 * z ^ 2 = (f : ℤ) ^ 2 ∧
                  Int.gcd (Int.gcd x y : ℤ) z = 1) ∧
              (∑ i : Fin 64, count (i.val + 1)) = 1246 ∧
                ∀ i : Fin 64,
                  count (i.val + 1) =
                      ((![0, 4, 0, 2, 0, 16, 0, 0, 0, 16, 0, 8, 0, 32, 0, 0, 0, 48, 0, 8, 0,
                48, 0, 0, 0, 48, 0, 16, 0, 64, 0, 0, 0, 64, 0, 24, 0, 80, 0, 0,
                0, 128, 0, 24, 0, 96, 0, 0, 0, 80, 0, 24, 0, 144, 0, 0, 0, 112,
                0, 32, 0, 128, 0, 0] : Fin 64 → ℕ) i : ℕ∞) ∧
                    (0 < count (i.val + 1) ↔ 2 ∣ i.val + 1 ∧ ¬8 ∣ i.val + 1) ∧
                      count (i.val + 1) ≤ 144 ∧ (count (i.val + 1) = 144 ↔ i.val + 1 = 54) := by
  intro quat inside basis gram O IsOptimalGenerator count
  have hc : ∀ i : Fin 64, count (i.val + 1) = (vals[i.val]! : ℕ∞) := fun i ↦ by
    change {α : ℍ[ℚ] | opt (i.val + 1) α}.encard = _
    rw [countC _ (Nat.succ_pos _), measure i]
  refine ⟨⟨1, 0, 0, 0, by rfl⟩, ?_, ?_, unitsC, ?_, ?_, ?_⟩
  · rintro _ _ ⟨a, x, y, z, rfl⟩ ⟨b, u, v, t, rfl⟩; constructor
    · refine ⟨a - b, x - u, y - v, z - t, ?_⟩;
      apply Quaternion.ext <;> dsimp [MetaMathlibExt.quat] <;> ring
    · exact ⟨_, _, _, _, mulC a x y z b u v t⟩
  · change MetaMathlibExt.gram.det = -4096; decide +kernel
  · intro f hf α
    change opt f α ↔ _
    rw [optC f hf]
    exact exists_congr fun x ↦ exists_congr fun y ↦ exists_congr fun z ↦
      and_congr Iff.rfl (and_congr Iff.rfl (satC x y z))
  · have total : ∑ i : Fin 64, vals[i.val]! = 1246 := by decide +kernel
    rw [Finset.sum_congr rfl (fun i _ ↦ hc i), ← Nat.cast_sum, total]; rfl
  · intro i
    obtain ⟨h1, h2, h3, h4⟩ :=
      (by decide +kernel :
          ∀ i : Fin 64,
            vals[i.val]! =
                (![0, 4, 0, 2, 0, 16, 0, 0, 0, 16, 0, 8, 0, 32, 0, 0, 0, 48, 0, 8, 0,
                48, 0, 0, 0, 48, 0, 16, 0, 64, 0, 0, 0, 64, 0, 24, 0, 80, 0, 0,
                0, 128, 0, 24, 0, 96, 0, 0, 0, 80, 0, 24, 0, 144, 0, 0, 0, 112,
                0, 32, 0, 128, 0, 0] : Fin 64 → ℕ) i ∧
              (0 < vals[i.val]! ↔ 2 ∣ i.val + 1 ∧ ¬8 ∣ i.val + 1) ∧
                vals[i.val]! ≤ 144 ∧ (vals[i.val]! = 144 ↔ i.val + 1 = 54))
        i
    rw [hc i]
    refine ⟨by rw [h1], by rw [Nat.cast_pos]; exact h2, by exact_mod_cast h3, ?_⟩
    rw [← h4]; exact_mod_cast Iff.rfl

end MetaMathlibExt
