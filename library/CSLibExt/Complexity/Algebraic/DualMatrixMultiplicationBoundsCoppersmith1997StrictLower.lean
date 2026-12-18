/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBounds
public import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsRectangularOperationRankBridge
public import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsRectangularNaiveUpper
import all CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsRectangularOperationRankBridge
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Bertrand

/-!
# Coppersmith's 1997 bound on the dual exponent

`coppersmith1997StrictLower` proves that the circuit dual exponent is strictly
greater than $0.29462$ over every field.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.DualMatrixMultiplicationBoundsWanted

open Cslib.Complexity.Algebraic MatrixMultiplicationExponent Polynomial Filter
open scoped BigOperators

universe u

/-! ## The Coppersmith–Winograd tensor -/

-- The coordinates of degrees zero and two each have one label. The degree-one
-- coordinates have q labels.
private abbrev CWIndex (q : ℕ) := Option (Option (Fin q))

private def cwCoefficient {F : Type u} [Field F] {q : ℕ} :
    CWIndex q → CWIndex q → CWIndex q → F
  | none, some (some i), some (some j)
  | some (some i), none, some (some j)
  | some (some i), some (some j), none => if i = j then 1 else 0
  | none, none, some none
  | none, some none, none
  | some none, none, none => 1
  | _, _, _ => 0

private noncomputable def cwFirst {F : Type u} [Field F] {q : ℕ} (i : Fin q) :
    CWIndex q → Polynomial F
  | none => 1
  | some none => 0
  | some (some j) => if i = j then X else 0

private noncomputable def cwSecond {F : Type u} [Field F] {q : ℕ} : CWIndex q → Polynomial F
  | none => 1
  | some none => 0
  | some (some _) => X ^ 2

private noncomputable def cwThird {F : Type u} [Field F] {q : ℕ} : CWIndex q → Polynomial F
  | none => 1
  | some none => X ^ 3
  | some (some _) => 0

private noncomputable def cwApproximation {F : Type u} [Field F] {q : ℕ}
    (a b c : CWIndex q) : Polynomial F :=
  (∑ i : Fin q, X * cwFirst i a * cwFirst i b * cwFirst i c) -
    cwSecond a * cwSecond b * cwSecond c +
    ((1 : Polynomial F) - C (q : F) * X) * cwThird a * cwThird b * cwThird c

private theorem cwApproximation_rank {F : Type u} [Field F] (q : ℕ) :
    HasTrilinearRankAtMost (cwApproximation (F := F) (q := q)) (q + 2) := by
  let first (i : Fin q) : RankOneTrilinearTerm (Polynomial F) (CWIndex q) (CWIndex q) (CWIndex q) :=
    ⟨fun a => X * cwFirst i a, cwFirst i, cwFirst i⟩
  let second : RankOneTrilinearTerm (Polynomial F) (CWIndex q) (CWIndex q) (CWIndex q) :=
    ⟨fun a => -cwSecond a, cwSecond, cwSecond⟩
  let third : RankOneTrilinearTerm (Polynomial F) (CWIndex q) (CWIndex q) (CWIndex q) :=
    ⟨fun a => (1 - C (q : F) * X) * cwThird a, cwThird, cwThird⟩
  refine ⟨List.ofFn first ++ [second, third], by simp, fun a b c => ?_⟩
  simp [cwApproximation, List.sum_ofFn, RankOneTrilinearTerm.eval, first, second, third,
    sub_eq_add_neg, add_assoc]

private theorem cwApproximation_coeff {F : Type u} [Field F] {q : ℕ}
    (a b c : CWIndex q) (d : ℕ) (hd : d ≤ 3) :
    (cwApproximation (F := F) a b c).coeff d =
      if d = 3 then cwCoefficient a b c else 0 := by
  interval_cases d <;>
  rcases a with _ | (_ | i) <;> rcases b with _ | (_ | j) <;> rcases c with _ | (_ | k) <;>
    simp only [cwApproximation, cwFirst, cwSecond, cwThird, cwCoefficient, mul_zero, zero_mul,
      mul_one, one_mul, Finset.sum_const_zero, sub_zero, add_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← C_eq_natCast,
      coeff_zero, ite_self]
  all_goals
    try (first
      | rw [Finset.sum_eq_single i]
      | rw [Finset.sum_eq_single j]
      | rw [Finset.sum_eq_single k])
  all_goals try (solve | intro l _ hl; simp_all)
  all_goals try (solve | simp)
  all_goals try (split_ifs <;> simp_all)
  all_goals ring_nf
  all_goals
    try (solve | simp [coeff_X_pow, coeff_mul, coeff_X, Finset.Nat.antidiagonal_eq_map,
      Finset.sum_range_succ])
  all_goals
    simp only [map_natCast, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
      Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, coeff_natCast_mul,
      coeff_X_pow, OfNat.one_ne_ofNat, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, ↓reduceIte,
      mul_zero, neg_zero, add_zero, zero_add]

private theorem rank_iff_indexed {R A B C : Type*} [Semiring R]
    {T : A → B → C → R} {r : ℕ} :
    HasTrilinearRankAtMost T r ↔
      ∃ (s : ℕ), s ≤ r ∧ ∃ terms : Fin s → RankOneTrilinearTerm R A B C,
        ∀ a b c, T a b c = ∑ i, (terms i).eval a b c := by
  constructor
  · rintro ⟨terms, hsize, ht⟩
    refine ⟨terms.length, hsize, terms.get, fun a b c => ?_⟩
    rw [ht]
    conv_lhs => rw [← List.ofFn_get terms]
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  · rintro ⟨s, hs, terms, ht⟩
    refine ⟨List.ofFn terms, by simpa using hs, fun a b c => ?_⟩
    simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using ht a b c

private theorem rank_of_sum {R A B C I : Type*} [Semiring R] [Fintype I]
    (u : I → A → R) (v : I → B → R) (w : I → C → R) :
    HasTrilinearRankAtMost (fun a b c => ∑ i, u i a * v i b * w i c) (Fintype.card I) := by
  let e := Fintype.equivFin I
  refine rank_iff_indexed.mpr ⟨_, le_rfl, (fun i => ⟨u (e.symm i), v (e.symm i), w (e.symm i)⟩),
    fun a b c => ?_⟩
  exact (Equiv.sum_comp e.symm fun i => u i a * v i b * w i c).symm

private theorem rank_pullback {R A B C X Y Z : Type*} [Semiring R]
    {T : A → B → C → R} {r : ℕ} (h : HasTrilinearRankAtMost T r)
    (f : X → A) (g : Y → B) (k : Z → C) :
    HasTrilinearRankAtMost (fun a b c => T (f a) (g b) (k c)) r := by
  obtain ⟨s, hs, terms, ht⟩ := rank_iff_indexed.mp h
  refine rank_iff_indexed.mpr ⟨s, hs, (fun i =>
    ⟨(terms i).left ∘ f, (terms i).middle ∘ g, (terms i).right ∘ k⟩), fun a b c =>
      ht (f a) (g b) (k c)⟩

private theorem rank_tensorProduct {R A B C X Y Z : Type*} [CommSemiring R]
    {T : A → B → C → R} {U : X → Y → Z → R} {r s : ℕ}
    (hT : HasTrilinearRankAtMost T r) (hU : HasTrilinearRankAtMost U s) :
    HasTrilinearRankAtMost (fun (a : A × X) (b : B × Y) (c : C × Z) =>
      T a.1 b.1 c.1 * U a.2 b.2 c.2) (r * s) := by
  obtain ⟨r', hr, t, ht⟩ := rank_iff_indexed.mp hT
  obtain ⟨s', hs, u, hu⟩ := rank_iff_indexed.mp hU
  have hd : Fintype.card (Fin r' × Fin s') ≤ r * s := by
    simpa using Nat.mul_le_mul hr hs
  refine (rank_of_sum
    (fun (i : Fin r' × Fin s') (a : A × X) => (t i.1).left a.1 * (u i.2).left a.2)
    (fun (i : Fin r' × Fin s') (b : B × Y) => (t i.1).middle b.1 * (u i.2).middle b.2)
    (fun (i : Fin r' × Fin s') (c : C × Z) => (t i.1).right c.1 * (u i.2).right c.2)).mono hd
    |> fun h => ?_
  convert h using 1
  funext a b c
  rw [ht, hu, Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum, RankOneTrilinearTerm.eval]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

private theorem rank_coefficient {F A B C : Type*} [Field F]
    {T : A → B → C → Polynomial F} {r : ℕ} (h : HasTrilinearRankAtMost T r) (d : ℕ) :
    HasTrilinearRankAtMost (fun a b c => (T a b c).coeff d) (r * ((d + 1) * (d + 1))) := by
  classical
  obtain ⟨s, hs, terms, ht⟩ := rank_iff_indexed.mp h
  let J := Σ ij : (Finset.antidiagonal d), ↥(Finset.antidiagonal ij.val.1)
  have hJ : Fintype.card J ≤ (d + 1) * (d + 1) := by
    rw [Fintype.card_sigma]
    calc
      (∑ ij : ↥(Finset.antidiagonal d), Fintype.card ↥(Finset.antidiagonal ij.val.1)) ≤
          (∑ _ : ↥(Finset.antidiagonal d), (d + 1)) := by
        apply Finset.sum_le_sum
        intro ij _
        have h := Finset.mem_antidiagonal.mp ij.property
        simp only [Fintype.card_coe, Finset.Nat.card_antidiagonal]
        omega
      _ = _ := by simp [Finset.Nat.card_antidiagonal]
  have hsize : Fintype.card (Fin s × J) ≤ r * ((d + 1) * (d + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul hs hJ
  have hr := (rank_of_sum
    (fun (i : Fin s × J) a => ((terms i.1).left a).coeff i.2.2.val.1)
    (fun (i : Fin s × J) b => ((terms i.1).middle b).coeff i.2.2.val.2)
    (fun (i : Fin s × J) c => ((terms i.1).right c).coeff i.2.1.val.2)).mono hsize
  convert hr using 1
  funext a b c
  rw [ht, finsetSum_coeff, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [RankOneTrilinearTerm.eval, coeff_mul, Finset.sum_mul, J, Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort (s := Finset.antidiagonal d)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (Finset.sum_coe_sort (s := Finset.antidiagonal j.val.1) (f := fun k =>
    ((terms i).left a).coeff k.1 * ((terms i).middle b).coeff k.2 *
      ((terms i).right c).coeff j.val.2)).symm

-- The order is shared by every coefficient. Higher terms may depend on the indices.
private def HasDegeneration {F A B C : Type*} [Field F]
    (T : A → B → C → F) (r : ℕ) : Prop :=
  ∃ (d : ℕ) (S : A → B → C → Polynomial F), HasTrilinearRankAtMost S r ∧
    ∀ a b c, ∃ E : Polynomial F, S a b c = X ^ d * (Polynomial.C (T a b c) + X * E)

private theorem cw_degeneration (F : Type u) [Field F] (q : ℕ) :
    HasDegeneration (cwCoefficient (F := F) (q := q)) (q + 2) := by
  refine ⟨3, cwApproximation, cwApproximation_rank q, fun a b c => ?_⟩
  have hd : X ^ 3 ∣ cwApproximation (F := F) a b c := by
    refine X_pow_dvd_iff.mpr fun d hd => ?_
    rw [cwApproximation_coeff a b c d hd.le, ite_eq_right hd.ne]
  obtain ⟨p, hp⟩ := hd
  have hc : p.coeff 0 = (cwCoefficient a b c : F) := by
    have h := cwApproximation_coeff (F := F) a b c 3 le_rfl
    simpa [hp, coeff_X_pow_mul'] using h
  obtain ⟨E, he⟩ : X ∣ p - Polynomial.C (cwCoefficient a b c) := by
    apply X_dvd_iff.mpr
    simp [hc]
  refine ⟨E, ?_⟩
  rw [hp, ← he]
  congr 1
  ring

private theorem degeneration_tensorProduct {F A B C X Y Z : Type*} [Field F]
    {T : A → B → C → F} {U : X → Y → Z → F} {r s : ℕ}
    (hT : HasDegeneration T r) (hU : HasDegeneration U s) :
    HasDegeneration (fun (a : A × X) (b : B × Y) (c : C × Z) =>
      T a.1 b.1 c.1 * U a.2 b.2 c.2) (r * s) := by
  obtain ⟨d, S, hs, hS⟩ := hT
  obtain ⟨e, V, hv, hV⟩ := hU
  refine ⟨d + e, _, rank_tensorProduct hs hv, fun a b c => ?_⟩
  obtain ⟨P, hp⟩ := hS a.1 b.1 c.1
  obtain ⟨Q, hq⟩ := hV a.2 b.2 c.2
  refine ⟨Polynomial.C (T a.1 b.1 c.1) * Q + Polynomial.C (U a.2 b.2 c.2) * P +
    Polynomial.X * P * Q, ?_⟩
  dsimp
  rw [hp, hq, pow_add, map_mul]
  ring

private theorem degeneration_pullback {F A B C X Y Z : Type*} [Field F]
    {T : A → B → C → F} {r : ℕ} (h : HasDegeneration T r)
    (f : X → A) (g : Y → B) (k : Z → C) :
    HasDegeneration (fun a b c => T (f a) (g b) (k c)) r := by
  obtain ⟨d, S, hs, hS⟩ := h
  exact ⟨d, _, rank_pullback hs f g k, fun a b c => hS (f a) (g b) (k c)⟩

/-! ## Numerical parameters -/

-- The outer dimensions are 6^204 * 7^385 and the inner dimension is 6^66 * 7^108.
private theorem aspect_certificate :
    ((6 : ℝ) ^ 204 * 7 ^ 385) ^ ((294621 : ℝ) / 1000000) <
      (6 : ℝ) ^ 66 * 7 ^ 108 := by
  have hpow : (7 : ℝ) ^ 58 < 6 ^ 63 := by norm_num
  have hl := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  have h₆ := Real.log_pos (by norm_num : (1 : ℝ) < 6)
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_ofNat]
  linarith

-- The products of multiplicities to their own powers compare the two marginal entropies.
set_option exponentiation.threshold 1000 in
set_option maxRecDepth 4096 in
private theorem marginal_certificate :
    (273 : ℝ) ^ 273 * 270 ^ 270 * 496 ^ 496 * 493 ^ 493 <
      68 ^ 136 * 408 ^ 408 * 110 ^ 220 * 770 ^ 770 := by
  have h : (273 : ℕ) ^ 273 * 270 ^ 270 * 496 ^ 496 * 493 ^ 493 <
      68 ^ 136 * 408 ^ 408 * 110 ^ 220 * 770 ^ 770 := by decide
  exact_mod_cast h

/-! ## Trilinear degenerations and direct sums -/

private theorem rank_map_scale {R S A B C : Type*} [CommSemiring R] [CommSemiring S]
    {T : A → B → C → R} {r : ℕ} (h : HasTrilinearRankAtMost T r) (f : R →+* S)
    (x : A → S) (y : B → S) (z : C → S) :
    HasTrilinearRankAtMost (fun a b c => (x a * y b * z c) * f (T a b c)) r := by
  obtain ⟨s, hs, terms, ht⟩ := rank_iff_indexed.mp h
  refine rank_iff_indexed.mpr ⟨s, hs, (fun i => ⟨fun a => x a * f ((terms i).left a),
    fun b => y b * f ((terms i).middle b), fun c => z c * f ((terms i).right c)⟩),
    fun a b c => ?_⟩
  rw [ht, map_sum, Finset.mul_sum]
  simp only [RankOneTrilinearTerm.eval, map_mul]
  exact Finset.sum_congr rfl fun i _ => by ac_rfl

-- Stretch the parameter before applying coordinate weights so error terms with zero leading
-- coefficient cannot appear below the new leading degree.
private theorem degeneration_weight {F A B C : Type*} [Field F]
    {T : A → B → C → F} {r : ℕ} (h : HasDegeneration T r) (w : ℕ)
    (x : A → ℕ) (y : B → ℕ) (z : C → ℕ)
    (hw : ∀ a b c, T a b c ≠ 0 → w ≤ x a + y b + z c) :
    HasDegeneration (fun a b c => if x a + y b + z c = w then T a b c else 0) r := by
  obtain ⟨d, S, hs, hS⟩ := h
  let f := (expand F (w + 1)).toRingHom
  refine ⟨(w + 1) * d + w, _,
    rank_map_scale hs f (fun a => X ^ x a) (fun b => X ^ y b) (fun c => X ^ z c),
    fun a b c => ?_⟩
  obtain ⟨E, he⟩ := hS a b c
  let k := x a + y b + z c
  change ∃ E' : Polynomial F, X ^ x a * X ^ y b * X ^ z c * f (S a b c) =
    X ^ ((w + 1) * d + w) * (Polynomial.C (if k = w then T a b c else 0) + X * E')
  have hp (e : ℕ) : (X : Polynomial F) ^ (e + (w + 1) * d + (w + 1)) =
      X ^ ((w + 1) * d + w) * X * X ^ e := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  have hscaled : X ^ x a * X ^ y b * X ^ z c * f (S a b c) =
      X ^ (k + (w + 1) * d) * Polynomial.C (T a b c) +
        X ^ ((w + 1) * d + w) * (X * (X ^ k * f E)) := by
    rw [he, ← pow_add, ← pow_add, map_mul, map_pow, map_add, map_mul]
    have hx : f X = (X : Polynomial F) ^ (w + 1) := expand_X _
    have hc : f (Polynomial.C (T a b c)) = Polynomial.C (T a b c) := expand_C _ _
    rw [hx, hc, ← pow_mul]
    change X ^ k * (X ^ ((w + 1) * d) *
      (Polynomial.C (T a b c) + X ^ (w + 1) * f E)) = _
    rw [← mul_assoc, ← pow_add, mul_add, ← mul_assoc, ← pow_add, hp]
    ring
  rw [hscaled]
  by_cases hk : k = w
  · refine ⟨X ^ k * f E, ?_⟩
    rw [ite_eq_left hk, hk, add_comm w ((w + 1) * d), mul_add]
  · simp only [ite_eq_right hk, map_zero, zero_add]
    by_cases hz : T a b c = 0
    · exact ⟨X ^ k * f E, by simp [hz]⟩
    · have hkw : w < k := lt_of_le_of_ne (hw a b c hz) (Ne.symm hk)
      refine ⟨X ^ (k - (w + 1)) * Polynomial.C (T a b c) + X ^ k * f E, ?_⟩
      have hk' : k + (w + 1) * d = ((w + 1) * d + w) + 1 + (k - (w + 1)) := by omega
      rw [hk', pow_add, pow_succ]
      ring

private theorem rank_one_constant {R A B C : Type*} [Semiring R] :
    HasTrilinearRankAtMost (fun (_ : A) (_ : B) (_ : C) => (1 : R)) 1 := by
  refine ⟨[⟨fun _ => 1, fun _ => 1, fun _ => 1⟩], by simp, ?_⟩
  intro a b c
  simp [RankOneTrilinearTerm.eval]

private theorem degeneration_power {F A B C : Type*} [Field F]
    {T : A → B → C → F} {r : ℕ} (h : HasDegeneration T r) (n : ℕ) :
    HasDegeneration (fun (a : Fin n → A) (b : Fin n → B) (c : Fin n → C) =>
      ∏ i, T (a i) (b i) (c i)) (r ^ n) := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, pow_zero]
    exact ⟨0, fun _ _ _ => 1, rank_one_constant, fun _ _ _ => ⟨0, by simp⟩⟩
  | succ n ih =>
    rw [pow_succ']
    have hp := degeneration_tensorProduct h ih
    simpa only [Fin.prod_univ_succ] using degeneration_pullback hp
      (fun (a : Fin (n + 1) → A) => (a 0, fun i => a i.succ))
      (fun (b : Fin (n + 1) → B) => (b 0, fun i => b i.succ))
      (fun (c : Fin (n + 1) → C) => (c 0, fun i => c i.succ))

private theorem rank_from_degeneration_power {F A B C : Type*} [Field F]
    {T : A → B → C → F} {r : ℕ} (h : HasDegeneration T r) :
    ∃ d : ℕ, ∀ n : ℕ,
      HasTrilinearRankAtMost (fun (a : Fin n → A) (b : Fin n → B) (c : Fin n → C) =>
        ∏ i, T (a i) (b i) (c i)) (r ^ n * ((d * n + 1) * (d * n + 1))) := by
  obtain ⟨d, S, hs, hS⟩ := h
  have hp (n : ℕ) : HasTrilinearRankAtMost
      (fun (a : Fin n → A) (b : Fin n → B) (c : Fin n → C) => ∏ i, S (a i) (b i) (c i))
      (r ^ n) := by
    induction n with
    | zero =>
      simpa only [Fin.prod_univ_zero, pow_zero] using rank_one_constant
    | succ n ih =>
      rw [pow_succ']
      simpa only [Fin.prod_univ_succ] using rank_pullback (rank_tensorProduct hs ih)
        (fun (a : Fin (n + 1) → A) => (a 0, fun i => a i.succ))
        (fun (b : Fin (n + 1) → B) => (b 0, fun i => b i.succ))
        (fun (c : Fin (n + 1) → C) => (c 0, fun i => c i.succ))
  refine ⟨d, fun n => ?_⟩
  convert rank_coefficient (hp n) (d * n) using 1
  funext a b c
  choose E hE using fun i => hS (a i) (b i) (c i)
  simp_rw [hE]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, coeff_X_pow_mul']
  simp only [le_refl, ite_true, Nat.sub_self]
  simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod, Polynomial.eval_mul]

private def batchTensor {F A B C L : Type*} [Zero F] [DecidableEq L]
    (T : A → B → C → F) (a : L × A) (b : L × B) (c : L × C) : F :=
  if a.1 = b.1 ∧ b.1 = c.1 then T a.2 b.2 c.2 else 0

-- Each copy processes all coordinates of one rank-one term of the smaller tensor.
private theorem rank_batch_product {F A B C U V W L : Type*} [Field F] [Fintype L]
    [DecidableEq L] {T : A → B → C → F} {S : U → V → W → F} {r : ℕ}
    (h : HasTrilinearRankAtMost (batchTensor (L := L) T) r)
    (hS : HasTrilinearRankAtMost S (Fintype.card L)) :
    HasTrilinearRankAtMost (fun (a : A × U) (b : B × V) (c : C × W) =>
      T a.1 b.1 c.1 * S a.2 b.2 c.2) r := by
  classical
  obtain ⟨s, hs, terms, ht⟩ := rank_iff_indexed.mp hS
  let e (i : Fin s) : L := (Fintype.equivFin L).symm (Fin.castLE hs i)
  have he : Function.Injective e :=
    (Fintype.equivFin L).symm.injective.comp (Fin.castLE_injective hs)
  obtain ⟨r', hr', base, hb⟩ := rank_iff_indexed.mp h
  let new (j : Fin r') : RankOneTrilinearTerm F (A × U) (B × V) (C × W) :=
    ⟨fun a => ∑ i, (terms i).left a.2 * (base j).left (e i, a.1),
      fun b => ∑ i, (terms i).middle b.2 * (base j).middle (e i, b.1),
      fun c => ∑ i, (terms i).right c.2 * (base j).right (e i, c.1)⟩
  refine rank_iff_indexed.mpr ⟨r', hr', new, fun a b c => ?_⟩
  have hexpand :
      (∑ j, (new j).eval a b c) =
        ∑ i : Fin s, ∑ l : Fin s, ∑ m : Fin s,
          ((terms i).left a.2 * (terms m).middle b.2 * (terms l).right c.2) *
            ∑ j, (base j).eval (e i, a.1) (e m, b.1) (e l, c.1) := by
    simp only [new, RankOneTrilinearTerm.eval]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl
  rw [hexpand, ht]
  simp_rw [← hb, batchTensor, he.eq_iff, mul_ite, mul_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp only [and_self, RankOneTrilinearTerm.eval]
      ac_rfl
    · intro j _ hj
      simp [hj]
    · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro l _
    rw [ite_eq_right]
    exact fun ⟨hl, hr⟩ => hj (hl.trans hr).symm
  · simp

/-! ## Isolation by affine hashes -/

private def isolated {P E : Type*} (hit : P → E → Prop) (conflict : E → E → Prop)
    (p : P) (e : E) : Prop :=
  hit p e ∧ ∀ e', conflict e e' → ¬ hit p e'

private instance isolatedDecidable {P E : Type*} [Fintype E]
    (hit : P → E → Prop) (conflict : E → E → Prop)
    [DecidableRel hit] [DecidableRel conflict] (p : P) :
    DecidablePred (isolated hit conflict p) := fun e =>
  inferInstanceAs (Decidable (hit p e ∧ ∀ f, conflict e f → ¬ hit p f))

-- The expected number of isolated edges is bounded below by the expected number of surviving
-- edges minus the expected number of ordered pairs of surviving edges that meet.
private theorem exists_many_isolated {P E : Type*} [Fintype P] [Fintype E]
    (hit : P → E → Prop) (conflict : E → E → Prop)
    [DecidableRel hit] [DecidableRel conflict] (M L D : ℕ)
    (hm : 2 * D ≤ M) (hne : Nonempty P)
    (hD : ∀ e, (Finset.univ.filter (conflict e)).card ≤ D)
    (h₁ : ∀ e, M * L ≤ (Finset.univ.filter (fun p => hit p e)).card)
    (h₂ : ∀ e f, conflict e f → (Finset.univ.filter (fun p => hit p e ∧ hit p f)).card ≤ L) :
    ∃ p, 2 * Fintype.card P * (Finset.univ.filter (isolated hit conflict p)).card ≥
      Fintype.card E * (M * L) := by
  classical
  let I (p : P) (e : E) : ℕ := if isolated hit conflict p e then 1 else 0
  let H (p : P) (e : E) : ℕ := if hit p e then 1 else 0
  let B (p : P) (e f : E) : ℕ := if conflict e f ∧ hit p e ∧ hit p f then 1 else 0
  have hsingle (p : P) (e : E) : H p e ≤ I p e + ∑ f, B p e f := by
    by_cases he : hit p e
    · by_cases hi : isolated hit conflict p e
      · simp [H, I, he, hi]
      · obtain ⟨f, hf, hp⟩ : ∃ f, conflict e f ∧ hit p f := by
          simpa [isolated, he, not_forall, Classical.not_imp] using hi
        have h₀ := Finset.single_le_sum (f := B p e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
        simpa only [H, I, B, he, hi, hf, hp, and_self, ite_true, ite_false, zero_add] using h₀
    · simp [H, he]
  have hsum : (∑ p, ∑ e, H p e) ≤ (∑ p, ∑ e, I p e) + (∑ p, ∑ e, ∑ f, B p e f) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun e _ => hsingle p e
  have hH : Fintype.card E * (M * L) ≤ ∑ p, ∑ e, H p e := by
    rw [Finset.sum_comm]
    change (Finset.univ : Finset E).card * (M * L) ≤ _
    rw [← Finset.sum_const_nat (f := fun _ : E => M * L) (fun _ _ => rfl)]
    refine Finset.sum_le_sum fun e _ => ?_
    simpa only [H, Finset.sum_boole, Nat.cast_id] using h₁ e
  have hB : (∑ p, ∑ e, ∑ f, B p e f) ≤ Fintype.card E * (D * L) := by
    rw [Finset.sum_comm]
    change _ ≤ (Finset.univ : Finset E).card * (D * L)
    rw [← Finset.sum_const_nat (f := fun _ : E => D * L) (fun _ _ => rfl)]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [Finset.sum_comm]
    calc
      (∑ f, ∑ p, B p e f) ≤ ∑ f, if conflict e f then L else 0 := by
        apply Finset.sum_le_sum
        intro f _
        by_cases h : conflict e f
        · simpa only [B, h, true_and, ite_true, Finset.sum_boole, Nat.cast_id] using h₂ e f h
        · simp [B, h]
      _ = (Finset.univ.filter (conflict e)).card * L := by
        rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl)]
      _ ≤ D * L := Nat.mul_le_mul_right _ (hD e)
  have hhalf : Fintype.card E * (M * L) ≤ 2 * ∑ p, ∑ e, I p e := by
    have ht := Nat.mul_le_mul_left (Fintype.card E) (Nat.mul_le_mul_right L hm)
    have ht' : 2 * (Fintype.card E * (D * L)) ≤ Fintype.card E * (M * L) := by
      convert ht using 1
      ring
    omega
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.univ : Finset P)
    (fun p => ∑ e, I p e) Finset.univ_nonempty
  refine ⟨p, ?_⟩
  have hle : (∑ q, ∑ e, I q e) ≤ Fintype.card P * (∑ e, I p e) := by
    change _ ≤ (Finset.univ : Finset P).card * (∑ e, I p e)
    rw [← Finset.sum_const_nat (f := fun _ : P => ∑ e, I p e) (fun _ _ => rfl)]
    exact Finset.sum_le_sum hp
  have hcard : (∑ e, I p e) = (Finset.univ.filter (isolated hit conflict p)).card := by
    simp only [I, Finset.sum_boole, Nat.cast_id]
  rw [← hcard, mul_assoc]
  exact hhalf.trans (Nat.mul_le_mul_left 2 hle)

private abbrev HashParameters (p : ℕ) (I : Type*) := ZMod p × ZMod p × (I → ZMod p)

private def hashLeft {I : Type*} [Fintype I] {p : ℕ} (h : HashParameters p I)
    (x : I → Fin 3) : ZMod p :=
  h.1 + ∑ i, h.2.2 i * (x i).val

private def hashMiddle {I : Type*} [Fintype I] {p : ℕ} (h : HashParameters p I)
    (y : I → Fin 3) : ZMod p :=
  h.2.1 + ∑ i, h.2.2 i * (y i).val

private def hashRight {I : Type*} [Fintype I] {p : ℕ} [Fact p.Prime] (h : HashParameters p I)
    (z : I → Fin 3) : ZMod p :=
  (h.1 + h.2.1 + ∑ i, h.2.2 i * ((2 : ZMod p) - (z i).val)) / (2 : ZMod p)

private theorem hash_balance {I : Type*} [Fintype I] {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (h : HashParameters p I) (x y z : I → Fin 3)
    (hxyz : ∀ i, (x i).val + (y i).val + (z i).val = 2) :
    hashLeft h x + hashMiddle h y = 2 * hashRight h z := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    simp [ZMod.val_ofNat, Nat.mod_eq_of_lt hp] at hv
  unfold hashLeft hashMiddle hashRight
  rw [mul_comm, div_mul_cancel₀ _ htwo]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add]
  congr 1
  apply eq_sub_iff_add_eq.mpr
  simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) (hxyz i)

private theorem cast_digit_injective {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    Function.Injective (fun a : Fin 3 => (a.val : ZMod p)) := by
  intro a b hab
  apply Fin.ext
  have ha : a.val < p := by omega
  have hb : b.val < p := by omega
  simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val hab

private theorem weight_determined {I : Type*} [Fintype I] {p : ℕ} [Fact p.Prime]
    {w v m : I → ZMod p} {i : I} (hi : m i ≠ 0) (h : ∀ j, j ≠ i → w j = v j)
    (hw : ∑ j, w j * m j = ∑ j, v j * m j) : w = v := by
  classical
  have hz : (∑ j, (w j - v j) * m j) = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hw, sub_self]
  rw [Finset.sum_eq_single i] at hz
  · have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hi)
    funext j
    by_cases hj : j = i
    · simpa [hj] using he
    · exact h j hj
  · intro j _ hj
    simp [h j hj]
  · simp

private def hashHit {I : Type*} [Fintype I] {p : ℕ} (h : HashParameters p I)
    (x y : I → Fin 3) (l : ℕ) : Prop :=
  hashLeft h x = hashMiddle h y ∧ (hashLeft h x).val < l

private instance hashHitDecidable {I : Type*} [Fintype I] {p : ℕ}
    (h : HashParameters p I) (x y : I → Fin 3) (l : ℕ) : Decidable (hashHit h x y l) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem hashHit_single {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime]
    (x y : I → Fin 3) {l : ℕ} (hl : l ≤ p) :
    l * p ^ Fintype.card I ≤
      (Finset.univ.filter (fun h : HashParameters p I => hashHit h x y l)).card := by
  classical
  let e (aw : Fin l × (I → ZMod p)) :
      {h : HashParameters p I // hashHit h x y l} :=
    let a : ZMod p := (aw.1.val : ℕ)
    let h : HashParameters p I := (a - ∑ i, aw.2 i * (x i).val,
      a - ∑ i, aw.2 i * (y i).val, aw.2)
    ⟨h, by
      have hx : hashLeft h x = a := by simp [hashLeft, h]
      have hy : hashMiddle h y = a := by simp [hashMiddle, h]
      have ha : (aw.1.val : ℕ) < p := aw.1.isLt.trans_le hl
      exact ⟨hx.trans hy.symm, by rw [hx, ZMod.val_natCast_of_lt ha]; exact aw.1.isLt⟩⟩
  have he : Function.Injective e := by
    intro u v huv
    have hw : u.2 = v.2 := congrArg (fun h => h.val.2.2) huv
    have hv := congrArg (fun h => (hashLeft h.val x).val) huv
    have hu' : u.1.val < p := u.1.isLt.trans_le hl
    have hv' : v.1.val < p := v.1.isLt.trans_le hl
    have hfirst : u.1.val = v.1.val := by
      simpa [e, hashLeft, ZMod.val_natCast_of_lt hu', ZMod.val_natCast_of_lt hv'] using hv
    exact Prod.ext (Fin.ext hfirst) hw
  simpa [Fintype.card_pi, ZMod.card, Fintype.card_subtype] using Fintype.card_le_of_injective e he

private theorem hashHit_pair {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (x y x' y' z z' : I → Fin 3) (l : ℕ)
    (h₁ : ∀ i, (x i).val + (y i).val + (z i).val = 2)
    (h₂ : ∀ i, (x' i).val + (y' i).val + (z' i).val = 2)
    (hne : x ≠ x' ∨ y ≠ y') (hshare : x = x' ∨ y = y' ∨ z = z') :
    (Finset.univ.filter
      (fun h : HashParameters p I => hashHit h x y l ∧ hashHit h x' y' l)).card ≤
      l * p ^ (Fintype.card I - 1) := by
  classical
  have halpha (h : HashParameters p I) (hA : hashHit h x y l) (hB : hashHit h x' y' l) :
      hashLeft h x = hashLeft h x' := by
    rcases hshare with hx | hy | hz
    · rw [hx]
    · rw [hA.1, hB.1, hy]
    · have ha := hash_balance hp h x y z h₁
      have hb := hash_balance hp h x' y' z' h₂
      rw [hz, ← hA.1, ← two_mul] at ha
      rw [← hB.1, ← two_mul] at hb
      have htwo : (2 : ZMod p) ≠ 0 := by
        intro he
        have hv := congrArg ZMod.val he
        simp [ZMod.val_ofNat, Nat.mod_eq_of_lt hp] at hv
      exact mul_left_cancel₀ htwo (ha.trans hb.symm)
  have hdot (s t : I → Fin 3) (w : I → ZMod p)
      (h : ∑ j, w j * (s j).val = ∑ j, w j * (t j).val) :
      ∑ j, w j * ((s j).val - (t j).val : ZMod p) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, h, sub_self]
  obtain ⟨s, t, hst, hzero⟩ : ∃ s t : I → Fin 3, s ≠ t ∧
      ∀ h : HashParameters p I, hashHit h x y l → hashHit h x' y' l →
        ∑ j, h.2.2 j * ((s j).val - (t j).val : ZMod p) = 0 := by
    rcases hne with hx | hy
    · refine ⟨x, x', hx, fun h hA hB => hdot x x' h.2.2 ?_⟩
      exact add_left_cancel (halpha h hA hB)
    · refine ⟨y, y', hy, fun h hA hB => hdot y y' h.2.2 ?_⟩
      exact add_left_cancel (hA.1.symm.trans ((halpha h hA hB).trans hB.1))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hst
  let e (h : {h : HashParameters p I // hashHit h x y l ∧ hashHit h x' y' l}) :
      Fin l × ({j : I // j ≠ i} → ZMod p) :=
    (⟨(hashLeft h.val x).val, h.property.1.2⟩, fun j => h.val.2.2 j.val)
  have he : Function.Injective e := by
    intro h k hk
    have hrest (j : I) (hj : j ≠ i) : h.val.2.2 j = k.val.2.2 j :=
      congrFun (congrArg Prod.snd hk) ⟨j, hj⟩
    have hz : (∑ j, h.val.2.2 j * ((s j).val - (t j).val : ZMod p)) =
        ∑ j, k.val.2.2 j * ((s j).val - (t j).val : ZMod p) :=
      (hzero h.val h.property.1 h.property.2).trans (hzero k.val k.property.1 k.property.2).symm
    have hm : ((s i).val : ZMod p) - (t i).val ≠ 0 :=
      sub_ne_zero.mpr (fun heq => hi (cast_digit_injective hp heq))
    let m (j : I) : ZMod p := ((s j).val : ZMod p) - ((t j).val : ZMod p)
    have hw := weight_determined (i := i) (m := m) hm hrest hz
    have ha : hashLeft h.val x = hashLeft k.val x :=
      ZMod.val_injective _ (congrArg (fun u : Fin l × _ => u.1.val) hk)
    have hb : hashMiddle h.val y = hashMiddle k.val y :=
      h.property.1.1.symm.trans (ha.trans k.property.1.1)
    apply Subtype.ext
    exact Prod.ext (add_right_cancel (by simpa only [hashLeft, hw] using ha))
      (Prod.ext (add_right_cancel (by simpa only [hashMiddle, hw] using hb)) hw)
  have hc : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
    simp
  simpa [Fintype.card_pi, ZMod.card, Fintype.card_subtype, hc] using
    Fintype.card_le_of_injective e he

private def wordConflict {E I : Type*} (x y z : E → I → Fin 3) (e f : E) : Prop :=
  e ≠ f ∧ (x e = x f ∨ y e = y f ∨ z e = z f)

private instance wordConflictDecidable {E I : Type*} [Fintype I] [DecidableEq E] [DecidableEq I]
    (x y z : E → I → Fin 3) : DecidableRel (wordConflict x y z) := fun e f =>
  inferInstanceAs (Decidable (e ≠ f ∧ (x e = x f ∨ y e = y f ∨ z e = z f)))

private theorem hashRight_value {I : Type*} [Fintype I] {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (h : HashParameters p I) (x y z : I → Fin 3)
    (hxyz : ∀ i, (x i).val + (y i).val + (z i).val = 2)
    (hhit : hashHit h x y (p / 2)) : hashRight h z = hashLeft h x := by
  have ha := hash_balance hp h x y z hxyz
  rw [← hhit.1, ← two_mul] at ha
  apply (mul_left_cancel₀ ?_ ha).symm
  intro htwo
  have hv := congrArg ZMod.val htwo
  simp [ZMod.val_ofNat, Nat.mod_eq_of_lt hp] at hv

private theorem hash_small_balance {p : ℕ} [Fact p.Prime] {a b c : ZMod p}
    (ha : a.val < p / 2) (hb : b.val < p / 2) (hc : c.val < p / 2)
    (h : a + b = 2 * c) :
    a.val + b.val = c.val + c.val := by
  rw [two_mul] at h
  have h' := congrArg ZMod.val h
  rwa [ZMod.val_add_of_lt (by omega), ZMod.val_add_of_lt (by omega)] at h'

private theorem small_balance_squares {a b c : ℕ} (h : a + b = c + c) :
    2 * c ^ 2 ≤ a ^ 2 + b ^ 2 ∧ (a ^ 2 + b ^ 2 = 2 * c ^ 2 ↔ a = b) := by
  have hr : (a : ℝ) + b = c + c := by exact_mod_cast h
  have he : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) - 2 * (c : ℝ) ^ 2 =
      ((a : ℝ) - b) ^ 2 / 2 := by
    have hc : (c : ℝ) = (a + b) / 2 := by linarith
    rw [hc]
    ring
  constructor
  · exact_mod_cast (show 2 * (c : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 by
      linarith [sq_nonneg ((a : ℝ) - b)])
  · constructor
    · intro h'
      have h'' : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 2 * (c : ℝ) ^ 2 := by exact_mod_cast h'
      have hz : ((a : ℝ) - b) ^ 2 = 0 := by linarith
      have hz' := (sq_eq_zero_iff.mp hz)
      have hab : (a : ℝ) = b := sub_eq_zero.mp hz'
      exact_mod_cast hab
    · intro hab
      have hbc : b = c := by omega
      simp [hab, hbc, two_mul]

private theorem large_isolated_hash {E I : Type*} [Fintype E] [Fintype I] [DecidableEq E]
    [DecidableEq I] [Nonempty I] (x y z : E → I → Fin 3)
    (hxyz : ∀ e i, (x e i).val + (y e i).val + (z e i).val = 2)
    (hinj : Function.Injective (fun e => (x e, y e)))
    (D : ℕ) (hD : 1 ≤ D)
    (hdeg : ∀ e, (Finset.univ.filter (wordConflict x y z e)).card ≤ D) :
    ∃ (p : ℕ) (_prime : Fact p.Prime) (_ : 2 < p) (h : HashParameters p I),
      Fintype.card E ≤ 36 * D *
        (Finset.univ.filter
          (isolated (fun h e => hashHit h (x e) (y e) (p / 2)) (wordConflict x y z) h)).card := by
  obtain ⟨p, hp, hlt, hub⟩ := Nat.exists_prime_lt_and_le_two_mul (max 2 (2 * D)) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  classical
  have hp₂ : 2 < p := (le_max_left _ _).trans_lt hlt
  have hn := Fintype.card_pos (α := I)
  have hpow : p * p ^ (Fintype.card I - 1) = p ^ Fintype.card I := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  let hit (h : HashParameters p I) (e : E) := hashHit h (x e) (y e) (p / 2)
  let conflict := wordConflict x y z
  have hl (e : E) : p * (p / 2 * p ^ (Fintype.card I - 1)) ≤
      (Finset.univ.filter (fun h => hit h e)).card := by
    have h := hashHit_single (p := p) (x e) (y e) (Nat.div_le_self p 2)
    simpa only [hit, mul_left_comm p, ← mul_assoc p, mul_assoc, hpow] using h
  have hu (e f : E) (hc : conflict e f) :
      (Finset.univ.filter (fun h => hit h e ∧ hit h f)).card ≤
        p / 2 * p ^ (Fintype.card I - 1) := by
    have hne : x e ≠ x f ∨ y e ≠ y f := by
      by_contra! he
      exact hc.1 (hinj (Prod.ext he.1 he.2))
    exact hashHit_pair hp₂ (x e) (y e) (x f) (y f) (z e) (z f) (p / 2)
      (hxyz e) (hxyz f) hne hc.2
  obtain ⟨h, hh⟩ := exists_many_isolated hit conflict p (p / 2 * p ^ (Fintype.card I - 1)) D
    ((le_max_right _ _).trans hlt.le) inferInstance hdeg hl hu
  refine ⟨p, ⟨hp⟩, hp₂, h, ?_⟩
  let a := (Finset.univ.filter (isolated hit conflict h)).card
  have hHp : Fintype.card (HashParameters p I) = p * (p * p ^ Fintype.card I) := by
    simp [Fintype.card_pi, ZMod.card]
  have hh' : (Fintype.card E * (p / 2)) * p ^ Fintype.card I ≤
      (2 * p * p * a) * p ^ Fintype.card I := by
    rw [hHp] at hh
    have hra : Fintype.card E * (p * (p / 2 * p ^ (Fintype.card I - 1))) =
        (Fintype.card E * (p / 2)) * p ^ Fintype.card I := by rw [← hpow]; ring
    rw [hra] at hh
    convert hh using 1
    ring
  have hc := Nat.le_of_mul_le_mul_right hh' (pow_pos (by omega) _)
  have h₁ : Fintype.card E * p ≤ Fintype.card E * (3 * (p / 2)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h₂ : Fintype.card E * (3 * (p / 2)) ≤ (6 * p * a) * p := by
    convert Nat.mul_le_mul_left 3 hc using 1 <;> ring
  have h₃ := Nat.le_of_mul_le_mul_right (h₁.trans h₂) (by omega : 0 < p)
  have hpD : p ≤ 6 * D := by omega
  calc
    Fintype.card E ≤ 6 * p * a := h₃
    _ ≤ 36 * D * a := by
      have h : 6 * p ≤ 36 * D := by omega
      exact Nat.mul_le_mul_right a h

-- A crossing block survives the quadratic weight only if its two input hashes agree.
-- Every such surviving block meets one of the selected isolated edges.
private theorem extract_batch {F I E A B C U V W : Type*} [Field F] [Fintype E] [Fintype I]
    [DecidableEq E] [DecidableEq I] [Nonempty I]
    {T : A → B → C → F} {S : U → V → W → F} {r : ℕ} (hT : HasDegeneration T r)
    (x y z : E → I → Fin 3)
    (hxyz : ∀ e i, (x e i).val + (y e i).val + (z e i).val = 2)
    (hinj : Function.Injective (fun e => (x e, y e)))
    (D : ℕ) (hD : 1 ≤ D)
    (hdeg : ∀ e, (Finset.univ.filter (wordConflict x y z e)).card ≤ D)
    (a : E → U → A) (b : E → V → B) (c : E → W → C)
    (hdiag : ∀ e u v w, T (a e u) (b e v) (c e w) = S u v w)
    (hsupp : ∀ e f g u v w, T (a e u) (b f v) (c g w) ≠ 0 →
      ∀ i, (x e i).val + (y f i).val + (z g i).val = 2)
    (hcomplete : ∀ e f g, (∀ i, (x e i).val + (y f i).val + (z g i).val = 2) →
      ∃ j, x j = x e ∧ y j = y f ∧ z j = z g) :
    ∃ n : ℕ, Fintype.card E ≤ 36 * D * n ∧ HasDegeneration (batchTensor (L := Fin n) S) r := by
  obtain ⟨p, prime, hp, h, hh⟩ := large_isolated_hash x y z hxyz hinj D hD hdeg
  let hit (h : HashParameters p I) (e : E) := hashHit h (x e) (y e) (p / 2)
  let conflict := wordConflict x y z
  let L := {e : E // isolated hit conflict h e}
  let A₀ (e : L) := (hashLeft h (x e.val)).val
  let B₀ (e : L) := (hashMiddle h (y e.val)).val
  let C₀ (e : L) := (hashRight h (z e.val)).val
  have hA (e : L) : A₀ e < p / 2 := e.property.1.2
  have hB (e : L) : B₀ e < p / 2 := by
    change (hashMiddle h (y e.val)).val < p / 2
    rw [← e.property.1.1]
    exact hA e
  have hC (e : L) : C₀ e < p / 2 := by
    have h' := hashRight_value hp h _ _ _ (hxyz e.val) e.property.1
    change (hashRight h (z e.val)).val < p / 2
    rw [h']
    exact hA e
  let M := 2 * p ^ 2
  let w₁ (a : L × U) := (A₀ a.1) ^ 2
  let w₂ (b : L × V) := (B₀ b.1) ^ 2
  let w₃ (c : L × W) := M - 2 * (C₀ c.1) ^ 2
  have hcp (g : L) : 2 * (C₀ g) ^ 2 ≤ M := by
    have hg := hC g
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : C₀ g ≤ p) _)
  have hbal (e f g : L) (hcompat : ∀ i,
      (x e.val i).val + (y f.val i).val + (z g.val i).val = 2) :
      A₀ e + B₀ f = C₀ g + C₀ g :=
    hash_small_balance (hA e) (hB f) (hC g) (hash_balance hp h _ _ _ hcompat)
  have hD₀ := degeneration_pullback hT
    (fun u : L × U => a u.1.val u.2) (fun v : L × V => b v.1.val v.2)
    (fun w : L × W => c w.1.val w.2)
  have h' := degeneration_weight hD₀ M w₁ w₂ w₃ (by
    intro u v w hne
    have hb := hbal u.1 v.1 w.1 (hsupp _ _ _ _ _ _ hne)
    have hl := (small_balance_squares hb).1
    have hm := hcp w.1
    change M ≤ A₀ u.1 ^ 2 + B₀ v.1 ^ 2 + (M - 2 * (C₀ w.1) ^ 2)
    omega)
  have heq (u : L × U) (v : L × V) (w : L × W) :
      (if w₁ u + w₂ v + w₃ w = M then T (a u.1.val u.2) (b v.1.val v.2) (c w.1.val w.2) else 0)
      = batchTensor (L := L) S u v w := by
    by_cases he : u.1 = v.1 ∧ v.1 = w.1
    · have hab : A₀ u.1 = B₀ u.1 := congrArg ZMod.val u.1.property.1.1
      have hac : A₀ u.1 = C₀ u.1 := congrArg ZMod.val
        (hashRight_value hp h _ _ _ (hxyz u.1.val) u.1.property.1).symm
      have hweight : w₁ u + w₂ v + w₃ w = M := by
        simp only [w₁, w₂, w₃, ← he.2, ← he.1, ← hab, ← hac]
        have hm := hcp u.1
        rw [← hac] at hm
        omega
      simp only [batchTensor, ite_eq_left he, ite_eq_left hweight]
      rw [← he.2, ← he.1]
      exact hdiag _ _ _ _
    · rw [batchTensor, ite_eq_right he]
      by_cases hnonzero : T (a u.1.val u.2) (b v.1.val v.2) (c w.1.val w.2) = 0
      · simp only [hnonzero, ite_self]
      · apply ite_eq_right
        intro hweight
        have hh' := hsupp _ _ _ _ _ _ hnonzero
        have hsquare : A₀ u.1 ^ 2 + B₀ v.1 ^ 2 = 2 * C₀ w.1 ^ 2 := by
          have hm := hcp w.1
          change A₀ u.1 ^ 2 + B₀ v.1 ^ 2 + (M - 2 * C₀ w.1 ^ 2) = M at hweight
          omega
        have hab := (small_balance_squares (hbal _ _ _ hh')).2.mp hsquare
        obtain ⟨j, hx, hy, hz⟩ := hcomplete _ _ _ hh'
        have hj : hit h j := by
          unfold hit hashHit
          rw [hx, hy]
          exact ⟨ZMod.val_injective _ hab, hA u.1⟩
        have hx' : u.1.val = j := by
          by_contra hn
          exact u.1.property.2 j ⟨hn, Or.inl hx.symm⟩ hj
        have hy' : v.1.val = j := by
          by_contra hn
          exact v.1.property.2 j ⟨hn, Or.inr (Or.inl hy.symm)⟩ hj
        have hz' : w.1.val = j := by
          by_contra hn
          exact w.1.property.2 j ⟨hn, Or.inr (Or.inr hz.symm)⟩ hj
        exact he ⟨Subtype.ext (hx'.trans hy'.symm), Subtype.ext (hy'.trans hz'.symm)⟩
  have hbatch : HasDegeneration (batchTensor (L := L) S) r := by
    convert h' using 1
    exact funext fun u => funext fun v => funext fun w => (heq u v w).symm
  refine ⟨Fintype.card L, ?_, ?_⟩
  · simpa [L, hit, conflict, Fintype.card_subtype] using hh
  · let e := (Fintype.equivFin L).symm
    have h := degeneration_pullback hbatch
      (fun u : Fin (Fintype.card L) × U => (e u.1, u.2))
      (fun v : Fin (Fintype.card L) × V => (e v.1, v.2))
      (fun w : Fin (Fintype.card L) × W => (e w.1, w.2))
    convert h using 1
    funext u v w
    simp only [batchTensor, e.injective.eq_iff]

/-! ## Asymptotic rank of a batch of rectangular products -/

private noncomputable def wordEquiv (b n : ℕ) : Fin (b ^ n) ≃ (Fin n → Fin b) := by
  let e := Fintype.equivFin (Fin n → Fin b)
  have h : Fintype.card (Fin n → Fin b) = b ^ n := by simp
  exact (finCongr h.symm).trans e.symm

private theorem rank_matrix_pad {F : Type*} [Field F] {a b c i j k R : ℕ}
    (h : HasTrilinearRankAtMost (matrixMultiplicationTensor F a b c) R)
    (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ c) :
    HasTrilinearRankAtMost (matrixMultiplicationTensor F i j k) R := by
  have hp := rank_pullback h
    (fun (x : MatrixCoordinate i j) => (Fin.castLE hi x.1, Fin.castLE hj x.2))
    (fun (y : MatrixCoordinate j k) => (Fin.castLE hj y.1, Fin.castLE hk y.2))
    (fun (z : MatrixCoordinate k i) => (Fin.castLE hk z.1, Fin.castLE hi z.2))
  convert hp using 1
  funext x y z
  simp only [matrixMultiplicationTensor, Fin.castLE_inj]

private theorem rank_matrix_of_tensorProduct {F : Type*} [Field F] {a b c m n p R : ℕ}
    (h : HasTrilinearRankAtMost (fun (x : MatrixCoordinate a b × MatrixCoordinate m n)
      (y : MatrixCoordinate b c × MatrixCoordinate n p)
      (z : MatrixCoordinate c a × MatrixCoordinate p m) =>
        matrixMultiplicationTensor F a b c x.1 y.1 z.1 *
          matrixMultiplicationTensor F m n p x.2 y.2 z.2) R) :
    HasTrilinearRankAtMost (matrixMultiplicationTensor F (a * m) (b * n) (c * p)) R := by
  let split {A B C D : ℕ} (ij : Fin (A * C) × Fin (B * D)) :
      (Fin A × Fin B) × (Fin C × Fin D) :=
    let (i, j) := (finProdFinEquiv.symm ij.1, finProdFinEquiv.symm ij.2)
    ((i.1, j.1), (i.2, j.2))
  have hh := rank_pullback h split split split
  convert hh using 1
  funext x y z
  dsimp [split]
  simp only [matrixMultiplicationTensor, ← finProdFinEquiv.symm.injective.eq_iff,
    Prod.ext_iff]
  split_ifs <;> simp_all

private theorem rank_matrix_product {F : Type*} [Field F] {a b c m n p R S : ℕ}
    (h₁ : HasTrilinearRankAtMost (matrixMultiplicationTensor F a b c) R)
    (h₂ : HasTrilinearRankAtMost (matrixMultiplicationTensor F m n p) S) :
    HasTrilinearRankAtMost (matrixMultiplicationTensor F (a * m) (b * n) (c * p)) (R * S) :=
  rank_matrix_of_tensorProduct (rank_tensorProduct h₁ h₂)

private theorem rank_matrix_pow {F : Type*} [Field F] {m r n R : ℕ}
    (h : HasTrilinearRankAtMost (matrixMultiplicationTensor F m r n) R) (t : ℕ) :
    HasTrilinearRankAtMost (matrixMultiplicationTensor F (m ^ t) (r ^ t) (n ^ t)) (R ^ t) := by
  induction t with
  | zero =>
    simp only [pow_zero]
    change HasTrilinearRankAtMost (matrixMultiplicationTensor F 1 1 1) 1
    have heq : matrixMultiplicationTensor F 1 1 1 = fun _ _ _ => 1 := by
      funext x y z
      unfold matrixMultiplicationTensor
      exact ite_eq_left ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [heq]
    exact rank_one_constant
  | succ t ih =>
    rw [pow_succ m, pow_succ r, pow_succ n, pow_succ R]
    exact rank_matrix_product ih h

private theorem rank_matrix_batch_pow {F : Type*} [Field F] {m r n c R : ℕ}
    (h : HasDegeneration (batchTensor (L := Fin c) (matrixMultiplicationTensor F m r n)) R) :
    ∃ d : ℕ, ∀ t : ℕ,
      HasTrilinearRankAtMost
        (batchTensor (L := Fin (c ^ t)) (matrixMultiplicationTensor F (m ^ t) (r ^ t) (n ^ t)))
        (R ^ t * ((d * t + 1) * (d * t + 1))) := by
  classical
  obtain ⟨d, hd⟩ := rank_from_degeneration_power h
  refine ⟨d, fun t => ?_⟩
  let splice {a b : ℕ} (x : Fin (c ^ t) × (Fin (a ^ t) × Fin (b ^ t))) :
      Fin t → Fin c × (Fin a × Fin b) :=
    fun i => (wordEquiv c t x.1 i, (wordEquiv a t x.2.1 i, wordEquiv b t x.2.2 i))
  have hp := rank_pullback (hd t) splice splice splice
  convert hp using 1
  funext x y z
  let pred (i : Fin t) := wordEquiv c t x.1 i = wordEquiv c t y.1 i ∧
    wordEquiv c t y.1 i = wordEquiv c t z.1 i ∧
    wordEquiv r t x.2.2 i = wordEquiv r t y.2.1 i ∧
    wordEquiv n t y.2.2 i = wordEquiv n t z.2.1 i ∧
    wordEquiv m t z.2.2 i = wordEquiv m t x.2.1 i
  have hright (i : Fin t) :
      batchTensor (L := Fin c) (matrixMultiplicationTensor F m r n)
        (splice x i) (splice y i) (splice z i) = if pred i then 1 else 0 := by
    simp only [batchTensor, matrixMultiplicationTensor, splice, pred, ite_and]
  have hleft :
      batchTensor (L := Fin (c ^ t)) (matrixMultiplicationTensor F (m ^ t) (r ^ t) (n ^ t))
        x y z = if ∀ i, pred i then 1 else 0 := by
    simp only [batchTensor, matrixMultiplicationTensor]
    have he : (∀ i, pred i) ↔ x.1 = y.1 ∧ y.1 = z.1 ∧ x.2.2 = y.2.1 ∧
        y.2.2 = z.2.1 ∧ z.2.2 = x.2.1 := by
      simp only [pred, forall_and, ← funext_iff, Equiv.apply_eq_iff_eq]
    simp only [he, ite_and]
  rw [hleft]
  simp_rw [hright]
  by_cases he : ∀ i, pred i
  · simp [he]
  · obtain ⟨i, hi⟩ := not_forall.mp he
    rw [ite_eq_right he]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

-- A fixed block rank bound gives an admissible exponent by tensor powers and zero padding.
private theorem rank_exponent_of_block {F : Type*} [Field F] {b r R : ℕ} {k w : ℝ}
    (hb : 2 ≤ b) (hr : (b : ℝ) ^ k ≤ r) (hk : 0 ≤ k) (hw : 0 ≤ w)
    (hR : (R : ℝ) ≤ (b : ℝ) ^ w)
    (h : HasTrilinearRankAtMost (matrixMultiplicationTensor F b r b) R) :
    HasRectangularMatrixMultiplicationRankExponent F k w := by
  refine ⟨hk, hw, fun ε hε => ?_⟩
  refine ⟨(R : ℝ) + 1, by positivity, 1, le_rfl, fun n hn => ?_⟩
  let t := Nat.log b n
  have hnb : n ≤ b ^ (t + 1) := (Nat.lt_pow_succ_log_self (by omega) n).le
  have hnr := inner_dimension_le_power b r n (t + 1) k hk hnb hr
  refine ⟨R ^ (t + 1), rank_matrix_pad (rank_matrix_pow h (t + 1)) hnb hnr hnb, ?_⟩
  have hbpow : (b : ℝ) ^ t ≤ n := by exact_mod_cast Nat.pow_log_le_self b (by omega : n ≠ 0)
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    ((R ^ (t + 1) : ℕ) : ℝ) = (R : ℝ) * (R : ℝ) ^ t := by rw [Nat.cast_pow, pow_succ']
    _ ≤ ((R : ℝ) + 1) * (((b : ℝ) ^ w) ^ t) := by
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hR _) (by positivity)
        (by positivity)
    _ = ((R : ℝ) + 1) * (((b : ℝ) ^ t) ^ w) := by
      rw [pow_rpow_comm _ _ _ (Nat.cast_nonneg b)]
    _ ≤ ((R : ℝ) + 1) * (n : ℝ) ^ w := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnreal (by linarith)) (by positivity)

private noncomputable def rankGrowth (F : Type*) [Field F] (k : ℝ) : ℝ :=
  sInf {w : ℝ | HasRectangularMatrixMultiplicationRankExponent F k w}

private theorem rankGrowth_bddBelow (F : Type*) [Field F] (k : ℝ) :
    BddBelow {w : ℝ | HasRectangularMatrixMultiplicationRankExponent F k w} :=
  ⟨0, fun _ h => h.2.1⟩

private theorem rankGrowth_le_of_block {F : Type*} [Field F] {b r R : ℕ} {k : ℝ}
    (hb : 2 ≤ b) (hk : 0 ≤ k) (hr : (b : ℝ) ^ k ≤ r) (hR : 0 < R)
    (h : HasTrilinearRankAtMost (matrixMultiplicationTensor F b r b) R) :
    rankGrowth F k * Real.log b ≤ Real.log R := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlog : 0 < Real.log b := Real.log_pos hb'
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  let w := Real.log R / Real.log b
  have hw : 0 ≤ w := div_nonneg hlogR hlog.le
  have hpow : (R : ℝ) ≤ (b : ℝ) ^ w := by
    have hpositive : 0 < (b : ℝ) := by linarith
    rw [Real.rpow_def_of_pos hpositive, mul_comm]
    dsimp only [w]
    rw [div_mul_cancel₀ _ hlog.ne', Real.exp_log (by exact_mod_cast hR)]
  have hadm := rank_exponent_of_block hb hr hk hw hpow h
  exact (le_div_iff₀ hlog).mp (csInf_le (rankGrowth_bddBelow F k) hadm)

private theorem rankGrowth_nonempty (F : Type*) [Field F] {k : ℝ} (hk : 0 ≤ k) :
    {w : ℝ | HasRectangularMatrixMultiplicationRankExponent F k w}.Nonempty := by
  let r := rectangularInnerDimension 2 k
  let R := 2 * r * 2
  have hR : 0 < R := by
    have hr : 0 < r := rectangularInnerDimension_pos (by decide) k
    positivity
  have h : HasTrilinearRankAtMost (matrixMultiplicationTensor F 2 r 2) R :=
    matrixMultiplicationTensor_rank_le_product F 2 r 2
  let w := Real.log R / Real.log 2
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hw : 0 ≤ w := div_nonneg (Real.log_nonneg (by exact_mod_cast hR)) hlog.le
  have hpow : (R : ℝ) ≤ (2 : ℝ) ^ w := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    dsimp only [w]
    rw [div_mul_cancel₀ _ hlog.ne', Real.exp_log (by exact_mod_cast hR)]
  exact ⟨w, rank_exponent_of_block (by decide) (Nat.le_ceil _) hk hw hpow h⟩

private theorem two_le_rankGrowth (F : Type*) [Field F] {k : ℝ} (hk : 0 ≤ k) :
    2 ≤ rankGrowth F k :=
  le_csInf (rankGrowth_nonempty F hk) fun _ h => (rank_admissible_circuit h).two_le

private theorem rank_positive_of_output {F : Type*} [Field F] {m n R : ℕ}
    (hn : 0 < n)
    (h : HasTrilinearRankAtMost (matrixMultiplicationTensor F m n m) R) : m * m ≤ R := by
  obtain ⟨s, hs, t, ht⟩ := rank_iff_indexed.mp h
  exact (decomposition_output_lower t ht ⟨0, hn⟩).trans hs

open scoped Topology

private theorem tendsto_log_linear_div (d : ℕ) :
    Tendsto (fun t : ℕ => Real.log ((d : ℝ) * t + 1) / t) atTop (𝓝 0) := by
  have hlog : Tendsto (fun t : ℕ => Real.log (t : ℝ) / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun t : ℕ => (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun t : ℕ => Real.log ((d : ℝ) + 1) / t + Real.log (t : ℝ) / t)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_add] using (tendsto_const_nhds.mul hinv).add hlog
  refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ hu
  · exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg t))))
      (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have htpos : (0 : ℝ) < t := by linarith
    rw [← add_div, ← Real.log_mul (by positivity) htpos.ne']
    apply div_le_div_of_nonneg_right _ htpos.le
    apply Real.log_le_log (by positivity)
    linarith

-- Schönhage's asymptotic sum inequality for copies of one rectangular product. A small
-- product with rank at most c^t can be substituted into the c^t copies in the tensor power.
private theorem rankGrowth_batch {F : Type*} [Field F] {b r c R : ℕ} {k : ℝ}
    (hb : 2 ≤ b) (hk : 0 ≤ k) (hr : (b : ℝ) ^ k ≤ r) (hc : 0 < c) (hR : 0 < R)
    (h : HasDegeneration (batchTensor (L := Fin c) (matrixMultiplicationTensor F b r b)) R) :
    rankGrowth F k * Real.log b + Real.log c ≤ Real.log R := by
  let β := rankGrowth F k
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (two_le_rankGrowth F hk)
  obtain ⟨d, hd⟩ := rank_matrix_batch_pow h
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hε (ε : ℝ) (he : 0 < ε) :
      β * (Real.log b + Real.log c / (β + ε)) ≤ Real.log R := by
    obtain ⟨w, hw, hwlt⟩ := exists_lt_of_csInf_lt (rankGrowth_nonempty F hk)
      (by dsimp [β]; linarith : rankGrowth F k < β + ε / 2)
    have hw' : HasRectangularMatrixMultiplicationRankExponent F k w := hw
    obtain ⟨m, hm, S, hS, terms, ht⟩ := large_block_decomposition hw' (show 0 < ε by exact he)
    let n := rectangularInnerDimension m k
    have hbase : HasTrilinearRankAtMost (matrixMultiplicationTensor F m n m) S :=
      rank_iff_indexed.mpr ⟨S, le_rfl, terms, ht⟩
    have hS₁ : 2 ≤ S := by
      have hsize :=
        rank_positive_of_output (rectangularInnerDimension_pos (by omega) k) hbase
      nlinarith
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
    have hlogS : Real.log S ≤ (β + ε) * Real.log m := by
      rw [← Real.log_rpow hmpos]
      apply Real.log_le_log hSpos
      exact hS.trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ m)) (by linarith))
    have hstep (t : ℕ) (htpos : 0 < t) :
        β * (Real.log b + Real.log c / (β + ε)) ≤
          Real.log R + 2 * (Real.log ((d : ℝ) * t + 1) / t) +
            (β * Real.log S / (β + ε)) * (t : ℝ)⁻¹ := by
      let j := Nat.log S (c ^ t)
      have hpow : S ^ j ≤ c ^ t := Nat.pow_log_le_self S (by positivity)
      have hpow' : c ^ t < S ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) _
      have hsmall := (rank_matrix_pow hbase j).mono hpow
      have hprod := rank_batch_product (hd t) (by simpa using hsmall)
      have hrank := rank_matrix_of_tensorProduct hprod
      have hblock : (2 : ℕ) ≤ b ^ t * m ^ j := calc
        2 ≤ b := hb
        _ ≤ b ^ t := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b) htpos
        _ ≤ b ^ t * m ^ j := by
          simpa using Nat.mul_le_mul_left (b ^ t) (Nat.one_le_pow j m (by omega))
      have hinner : ((b ^ t * m ^ j : ℕ) : ℝ) ^ k ≤ (r ^ t * n ^ j : ℕ) := by
        push_cast
        rw [Real.mul_rpow (by positivity) (by positivity), ← pow_rpow_comm _ _ _ hbpos.le,
          ← pow_rpow_comm _ _ _ hmpos.le]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hr _) (pow_le_pow_left₀ (by positivity)
          (Nat.le_ceil _) _) (by positivity) (by positivity)
      have hlog := rankGrowth_le_of_block hblock hk hinner (by positivity) hrank
      push_cast at hlog
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by positivity)] at hlog
      have hcount := Real.log_lt_log (by positivity : 0 < (c : ℝ) ^ t)
        (show (c : ℝ) ^ t < (S : ℝ) ^ (j + 1) by exact_mod_cast hpow')
      rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at hcount
      have hj : (t : ℝ) * Real.log c - Real.log S ≤ (β + ε) * ((j : ℝ) * Real.log m) := by
        have hh := mul_le_mul_of_nonneg_left hlogS (Nat.cast_nonneg j)
        nlinarith
      have htR : (0 : ℝ) < t := by exact_mod_cast htpos
      have hβe : 0 < β + ε := add_pos hβ he
      have hj' : ((t : ℝ) * Real.log c - Real.log S) / (β + ε) ≤ (j : ℝ) * Real.log m :=
        (div_le_iff₀ hβe).mpr (by nlinarith only [hj])
      have hlog' : β * ((t : ℝ) * Real.log b + (j : ℝ) * Real.log m) ≤
          (t : ℝ) * Real.log R + 2 * Real.log ((d : ℝ) * t + 1) := by
        simpa only [β, Nat.cast_mul, Nat.cast_add, Nat.cast_one, two_mul] using hlog
      have hsum : (t : ℝ) * Real.log b + ((t : ℝ) * Real.log c - Real.log S) / (β + ε) ≤
          (t : ℝ) * Real.log b + (j : ℝ) * Real.log m :=
        add_le_add_right hj' _
      have hcombined := (mul_le_mul_of_nonneg_left hsum hβ.le).trans hlog'
      apply (mul_le_mul_iff_right₀ htR).mp
      calc
        (t : ℝ) * (β * (Real.log b + Real.log c / (β + ε))) =
            β * ((t : ℝ) * Real.log b + ((t : ℝ) * Real.log c - Real.log S) / (β + ε)) +
              β * Real.log S / (β + ε) := by ring
        _ ≤ ((t : ℝ) * Real.log R + 2 * Real.log ((d : ℝ) * t + 1)) +
              β * Real.log S / (β + ε) := add_le_add_left hcombined _
        _ = (t : ℝ) * (Real.log R + 2 * (Real.log ((d : ℝ) * t + 1) / t) +
              (β * Real.log S / (β + ε)) * (t : ℝ)⁻¹) := by
          field_simp [htR.ne', hβe.ne']
    have hlim : Tendsto (fun t : ℕ =>
        Real.log R + 2 * (Real.log ((d : ℝ) * t + 1) / t) +
          (β * Real.log S / (β + ε)) * (t : ℝ)⁻¹) atTop (𝓝 (Real.log R)) := by
      have hinv : Tendsto (fun t : ℕ => (t : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_log_linear_div d))).add
          (tendsto_const_nhds.mul hinv)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.eventually_atTop.mpr ⟨1, fun t ht => hstep t ht⟩)
  have hlim : Tendsto (fun t : ℕ => β * (Real.log b + Real.log c / (β + ((t : ℝ) + 1)⁻¹)))
      atTop (𝓝 (β * (Real.log b + Real.log c / β))) := by
    have ht : Tendsto (fun t : ℕ => ((t : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hdiv : Tendsto (fun t : ℕ => Real.log c / (β + ((t : ℝ) + 1)⁻¹))
        atTop (𝓝 (Real.log c / (β + 0))) :=
      by
        have hc : ContinuousAt (fun r : ℝ => Real.log c / (β + r)) 0 :=
          continuousAt_const.div (continuousAt_const.add continuousAt_id)
            (by simpa using hβ.ne')
        exact hc.tendsto.comp ht
    simpa only [add_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.add hdiv)
  have hf := le_of_tendsto_of_tendsto' hlim tendsto_const_nhds
    (fun t => hε (((t : ℝ) + 1)⁻¹) (by positivity))
  have hcancel : β * (Real.log c / β) = Real.log c := by field_simp
  rwa [mul_add, hcancel] at hf

/-! ## Counting words with prescribed multiplicities -/

open scoped Nat

private def multiplicity {I A : Type*} [Fintype I] [DecidableEq A]
    (w : I → A) (a : A) : ℕ :=
  (Finset.univ.filter fun i => w i = a).card

private abbrev Words (I A : Type*) [Fintype I] [DecidableEq A] (m : A → ℕ) :=
  {w : I → A // ∀ a, multiplicity w a = m a}

private instance wordsDecidable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (m : A → ℕ) : DecidablePred (fun w : I → A => ∀ a, multiplicity w a = m a) :=
  fun _ => inferInstance

private instance wordsFintype {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    [DecidableEq I] (m : A → ℕ) : Fintype (Words I A m) :=
  Subtype.fintype _

private theorem multiplicity_equiv {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq A]
    (w : I → A) (e : J ≃ I) (a : A) :
    multiplicity (w ∘ e) a = multiplicity w a := by
  simp only [multiplicity, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)

private theorem same_word_orbit {I A : Type*} [Fintype I] [DecidableEq A]
    {m : A → ℕ} (v w : Words I A m) :
    ∃ e : Equiv.Perm I, ∀ i, w.val (e i) = v.val i := by
  have h (a : A) :
      Fintype.card {i // v.val i = a} = Fintype.card {i // w.val i = a} := by
    simp only [Fintype.card_subtype]
    exact (v.property a).trans (w.property a).symm
  let e a := Fintype.equivOfCardEq (h a)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private def sigmaFinFiber {A : Type*} (m : A → ℕ) (a : A) :
    {x : (Σ a, Fin (m a)) // x.1 = a} ≃ Fin (m a) where
  toFun x := cast (congrArg (fun b => Fin (m b)) x.property) x.val.2
  invFun i := ⟨⟨a, i⟩, rfl⟩
  left_inv := by rintro ⟨⟨b, i⟩, h⟩; cases h; rfl
  right_inv := fun _ => rfl

private noncomputable def wordsFromEquiv {I A : Type*} [Fintype I] [DecidableEq A]
    {m : A → ℕ} (e : I ≃ Σ a, Fin (m a)) : Words I A m := by
  refine ⟨fun i => (e i).1, fun a => ?_⟩
  rw [multiplicity, ← Fintype.card_subtype, ← Fintype.card_fin (m a)]
  apply Fintype.card_congr
  exact (Equiv.subtypeEquiv e (fun _ => Iff.rfl)).trans
    (sigmaFinFiber m a)

private noncomputable def wordsLabellingEquiv {I A : Type*} [Fintype I] [DecidableEq A]
    (m : A → ℕ) :
    (Σ w : Words I A m, ∀ a, {i // w.val i = a} ≃ Fin (m a)) ≃
      (I ≃ Σ a, Fin (m a)) := by
  let encode (x : Σ w : Words I A m, ∀ a, {i // w.val i = a} ≃ Fin (m a)) :
      I ≃ Σ a, Fin (m a) :=
    (Equiv.sigmaFiberEquiv x.1.val).symm.trans (Equiv.sigmaCongrRight x.2)
  let decode (e : I ≃ Σ a, Fin (m a)) :
      Σ w : Words I A m, ∀ a, {i // w.val i = a} ≃ Fin (m a) :=
    ⟨wordsFromEquiv e, fun a =>
      (Equiv.subtypeEquiv e (fun _ => Iff.rfl)).trans
        (sigmaFinFiber m a)⟩
  have he (e : I ≃ Σ a, Fin (m a)) : encode (decode e) = e := by
    apply Equiv.ext
    intro i
    change ⟨(e i).1, cast (congrArg (fun a => Fin (m a)) rfl) (e i).2⟩ = e i
    cases e i
    rfl
  refine ⟨encode, decode, ?_, he⟩
  rintro ⟨w, l⟩
  apply Sigma.ext (show wordsFromEquiv (encode ⟨w, l⟩) = w from Subtype.ext rfl)
  apply heq_of_eq
  funext a
  apply Equiv.ext
  intro i
  rcases i with ⟨i, hi⟩
  change cast (congrArg (fun a => Fin (m a)) hi) (l (w.val i) ⟨i, rfl⟩) = l a ⟨i, hi⟩
  cases hi
  rfl

private theorem card_words_mul {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    [DecidableEq I]
    (m : A → ℕ) (e : I ≃ Σ a, Fin (m a)) :
    Fintype.card (Words I A m) * ∏ a, (m a)! = (Fintype.card I)! := by
  classical
  rw [← Fintype.card_perm]
  have hcard := Fintype.card_congr ((wordsLabellingEquiv (I := I) m).trans
    (Equiv.equivCongr (Equiv.refl _) e.symm))
  rw [Fintype.card_sigma] at hcard
  rw [← hcard]
  symm
  calc
    _ = ∑ _w : Words I A m, ∏ a, (m a)! := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun a _ => ?_
      have he : Fintype.card {i // w.val i = a} = Fintype.card (Fin (m a)) := by
        simpa only [Fintype.card_subtype, Fintype.card_fin, multiplicity] using w.property a
      exact (Fintype.card_congr
        (Equiv.equivCongr (Fintype.equivOfCardEq he) (Equiv.refl _))).trans
          (by rw [Fintype.card_perm, Fintype.card_fin])
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_id]

private theorem multiplicity_comp {I A B : Type*} [Fintype I] [Fintype A]
    [DecidableEq A] [DecidableEq B] (w : I → A) (f : A → B) (b : B) :
    multiplicity (f ∘ w) b = ∑ a ∈ Finset.univ.filter (fun a => f a = b), multiplicity w a := by
  classical
  have hmap : ((Finset.univ.filter fun i => f (w i) = b : Finset I) : Set I).MapsTo w
      (Finset.univ.filter fun a => f a = b) := by
    intro i hi
    simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  unfold multiplicity
  calc
    _ = ∑ a ∈ Finset.univ.filter (fun a => f a = b),
        ((Finset.univ.filter fun i => f (w i) = b).filter fun i => w i = a).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      congr 1
      ext i
      have ha' := (Finset.mem_filter.mp ha).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun e => ⟨e ▸ ha', e⟩⟩

/-! ## The two bands of the construction -/

private def letter (j : Fin 6) : Fin 3 → Fin 3 :=
  ![![0, 0, 2], ![0, 2, 0], ![2, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] j

private theorem letter_balance (j : Fin 6) :
    (letter j 0).val + (letter j 1).val + (letter j 2).val = 2 := by revert j; decide

private theorem letter_complete (a b c : Fin 3)
    (h : a.val + b.val + c.val = 2) :
    ∃ j, letter j 0 = a ∧ letter j 1 = b ∧ letter j 2 = c := by
  revert a b c
  decide

private def bandLength (band : Fin 2) : ℕ := ![544, 990] band

private def jointCount (band : Fin 2) (j : Fin 6) : ℕ :=
  ![![68, 1, 1, 204, 204, 66], ![110, 1, 1, 385, 385, 108]] band j

private def sideCount (band : Fin 2) (s d : Fin 3) : ℕ :=
  ![![![273, 270, 1], ![273, 270, 1], ![68, 408, 68]],
    ![![496, 493, 1], ![496, 493, 1], ![110, 770, 110]]] band s d

private theorem jointCount_sum (band : Fin 2) : (∑ j, jointCount band j) = bandLength band := by
  revert band
  decide

private theorem sideCount_sum (band : Fin 2) (s : Fin 3) :
    (∑ d, sideCount band s d) = bandLength band := by
  revert band s
  decide

private theorem sideCount_fiber (band : Fin 2) (s d : Fin 3) :
    (∑ j ∈ Finset.univ.filter (fun j => letter j s = d), jointCount band j) =
      sideCount band s d := by
  revert band s d
  decide

private noncomputable def sizeEquiv {A : Type*} [Fintype A] (m : A → ℕ) {n : ℕ}
    (h : ∑ a, m a = n) (t : ℕ) : Fin (n * t) ≃ Σ a, Fin (m a * t) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.sum_mul, h])

private abbrev BandIndex (t : ℕ) := Σ i : Fin 2, Fin (bandLength i * t)

private abbrev Side (t : ℕ) (s : Fin 3) :=
  (b : Fin 2) → Words (Fin (bandLength b * t)) (Fin 3) (fun d => sideCount b s d * t)

private def sideWord {t : ℕ} {s : Fin 3} (w : Side t s) (i : BandIndex t) : Fin 3 :=
  (w i.1).val i.2

private theorem sideWord_injective {t : ℕ} {s : Fin 3} :
    Function.Injective (sideWord (t := t) (s := s)) := by
  intro x y h
  funext b
  apply Subtype.ext
  funext i
  exact congrFun h ⟨b, i⟩

private abbrev Edge (t : ℕ) := {e : (s : Fin 3) → Side t s //
  ∀ i : BandIndex t, (sideWord (e 0) i).val + (sideWord (e 1) i).val +
    (sideWord (e 2) i).val = 2}

private instance edgeFintype (t : ℕ) : Fintype (Edge t) := by
  classical
  exact Subtype.fintype _

private def edgeWord {t : ℕ} (s : Fin 3) (e : Edge t) : BandIndex t → Fin 3 :=
  sideWord (e.val s)

private theorem edge_nonempty (t : ℕ) : Nonempty (Edge t) := by
  let w (b : Fin 2) := wordsFromEquiv (sizeEquiv (jointCount b) (jointCount_sum b) t)
  refine ⟨⟨fun s b => ⟨(fun j => letter j s) ∘ (w b).val, fun d => ?_⟩, fun i => ?_⟩⟩
  · rw [multiplicity_comp]
    simp_rw [(w b).property, ← Finset.sum_mul, sideCount_fiber]
  · exact letter_balance ((w i.1).val i.2)

private theorem edgeWord_pair_injective (t : ℕ) :
    Function.Injective (fun e : Edge t => (edgeWord 0 e, edgeWord 1 e)) := by
  intro e f h
  have h₀ : edgeWord 0 e = edgeWord 0 f := congrArg Prod.fst h
  have h₁ : edgeWord 1 e = edgeWord 1 f := congrArg Prod.snd h
  have h₂ : edgeWord 2 e = edgeWord 2 f := by
    funext i
    apply Fin.ext
    have he := e.property i
    have hf := f.property i
    change (edgeWord 0 e i).val + (edgeWord 1 e i).val + (edgeWord 2 e i).val = 2 at he
    change (edgeWord 0 f i).val + (edgeWord 1 f i).val + (edgeWord 2 f i).val = 2 at hf
    rw [h₀, h₁] at he
    omega
  apply Subtype.ext
  funext s
  fin_cases s
  · exact sideWord_injective h₀
  · exact sideWord_injective h₁
  · exact sideWord_injective h₂

private theorem edge_complete {t : ℕ} (e f g : Edge t)
    (h : ∀ i, (edgeWord 0 e i).val + (edgeWord 1 f i).val + (edgeWord 2 g i).val = 2) :
    ∃ j, edgeWord 0 j = edgeWord 0 e ∧ edgeWord 1 j = edgeWord 1 f ∧
      edgeWord 2 j = edgeWord 2 g := by
  let w (i : Fin 3) : Side t i :=
    if hi : i = 0 then hi ▸ e.val 0 else
    if hi : i = 1 then hi ▸ f.val 1 else
      (show i = 2 by omega) ▸ g.val 2
  have h₀ : w 0 = e.val 0 := rfl
  have h₁ : w 1 = f.val 1 := rfl
  have h₂ : w 2 = g.val 2 := rfl
  let j : Edge t := ⟨w, by simpa only [h₀, h₁, h₂, edgeWord] using h⟩
  exact ⟨j, congrArg sideWord h₀, congrArg sideWord h₁, congrArg sideWord h₂⟩

private noncomputable def edgePerm {t : ℕ}
    (p : ∀ b : Fin 2, Equiv.Perm (Fin (bandLength b * t))) : Equiv.Perm (Edge t) := by
  let act (p : ∀ b : Fin 2, Equiv.Perm (Fin (bandLength b * t))) (e : Edge t) : Edge t :=
    ⟨fun s b => ⟨(e.val s b).val ∘ p b, fun a =>
      (multiplicity_equiv _ _ _).trans ((e.val s b).property a)⟩,
      fun i => e.property ⟨i.1, p i.1 i.2⟩⟩
  refine ⟨act p, act (fun b => (p b).symm), ?_, ?_⟩
  all_goals
    intro e
    apply Subtype.ext
    funext s b
    apply Subtype.ext
    funext i
    simp [act, Function.comp_def]

private theorem card_edge_fiber {t : ℕ} (s : Fin 3) (e : Edge t) :
    Fintype.card (Edge t) =
      Fintype.card (Side t s) * multiplicity (fun e : Edge t => e.val s) (e.val s) := by
  classical
  let f (e : Edge t) := e.val s
  have he (a : Side t s) : Fintype.card {u // f u = a} = Fintype.card {u // f u = f e} := by
    choose p hp using fun b => same_word_orbit (e.val s b) (a b)
    have h (u : Edge t) :
        f (edgePerm p u) = f e ↔ f u = a := by
      constructor
      · intro h
        funext b
        apply Subtype.ext
        funext i
        let j := (p b).symm i
        have hu := congrFun (congrArg Subtype.val (congrFun h b)) j
        change (u.val s b).val (p b j) = (e.val s b).val j at hu
        have hv := hp b j
        simp only [j, Equiv.apply_symm_apply] at hu hv
        exact hu.trans hv.symm
      · rintro h
        funext b
        apply Subtype.ext
        funext i
        change (f u b).val (p b i) = (f e b).val i
        rw [h]
        exact hp b i
    exact Fintype.card_congr (Equiv.subtypeEquiv (edgePerm p) fun u => (h u).symm)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_subtype]
  rfl

private noncomputable def jointWord {t : ℕ} (e : Edge t) (i : BandIndex t) : Fin 6 :=
  (letter_complete _ _ _ (e.property i)).choose

private theorem jointWord_spec {t : ℕ} (e : Edge t) (i : BandIndex t) (s : Fin 3) :
    letter (jointWord e i) s = edgeWord s e i := by
  have h := (letter_complete _ _ _ (e.property i)).choose_spec
  fin_cases s
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem jointWord_count {t : ℕ} (e : Edge t) (b : Fin 2) (j : Fin 6) :
    multiplicity (fun i => jointWord e ⟨b, i⟩) j = jointCount b j * t := by
  let w (i : Fin (bandLength b * t)) := jointWord e ⟨b, i⟩
  have h (s d : Fin 3) :
      (∑ j ∈ Finset.univ.filter (fun j => letter j s = d), multiplicity w j) =
        sideCount b s d * t := by
    rw [← multiplicity_comp]
    have hh : (fun j => letter j s) ∘ w = (e.val s b).val := funext fun i =>
      jointWord_spec e ⟨b, i⟩ s
    rw [hh]
    exact (e.val s b).property d
  have h₀ := h 2 2
  have h₁ := h 1 2
  have h₂ := h 0 2
  have h₃ := h 2 1
  have h₄ := h 1 1
  have h₅ := h 0 1
  have ef₀ : Finset.univ.filter (fun j => letter j 2 = 2) = {0} := by decide
  have ef₁ : Finset.univ.filter (fun j => letter j 1 = 2) = {1} := by decide
  have ef₂ : Finset.univ.filter (fun j => letter j 0 = 2) = {2} := by decide
  have ef₃ : Finset.univ.filter (fun j => letter j 2 = 1) = {3, 4} := by decide
  have ef₄ : Finset.univ.filter (fun j => letter j 1 = 1) = {3, 5} := by decide
  have ef₅ : Finset.univ.filter (fun j => letter j 0 = 1) = {4, 5} := by decide
  rw [ef₀] at h₀
  rw [ef₁] at h₁
  rw [ef₂] at h₂
  rw [ef₃] at h₃
  rw [ef₄] at h₄
  rw [ef₅] at h₅
  change multiplicity w j = _
  fin_cases b <;> fin_cases j <;>
    norm_num [Finset.sum_insert, Finset.sum_singleton, sideCount, jointCount] at * <;> omega

/-! ## Rectangular matrix products inside the tensor powers -/

private def bandAlphabet (b : Fin 2) : ℕ := ![6, 7] b

private def baseDimension (j : Fin 6) : ℕ :=
  6 ^ jointCount 0 j * 7 ^ jointCount 1 j

private abbrev Labels {t : ℕ} (e : Edge t) (j : Fin 6) :=
  (i : BandIndex t) → Fin (if jointWord e i = j then bandAlphabet i.1 else 1)

private noncomputable def labelsEquiv {t : ℕ} (e : Edge t) (j : Fin 6) :
    Fin (baseDimension j ^ t) ≃ Labels e j := by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin, Fintype.card_pi]
  simp only [Fintype.card_fin, ← Finset.univ_sigma_univ, Finset.prod_sigma]
  have h (b : Fin 2) : (∏ i : Fin (bandLength b * t),
      if jointWord e ⟨b, i⟩ = j then bandAlphabet b else 1) =
        bandAlphabet b ^ (jointCount b j * t) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    exact congrArg (fun n => bandAlphabet b ^ n) (jointWord_count e b j)
  rw [Fin.prod_univ_two]
  rw [h 0, h 1, baseDimension, mul_pow, pow_mul, pow_mul]
  rfl

private noncomputable def labelAt {t : ℕ} {e : Edge t} {j : Fin 6}
    (v : Labels e j) (i : BandIndex t) : Fin (bandAlphabet i.1) :=
  if h : jointWord e i = j then Fin.cast (ite_eq_left h) (v i)
  else ⟨0, (show ∀ b, 0 < bandAlphabet b by decide) i.1⟩

private theorem labels_ext {t : ℕ} {e : Edge t} {j : Fin 6} {v w : Labels e j}
    (h : ∀ i, jointWord e i = j → labelAt v i = labelAt w i) : v = w := by
  funext i
  by_cases hi : jointWord e i = j
  · have he := h i hi
    simpa only [labelAt, dite_eq_left hi, Fin.cast_inj] using he
  · exact Subsingleton.elim (Fin.cast (ite_eq_right hi) (v i))
      (Fin.cast (ite_eq_right hi) (w i)) |> Fin.cast_injective _

private abbrev CWWord (t : ℕ) := (i : BandIndex t) → CWIndex (bandAlphabet i.1)

private def cwLabel {q : ℕ} (d : Fin 3) (a : Fin q) : CWIndex q :=
  if d = 0 then none else if d = 2 then some none else some (some a)

private def cwDegree {q : ℕ} : CWIndex q → Fin 3
  | none => 0
  | some none => 2
  | some (some _) => 1

private theorem cwDegree_label {q : ℕ} (d : Fin 3) (a : Fin q) :
    cwDegree (cwLabel d a) = d := by
  fin_cases d <;> rfl

private theorem cw_support {F : Type*} [Field F] {q : ℕ} (a b c : CWIndex q)
    (h : cwCoefficient (F := F) a b c ≠ 0) :
    (cwDegree a).val + (cwDegree b).val + (cwDegree c).val = 2 := by
  rcases a with _ | (_ | a) <;> rcases b with _ | (_ | b) <;> rcases c with _ | (_ | c) <;>
    first | rfl | exact (h rfl).elim

private def cwWordTensor (F : Type*) [Field F] (t : ℕ) (a b c : CWWord t) : F :=
  ∏ i, cwCoefficient (a i) (b i) (c i)

private def Outer : ℕ := 6 ^ 204 * 7 ^ 385
private def Inner : ℕ := 6 ^ 66 * 7 ^ 108
private def RankBase : ℕ := 8 ^ 544 * 9 ^ 990

private theorem cwWord_degeneration (F : Type*) [Field F] (t : ℕ) :
    HasDegeneration (cwWordTensor F t) (RankBase ^ t) := by
  have h₀ := degeneration_power (cw_degeneration F 6) (544 * t)
  have h₁ := degeneration_power (cw_degeneration F 7) (990 * t)
  let split (w : CWWord t) := ((fun i : Fin (544 * t) => w ⟨0, i⟩),
    (fun i : Fin (990 * t) => w ⟨1, i⟩))
  have h := degeneration_pullback (degeneration_tensorProduct h₀ h₁) split split split
  convert h using 1
  · funext a b c
    simp only [cwWordTensor, ← Finset.univ_sigma_univ, Finset.prod_sigma, Fin.prod_univ_two]
    rfl
  · change _ = 8 ^ (544 * t) * 9 ^ (990 * t)
    rw [RankBase, mul_pow, pow_mul, pow_mul]

private theorem cwCoefficient_letter {F : Type*} [Field F] {q : ℕ} (j : Fin 6)
    (a a' b b' c c' : Fin q) :
    cwCoefficient (F := F)
      (cwLabel (letter j 0) (if j = 4 then a else b))
      (cwLabel (letter j 1) (if j = 3 then c else b'))
      (cwLabel (letter j 2) (if j = 4 then a' else c')) =
    if (j = 4 → a = a') ∧ (j = 5 → b = b') ∧ (j = 3 → c = c') then 1 else 0 := by
  fin_cases j <;> simp [cwLabel, cwCoefficient, letter, Eq.comm]

private theorem baseDimension_row : baseDimension 4 = Outer := by
  rw [baseDimension, Outer, show jointCount 0 4 = 204 from rfl,
    show jointCount 1 4 = 385 from rfl]
private theorem baseDimension_inner : baseDimension 5 = Inner := by
  rw [baseDimension, Inner, show jointCount 0 5 = 66 from rfl,
    show jointCount 1 5 = 108 from rfl]
private theorem baseDimension_col : baseDimension 3 = Outer := by
  rw [baseDimension, Outer, show jointCount 0 3 = 204 from rfl,
    show jointCount 1 3 = 385 from rfl]

private noncomputable def blockLeft {t : ℕ} (e : Edge t)
    (x : MatrixCoordinate (Outer ^ t) (Inner ^ t)) (i : BandIndex t) :
    CWIndex (bandAlphabet i.1) :=
  cwLabel (letter (jointWord e i) 0)
    (if jointWord e i = 4 then labelAt (labelsEquiv e 4 (Fin.cast
      (congrArg (· ^ t) baseDimension_row.symm) x.1)) i
    else labelAt (labelsEquiv e 5 (Fin.cast
      (congrArg (· ^ t) baseDimension_inner.symm) x.2)) i)

private noncomputable def blockMiddle {t : ℕ} (e : Edge t)
    (y : MatrixCoordinate (Inner ^ t) (Outer ^ t)) (i : BandIndex t) :
    CWIndex (bandAlphabet i.1) :=
  cwLabel (letter (jointWord e i) 1)
    (if jointWord e i = 3 then labelAt (labelsEquiv e 3 (Fin.cast
      (congrArg (· ^ t) baseDimension_col.symm) y.2)) i
    else labelAt (labelsEquiv e 5 (Fin.cast
      (congrArg (· ^ t) baseDimension_inner.symm) y.1)) i)

private noncomputable def blockRight {t : ℕ} (e : Edge t)
    (z : MatrixCoordinate (Outer ^ t) (Outer ^ t)) (i : BandIndex t) :
    CWIndex (bandAlphabet i.1) :=
  cwLabel (letter (jointWord e i) 2)
    (if jointWord e i = 4 then labelAt (labelsEquiv e 4 (Fin.cast
      (congrArg (· ^ t) baseDimension_row.symm) z.2)) i
    else labelAt (labelsEquiv e 3 (Fin.cast
      (congrArg (· ^ t) baseDimension_col.symm) z.1)) i)

private theorem cwWord_block {F : Type*} [Field F] {t : ℕ} (e : Edge t)
    (x : MatrixCoordinate (Outer ^ t) (Inner ^ t))
    (y : MatrixCoordinate (Inner ^ t) (Outer ^ t))
    (z : MatrixCoordinate (Outer ^ t) (Outer ^ t)) :
    cwWordTensor F t (blockLeft e x) (blockMiddle e y) (blockRight e z) =
      matrixMultiplicationTensor F (Outer ^ t) (Inner ^ t) (Outer ^ t) x y z := by
  classical
  unfold cwWordTensor blockLeft blockMiddle blockRight matrixMultiplicationTensor
  simp_rw [cwCoefficient_letter]
  split_ifs with h
  · obtain ⟨h₁, h₂, h₃⟩ := h
    simp [h₁, h₂, h₃]
  · by_contra hn
    have hl (i : BandIndex t) := Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)
    simp only [ite_ne_right_iff] at hl
    refine h ⟨?_, ?_, ?_⟩
    · exact Fin.cast_injective _ ((labelsEquiv e 5).injective (labels_ext fun i => (hl i).1.2.1))
    · exact Fin.cast_injective _ ((labelsEquiv e 3).injective (labels_ext fun i => (hl i).1.2.2))
    · symm
      exact Fin.cast_injective _ ((labelsEquiv e 4).injective (labels_ext fun i => (hl i).1.1))

private theorem cwWord_support {F : Type*} [Field F] {t : ℕ} (e f g : Edge t)
    (x : MatrixCoordinate (Outer ^ t) (Inner ^ t))
    (y : MatrixCoordinate (Inner ^ t) (Outer ^ t))
    (z : MatrixCoordinate (Outer ^ t) (Outer ^ t))
    (h : cwWordTensor F t (blockLeft e x) (blockMiddle f y) (blockRight g z) ≠ 0)
    (i : BandIndex t) :
    (edgeWord 0 e i).val + (edgeWord 1 f i).val + (edgeWord 2 g i).val = 2 := by
  classical
  have hn := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  simpa only [blockLeft, blockMiddle, blockRight, cwDegree_label, jointWord_spec] using
    cw_support _ _ _ hn

/-! ## The rate of growth of the word counts -/

private noncomputable def factorialError (d t : ℕ) : ℝ :=
  (Real.log ((d * t)!) - ((d : ℝ) * t * Real.log ((d : ℝ) * t) - (d : ℝ) * t)) / t

private theorem factorialError_tendsto (d : ℕ) (hd : 0 < d) :
    Tendsto (factorialError d) atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℕ => 1 / (t : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun t : ℕ => Real.log ((d : ℝ) * t + 1) / t + 1 / t)
      atTop (𝓝 0) := by
    simpa only [zero_add] using (tendsto_log_linear_div d).add hinv
  refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ hlim
  · have h := Real.le_sum_log_nat (d * t)
    rw [Real.sum_log_eq_log_factorial, Nat.cast_mul] at h
    exact div_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg t)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    have hpos : (0 : ℝ) < (d : ℝ) * t := by positivity
    have hge : (1 : ℝ) ≤ (d : ℝ) * t := by exact_mod_cast (by positivity : 0 < d * t)
    have hu := Real.sum_log_le hge
    rw [← Nat.cast_mul, Nat.floor_natCast, Real.sum_log_eq_log_factorial, Nat.cast_mul] at hu
    rw [factorialError, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg t)
    have hl := Real.log_le_log hpos (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
    linarith

private noncomputable def entropyCount {A : Type*} [Fintype A] (n : ℕ) (m : A → ℕ) : ℝ :=
  (n : ℝ) * Real.log n - ∑ a, (m a : ℝ) * Real.log (m a)

private theorem log_card_words_limit {A : Type*} [Fintype A] [DecidableEq A]
    {n : ℕ} (hn : 0 < n) (m : A → ℕ) (hm : ∀ a, 0 < m a) (hsum : ∑ a, m a = n) :
    Tendsto (fun t : ℕ =>
      Real.log (Fintype.card (Words (Fin (n * t)) A (fun a => m a * t))) / t)
      atTop (𝓝 (entropyCount n m)) := by
  classical
  have hsumError : Tendsto (fun t : ℕ => ∑ a, factorialError (m a) t) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun a _ => factorialError_tendsto (m a) (hm a))
  have he : Tendsto (fun t => entropyCount n m + (factorialError n t -
      ∑ a, factorialError (m a) t)) atTop (𝓝 (entropyCount n m)) := by
    simpa only [sub_self, add_zero] using
      tendsto_const_nhds.add ((factorialError_tendsto n hn).sub hsumError)
  apply he.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  let W := Words (Fin (n * t)) A (fun a => m a * t)
  let : Nonempty W := ⟨wordsFromEquiv (sizeEquiv m hsum t)⟩
  have h := card_words_mul _ (sizeEquiv m hsum t)
  have hr : (Fintype.card W : ℝ) * ∏ a, (((m a * t)!) : ℝ) = ((n * t)!) := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using h)
  have hlog := congrArg Real.log hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_prod (by intros; positivity)] at hlog
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have htNe := htR.ne'
  have hsumR : (∑ a, (m a : ℝ)) = n := by exact_mod_cast hsum
  have hlin (d : ℕ) (hd : 0 < d) :
      ((d : ℝ) * t * Real.log ((d : ℝ) * t) - (d : ℝ) * t) / t =
        (d : ℝ) * Real.log d + (d : ℝ) * (Real.log t - 1) := by
    rw [Real.log_mul (by positivity) htNe]
    field_simp [htNe]
    ring
  have hterm (d : ℕ) (hd : 0 < d) :
      factorialError d t = Real.log ((d * t)!) / t -
        ((d : ℝ) * Real.log d + (d : ℝ) * (Real.log t - 1)) := by
    rw [factorialError, sub_div, hlin d hd]
  change _ = Real.log (Fintype.card W) / t
  simp_rw [entropyCount, hterm n hn]
  simp_rw [fun a => hterm (m a) (hm a), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hsumR, ← Finset.sum_div]
  have hl : Real.log (Fintype.card W) / t +
      (∑ a, Real.log ((m a * t)!)) / t = Real.log ((n * t)!) / t := by
    rw [← add_div, hlog]
  linarith

private noncomputable def sideEntropy (s : Fin 3) : ℝ :=
  ∑ b, entropyCount (bandLength b) (sideCount b s)

private theorem sideEntropy_limit (s : Fin 3) :
    Tendsto (fun t : ℕ => Real.log (Fintype.card (Side t s)) / t)
      atTop (𝓝 (sideEntropy s)) := by
  have hpos : ∀ b, 0 < bandLength b := by decide
  have hcnt : ∀ b s d, 0 < sideCount b s d := by decide
  have hl (b : Fin 2) :=
    log_card_words_limit (hpos b) (sideCount b s) (hcnt b s) (sideCount_sum b s)
  have h := tendsto_finsetSum Finset.univ (fun b _ => hl b)
  apply h.congr'
  filter_upwards with t
  let (b : Fin 2) : Nonempty
      (Words (Fin (bandLength b * t)) (Fin 3) (fun d => sideCount b s d * t)) :=
    ⟨wordsFromEquiv (sizeEquiv (sideCount b s) (sideCount_sum b s) t)⟩
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (by intros; positivity), Finset.sum_div]

private theorem sideEntropy_y : sideEntropy 1 = sideEntropy 0 := rfl

private theorem sideEntropy_z_le : sideEntropy 2 ≤ sideEntropy 0 := by
  have h := Real.log_lt_log (by positivity) marginal_certificate
  repeat rw [Real.log_mul (by positivity) (by positivity)] at h
  simp only [Real.log_pow, Nat.cast_ofNat] at h
  unfold sideEntropy entropyCount
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, bandLength, sideCount, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Matrix.cons_val_succ, Nat.cast_ofNat, Nat.cast_one, Real.log_one,
    mul_zero, add_zero]
  linarith

private theorem sideEntropy_z_value : sideEntropy 2 + 2 * Real.log Outer = Real.log RankBase := by
  unfold sideEntropy entropyCount Outer RankBase
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, bandLength, sideCount, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Nat.cast_ofNat,
    Nat.cast_mul, Nat.cast_pow]
  change 544 * Real.log 544 - (68 * Real.log 68 + 408 * Real.log 408 + 68 * Real.log 68) +
    (990 * Real.log 990 - (110 * Real.log 110 + 770 * Real.log 770 + 110 * Real.log 110)) +
    2 * Real.log (6 ^ 204 * 7 ^ 385) = Real.log (8 ^ 544 * 9 ^ 990)
  rw [show (544 : ℝ) = 68 * 8 by norm_num, show (408 : ℝ) = 68 * 6 by norm_num,
    show (990 : ℝ) = 110 * 9 by norm_num, show (770 : ℝ) = 110 * 7 by norm_num]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_ofNat]
  ring

private def minSideSize (t : ℕ) : ℕ :=
  min (Fintype.card (Side t 0)) (min (Fintype.card (Side t 1)) (Fintype.card (Side t 2)))

private theorem minSideSize_le (t : ℕ) (s : Fin 3) :
    minSideSize t ≤ Fintype.card (Side t s) := by
  fin_cases s
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem minSideSize_pos (t : ℕ) : 0 < minSideSize t := by
  obtain ⟨e⟩ := edge_nonempty t
  have h (s : Fin 3) : 0 < Fintype.card (Side t s) := Fintype.card_pos_iff.mpr ⟨e.val s⟩
  exact lt_min (h 0) (lt_min (h 1) (h 2))

private theorem log_minSideSize_limit :
    Tendsto (fun t : ℕ => Real.log (minSideSize t) / t) atTop (𝓝 (sideEntropy 2)) := by
  have hu := (sideEntropy_limit 0).min ((sideEntropy_limit 1).min (sideEntropy_limit 2))
  rw [sideEntropy_y, min_eq_right sideEntropy_z_le, min_eq_right sideEntropy_z_le] at hu
  apply hu.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have h (s : Fin 3) : 0 < Fintype.card (Side t s) :=
    (minSideSize_pos t).trans_le (minSideSize_le t s)
  have hm (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      Real.log (min a b : ℕ) / t = min (Real.log a / t) (Real.log b / t) := by
    rcases le_total a b with hh | hh
    · rw [min_eq_left hh, min_eq_left (div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (by exact_mod_cast hh)) htR.le)]
    · rw [min_eq_right hh, min_eq_right (div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (by exact_mod_cast hh)) htR.le)]
  rw [minSideSize, hm _ _ (h 0) (lt_min (h 1) (h 2)), hm _ _ (h 1) (h 2)]

/-! ## Application to the circuit dual exponent -/

private theorem edge_degree_bound {t : ℕ} (s : Fin 3) (e : Edge t) :
    multiplicity (edgeWord s) (edgeWord s e) ≤ Fintype.card (Edge t) / minSideSize t := by
  have heq :
      multiplicity (edgeWord s) (edgeWord s e) =
        multiplicity (fun f : Edge t => f.val s) (e.val s) := by
    unfold multiplicity
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeWord,
      sideWord_injective.eq_iff]
  rw [heq, Nat.le_div_iff_mul_le (minSideSize_pos t), card_edge_fiber s e]
  rw [Nat.mul_comm _ (minSideSize t)]
  exact Nat.mul_le_mul_right _ (minSideSize_le t s)

set_option maxHeartbeats 800000 in
-- Instantiating the extraction lemma requires elaborating the three dependent coordinate maps.
private theorem exists_rectangular_batch (F : Type*) [Field F] (t : ℕ) (ht : 0 < t) :
    ∃ c : ℕ, minSideSize t ≤ 108 * c ∧
      HasDegeneration (batchTensor (L := Fin c)
        (matrixMultiplicationTensor F (Outer ^ t) (Inner ^ t) (Outer ^ t))) (RankBase ^ t) := by
  classical
  let : Nonempty (BandIndex t) := ⟨⟨0, ⟨0, by change 0 < 544 * t; positivity⟩⟩⟩
  obtain ⟨e₀⟩ := edge_nonempty t
  let N := Fintype.card (Edge t)
  let D := N / minSideSize t
  have hD : 1 ≤ D := by
    apply le_trans _ (edge_degree_bound 0 e₀)
    apply Finset.card_pos.mpr
    exact ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hdeg (e : Edge t) :
      (Finset.univ.filter (wordConflict (edgeWord 0) (edgeWord 1) (edgeWord 2) e)).card ≤
        3 * D := by
    let U (s : Fin 3) := Finset.univ.filter (fun f : Edge t => edgeWord s f = edgeWord s e)
    have hU (s : Fin 3) : (U s).card ≤ D := edge_degree_bound s e
    have hs : Finset.univ.filter (wordConflict (edgeWord 0) (edgeWord 1) (edgeWord 2) e) ⊆
        U 0 ∪ (U 1 ∪ U 2) := by
      intro f hf
      have hf' := (Finset.mem_filter.mp hf).2.2
      simpa only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
        using hf'
    have h := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have hu := Finset.card_union_le (U 1) (U 2)
    have h₀ := hU 0
    have h₁ := hU 1
    have h₂ := hU 2
    omega
  obtain ⟨c, hc, hr⟩ := extract_batch (cwWord_degeneration F t) (edgeWord 0) (edgeWord 1)
    (edgeWord 2) (fun e => e.property) (edgeWord_pair_injective t) (3 * D) (by omega)
    (fun e => by
      rw [Finset.filter_congr_decidable _ _ (wordConflictDecidable _ _ _ _)]
      exact hdeg e)
    (S := matrixMultiplicationTensor F (Outer ^ t) (Inner ^ t) (Outer ^ t))
    blockLeft blockMiddle blockRight cwWord_block cwWord_support edge_complete
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨e₀⟩
  refine ⟨c, Nat.le_of_mul_le_mul_right ?_ hN, hr⟩
  calc
    minSideSize t * N ≤ minSideSize t * (36 * (3 * D) * c) := Nat.mul_le_mul_left _ hc
    _ = 108 * (minSideSize t * D) * c := by ring
    _ ≤ 108 * N * c := by
      have hh : minSideSize t * D ≤ N := by
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self _ _
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
    _ = (108 * c) * N := by ring

private noncomputable def chosenAspect : ℝ := 294621 / 1000000

private theorem rectangular_circuit_exp_at_aspect (F : Type*) [Field F] :
    rectangularCircuitExponent F chosenAspect = 2 := by
  have hk : 0 ≤ chosenAspect := by norm_num [chosenAspect]
  have hb : 2 ≤ Outer := by
    have h (a b s t : ℕ) (ha : 2 ≤ a) (hb : 0 < b) (hs : 1 ≤ s) : 2 ≤ a ^ s * b ^ t := by
      have hap : a ≤ a ^ s := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < a) hs
      exact ha.trans (hap.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)))
    exact h 6 7 204 385 (by decide) (by decide) (by decide)
  have hbpos : (0 : ℝ) < Outer := by exact_mod_cast (by omega : 0 < Outer)
  have hlogb : 0 < Real.log Outer := Real.log_pos (by exact_mod_cast (by omega : 1 < Outer))
  have hr : (Outer : ℝ) ^ chosenAspect ≤ Inner := by
    simpa only [Outer, Inner, chosenAspect, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      aspect_certificate.le
  have hpoint (t : ℕ) (ht : 0 < t) :
      rankGrowth F chosenAspect * Real.log Outer + Real.log (minSideSize t) / t ≤
        Real.log RankBase + Real.log 108 / t := by
    obtain ⟨c, hc, hdeg⟩ := exists_rectangular_batch F t ht
    have hcp : 0 < c := by have hp := minSideSize_pos t; omega
    have hb' : 2 ≤ Outer ^ t := hb.trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < Outer) ht)
    have hr' : ((Outer ^ t : ℕ) : ℝ) ^ chosenAspect ≤ (Inner ^ t : ℕ) := by
      push_cast
      rw [← pow_rpow_comm _ _ _ hbpos.le]
      exact pow_le_pow_left₀ (by positivity) hr t
    have h := rankGrowth_batch hb' hk hr' hcp (by unfold RankBase; positivity) hdeg
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow] at h
    have hmult : (minSideSize t : ℝ) ≤ (108 : ℝ) * c := by exact_mod_cast hc
    have hm : (0 : ℝ) < minSideSize t := by exact_mod_cast minSideSize_pos t
    have hl := Real.log_le_log hm hmult
    rw [Real.log_mul (by norm_num) (by positivity)] at hl
    have htR : (0 : ℝ) < t := by exact_mod_cast ht
    apply (mul_le_mul_iff_right₀ htR).mp
    field_simp [htR.ne']
    nlinarith
  have hinv : Tendsto (fun t : ℕ => (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hright : Tendsto (fun t : ℕ => Real.log RankBase + Real.log 108 / t) atTop
      (𝓝 (Real.log RankBase)) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hlim := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add log_minSideSize_limit) hright
    (Filter.eventually_atTop.mpr ⟨1, fun t ht => hpoint t ht⟩)
  have hβ : rankGrowth F chosenAspect ≤ 2 := by
    apply le_of_mul_le_mul_right _ hlogb
    linarith [sideEntropy_z_value]
  apply le_antisymm _ (two_le_rectangularCircuitExponent _ _)
  have hadm : HasRectangularCircuitExponent F chosenAspect 2 := by
    refine ⟨hk, by norm_num, fun ε hε => ?_⟩
    obtain ⟨w, hw, hlt⟩ := exists_lt_of_csInf_lt (rankGrowth_nonempty F hk)
      (hβ.trans_lt (by linarith : (2 : ℝ) < 2 + ε / 2))
    obtain ⟨C, hC, N, hN, hout⟩ := (rank_admissible_circuit hw).2.2 (ε / 2) (by linarith)
    refine ⟨C, hC, N, hN, fun n hn => ?_⟩
    obtain ⟨c, hc, hs⟩ := hout n hn
    refine ⟨c, hc, hs.trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.trans hn) (by linarith)) hC.le
  simpa using rectangularCircuitExponent_le_of_admissible F hadm

/-- **Coppersmith's 1997 bound on the dual exponent.** For every field $F$, the dual matrix
multiplication exponent $\alpha(F)$ of the arithmetic-circuit model satisfies
$\alpha(F) > 0.29462$.

Source: C15b/LG2012 abstract, the previous Coppersmith 1997 record is strict. -/
public theorem coppersmith1997StrictLower :
    ∀ (F : Type u) [Field F], ENNReal.ofReal ((29462 : ℝ) / 100000) < dualCircuitExponent F := by
  intro F _
  exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num [chosenAspect])).mpr
    (by norm_num [chosenAspect])).trans_le
      (le_dualCircuitExponent F (by norm_num [chosenAspect]) (rectangular_circuit_exp_at_aspect F))

end Cslib.Complexity.Algebraic.DualMatrixMultiplicationBoundsWanted
