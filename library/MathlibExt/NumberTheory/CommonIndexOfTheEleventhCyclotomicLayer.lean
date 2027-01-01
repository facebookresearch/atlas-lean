/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-! # The common index at a completely split ternary prime -/

namespace MetaMathlibExt
open Finset Matrix Module Algebra Polynomial NumberField
private abbrev J :=
  Fin 11

private abbrev Z :=
  ZMod (3 ^ 18)

private def occ {q : ℕ} (v : J → Fin q) (s : Finset J) (a : Fin q) :=
  (s.filter (fun i ↦ v i = a)).card

private def pairs {q : ℕ} (v : J → Fin q) (s : Finset J) :=
  ∑ i ∈ s, ∑ j ∈ s, if i < j ∧ v i = v j then 1 else 0

private lemma mass {q : ℕ} (v : J → Fin q) (s : Finset J) :
    pairs v s = ∑ a, (occ v s a).choose 2 := by
  induction s using Finset.induction_on with
  | empty => simp [pairs, occ]
  | @insert x s hx
    ih =>
    let f (i j : J) : ℕ := if i < j ∧ v i = v j then 1 else 0
    have d (j) (H : j ∈ s) : f x j + f j x = if v j = v x then 1 else 0 := by
      have n : j ≠ x := fun T ↦ hx (T ▸ H); dsimp [f]; split_ifs <;> grind
    have L : pairs v (insert x s) = pairs v s + occ v s (v x) := by
      change (∑ i ∈ insert x s, ∑ j ∈ insert x s, f i j) = _;
      simp only [sum_insert hx, sum_add_distrib, show f x x = 0 by simp [f], zero_add];
      change _ = (∑ i ∈ s, ∑ j ∈ s, f i j) + _;
      rw [add_comm (∑ i ∈ s, ∑ j ∈ s, f i j), ← add_assoc]; congr 1;
      rw [← sum_add_distrib, sum_congr rfl d]; simp [occ, Finset.sum_boole]
    have R (a : Fin q) :
      (occ v (insert x s) a).choose 2 =
        (occ v s a).choose 2 + (if v x = a then occ v s a else 0) := by
      by_cases h : v x = a
      · have R : (occ v s a + 1).choose 2 = (occ v s a).choose 2 + occ v s a := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        simpa [occ, Finset.filter_insert, h, hx] using R
      · simp [occ, Finset.filter_insert, h]
    rw [L, ih]; simp_rw [R, sum_add_distrib]; simp

private def bal {q : ℕ} (v : J → Fin q) (b : ℕ) :=
  ∀ a, occ v univ a = b ∨ occ v univ a = b + 1

private lemma countBound {q b target : ℕ} (v : J → Fin q)
    (h : q * b * (b + 1) + 2 * target = 2 * b * 11) :
    target ≤ pairs v univ ∧ (pairs v univ = target ↔ bal v b) := by
  let c := occ v univ
  have total : ∑ a, c a = 11 := by
    simpa [c, occ] using
      sum_card_fiberwise_eq_card_filter (univ : Finset J) (univ : Finset (Fin q)) v
  have bin (k : ℕ) : 2 * k.choose 2 + k = k * k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith
  let f (a : Fin q) := 2 * b * c a + c a
  let g (a : Fin q) := 2 * (c a).choose 2 + c a + b * (b + 1)
  have le (a) : f a ≤ g a := by
    dsimp [f, g]; have B := bin (c a); zify at B ⊢; rcases le_or_gt (c a) b with H | H
    · nlinarith [Int.mul_nonneg (show 0 ≤ (b : ℤ) - c a by omega)
          (show 0 ≤ (b : ℤ) + 1 - c a by omega)]
    · nlinarith [Int.mul_nonneg (show 0 ≤ (c a : ℤ) - b by omega)
          (show 0 ≤ (c a : ℤ) - b - 1 by omega)]
  have eq (a) : f a = g a ↔ c a = b ∨ c a = b + 1 := by
    dsimp [f, g]; have B := bin (c a); zify at B ⊢; constructor
    · intro H
      have T : ((c a : ℤ) - b) * ((c a : ℤ) - b - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp T with T | T <;> omega
    · rintro (H | H) <;> nlinarith
  have F : ∑ a, f a = 2 * b * 11 + 11 := by simp only [f, sum_add_distrib, ← mul_sum, total]
  have G : ∑ a, g a = 2 * pairs v univ + 11 + q * (b * (b + 1)) := by
    rw [mass];
    simp only [g, sum_add_distrib, ← mul_sum, total, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul];
    dsimp [c]; ring
  have L := Finset.sum_le_sum (s := univ) (fun a _ ↦ le a); rw [F, G] at L;
  rw [Nat.mul_assoc] at h
  refine ⟨by omega, ?_⟩; have T := Finset.sum_eq_sum_iff_of_le (s := univ) (fun a _ ↦ le a);
  rw [F, G] at T;
  simpa only [mem_univ, forall_const, eq, bal, c] using
    (show pairs v univ = target ↔ ∀ a, f a = g a from
      (by
        constructor
        · intro H; exact fun a ↦ T.mp (by omega) a (mem_univ _)
        · intro H; have W := T.mpr (fun a _ ↦ H a); omega))

private def color (q : ℕ) [NeZero q] (v : J → ℤ) (i : J) : Fin q :=
  ⟨(v i : ZMod q).val, ZMod.val_lt _⟩

private lemma sameColor (q : ℕ) [NeZero q] (v : J → ℤ) (i j : J) :
    color q v i = color q v j ↔ q ∣ (v j - v i).natAbs := by
  rw [← Int.natCast_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub]; constructor
  · intro h; exact ZMod.val_injective _ (congrArg Fin.val h)
  · intro h; apply Fin.ext; exact congrArg ZMod.val h

private abbrev acc (f : J → J → ℕ) :=
  ∑ i, ∑ j ∈ Ioi i, f i j

private def hit (q : ℕ) [NeZero q] (v : J → ℤ) (i j : J) :=
  if color q v i = color q v j then 1 else 0

private lemma accHit (q : ℕ) [NeZero q] (v : J → ℤ) :
    acc (hit q v) = pairs (color q v) univ := by
  unfold acc pairs; apply sum_congr rfl;
  intro i _; rw [show Ioi i = univ.filter (i < ·) by ext j; simp]; rw [sum_filter];
  apply sum_congr rfl; intro j _; simp only [hit]; split_ifs <;> tauto

private lemma valFormula {v : J → ℤ} (H : Function.Injective v) :
    ((Matrix.vandermonde v).det).natAbs.factorization 3 =
      acc (fun i j ↦ (v j - v i).natAbs.factorization 3) := by
  have d {i j : J} (h : j ∈ Ioi i) : (v j - v i).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero, sub_ne_zero]; exact H.ne (mem_Ioi.mp h).ne'
  rw [Matrix.det_vandermonde]; simp only [← Int.natAbsHom_apply, map_prod];
  change (∏ i : J, ∏ j ∈ Ioi i, (v j - v i).natAbs).factorization 3 = _;
  rw [Nat.factorization_prod_apply (g := fun i : J ↦ ∏ j ∈ Ioi i, (v j - v i).natAbs)
      (fun i _ ↦ prod_ne_zero_iff.mpr (fun j h ↦ d h))];
  apply sum_congr rfl; intro i _; exact Nat.factorization_prod_apply (fun j h ↦ d h)

private lemma localIndex (v : J → ℤ) :
    3 ^ 17 ∣ (Matrix.vandermonde v).det.natAbs ∧
      (¬3 ^ 18 ∣ (Matrix.vandermonde v).det.natAbs ↔
        bal (color 3 v) 3 ∧ bal (color 9 v) 1 ∧ Function.Injective (color 27 v)) := by
  by_cases V : Function.Injective v
  swap
  · have z := not_ne_iff.mp (fun D ↦ V (Matrix.det_vandermonde_ne_zero_iff.mp D)); rw [z];
    simp only [Int.natAbs_zero, dvd_zero, true_and, not_true_eq_false, false_iff];
    rintro ⟨_, _, h⟩; apply V; intro i j E; apply h; apply Fin.ext;
    exact congrArg (fun n : ℤ ↦ (n : ZMod 27).val) E
  let t (i j : J) := (v j - v i).natAbs.factorization 3
  have p3 : Nat.Prime 3 := by decide
  have d {i j : J} (H : i < j) : (v j - v i).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (V.ne H.ne'))
  have test (n : ℕ) {i j : J} (H : i < j) :
    color (3 ^ n) v i = color (3 ^ n) v j ↔ n ≤ t i j :=
    (sameColor _ ..).trans (p3.pow_dvd_iff_le_factorization (d H))
  let h (i j : J) := hit 3 v i j + hit 9 v i j
  have digit {i j : J} (L : i < j) :
    h i j ≤ t i j ∧ (h i j = t i j ↔ color 27 v i ≠ color 27 v j) := by
    have a := test 1 L;
    have b := test 2 L; have c := test 3 L;
    change (color 3 v i = color 3 v j ↔ 1 ≤ t i j) at a;
    change (color 9 v i = color 9 v j ↔ 2 ≤ t i j) at b;
    change (color 27 v i = color 27 v j ↔ 3 ≤ t i j) at c; dsimp only [h, hit];
    simp only [ne_eq, c, a, b]; split_ifs <;> omega
  have le (i : J) : ∑ j ∈ Ioi i, h i j ≤ ∑ j ∈ Ioi i, t i j :=
    sum_le_sum (fun j J ↦ (digit (mem_Ioi.mp J)).1)
  have LE : acc h ≤ acc t := sum_le_sum (fun i _ ↦ le i)
  have EQ : acc h = acc t ↔ Function.Injective (color 27 v) := by
    rw [Finset.sum_eq_sum_iff_of_le (fun i _ ↦ le i)]; simp only [mem_univ, forall_const];
    constructor
    · intro A i j H; by_contra! ne; rcases lt_or_gt_of_ne ne with L | L
      · have C :=
          (sum_eq_sum_iff_of_le (fun j J ↦ (digit (i := i) (j := j) (mem_Ioi.mp J)).1)).mp
            (A i) j (mem_Ioi.mpr L);
        exact (digit L).2.mp C H
      · have C :=
          (sum_eq_sum_iff_of_le (fun i I ↦ (digit (i := j) (j := i) (mem_Ioi.mp I)).1)).mp
            (A j) i (mem_Ioi.mpr L);
        exact (digit L).2.mp C H.symm
    · intro A i; apply sum_congr rfl; intro j J;
      exact (digit (mem_Ioi.mp J)).2.mpr (A.ne (mem_Ioi.mp J).ne)
  have eqH : acc h = pairs (color 3 v) univ + pairs (color 9 v) univ := by
    dsimp only [acc, h]; simp only [sum_add_distrib]; rw [← accHit, ← accHit]
  have a := countBound (b := 3) (target := 15) (color 3 v) (by decide);
  have b := countBound (b := 1) (target := 2) (color 9 v) (by decide)
  have z : (Matrix.vandermonde v).det.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr V)
  rw [p3.pow_dvd_iff_le_factorization z, p3.pow_dvd_iff_le_factorization z, valFormula V];
  change 17 ≤ acc t ∧ _; rw [← a.2, ← b.2, ← EQ]; change 17 ≤ acc t ∧ (¬18 ≤ acc t ↔ _);
  have LA := a.1; have LB := b.1; omega

private noncomputable abbrev ix {R : Type*} [CommRing R] (a : R) :=
  (Algebra.adjoin ℤ { a }).toSubmodule.toAddSubgroup.index

private abbrev cols {R : Type*} [CommRing R] (a : R) (j : J) :=
  a ^ j.val

private lemma indexDet {R : Type*} [CommRing R] (b : Module.Basis J ℤ R) (a : R) :
    ix a = (b.toMatrix (cols a)).det.natAbs := by
  classical
  let M := b.toMatrix (cols a); let S := (Algebra.adjoin ℤ { a }).toSubmodule
  let A := Algebra.leftMulMatrix b a
  have E :
    (Finset.range A.charpoly.natDegree).image (fun n ↦ a ^ n) = (univ.image (cols a)) := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; ext x;
    simp only [Finset.mem_image, mem_range, mem_univ, true_and];
    exact ⟨fun ⟨i, H, E⟩ ↦ ⟨⟨i, H⟩, E⟩, fun ⟨i, E⟩ ↦ ⟨_, i.isLt, E⟩⟩
  have span : Submodule.span ℤ (Set.range (cols a)) = S := by
    have H :=
      Submodule.span_range_natDegree_eq_adjoin A.charpoly_monic
        (Algebra.aeval_charpoly_leftMulMatrix b a);
    rw [E] at H; simpa [S] using H
  by_cases H : M.det = 0
  · rw [H, Int.natAbs_zero]; by_contra! nz
    have V (i : J) : ∃ c : J → ℤ, ∑ j, c j • cols a j = (ix a) • b i := by
      have D := S.toAddSubgroup.nsmul_index_mem (b i); change ix a • b i ∈ S at D;
      rw [← span, Submodule.mem_span_range_iff_exists_fun] at D; exact D
    choose c C using V; let N : Matrix J J ℤ := of fun j i ↦ c i j
    have mn : M * N = (ix a : ℤ) • (1 : Matrix J J ℤ) := by
      ext i j; rw [Matrix.mul_apply]; let g := b.coord i
      have V : ∑ l, c j l • cols a l = (ix a : ℤ) • b j := by
        simpa only [natCast_zsmul] using C j
      have T := congrArg g V; rw [map_sum, g.map_smul] at T; simp_rw [g.map_smul] at T
      by_cases e : i = j <;>
        simpa [g, M, N, Basis.toMatrix_apply, Basis.repr_self_apply, Matrix.one_apply, e,
          Ne.symm, mul_comm] using T
    have P := congrArg Matrix.det mn;
    rw [Matrix.det_mul, H, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at P;
    exact (pow_ne_zero 11 (Int.natCast_ne_zero.mpr nz)) P.symm
  · have li : LinearIndependent ℤ (cols a) :=
      LinearIndependent.of_comp b.equivFun.toLinearMap
        (Matrix.linearIndependent_cols_of_det_ne_zero H)
    let B := Module.Basis.span li; let _ := Module.Free.of_basis b;
    let _ := Module.Finite.of_basis b
    have V := Submodule.natAbs_det_basis_change b (Submodule.span ℤ (Set.range (cols a))) B
    rw [← show Nat.card (R ⧸ S) = ix a from rfl, ← span, ← V, Module.Basis.det_apply];
    have E : (Subtype.val ∘ ⇑B) = cols a := by
      funext i;
      exact congrArg Subtype.val (Module.Basis.span_apply li i)
    rw [E]

private lemma matrixSplit {R : Type*} [CommRing R] (b : Module.Basis J ℤ R)
    (φ : R →+* (J → Z)) (S : Function.Surjective φ) :
    ∃ u : Z,
      IsUnit u ∧
        ∀ a : R,
          u * ((b.toMatrix (cols a)).det : ℤ) = Matrix.det (Matrix.vandermonde (φ a)) := by
  let M : Matrix J J Z := of fun i j ↦ φ (b j) i
  have ev (a : R) : M.mulVec (fun i ↦ ((b.repr a) i : Z)) = φ a := by
    have H := congrArg φ (b.sum_repr a); funext i; have T := congrFun H i;
    simp only [map_sum, Finset.sum_apply, zsmul_eq_mul] at T;
    simpa [Matrix.mulVec, dotProduct, M, map_mul, map_intCast, Pi.mul_apply, mul_comm] using T
  have U : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_surjective_iff_isUnit.mp
        (fun v ↦ by obtain ⟨a, h⟩ := S v; exact ⟨_, (ev a).trans h⟩))
  refine ⟨_, U, ?_⟩; intro a
  have V :
    M * (Int.castRingHom Z).mapMatrix (b.toMatrix (cols a)) = Matrix.vandermonde (φ a) := by
    ext i j; have H := congrFun (ev (a ^ j.val)) i; rw [map_pow φ, Pi.pow_apply] at H; exact H
  have H := congrArg Matrix.det V; rw [Matrix.det_mul, ← RingHom.map_det] at H; exact H

private lemma divCast (n : ℕ) (h : n ≤ 18) (x : ℤ) :
    (3 ^ n : Z) ∣ (x : Z) ↔ 3 ^ n ∣ x.natAbs := by
  rw [← Int.natCast_dvd, Int.natCast_pow]; change (3 ^ n : Z) ∣ (x : Z) ↔ (3 : ℤ) ^ n ∣ x
  constructor
  · rintro ⟨z, C⟩; obtain ⟨t, rfl⟩ := ZMod.intCast_surjective z;
    have E : (x : Z) = (((3 : ℤ) ^ n * t : ℤ) : Z) := by push_cast; exact C
    have D := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp E;
    have L : (3 : ℤ) ^ n ∣ (3 : ℤ) ^ n * t - x :=
      (pow_dvd_pow 3 h).trans (by exact_mod_cast D)
    exact (dvd_sub_right (dvd_mul_right _ _)).mp L
  · rintro ⟨z, rfl⟩; exact ⟨z, by push_cast; rfl⟩

private def digits {R : Type*} [CommRing R] (φ : R →+* (J → Z)) (a : R) (i : J) : ℤ :=
  (φ a i).val

private lemma transported {R : Type*} [CommRing R] (b : Module.Basis J ℤ R)
    (φ : R →+* (J → Z)) (S : Function.Surjective φ) (a : R) (n : ℕ) (N : n ≤ 18) :
    3 ^ n ∣ ix a ↔ 3 ^ n ∣ (Matrix.vandermonde (digits φ a)).det.natAbs := by
  obtain ⟨u, U, T⟩ := matrixSplit b φ S; rw [indexDet b, ← divCast n N, ← divCast n N]
  have H :
    (Int.castRingHom Z).mapMatrix (Matrix.vandermonde (digits φ a)) =
      Matrix.vandermonde (φ a) :=
    by ext i j; simp [Matrix.vandermonde_apply, digits]
  have P := congrArg Matrix.det H; rw [← RingHom.map_det] at P;
  change ((Matrix.vandermonde (digits φ a)).det : Z) = _ at P; rw [P, ← T, U.dvd_mul_left]

private lemma exactCommon {R : Type*} [CommRing R] (b : Module.Basis J ℤ R)
    (φ : R →+* (J → Z)) (surj : Function.Surjective φ)
    (support : ∀ q : ℕ, q.Prime → q ≠ 3 → ∃ a : R, ¬q ∣ ix a) :
    Nat.setGcd (Set.range (ix (R := R))) = 3 ^ 17 ∧
      (∃ x : R, (∀ i : J, φ x i = i.val) ∧ 3 ^ 17 ∣ ix x ∧ ¬3 ^ 18 ∣ ix x) ∧
        ∀ x : R,
          3 ^ 17 ∣ ix x ∧
            (¬3 ^ 18 ∣ ix x ↔
              bal (color 3 (digits φ x)) 3 ∧
                bal (color 9 (digits φ x)) 1 ∧ Function.Injective (color 27 (digits φ x))) := by
  have each (x : R) := localIndex (digits φ x)
  have ctx (x : R) :
    3 ^ 17 ∣ ix x ∧
      (¬3 ^ 18 ∣ ix x ↔
        bal (color 3 (digits φ x)) 3 ∧
          bal (color 9 (digits φ x)) 1 ∧ Function.Injective (color 27 (digits φ x))) :=
    by
    rw [transported b φ surj x 17 (by decide), transported b φ surj x 18 (by decide)];
    exact each x
  obtain ⟨x, X⟩ := surj (fun i : J ↦ (i.val : Z));
  have V : digits φ x = fun i ↦ (i.val : ℤ) := by
    funext i; dsimp [digits];
    rw [X, ZMod.val_natCast_of_lt (by have := i.isLt; omega)]
  have cert :
    bal (color 3 (fun i : J ↦ (i.val : ℤ))) 3 ∧
      bal (color 9 (fun i : J ↦ (i.val : ℤ))) 1 ∧
        Function.Injective (color 27 (fun i : J ↦ (i.val : ℤ))) :=
    by unfold bal Function.Injective; decide +kernel
  have W := (ctx x).2.mpr (V ▸ cert)
  let g := Nat.setGcd (Set.range (ix (R := R)))
  have lo : 3 ^ 17 ∣ g := Nat.dvd_setGcd_iff.mpr (by rintro _ ⟨a, rfl⟩; exact (ctx a).1)
  have gx {a : R} : g ∣ ix a := Nat.setGcd_dvd_of_mem (Set.mem_range_self _)
  have hi : ¬3 ^ 18 ∣ g := fun h ↦ W (h.trans gx)
  have gp :=
    Nat.eq_prime_pow_of_unique_prime_dvd (n := g) (p := 3) (fun h ↦ hi (h ▸ dvd_zero _))
      (fun {q} Q D ↦ by by_contra! H; obtain ⟨a, A⟩ := support q Q H; exact A (D.trans gx))
  change g = _ ∧ _; refine ⟨?_, ⟨x, congrFun X, (ctx x).1, W⟩, ctx⟩; rw [gp] at lo hi ⊢;
  have H : 1 < 3 := by decide
  rw [Nat.pow_dvd_pow_iff_le_right H] at lo hi; congr 1; omega

/-- **The common index of the degree-eleven field of conductor 121.**

In the degree-eleven subfield of the 121st cyclotomic field, 3 is completely split and no other
prime divides every power-order index. Use these two arithmetic inputs, expressing the splitting
by the eleven residue coordinates modulo $3^{18}$. The gcd of the indices is exactly $3^{17}$.
There is an integer with coordinates $0,1,\ldots,10$ at this level whose index has precisely
17 factors of three. Its global index need not be $3^{17}$.

For any integer, the minimum exponent occurs exactly when the occupancies modulo 3 are three or
four, the occupancies modulo 9 are one or two, and its eleven coordinates are distinct modulo 27.
The formula includes nongenerators: when the additive subgroup generated by the powers of the
integer has infinite index, the index convention gives zero, which contributes zero to the gcd.

Source: Keith Conrad, [Dedekind's Index Theorem](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf#page=15),
Corollary 5.12 and Example 5.13. The exact exponent and the equality criterion are derived here. -/
public theorem common_index_degree_eleven_conductor_121
    (K : IntermediateField ℚ (CyclotomicField 121 ℚ)) (degree : Module.finrank ℚ K = 11)
    (split : (𝓞 K ⧸ Ideal.span {((3 : 𝓞 K) ^ 18)}) ≃+* (Fin 11 → ZMod (3 ^ 18)))
    (support :
      ∀ q : ℕ,
        q.Prime →
          q ≠ 3 → ∃ a : 𝓞 K, ¬q ∣ (Algebra.adjoin ℤ { a }).toSubmodule.toAddSubgroup.index) :
    let idx (x : 𝓞 K) := (Algebra.adjoin ℤ { x }).toSubmodule.toAddSubgroup.index
    let φ := split.toRingHom.comp (Ideal.Quotient.mk _)
    let v (x : 𝓞 K) (i : Fin 11) : ℤ := (φ x i).val
    let freq (x : 𝓞 K) (m : ℕ) (y : ZMod m) :=
      (Finset.univ.filter (fun i : Fin 11 ↦ (v x i : ZMod m) = y)).card
    Nat.setGcd (Set.range idx) = 3 ^ 17 ∧
      (∃ x : 𝓞 K, (∀ i : Fin 11, φ x i = i.val) ∧ 3 ^ 17 ∣ idx x ∧ ¬3 ^ 18 ∣ idx x) ∧
        ∀ x : 𝓞 K,
          3 ^ 17 ∣ idx x ∧
            (¬3 ^ 18 ∣ idx x ↔
              (∀ y : ZMod 3, freq x 3 y = 3 ∨ freq x 3 y = 4) ∧
                (∀ y : ZMod 9, freq x 9 y = 1 ∨ freq x 9 y = 2) ∧
                  Function.Injective (fun i ↦ (v x i : ZMod 27))) := by
  let φ := split.toRingHom.comp (Ideal.Quotient.mk _);
  have S : Function.Surjective φ := split.surjective.comp Ideal.Quotient.mk_surjective
  let b :=
    Module.finBasisOfFinrankEq ℤ (𝓞 K) ((NumberField.RingOfIntegers.rank K).trans degree)
  obtain ⟨H, W, T⟩ := exactCommon b φ S support; refine ⟨H, W, ?_⟩; intro x;
  obtain ⟨D, E⟩ := T x; refine ⟨D, E.trans ?_⟩
  have B (m k : ℕ) [NeZero m] :
    bal (color m (digits φ x)) k ↔
      ∀ y : ZMod m,
        let n := (Finset.univ.filter (fun i : J ↦ (digits φ x i : ZMod m) = y)).card;
        n = k ∨ n = k + 1 := by
    have F (y : ZMod m) :
      occ (color m (digits φ x)) univ ⟨y.val, y.val_lt⟩ =
        (Finset.univ.filter (fun i : J ↦ (digits φ x i : ZMod m) = y)).card :=
      by
      unfold occ; apply congrArg Finset.card; ext i;
      simp [color, Fin.ext_iff, (ZMod.val_injective m).eq_iff]
    constructor
    · intro h y; rw [← F]; exact h _
    · intro h y;
      have e : (⟨((y.val : ZMod m)).val, ZMod.val_lt _⟩ : Fin m) = y :=
        Fin.ext (ZMod.val_natCast_of_lt y.isLt);
      rw [← e, F]; exact h _
  refine and_congr (B 3 3) (and_congr (B 9 1) ?_)
  constructor
  · intro h i j H; apply h; apply Fin.ext; exact congrArg ZMod.val H
  · intro h i j H; exact h (ZMod.val_injective _ (congrArg Fin.val H))

private lemma coordEval {R T : Type*} [CommRing R] [CommRing T] (b : Module.Basis J ℤ R)
    (f : R →+* (J → T)) (x : R) :
    (Matrix.of (fun i j ↦ f (b j) i)).mulVec (fun i ↦ ((b.repr x) i : T)) = f x := by
  have H := congrArg f (b.sum_repr x); funext i; have V := congrFun H i
  simp only [map_sum, Finset.sum_apply, zsmul_eq_mul] at V
  simpa [Matrix.mulVec, dotProduct, map_mul, map_intCast, Pi.mul_apply, mul_comm] using V

private lemma vpProd {ι : Type*} (s : Finset ι) (f : ι → ℤ_[3]) (H : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).valuation = ∑ i ∈ s, (f i).valuation := by
  classical
    induction s using Finset.induction_on with
  | empty => simp
  | insert x s X ih =>
    rw [prod_insert X, sum_insert X,
      PadicInt.valuation_mul (H _ (mem_insert_self ..))
        (Finset.prod_ne_zero_iff.mpr (fun i I ↦ H i (mem_insert_of_mem I))),
      ih (fun i I ↦ H i (mem_insert_of_mem I))]

/-- **The local index is a sum of distances in valuation.**

For the eleven integral 3-adic coordinates of a completely split degree-eleven order, the
3-adic valuation of a nonzero power-order index is the sum of the valuations of the 55 pairwise
differences. Surjectivity of the residue coordinates suffices; no basis is assumed to map to the
standard coordinate vectors. -/
public theorem common_index_split_ternary_valuation {R : Type*} [CommRing R]
    (b : Module.Basis (Fin 11) ℤ R) (φ : R →+* (Fin 11 → ℤ_[3]))
    (red : Function.Surjective (fun x i ↦ PadicInt.toZMod (φ x i))) (a : R)
    (h : (Algebra.adjoin ℤ { a }).toSubmodule.toAddSubgroup.index ≠ 0) :
    ((↑(Algebra.adjoin ℤ { a }).toSubmodule.toAddSubgroup.index : ℤ_[3])).valuation =
      ∑ i, ∑ j ∈ Finset.Ioi i, (φ a j - φ a i).valuation := by
  let M : Matrix J J ℤ_[3] := of fun i j ↦ φ (b j) i
  let ρ := PadicInt.toZMod (p := 3);
  let f : R →+* (J → ZMod 3) := RingHom.pi (fun i ↦ ρ.comp ((Pi.evalRingHom _ i).comp φ))
  have sur : Function.Surjective f := red
  have U : IsUnit ((ρ.mapMatrix M).det) :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_surjective_iff_isUnit.mp
        (fun v ↦ by obtain ⟨x, rfl⟩ := sur v; exact ⟨_, coordEval b f x⟩))
  rw [← RingHom.map_det] at U
  have unit : IsUnit M.det := by
    by_contra A;
    have H : M.det ∈ IsLocalRing.maximalIdeal ℤ_[3] := A;
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at H; exact U.ne_zero H
  let G := b.toMatrix (cols a);
  have D : M * (Int.castRingHom ℤ_[3]).mapMatrix G = Matrix.vandermonde (φ a) := by
    apply Matrix.ext; intro i j; have H := congrFun (coordEval b φ (a ^ j.val)) i;
    rw [map_pow φ, Pi.pow_apply] at H; exact H
  have E := congrArg Matrix.det D; rw [Matrix.det_mul, ← RingHom.map_det] at E
  have dg : G.det ≠ 0 := by
    intro Z; apply h; change ix a = 0;
    rw [indexDet b, show (b.toMatrix (cols a)).det = 0 from Z]; rfl
  have nz : ((G.det : ℤ) : ℤ_[3]) ≠ 0 := Int.cast_ne_zero.mpr dg
  have V : (Matrix.vandermonde (φ a)).det ≠ 0 := E ▸ mul_ne_zero unit.ne_zero nz
  have inj := Matrix.det_vandermonde_ne_zero_iff.mp V
  have uv : M.det.valuation = 0 := by
    obtain ⟨w, W⟩ := isUnit_iff_exists_inv.mp unit;
    have wn := right_ne_zero_of_mul_eq_one W; have H := congrArg PadicInt.valuation W;
    rw [PadicInt.valuation_mul unit.ne_zero wn, PadicInt.valuation_one] at H; omega
  change M.det * (G.det : ℤ_[3]) = _ at E
  have H := congrArg PadicInt.valuation E
  rw [PadicInt.valuation_mul unit.ne_zero nz, uv, zero_add, Matrix.det_vandermonde,
    vpProd _ _
      (fun i _ ↦
        prod_ne_zero_iff.mpr (fun j J ↦ sub_ne_zero.mpr (inj.ne (mem_Ioi.mp J).ne')))] at H
  simp_rw [vpProd _ _ (fun j J ↦ sub_ne_zero.mpr (inj.ne (mem_Ioi.mp J).ne'))] at H
  change ((ix a : ℕ) : ℤ_[3]).valuation = _; rw [indexDet b];
  suffices ((G.det.natAbs : ℤ_[3])).valuation = ((G.det : ℤ_[3])).valuation by
    exact this.trans H
  rcases Int.natAbs_eq G.det with A | A
  · exact congrArg (fun x : ℤ ↦ (x : ℤ_[3]).valuation) A.symm
  · have V := congrArg (fun x : ℤ ↦ (x : ℤ_[3])) A;
    simp only [Int.cast_neg, Int.cast_natCast] at V; rw [V];
    rw [show (-((G.det.natAbs : ℕ) : ℤ_[3])) = (-1) * ((G.det.natAbs : ℕ) : ℤ_[3]) by ring,
      PadicInt.valuation_mul (by simp) (by exact_mod_cast (Int.natAbs_ne_zero.mpr dg))]
    have negOne :=
      PadicInt.valuation_mul (show (-1 : ℤ_[3]) ≠ 0 by simp) (show (-1 : ℤ_[3]) ≠ 0 by simp)
    rw [neg_one_mul, neg_neg, PadicInt.valuation_one] at negOne; omega

end MetaMathlibExt
