/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! # The centralizer and conductor of a quadratic Kronecker sum -/

namespace MetaMathlibExt
open Matrix Polynomial
private abbrev Mat :=
  Matrix (Fin 4) (Fin 4) ℤ

private abbrev V :=
  Fin 4 → ℤ

private abbrev K : Mat :=
  !![0, 3, 2, 0; 1, 0, 0, 2; 1, 0, 0, 3; 0, 1, 1, 0]

private def reg (v : V) : Mat :=
  !![v 0, 3 * v 1, 2 * v 2, 6 * v 3;
    v 1, v 0, 2 * v 3, 2 * v 2;
    v 2, 3 * v 3, v 0, 3 * v 1;
    v 3, v 2, v 1, v 0]

private abbrev col (m : Mat) : V := fun i ↦ m i 0

private def mulv (u v : V) : V :=
  ![u 0 * v 0 + 3 * u 1 * v 1 + 2 * u 2 * v 2 + 6 * u 3 * v 3,
    u 0 * v 1 + u 1 * v 0 + 2 * u 2 * v 3 + 2 * u 3 * v 2,
    u 0 * v 2 + 3 * u 1 * v 3 + u 2 * v 0 + 3 * u 3 * v 1,
    u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0]

private lemma regular (u v : V) : reg u * reg v = reg (mulv u v) := by
  ext i j;
  fin_cases i <;> fin_cases j <;> simp [reg, mulv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

private lemma firstCol (v : V) : col (reg v) = v := by ext i; fin_cases i <;> rfl

private lemma central (m : Mat) : m * K = K * m ↔ m = reg (col m) := by
  constructor
  · intro E
    have e00 := congrFun (congrFun E (0 : Fin 4)) (0 : Fin 4)
    have e01 := congrFun (congrFun E (0 : Fin 4)) (1 : Fin 4)
    have e02 := congrFun (congrFun E (0 : Fin 4)) (2 : Fin 4)
    have e03 := congrFun (congrFun E (0 : Fin 4)) (3 : Fin 4)
    have e10 := congrFun (congrFun E (1 : Fin 4)) (0 : Fin 4)
    have e11 := congrFun (congrFun E (1 : Fin 4)) (1 : Fin 4)
    have e12 := congrFun (congrFun E (1 : Fin 4)) (2 : Fin 4)
    have e13 := congrFun (congrFun E (1 : Fin 4)) (3 : Fin 4)
    have e20 := congrFun (congrFun E (2 : Fin 4)) (0 : Fin 4)
    have e21 := congrFun (congrFun E (2 : Fin 4)) (1 : Fin 4)
    have e22 := congrFun (congrFun E (2 : Fin 4)) (2 : Fin 4)
    have e23 := congrFun (congrFun E (2 : Fin 4)) (3 : Fin 4)
    have e30 := congrFun (congrFun E (3 : Fin 4)) (0 : Fin 4)
    have e31 := congrFun (congrFun E (3 : Fin 4)) (1 : Fin 4)
    have e32 := congrFun (congrFun E (3 : Fin 4)) (2 : Fin 4)
    have e33 := congrFun (congrFun E (3 : Fin 4)) (3 : Fin 4)
    simp [K, Matrix.mul_apply,
      Fin.sum_univ_four] at e00 e01 e02 e03 e10 e11 e12 e13 e20 e21 e22 e23 e30 e31 e32 e33
    ext i j; fin_cases i <;> fin_cases j <;> simp [reg, col] <;> omega
  · intro E; rw [E]; ext i j;
    fin_cases i <;> fin_cases j <;> simp [reg, K, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring

private abbrev A :=
  Algebra.adjoin ℤ ({ K } : Set Mat)

private abbrev evenV (v : V) :=
  (v 1 - v 2) % 2 = 0 ∧ v 3 % 2 = 0

private lemma modTwo (v : V) : evenV v ↔ (v 1 : ZMod 2) = v 2 ∧ (v 3 : ZMod 2) = 0 := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero];
  rfl

private lemma parity (v : V) : reg v ∈ A ↔ evenV v := by
  constructor
  · intro h;
    have aux : ∀ m ∈ A, m = reg (col m) ∧ evenV (col m) := by
      intro m H;
      induction H using Algebra.adjoin_induction with
      | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; decide +kernel
      | algebraMap z =>
        constructor
        · change Matrix.scalar (Fin 4) z = reg (col (Matrix.scalar (Fin 4) z)); ext i j;
          fin_cases i <;> fin_cases j <;>
              simp (config := { zeta := true }) only [reg, col, Matrix.scalar_apply,
                Matrix.diagonal_apply, Matrix.of_apply] <;>
            norm_num
        · change evenV (col (Matrix.scalar (Fin 4) z));
          simp only [evenV, col, Matrix.scalar_apply, Matrix.diagonal_apply]; norm_num
      | add x y hx hy ih jh =>
        obtain ⟨X, P⟩ := ih; obtain ⟨Y, Q⟩ := jh; constructor
        · conv_lhs => rw [X, Y]
          ext i j; fin_cases i <;> fin_cases j <;> simp [reg, col] <;> ring
        · dsimp [evenV, col] at P Q ⊢; omega
      | mul x y hx hy ih jh =>
        obtain ⟨X, P⟩ := ih; obtain ⟨Y, Q⟩ := jh
        have F : x * y = reg (mulv (col x) (col y)) := by
          conv_lhs => rw [X, Y]
          rw [regular]
        rw [F, firstCol]; refine ⟨rfl, ?_⟩; rw [modTwo] at P Q ⊢; dsimp [mulv]; push_cast;
        rw [P.1, P.2, Q.1, Q.2];
        constructor <;> ring_nf; norm_num; exact Or.inr (by decide)
    simpa only [firstCol] using (aux _ h).2
  · rintro ⟨B, D⟩; obtain ⟨z, Z⟩ := Int.dvd_of_emod_eq_zero B;
    obtain ⟨t, T⟩ := Int.dvd_of_emod_eq_zero D
    let w := -z; let y := v 1 - 9 * w; let x := v 0 - 5 * t
    have lin (a : ℤ) (F : Mat) (i j : Fin 4) : (a • F) i j = a * F i j := rfl
    have F : reg v = x • (1 : Mat) + y • K + t • K ^ 2 + w • K ^ 3 := by
      ext i j;
      simp only [Matrix.add_apply, lin];
      fin_cases i <;> fin_cases j <;>
          norm_num [reg, K, show (2 : ℕ) = 1 + 1 from rfl, pow_succ, Matrix.mul_apply,
            Fin.sum_univ_four, Matrix.one_apply, x, y, w] <;>
        omega
    have HK : K ∈ A := Algebra.subset_adjoin (Set.mem_singleton _); rw [F];
    exact
      A.add_mem
        (A.add_mem (A.add_mem (A.smul_mem A.one_mem x) (A.smul_mem HK y))
          (A.smul_mem (A.pow_mem HK 2) t))
        (A.smul_mem (A.pow_mem HK 3) w)

private abbrev eps (v : V) : ZMod 2 × ZMod 2 :=
  ((v 1 - v 2 : ℤ), (v 3 : ℤ))

private def defect : V →+ ZMod 2 × ZMod 2
    where
  toFun := eps
  map_zero' := by simp [eps]
  map_add' x y := by ext <;> simp [eps]; ring

private lemma defectZero (v : V) : defect v = 0 ↔ evenV v := by
  change ((_, _) : ZMod 2 × ZMod 2) = (0, 0) ↔ _; rw [Prod.mk.injEq];
  change _ ↔ (v 1 - v 2) % 2 = 0 ∧ v 3 % 2 = 0;
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero];
  rfl

private lemma onto : Function.Surjective defect := by
  rintro ⟨a, b⟩;
  refine ⟨![0, (a.val : ℤ), 0, (b.val : ℤ)], ?_⟩; change eps _ = _; simp [eps]

private lemma conductor (v : V) : (∀ w : V, reg v * reg w ∈ A) ↔ ∀ i, 2 ∣ v i := by
  simp_rw [regular, parity]; constructor
  · intro H
    have a := H ![1, 0, 0, 0]; have b := H ![0, 1, 0, 0]; have c := H ![0, 0, 1, 0];
    have d := H ![0, 0, 0, 1]
    have evenD : (v 3) % 2 = 0 := by simpa [evenV, mulv] using a.2
    have evenC : (v 2) % 2 = 0 := by simpa [evenV, mulv] using b.2
    have evenB : (v 1) % 2 = 0 := by simpa [evenV, mulv] using c.2
    have evenA : (v 0) % 2 = 0 := by simpa [evenV, mulv] using d.2
    intro i; fin_cases i <;> apply Int.dvd_of_emod_eq_zero <;> assumption
  · intro H w; rw [modTwo]; dsimp [mulv]; push_cast;
    have Z (i : Fin 4) : (v i : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (H i);
    simp [Z]

private abbrev E :=
  Subalgebra.centralizer ℤ ({ K } : Set Mat)

private lemma commMem (x : Mat) : x ∈ E ↔ x * K = K * x := by
  simp [E, Subalgebra.mem_centralizer_iff, eq_comm]

private def defectE : E →+ ZMod 2 × ZMod 2
    where
  toFun u := defect (col u.val)
  map_zero' := defect.map_zero
  map_add' x y := defect.map_add (col x.val) (col y.val)

private lemma ontoE : Function.Surjective defectE := by
  intro b; obtain ⟨v, V⟩ := onto b
  refine ⟨⟨reg v, (commMem _).mpr ((central _).mpr (by rw [firstCol]))⟩, ?_⟩;
  change defect (col (reg v)) = b; rw [firstCol, V]

private lemma kernelE :
    defectE.ker = A.toSubmodule.toAddSubgroup.comap E.val.toAddMonoidHom := by
  ext x;
  change defect (col x.val) = 0 ↔ x.val ∈ A; rw [defectZero, ← parity];
  exact ((central _).mp ((commMem _).mp x.property)) ▸ Iff.rfl

/-- **The integral centralizer and conductor of a quadratic Kronecker sum.**
The sum of the regular multiplication matrices of $s=√2$ and $t=√3$, in the basis
$(1,t,s,st)$, generates a proper suborder of its integral centralizer. Every commuting
matrix is multiplication by a unique $a+bt+cs+dst$. It is an integral polynomial in the
sum precisely when $b≡c$ modulo 2 and $d$ is even. The additive quotient is the product
of two groups of order two; the conductor consists of the doubles of the centralizer.

Source: K. Conrad, [*Tensor Products II*](https://kconrad.math.uconn.edu/blurbs/linmultialg/tensorprod2.pdf),
Example 2.4, p. 3, for the matrix and its characteristic polynomial. The integral
centralizer, its polynomial suborder and the conductor are derived here. -/
public theorem the_integral_centralizer_and_conductor_of_the_quadratic_kronecker_sum :
    let K : Matrix (Fin 4) (Fin 4) ℤ := !![0, 3, 2, 0; 1, 0, 0, 2; 1, 0, 0, 3; 0, 1, 1, 0]
    let reg (v : Fin 4 → ℤ) :=
      !![v 0, 3 * v 1, 2 * v 2, 6 * v 3;
        v 1, v 0, 2 * v 3, 2 * v 2;
        v 2, 3 * v 3, v 0, 3 * v 1;
        v 3, v 2, v 1, v 0]
    let A := Algebra.adjoin ℤ ({ K } : Set _);
    let E := Subalgebra.centralizer ℤ ({ K } : Set _)
    (∀ x : Matrix (Fin 4) (Fin 4) ℤ, x * K = K * x ↔ ∃! v, x = reg v) ∧
      (∀ v, reg v ∈ A ↔ (v 1 - v 2) % 2 = 0 ∧ v 3 % 2 = 0) ∧
        Nonempty
            ((↥E ⧸ A.toSubmodule.toAddSubgroup.comap E.val.toAddMonoidHom) ≃+
              ZMod 2 × ZMod 2) ∧
          ∀ v, (∀ x ∈ E, reg v * x ∈ A) ↔ ∀ i, 2 ∣ v i := by
  intro k r a e; refine ⟨?_, parity, ?_, ?_⟩
  · intro x; rw [central]; constructor
    · intro H; exact ⟨col x, H, fun v E ↦ (firstCol v).symm.trans (congrArg col E).symm⟩
    · rintro ⟨v, H, _⟩; rw [H]; change reg v = reg (col (reg v)); rw [firstCol]
  · change Nonempty ((↥E ⧸ _) ≃+ _); rw [← kernelE];
    exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ ontoE⟩
  · intro v; rw [← conductor]; constructor
    · intro H w; exact H _ ((commMem _).mpr ((central _).mpr (by rw [firstCol])))
    · intro H x X; have h := (central _).mp ((commMem _).mp X); exact h ▸ H (col x)

end MetaMathlibExt
