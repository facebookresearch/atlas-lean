/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Kernels of integral intertwiners

Take integral two by two matrices with `X' T = T X` and `Y' T = T Y`, where `det T ≠ 0`
and no prime divides every entry of `T`. Suppose `X² = nI` and the lower left entry of `X` is
coprime to the difference of its diagonal entries. Modulo each exact prime power in
`|det T|` there is a square root of `n` for which the kernel of `T` is the corresponding
eigenspace of `X`.

For integral square matrices `A, B` of equal size with the same nonzero determinant,
suppose the kernel of `A` is contained in that of `B` modulo each exact prime power in
the absolute determinant. Then there is an integral matrix `G` of determinant one
with `G A = B`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Matrix

local notation "M₂" => Matrix (Fin 2) (Fin 2)

section Pivot

variable {R : Type*} [CommRing R] {T X X' Y Y' : M₂ R}

-- A single row with a unit entry makes the cross product of any two null vectors zero.
private lemma kernel_span (ht : ∃ i j, IsUnit (T i j)) {v : Fin 2 → R} {k : Fin 2}
    (hv : T *ᵥ v = 0) (hu : IsUnit (v k)) {w : Fin 2 → R} (hw : T *ᵥ w = 0) :
    ∃ c : R, w = c • v := by
  obtain ⟨i, j, hj⟩ := ht
  have h := congrFun hv i
  have h' := congrFun hw i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h h'
  have cross : v 0 * w 1 = v 1 * w 0 := by
    apply hj.mul_left_cancel
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · linear_combination w 1 * h - v 1 * h'
    · linear_combination v 0 * h' - w 0 * h
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  refine ⟨b * w k, ?_⟩
  ext l
  apply hu.mul_left_cancel
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc, hb, one_mul]
  fin_cases k <;> fin_cases l <;> simp [mul_comm, cross]

private lemma shift_pivot [IsLocalRing R] (hc : IsCoprime (X 1 0) (X 0 0 - X 1 1))
    (r : R) : ∃ i j, IsUnit ((X - r • (1 : M₂ R)) i j) := by
  obtain ⟨u, v, h⟩ := hc
  have hu : IsUnit (u * X 1 0 + v * (X 0 0 - X 1 1)) := h.symm ▸ isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with ha | hb
  · exact ⟨1, 0, by simpa [one_apply] using (IsUnit.mul_iff.mp ha).2⟩
  have hd : IsUnit ((X 0 0 - r) + -(X 1 1 - r)) := by
    rw [← sub_eq_add_neg, sub_sub_sub_cancel_right]
    exact (IsUnit.mul_iff.mp hb).2
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hd with h₀ | h₁
  · exact ⟨0, 0, by simpa using h₀⟩
  · exact ⟨1, 1, by simpa using h₁.neg⟩

private lemma local_kernel [IsLocalRing R] {n : R}
    (hd : T.det = 0) (ht : ∃ i j, IsUnit (T i j))
    (hx : X' * T = T * X) (hy : Y' * T = T * Y)
    (hs : X * X = n • (1 : M₂ R)) (hc : IsCoprime (X 1 0) (X 0 0 - X 1 1)) :
    (X * Y - Y * X).det = 0 ∧
      ∃ r : R, r ^ 2 = n ∧ ∀ w, T *ᵥ w = 0 ↔ X *ᵥ w = r • w := by
  obtain ⟨i, j, hij⟩ := ht
  let v := ![-T i 1, T i 0]
  have hv : T *ᵥ v = 0 := by
    rw [det_fin_two] at hd
    ext k
    fin_cases k <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply, cons_val_zero, cons_val_one,
        v, mulVec, dotProduct, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination hd | linear_combination -hd
  obtain ⟨k, hu⟩ : ∃ k, IsUnit (v k) := by
    fin_cases j
    · exact ⟨1, hij⟩
    · exact ⟨0, hij.neg⟩
  have span := @kernel_span R _ T ⟨i, j, hij⟩ v k hv hu
  obtain ⟨r, hr⟩ := span (w := X *ᵥ v) (by
    rw [mulVec_mulVec, ← hx, ← mulVec_mulVec, hv, mulVec_zero])
  obtain ⟨s, hs'⟩ := span (w := Y *ᵥ v) (by
    rw [mulVec_mulVec, ← hy, ← mulVec_mulVec, hv, mulVec_zero])
  refine ⟨?_, r, ?_, ?_⟩
  · apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors _ hu.mem_nonZeroDivisors
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hr, hs', mulVec_smul,
      mulVec_smul, hr, hs', smul_comm, sub_self]
  · have he : (r ^ 2) • v = n • v := by
      rw [sq, mul_smul, ← hr, ← mulVec_smul, ← hr, mulVec_mulVec, hs, smul_mulVec, one_mulVec]
    exact hu.mul_right_cancel (congrFun he k)
  · intro w
    constructor
    · intro hw
      obtain ⟨c, rfl⟩ := span hw
      rw [mulVec_smul, hr, smul_comm]
    · intro hw
      have he : (X - r • (1 : M₂ R)) *ᵥ v = 0 := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, hr, sub_self]
      obtain ⟨c, rfl⟩ := kernel_span (shift_pivot hc r) he hu (w := w) (by
        rw [sub_mulVec, smul_mulVec, one_mulVec, hw, sub_self])
      rw [mulVec_smul, hv, smul_zero]

end Pivot

-- Test divisibility using the full prime powers in |d|, including the empty test for |d| = 1.
private lemma dvd_of_local_zero {d a : ℤ} (hd : d ≠ 0)
    (h : ∀ p ∈ d.natAbs.primeFactors, (a : ZMod (p ^ d.natAbs.factorization p)) = 0) :
    d ∣ a := by
  by_cases ha : a = 0
  · exact ha ▸ dvd_zero _
  rw [← Int.natAbs_dvd_natAbs, ← Nat.factorization_prime_le_iff_dvd
    (Int.natAbs_ne_zero.mpr hd) (Int.natAbs_ne_zero.mpr ha)]
  intro p hp
  by_cases hpd : p ∣ d.natAbs
  · rw [← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha), ← Int.natCast_dvd]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (h p (Nat.mem_primeFactors.mpr ⟨hp, hpd, Int.natAbs_ne_zero.mpr hd⟩))
  · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
    exact Nat.zero_le _

variable {T X X' Y Y' : M₂ ℤ}

/-- Let an integral two by two matrix `T` of nonzero determinant intertwine `X,Y` with
`X',Y'`, and suppose no prime divides all entries of `T`. If `X² = nI` and the lower
left entry of `X` is coprime to the difference of its diagonal entries, then `det T`
divides `det (XY - YX)`. Modulo each full prime power in `|det T|`, the kernel of `T`
consists exactly of the vectors on which `X` acts by some fixed square root of `n`. -/
public theorem kernel_eq_eigenspace {n : ℤ} (hd : T.det ≠ 0)
    (ht : ∀ p : ℕ, p.Prime → ∃ i j, ¬(p : ℤ) ∣ T i j)
    (hx : X' * T = T * X) (hy : Y' * T = T * Y)
    (hs : X * X = n • (1 : M₂ ℤ)) (hc : IsCoprime (X 1 0) (X 0 0 - X 1 1)) :
    T.det ∣ (X * Y - Y * X).det ∧
      ∀ p ∈ T.det.natAbs.primeFactors,
        let R := ZMod (p ^ T.det.natAbs.factorization p)
        ∃ r : R, r ^ 2 = (n : R) ∧ ∀ w, (Int.castRingHom R).mapMatrix T *ᵥ w = 0 ↔
          (Int.castRingHom R).mapMatrix X *ᵥ w = r • w := by
  suffices h : ∀ p ∈ T.det.natAbs.primeFactors,
      let R := ZMod (p ^ T.det.natAbs.factorization p)
      ((X * Y - Y * X).det : R) = 0 ∧
        ∃ r : R, r ^ 2 = (n : R) ∧ ∀ w, (Int.castRingHom R).mapMatrix T *ᵥ w = 0 ↔
          (Int.castRingHom R).mapMatrix X *ᵥ w = r • w from
    ⟨dvd_of_local_zero hd fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩
  intro p hp
  obtain ⟨hpp, hpd, hne⟩ := Nat.mem_primeFactors.mp hp
  let e := T.det.natAbs.factorization p
  let : Fact p.Prime := ⟨hpp⟩
  let : NeZero e := ⟨(hpp.factorization_pos_of_dvd hne hpd).ne'⟩
  let f := Int.castRingHom (ZMod (p ^ e))
  have hz : (f.mapMatrix T).det = 0 := by
    rw [← f.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
      (Int.natCast_dvd.mpr (Nat.ordProj_dvd _ _))
  have hu : ∃ i j, IsUnit (f.mapMatrix T i j) := by
    obtain ⟨i, j, hij⟩ := ht p hpp
    refine ⟨i, j, (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr ?_⟩
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact (hpp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hij)).pow_left _
  have hsq : f.mapMatrix X * f.mapMatrix X = (n : ZMod (p ^ e)) • (1 : M₂ _) := by
    rw [← map_mul, hs, map_zsmul, map_one, Int.cast_smul_eq_zsmul]
  have ha : IsCoprime (f.mapMatrix X 1 0) (f.mapMatrix X 0 0 - f.mapMatrix X 1 1) := by
    have h := hc.map f
    rw [map_sub] at h
    exact h
  obtain ⟨hdet, hr⟩ := local_kernel hz hu
    (X' := f.mapMatrix X') (Y' := f.mapMatrix Y') (Y := f.mapMatrix Y)
    (by rw [← map_mul, hx, map_mul]) (by rw [← map_mul, hy, map_mul]) hsq ha
  refine ⟨?_, hr⟩
  change f (X * Y - Y * X).det = 0
  rw [f.map_det, map_sub, map_mul, map_mul, hdet]

/-- Let `A,B` be integral square matrices of the same size and the same nonzero
determinant. Suppose that modulo each full prime power in its absolute value, the kernel
of `A` is contained in that of `B`. Then `B = GA` for an integral matrix `G` of
determinant one. Whenever `A,B` intertwine a common matrix with `Y,Z` respectively,
the same `G` intertwines `Y` with `Z`. -/
public theorem exists_conjugator_of_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℤ} (hd : A.det ≠ 0) (he : B.det = A.det)
    (hk : ∀ p ∈ A.det.natAbs.primeFactors,
      let R := ZMod (p ^ A.det.natAbs.factorization p)
      ∀ w, (Int.castRingHom R).mapMatrix A *ᵥ w = 0 →
        (Int.castRingHom R).mapMatrix B *ᵥ w = 0) :
    ∃ G : Matrix ι ι ℤ, G.det = 1 ∧ G * A = B ∧
      ∀ X Y Z : Matrix ι ι ℤ, Y * A = A * X → Z * B = B * X → Z * G = G * Y := by
  have hdiv (i j) : A.det ∣ (B * A.adjugate) i j := by
    apply dvd_of_local_zero hd
    intro p hp
    let f := Int.castRingHom (ZMod (p ^ A.det.natAbs.factorization p))
    have hz : (f.mapMatrix A).det = 0 := by
      rw [← f.map_det]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
        (Int.natCast_dvd.mpr (Nat.ordProj_dvd _ _))
    have hcol : f.mapMatrix A *ᵥ (f.mapMatrix A).adjugate.col j = 0 := by
      rw [← col_mul_eq_mulVec_col, mul_adjugate, hz, zero_smul]
      rfl
    change f.mapMatrix (B * A.adjugate) i j = 0
    rw [map_mul, f.map_adjugate]
    have h := hk p hp _ hcol
    rw [← col_mul_eq_mulVec_col] at h
    exact congrFun h i
  let G := Matrix.of fun i j => (B * A.adjugate) i j / A.det
  have hG : A.det • G = B * A.adjugate :=
    Matrix.ext fun i j => Int.mul_ediv_cancel' (hdiv i j)
  have ha := (IsRegular.of_ne_zero hd).left
  have hGA : G * A = B := by
    apply ha.matrix
    change A.det • (G * A) = A.det • B
    rw [← Matrix.smul_mul, hG, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, mul_one]
  refine ⟨G, ?_, hGA, ?_⟩
  · apply mul_right_cancel₀ hd
    rw [← det_mul, hGA, he, one_mul]
  · intro X Y Z hY hZ
    apply (isRegular_of_isLeftRegular_det ha).right
    change Z * G * A = G * Y * A
    rw [Matrix.mul_assoc, hGA, hZ, Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hGA]

end MathlibExt.NumberTheory.BoundedTernary
