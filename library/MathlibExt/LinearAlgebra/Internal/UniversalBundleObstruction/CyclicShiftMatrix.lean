/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Cyclic shifts and diagonal matrices
-/

namespace MathlibExt.LinearAlgebra.CyclicShiftMatrix.Internal

variable {R : Type*} [CommRing R] {n : ℕ} [NeZero n]

-- The twisted cyclic shift: it sends `e_j` to `e_{j+1}` for `j + 1 < n` and `e_{n-1}` to `u
-- e_0`.
def shift (u : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i : ℕ) = ((j : ℕ) + 1) % n then (if (j : ℕ) + 1 = n then u else 1) else 0

-- The index `(j + k) mod n`.
private def idx (j : Fin n) (k : ℕ) : Fin n := ⟨((j : ℕ) + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩

private theorem shift_mulVec_single (u : R) (j : Fin n) (c : R) :
    (shift u).mulVec (Pi.single j c) = Pi.single (idx j 1) ((if (j : ℕ) + 1 =
      n then u else 1) * c) := by
  classical
  funext i
  simp only [Matrix.mulVec_single, shift, Pi.single_apply, idx]
  by_cases h : (i : ℕ) = ((j : ℕ) + 1) % n
  · have : i = ⟨((j : ℕ) + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := Fin.ext h
    simp [this, mul_comm]
  · have : i ≠ ⟨((j : ℕ) + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := fun e ↦ h (congrArg Fin.val e)
    simp [h, this]

private theorem coeff_succ (u : R) (a : ℕ) :
    (if a % n + 1 = n then u else 1) * u ^ (a / n) = u ^ ((a + 1) / n) := by
  have hn := NeZero.pos n
  have hlt := Nat.mod_lt a hn
  split_ifs with h
  · have hd : n ∣ a + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, h, Nat.mod_self]
    rw [Nat.succ_div_of_dvd hd, pow_succ, mul_comm]
  · have hd : ¬ n ∣ a + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [Nat.succ_div_of_not_dvd hd, one_mul]

private theorem idx_succ (j : Fin n) (k : ℕ) : idx (idx j k) 1 = idx j (k + 1) := by
  apply Fin.ext
  simp only [idx]
  rw [← Nat.add_assoc, Nat.mod_add_mod]

private theorem shift_pow_mulVec_single (u : R) (j : Fin n) (c : R) (k : ℕ) :
    (shift u ^ k).mulVec (Pi.single j c) = Pi.single (idx j k) (u ^ (((j : ℕ) + k) / n) * c) := by
  induction k with
  | zero =>
    have : idx j 0 = j := Fin.ext (by simp [idx, Nat.mod_eq_of_lt j.2])
    rw [pow_zero, Matrix.one_mulVec, this, Nat.add_zero, Nat.div_eq_of_lt j.2, pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, shift_mulVec_single, idx_succ]
    congr 1
    rw [← mul_assoc]
    change (if ((j : ℕ) + k) % n + 1 = n then u else 1) * u ^ (((j : ℕ) + k) / n) * c = _
    rw [coeff_succ, Nat.add_assoc]

-- **The `n`-th power of the shift is `u` times the identity,** for `n ≥ 1`.
theorem shift_pow (u : R) : shift u ^ n = u • (1 : Matrix (Fin n) (Fin n) R) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [shift_pow_mulVec_single]
  have h1 : idx j n = j := Fin.ext (by simp [idx, Nat.mod_eq_of_lt j.2])
  have h2 : ((j : ℕ) + n) / n = 1 := by
    rw [Nat.add_div_right _ (NeZero.pos n), Nat.div_eq_of_lt j.2]
  rw [h1, h2, pow_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  simp [Pi.single_apply]

omit [NeZero n] in
private theorem pow_mod_eq {ζ : R} (hζ : ζ ^ n = 1) (m : ℕ) : ζ ^ (m % n) = ζ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hζ, one_pow, one_mul]

-- The diagonal matrix `diag(z, ζ z, …, ζ^{n-1} z)`.
def twistDiag (ζ z : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i ↦ ζ ^ (i : ℕ) * z

-- **The shift moves `z` to `ζ z`.** If `n ≥ 1` and `ζ ^ n = 1`, then `D(z) S = S D(ζ z)`, where
-- `S` is the twisted shift and `D(z) = diag(z, ζ z, …, ζ^{n-1} z)`.
theorem twistDiag_mul_shift {ζ : R} (hζ : ζ ^ n = 1) (u z : R) :
    (twistDiag ζ z : Matrix (Fin n) (Fin n) R) * shift u = shift u * twistDiag ζ (ζ * z) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, shift_mulVec_single, twistDiag, twistDiag,
    Matrix.diagonal_mulVec_single, Matrix.diagonal_mulVec_single, shift_mulVec_single]
  congr 1
  change ζ ^ (((j : ℕ) + 1) % n) * z * _ = _
  rw [pow_mod_eq hζ, pow_succ]
  ring

omit [NeZero n] in
-- Entrywise change of scalars preserves cyclic shifts.
theorem shift_map {S : Type*} [CommRing S] (f : R →+* S) (u : R) :
    (shift u : Matrix (Fin n) (Fin n) R).map f = shift (f u) := by
  ext i j
  simp only [shift, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

omit [NeZero n] in
-- Entrywise change of scalars preserves the twisted diagonal.
theorem twistDiag_map {S : Type*} [CommRing S] (f : R →+* S) (ζ z : R) :
    (twistDiag ζ z : Matrix (Fin n) (Fin n) R).map f = twistDiag (f ζ) (f z) := by
  ext i j
  simp only [twistDiag, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

-- The inverse of the shift, when `u` is invertible.
def shiftInv (u v : R) : Matrix (Fin n) (Fin n) R := v • shift u ^ (n - 1)

-- A shift with invertible parameter has the displayed right inverse.
theorem shift_mul_shiftInv {u v : R} (huv : u * v = 1) :
    (shift u : Matrix (Fin n) (Fin n) R) * shiftInv u v = 1 := by
  rw [shiftInv, Matrix.mul_smul, ← pow_succ', Nat.sub_add_cancel (NeZero.pos n), shift_pow,
    smul_smul, mul_comm, huv, one_smul]

-- A shift with invertible parameter has the displayed left inverse.
theorem shiftInv_mul_shift {u v : R} (huv : u * v = 1) :
    shiftInv u v * (shift u : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [shiftInv, Matrix.smul_mul, ← pow_succ, Nat.sub_add_cancel (NeZero.pos n), shift_pow,
    smul_smul, mul_comm, huv, one_smul]

section Field

variable {K : Type*} [Field K]

open scoped Classical in
omit [NeZero n] in
-- A subspace invariant under a diagonal matrix with distinct entries contains the coordinate
-- vectors of the support of each of its elements: if `v ∈ A` and `v i ≠ 0` then `e_i ∈ A`.
private theorem single_mem_of_diagonal_invariant (d : Fin n → K) (hd : Function.Injective d)
    (A : Submodule K (Fin n → K)) (hA : ∀ v ∈ A, (Matrix.diagonal d).mulVec v ∈ A) :
    ∀ (m : ℕ) (v : Fin n → K), (Finset.univ.filter fun i ↦ v i ≠ 0).card ≤ m → v ∈ A →
      ∀ i, v i ≠ 0 → Pi.single i (1 : K) ∈ A := by
  classical
  intro m
  induction m with
  | zero =>
    intro v hv _ i hi
    have : i ∈ Finset.univ.filter fun i ↦ v i ≠ 0 := by simp [hi]
    have := Finset.card_pos.mpr ⟨i, this⟩
    omega
  | succ m ih =>
    intro v hv hvA i hi
    by_cases hj : ∃ j, j ≠ i ∧ v j ≠ 0
    · obtain ⟨j, hji, hvj⟩ := hj
      -- `w = D v - d j • v` kills the `j`-coordinate and keeps the `i`-coordinate
      set w : Fin n → K := (Matrix.diagonal d).mulVec v - d j • v with hw
      have hwA : w ∈ A := A.sub_mem (hA v hvA) (A.smul_mem _ hvA)
      have hwk : ∀ l, w l = (d l - d j) * v l := fun l ↦ by
        simp [hw, Matrix.mulVec_diagonal, sub_mul]
      have hsub : (Finset.univ.filter fun l ↦ w l ≠ 0) ⊆
          (Finset.univ.filter fun l ↦ v l ≠ 0).erase j := by
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwk] at hl
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hlj ↦ ?_, right_ne_zero_of_mul hl⟩
        rw [hlj, sub_self, zero_mul] at hl
        exact hl rfl
      have hcard : (Finset.univ.filter fun l ↦ w l ≠ 0).card ≤ m := by
        have h1 := Finset.card_le_card hsub
        have h2 : j ∈ Finset.univ.filter fun l ↦ v l ≠ 0 := by simp [hvj]
        rw [Finset.card_erase_of_mem h2] at h1
        omega
      have hwi : w i ≠ 0 := by
        rw [hwk]
        exact mul_ne_zero (sub_ne_zero.mpr fun h ↦ hji (hd h).symm) hi
      exact ih w hcard hwA i hwi
    · push Not at hj
      have hv' : v = Pi.single i (v i) := by
        funext l
        by_cases hl : l = i
        · subst hl; simp
        · simp [hl, hj l hl]
      have : Pi.single i (1 : K) = (v i)⁻¹ • v := by
        rw [hv']
        funext l
        simp [Pi.single_apply, hi]
      rw [this]
      exact A.smul_mem _ hvA

-- **No common invariant subspace.** A subspace invariant under the shift (with `u ≠ 0`) and under
-- a diagonal matrix with distinct entries is zero or everything.
theorem eq_bot_or_eq_top_of_invariant {u : K} (hu : u ≠ 0) (d : Fin n → K)
    (hd : Function.Injective d) (A : Submodule K (Fin n → K))
    (hS : ∀ v ∈ A, (shift u).mulVec v ∈ A) (hD : ∀ v ∈ A, (Matrix.diagonal d).mulVec v ∈ A) :
    A = ⊥ ∨ A = ⊤ := by
  classical
  by_cases hA : A = ⊥
  · exact Or.inl hA
  right
  obtain ⟨v, hvA, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  have hei := single_mem_of_diagonal_invariant d hd A hD _ v le_rfl hvA i hi
  have hstep : ∀ j, Pi.single j (1 : K) ∈ A → Pi.single (idx j 1) (1 : K) ∈ A := by
    intro j hj
    have h1 := hS _ hj
    rw [shift_mulVec_single, mul_one] at h1
    have hw : (if (j : ℕ) + 1 = n then u else 1) ≠ 0 := by split_ifs <;> simp [hu]
    have : Pi.single (idx j 1) (1 : K) =
        (if (j : ℕ) + 1 = n then u else 1)⁻¹ • Pi.single (idx j 1) (if (j : ℕ) + 1 =
          n then u else 1) := by
      rw [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hw]
    rw [this]
    exact A.smul_mem _ h1
  have hall : ∀ m, Pi.single (idx i m) (1 : K) ∈ A := by
    intro m
    induction m with
    | zero =>
      have : idx i 0 = i := Fin.ext (by simp [idx, Nat.mod_eq_of_lt i.2])
      rw [this]; exact hei
    | succ m ih => rw [← idx_succ]; exact hstep _ ih
  rw [eq_top_iff]
  rintro w -
  have hw : w = ∑ l, w l • Pi.single l (1 : K) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  refine A.sum_mem fun l _ ↦ A.smul_mem _ ?_
  have : idx i ((l : ℕ) + n - (i : ℕ)) = l := by
    apply Fin.ext
    simp only [idx]
    rw [show (i : ℕ) + ((l : ℕ) + n - (i : ℕ)) = (l : ℕ) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt l.2]
  rw [← this]
  exact hall _

end Field

end MathlibExt.LinearAlgebra.CyclicShiftMatrix.Internal
