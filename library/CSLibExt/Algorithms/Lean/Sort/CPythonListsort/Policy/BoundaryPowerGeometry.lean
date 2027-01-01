/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Equivalence.PowerloopResults
public import Mathlib

@[expose] public section

/-!
# Boundary-power geometry

This file proves the three-run geometry used by CPython's PowerSort policy.
The public theorem is stated for the actual finite-width `powerloop`; the
proof transfers each call to its canonical quotient-bit characterization.
-/

namespace CPythonListsort

/-- A natural number in the admitted list-size range is represented exactly
by the selected 64-bit `Py_ssize_t` model. -/
private theorem ofNat64_toNat_of_le_pyListMax {x : Nat}
    (hx : x ≤ PY_LIST_MAX) :
    (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [pyListMax_eq] at hx
  norm_num at hx ⊢
  omega

/-- Values in the admitted list-size range are signed-nonnegative after the
exact `BitVec.ofNat 64` conversion. -/
private theorem ofNat64_nonnegative_of_le_pyListMax {x : Nat}
    (hx : x ≤ PY_LIST_MAX) :
    PySSize.Nonnegative (BitVec.ofNat 64 x) := by
  rw [PySSize.Nonnegative, BitVec.msb_eq_false_iff_two_mul_lt]
  rw [ofNat64_toNat_of_le_pyListMax hx]
  rw [pyListMax_eq] at hx
  norm_num at hx ⊢
  omega

/-- Ordinary natural-number run geometry below `PY_LIST_MAX` supplies every
finite-width premise required by `powerloopResult`. -/
theorem validPowerloopInput_ofNat {s u v n : Nat}
    (hu : 0 < u) (hv : 0 < v)
    (hfits : s + u + v ≤ n) (hnmax : n ≤ PY_LIST_MAX) :
    ValidPowerloopInput (BitVec.ofNat 64 s) (BitVec.ofNat 64 u)
      (BitVec.ofNat 64 v) (BitVec.ofNat 64 n) := by
  have hs : s ≤ PY_LIST_MAX := by omega
  have huMax : u ≤ PY_LIST_MAX := by omega
  have hvMax : v ≤ PY_LIST_MAX := by omega
  refine ⟨ofNat64_nonnegative_of_le_pyListMax hs,
    ofNat64_nonnegative_of_le_pyListMax huMax,
    ofNat64_nonnegative_of_le_pyListMax hvMax,
    ofNat64_nonnegative_of_le_pyListMax hnmax, ?_, ?_, ?_, ?_⟩
  · rwa [ofNat64_toNat_of_le_pyListMax huMax]
  · rwa [ofNat64_toNat_of_le_pyListMax hvMax]
  · rw [ofNat64_toNat_of_le_pyListMax hs,
      ofNat64_toNat_of_le_pyListMax huMax,
      ofNat64_toNat_of_le_pyListMax hvMax,
      ofNat64_toNat_of_le_pyListMax hnmax]
    exact hfits
  · rwa [ofNat64_toNat_of_le_pyListMax hnmax]

/-- The scaled quotient whose low bit is `powerloopQuotientBit`. -/
private def scaledQuotient (x n k : Nat) : Nat :=
  2 ^ k * x / n

private theorem scaledQuotient_mod_two (x n k : Nat) :
    scaledQuotient x n k % 2 = powerloopQuotientBit x n k := by
  rfl

/-- Removing the low bit of the next scaled quotient recovers the preceding
scaled quotient. -/
private theorem scaledQuotient_succ_div_two (x n k : Nat) :
    scaledQuotient x n (k + 1) / 2 = scaledQuotient x n k := by
  unfold scaledQuotient
  rw [Nat.div_div_eq_div_mul]
  rw [pow_succ]
  have htwo : 0 < (2 : Nat) := by omega
  calc
    2 ^ k * 2 * x / (n * 2) = 2 * (2 ^ k * x) / (2 * n) := by
      congr 1 <;> ring
    _ = 2 ^ k * x / n := Nat.mul_div_mul_left (2 ^ k * x) n htwo

/-- For points in the doubled unit interval, agreement of quotient bits
through depth `k` is equivalent to agreement of the whole scaled quotient at
that depth.  Only the forward direction is needed below. -/
private theorem scaledQuotient_eq_of_bits_eq_up_to
    {x y n k : Nat} (hx : x < 2 * n) (hy : y < 2 * n)
    (hbits : ∀ j ≤ k,
      powerloopQuotientBit x n j = powerloopQuotientBit y n j) :
    scaledQuotient x n k = scaledQuotient y n k := by
  induction k with
  | zero =>
      have hn : 0 < n := by omega
      have hxq : scaledQuotient x n 0 < 2 := by
        simpa [scaledQuotient] using (Nat.div_lt_iff_lt_mul hn).2 hx
      have hyq : scaledQuotient y n 0 < 2 := by
        simpa [scaledQuotient] using (Nat.div_lt_iff_lt_mul hn).2 hy
      have hmod : scaledQuotient x n 0 % 2 = scaledQuotient y n 0 % 2 :=
        (scaledQuotient_mod_two x n 0).trans
          ((hbits 0 (by omega)).trans (scaledQuotient_mod_two y n 0).symm)
      rwa [Nat.mod_eq_of_lt hxq, Nat.mod_eq_of_lt hyq] at hmod
  | succ k ih =>
      have hprior : ∀ j ≤ k,
          powerloopQuotientBit x n j = powerloopQuotientBit y n j := by
        intro j hj
        exact hbits j (by omega)
      have hdiv :
          scaledQuotient x n (k + 1) / 2 =
            scaledQuotient y n (k + 1) / 2 := by
        rw [scaledQuotient_succ_div_two, scaledQuotient_succ_div_two]
        exact ih hprior
      have hmod :
          scaledQuotient x n (k + 1) % 2 =
            scaledQuotient y n (k + 1) % 2 := by
        rw [scaledQuotient_mod_two, scaledQuotient_mod_two]
        exact hbits (k + 1) (by omega)
      have hxsplit := Nat.mod_add_div (scaledQuotient x n (k + 1)) 2
      have hysplit := Nat.mod_add_div (scaledQuotient y n (k + 1)) 2
      omega

/-- Every point between two endpoints with a common quotient-bit prefix has
that same prefix.  This is the dyadic-cell convexity fact used by both
absorption laws. -/
private theorem quotientBits_eq_of_between
    {x q z n k : Nat} (hxq : x ≤ q) (hqz : q ≤ z)
    (hx : x < 2 * n) (hz : z < 2 * n)
    (hbits : ∀ j ≤ k,
      powerloopQuotientBit x n j = powerloopQuotientBit z n j) :
    ∀ j ≤ k, powerloopQuotientBit x n j = powerloopQuotientBit q n j := by
  intro j hj
  have hprefix : scaledQuotient x n j = scaledQuotient z n j :=
    scaledQuotient_eq_of_bits_eq_up_to hx hz (fun i hi => hbits i (le_trans hi hj))
  have hleft : scaledQuotient x n j ≤ scaledQuotient q n j := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul_left (2 ^ j) hxq
  have hright : scaledQuotient q n j ≤ scaledQuotient z n j := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul_left (2 ^ j) hqz
  have hscaled : scaledQuotient x n j = scaledQuotient q n j := by omega
  rw [← scaledQuotient_mod_two, ← scaledQuotient_mod_two, hscaled]

/-- A canonical first differing quotient bit is unique. -/
private theorem firstDifferingQuotientBit_unique
    {x y n k l : Nat}
    (hk : IsFirstDifferingQuotientBit x y n k)
    (hl : IsFirstDifferingQuotientBit x y n l) :
    k = l := by
  rcases hk with ⟨hxk, hyk, hpriorK⟩
  rcases hl with ⟨hxl, hyl, hpriorL⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · have := hpriorL k hkl
    omega
  · have := hpriorK l hlk
    omega

/-- Moving either endpoint without changing its bits through the first difference
preserves the position of that difference. -/
private theorem firstDifferingQuotientBit_eq_of_prefix {x y x' y' n k l : Nat}
    (hk : IsFirstDifferingQuotientBit x y n k) (hl : IsFirstDifferingQuotientBit x' y' n l)
    (hx : ∀ j ≤ k, powerloopQuotientBit x n j = powerloopQuotientBit x' n j)
    (hy : ∀ j ≤ k, powerloopQuotientBit y n j = powerloopQuotientBit y' n j) :
    l = k := by
  apply firstDifferingQuotientBit_unique hl
  refine ⟨(hx k le_rfl).symm.trans hk.1, (hy k le_rfl).symm.trans hk.2.1, ?_⟩
  intro j hj
  exact (hx j hj.le).symm.trans ((hk.2.2 j hj).trans (hy j hj.le))

/-- For two adjacent nonempty runs in a list of length at most `PY_LIST_MAX`, the power
is one plus the first zero-based quotient-bit position where their doubled midpoints differ. -/
private theorem powerloopResult_ofNat {n : Nat} (hnmax : n ≤ PY_LIST_MAX) (s u v : Nat)
    (hu : 0 < u) (hv : 0 < v) (hfits : s + u + v ≤ n) :
    ∃ k, powerloop (BitVec.ofNat 64 s) (BitVec.ofNat 64 u) (BitVec.ofNat 64 v)
        (BitVec.ofNat 64 n) = k + 1 ∧
      IsFirstDifferingQuotientBit (2 * s + u) (2 * (s + u) + v) n k := by
  have hvalid := validPowerloopInput_ofNat hu hv hfits hnmax
  obtain ⟨_, k, _, hp, hk⟩ := powerloopResult _ _ _ _ hvalid
  refine ⟨k, hp, ?_⟩
  have hmid : 2 * s + u + u + v = 2 * (s + u) + v := by omega
  simpa (disch := omega) only [ofNat64_toNat_of_le_pyListMax, hmid] using hk

/-- The actual transcribed powers of three consecutive positive runs obey the
PowerSort boundary geometry: adjacent powers differ, and absorbing the run on
the deeper side leaves the shallower boundary power unchanged. -/
theorem boundaryPowerGeometry (s a b c n : Nat)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hfits : s + a + b + c ≤ n) (hnmax : n ≤ PY_LIST_MAX) :
    let P := fun x u v : Nat =>
      powerloop (BitVec.ofNat 64 x) (BitVec.ofNat 64 u)
        (BitVec.ofNat 64 v) (BitVec.ofNat 64 n)
    let pAB := P s a b
    let pBC := P (s + a) b c
    pAB ≠ pBC ∧
      (pAB < pBC → P s a (b + c) = pAB) ∧
      (pBC < pAB → P s (a + b) c = pBC) := by
  dsimp only
  obtain ⟨kAB, hpAB, hkAB⟩ := powerloopResult_ofNat hnmax s a b ha hb (by omega)
  obtain ⟨kBC, hpBC, hkBC⟩ := powerloopResult_ofNat hnmax (s + a) b c hb hc hfits
  obtain ⟨kRight, hpRight, hkRight⟩ :=
    powerloopResult_ofNat hnmax s a (b + c) ha (by omega) (by omega)
  obtain ⟨kLeft, hpLeft, hkLeft⟩ :=
    powerloopResult_ofNat hnmax s (a + b) c (by omega) hc (by omega)
  rw [← Nat.add_assoc s a b] at hkLeft
  simp only [hpAB, hpBC, hpRight, hpLeft, ne_eq, Nat.add_right_cancel_iff,
    Nat.add_lt_add_iff_right]
  let x := 2 * s + a
  let m := 2 * (s + a) + b
  let z := 2 * (s + a + b) + c
  let qRight := 2 * (s + a) + (b + c)
  let qLeft := 2 * s + (a + b)
  have hx : x < 2 * n := by dsimp [x]; omega
  have hm : m < 2 * n := by dsimp [m]; omega
  have hz : z < 2 * n := by dsimp [z]; omega
  have hmqRight : m ≤ qRight := by dsimp [m, qRight]; omega
  have hqRightz : qRight ≤ z := by dsimp [qRight, z]; omega
  have hxqLeft : x ≤ qLeft := by dsimp [x, qLeft]; omega
  have hqLeftm : qLeft ≤ m := by dsimp [qLeft, m]; omega
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact Nat.zero_ne_one (hkBC.1.symm.trans hkAB.2.1)
  · intro hkLt
    apply firstDifferingQuotientBit_eq_of_prefix hkAB hkRight (fun _ _ => rfl)
    exact quotientBits_eq_of_between hmqRight hqRightz hm hz
      (fun j hj => hkBC.2.2 j (hj.trans_lt hkLt))
  · intro hkLt
    refine firstDifferingQuotientBit_eq_of_prefix hkBC hkLeft ?_ (fun _ _ => rfl)
    have hxmBits : ∀ j ≤ kBC, powerloopQuotientBit x n j = powerloopQuotientBit m n j :=
      fun j hj => hkAB.2.2 j (hj.trans_lt hkLt)
    have hxLeftBits := quotientBits_eq_of_between hxqLeft hqLeftm hx hm hxmBits
    exact fun j hj => (hxmBits j hj).symm.trans (hxLeftBits j hj)

end CPythonListsort
