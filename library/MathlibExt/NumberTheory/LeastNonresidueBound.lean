/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# A square-root bound for the least quadratic nonresidue

## References

* K. McGown and E. Treviño, [*The least quadratic non-residue*](https://campus.lakeforest.edu/trevino/SurveyLeastNonResidue.pdf#page=4),
  18 July 2019, Remark 2.3, p. 4.
-/

/-- **Elementary bound for the least quadratic nonresidue.** For an odd prime $p$, the least
positive integer that is not a square modulo $p$ exists and is strictly less than $\sqrt p+1$.

Source: K. McGown and E. Treviño, [*The least quadratic non-residue*](https://campus.lakeforest.edu/trevino/SurveyLeastNonResidue.pdf#page=4),
18 July 2019, Remark 2.3, p. 4. -/
public theorem Nat.exists_isLeast_nonsquare_lt_sqrt_add_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ m : ℕ, IsLeast {n : ℕ | 0 < n ∧ ¬IsSquare (n : ZMod p)} m ∧ (m : ℝ) < Real.sqrt p + 1 := by
  classical
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have H : ∃ n : ℕ, 0 < n ∧ ¬IsSquare (n : ZMod p) :=
    ⟨u.val, ZMod.val_pos.mpr (fun h ↦ hu (h ▸ IsSquare.zero)), by simpa using hu⟩
  let m := Nat.find H
  have hmin : IsLeast {n : ℕ | 0 < n ∧ ¬IsSquare (n : ZMod p)} m :=
    ⟨Nat.find_spec H, fun _ h ↦ Nat.find_min' H h⟩
  obtain ⟨hm₀, hm⟩ := hmin.1
  have hm₁ : 1 < m := by
    by_contra! h
    exact hm (by rw [show m = 1 by omega, Nat.cast_one]; exact IsSquare.one)
  have huMem : u.val ∈ {n : ℕ | 0 < n ∧ ¬IsSquare (n : ZMod p)} :=
    ⟨ZMod.val_pos.mpr (fun h ↦ hu (h ▸ IsSquare.zero)), by simpa using hu⟩
  have hmp : m < p := (hmin.2 huMem).trans_lt (ZMod.val_lt u)
  have hrem : 0 < p % m := by
    by_contra! h
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd m
        (Nat.dvd_of_mod_eq_zero (by omega)) with h | h <;> omega
  let r := m - p % m
  let k := p / m + 1
  have hr : 0 < r := Nat.sub_pos_of_lt (Nat.mod_lt _ hm₀)
  have hrm : r < m := Nat.sub_lt hm₀ hrem
  have hsq {n : ℕ} (hn : 0 < n) (hnm : n < m) : IsSquare (n : ZMod p) :=
    by_contra fun h ↦ hnm.not_ge (hmin.2 ⟨hn, h⟩)
  have hkr : k * m = p + r := by
    have h := Nat.mod_add_div p m
    dsimp [k, r]; rw [Nat.add_mul, Nat.mul_comm (p / m) m]; omega
  have hkm : m ≤ k := by
    by_contra! h
    have hk₀ : 0 < k := Nat.succ_pos _
    have hkz : (k : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hk₀ (h.trans hmp)
    have hrz : (r : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hr (hrm.trans hmp)
    have hkχ := (quadraticChar_one_iff_isSquare hkz).mpr (hsq hk₀ h)
    have hrχ := (quadraticChar_one_iff_isSquare hrz).mpr (hsq hr hrm)
    have hχ := congrArg (quadraticChar (ZMod p)) (congrArg (Nat.cast : ℕ → ZMod p) hkr)
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add, map_mul] at hχ
    change quadraticChar (ZMod p) (k : ZMod p) = 1 at hkχ
    change quadraticChar (ZMod p) (r : ZMod p) = 1 at hrχ
    rw [hkχ, one_mul, hrχ] at hχ
    exact hm ((quadraticChar_one_iff_isSquare (fun h₀ ↦ by simp [h₀] at hχ)).mp hχ)
  refine ⟨m, hmin, ?_⟩
  have hlen : (m - 1) ^ 2 < p := by
    have h₁ : m - 1 ≤ p / m := by dsimp [k] at hkm; omega
    have h₂ := Nat.mul_le_mul_left m h₁
    have h₃ := Nat.div_mul_le_self p m
    rw [Nat.mul_comm (p / m) m] at h₃
    have hx : m = m - 1 + 1 := by omega
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have he : ((m : ℝ) - 1) ^ 2 < p := by
    have H : ((m - 1 : ℕ) : ℝ) ^ 2 < p := by exact_mod_cast hlen
    simpa [Nat.cast_sub hm₁.le] using H
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg (p : ℝ),
    sq_nonneg ((m : ℝ) - 1 - Real.sqrt p)]
