/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Rates
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Soundness of the interval tests
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates

open Polynomial

variable {R S : Type} [CommSemiring R] [CommSemiring S]

private def Moments.map (g : R →+* S) (v : Moments R) : Moments S :=
  ⟨g v.size, g v.same, g v.mixed, g v.pos, g v.neg⟩

private def Test.map (g : R →+* S) (t : Test R) : Test S := ⟨g t.lhs, g t.rhs⟩

private def Conditions.map (g : R →+* S) (c : Conditions R) : Conditions S :=
  ⟨c.reserve.map g, c.positive.map g, c.negative.map g, c.terminal.map g⟩

private theorem map_addCell (g : R →+* S) (v : Moments R) (i j : ℕ) (u r : R) :
    (addCell v i j u r).map g = addCell (v.map g) i j (g u) (g r) := by
  simp only [addCell, Moments.map, map_add, map_mul, map_natCast]

private theorem map_diagonal (g : R →+* S) (s : Slab) (x z : R) (d k : ℕ) :
    (diagonal s x z d k).map g = diagonal s (g x) (g z) d k := by
  induction k with
  | zero => simp only [diagonal, Moments.map, map_zero]
  | succ k ih =>
    simp only [diagonal]
    split
    · exact ih
    · rw [map_addCell, ih]
      simp only [Curve.eval, Slab.rate, map_mul, map_add, map_pow, map_natCast, apply_ite g,
        map_one, map_ofNat]

private theorem map_combine (g : R →+* S) (v w : Moments R) (p r : R) :
    (combine v w p r).map g = combine (v.map g) (w.map g) (g p) (g r) := by
  simp only [combine, Moments.map, map_add, map_mul]

private theorem map_total (g : R →+* S) (s : Slab) (x z p r : R) (k : ℕ) :
    (total s x z p r k).map g = total s (g x) (g z) (g p) (g r) k := by
  induction k with
  | zero => simp only [total, map_diagonal]
  | succ k ih => simp only [total, map_combine, ih, map_diagonal, map_pow]

private theorem map_conditions (g : R →+* S) (s : Slab) (x z : R) :
    (conditions s x z).map g = conditions s (g x) (g z) := by
  have h := map_total g s x z
  unfold conditions
  simp only [Conditions.map, Test.map, map_add, map_mul, map_natCast, map_pow, map_ofNat]
  simp only [← map_add, ← map_mul, ← map_natCast g, ← map_pow, ← map_ofNat g, ← h, Moments.map]

private theorem atNat (s : Slab) (z : ℕ) :
    (conditions s (1 : ℕ[X]) X).map (evalRingHom z) = conditions s 1 z := by
  rw [map_conditions, map_one]
  simp only [coe_evalRingHom, eval_X]

private theorem atReal (s : Slab) (z : ℝ) :
    (conditions s (1 : ℕ[X]) X).map (eval₂RingHom (Nat.castRingHom ℝ) z) =
      conditions s 1 z := by
  rw [map_conditions, map_one]
  simp only [coe_eval₂RingHom, eval₂_X]

private theorem valid_pair (p : Test ℕ[X]) {z : ℝ} (hz : 0 ≤ z)
    (h : checkPair (p.map (evalRingHom 1)) (p.map (evalRingHom radix)) = true) :
    let v := p.map (eval₂RingHom (Nat.castRingHom ℝ) z)
    v.lhs ≤ v.rhs :=
  eval₂_le_of_checkPacked p.lhs p.rhs radix 68 h hz

-- Successful checks give all three real inequalities for every `z ≥ 0`.
theorem conditions_of_checkSlab {s : Slab} (h : checkSlab s = true) {z : ℝ} (hz : 0 ≤ z) :
    let c := conditions s 1 z
    c.reserve.lhs ≤ c.reserve.rhs ∧ c.positive.lhs ≤ c.positive.rhs ∧
      c.negative.lhs ≤ c.negative.rhs := by
  simp only [checkSlab, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, h₀⟩, h₁⟩, h₂⟩ := h
  rw [← atReal s z]
  rw [← atNat s 1, ← atNat s radix] at h₀ h₁ h₂
  let c := conditions s (1 : ℕ[X]) X
  exact ⟨valid_pair c.reserve hz h₀, valid_pair c.positive hz h₁, valid_pair c.negative hz h₂⟩

-- A successful endpoint check implies the real terminal inequality.
theorem terminal_of_checkEnd {s : Slab} (h : checkEnd s = true) :
    let c := conditions s (0 : ℝ) 1
    c.terminal.lhs ≤ c.terminal.rhs := by
  have he := map_conditions (Nat.castRingHom ℝ) s 0 1
  rw [map_zero, map_one] at he
  rw [← he]
  simp only [checkEnd, decide_eq_true_eq] at h
  exact Nat.cast_le.mpr h

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates
