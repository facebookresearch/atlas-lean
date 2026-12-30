/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.RingTheory.Polynomial.ShiftedLegendreSquare

/-!
# A Wronskian identity for the shifted Legendre polynomial modulo `p`

Let `p = 2m + 1` be an odd prime and let `S` be the shifted Legendre polynomial of degree `m`
reduced modulo `p`. Its companion `U` has coefficients `sₖ wₖ` for `k ≤ m`, where `sₖ` are those
of `S` and `wₖ = ∑_{j<k} (4 (2j+1)⁻¹ - 2 (j+1)⁻¹)` with inverses taken in `ZMod p`. Then
`(1 - X) (S² + X (S U' - S' U)) = 1 - X^p`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.CentralBinomialCubeInternal

open Polynomial Finset

-- The weights `wₖ = ∑_{j<k} (4 (2j+1)⁻¹ - 2 (j+1)⁻¹)` of the logarithmic companion, with `⁻¹` the
-- inverse of `ZMod p` (which sends `0` to `0`).
def logWeight (p k : ℕ) : ZMod p :=
  ∑ j ∈ range k, (4 * ((2 * j + 1 : ℕ) : ZMod p)⁻¹ - 2 * ((j + 1 : ℕ) : ZMod p)⁻¹)

-- The shifted Legendre polynomial of degree `m` reduced modulo `p`.
noncomputable def legendreModP (p m : ℕ) : (ZMod p)[X] :=
  (shiftedLegendre m).map (Int.castRingHom (ZMod p))

-- The logarithmic companion of `legendreModP p m`.
noncomputable def logCompanion (p m : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ range (m + 1), C (((shiftedLegendre m).coeff k : ZMod p) * logWeight p k) * X ^ k

end MathlibExt.NumberTheory.CentralBinomialCubeInternal

end

namespace MathlibExt.NumberTheory.CentralBinomialCubeInternal

open Polynomial Finset

variable {p m : ℕ} [Fact p.Prime]

private lemma coeff_legendreModP (n : ℕ) :
    (legendreModP p m).coeff n = ((shiftedLegendre m).coeff n : ZMod p) := by
  simp [legendreModP]

private lemma coeff_logCompanion (n : ℕ) :
    (logCompanion p m).coeff n = ((shiftedLegendre m).coeff n : ZMod p) * logWeight p n := by
  rw [logCompanion, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [mem_range, not_lt] at hn
    simp [coeff_shiftedLegendre, Nat.choose_eq_zero_of_lt (by omega : m < n)]

private lemma coeff_rec (h : 2 * m + 1 = p) (k : ℕ) :
    4 * ((k + 1 : ℕ) : ZMod p) ^ 2 * ((shiftedLegendre m).coeff (k + 1) : ZMod p) =
      ((2 * k + 1 : ℕ) : ZMod p) ^ 2 * ((shiftedLegendre m).coeff k : ZMod p) := by
  have hs := congrArg (Int.cast : ℤ → ZMod p) (Polynomial.LegendreSquare.coeff_step m k)
  have hm : (2 * (m : ZMod p) + 1) = 0 := by
    exact_mod_cast (show ((2 * m + 1 : ℕ) : ZMod p) = 0 by rw [h, ZMod.natCast_self])
  push_cast at hs ⊢
  linear_combination 4 * hs - ((shiftedLegendre m).coeff k : ZMod p) * (2 * m + 1) * hm

-- The Euler operator `θ = X d/dX`.
private noncomputable def θ (f : (ZMod p)[X]) : (ZMod p)[X] := X * derivative f

private lemma coeff_θ (f : (ZMod p)[X]) (k : ℕ) : (θ f).coeff k = k * f.coeff k := by
  cases k with
  | zero => simp [θ]
  | succ k => rw [θ, coeff_X_mul, coeff_derivative]; push_cast; ring

private lemma logWeight_succ (k : ℕ) :
    logWeight p (k + 1) =
      logWeight p k + (4 * ((2 * k + 1 : ℕ) : ZMod p)⁻¹ - 2 * ((k + 1 : ℕ) : ZMod p)⁻¹) := by
  rw [logWeight, Finset.sum_range_succ, ← logWeight]

private lemma two_ne_zero' (h : 2 * m + 1 = p) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h2)
  have := Nat.le_of_dvd (by norm_num) hd
  have := (Fact.out : p.Prime).two_le
  omega

-- The differential equation of `S` in the variable `θ`, multiplied by `4`.
private lemma ode_legendre (h : 2 * m + 1 = p) :
    4 * θ (θ (legendreModP p m)) - 4 * (X * θ (θ (legendreModP p m))) =
      4 * (X * θ (legendreModP p m)) + X * legendreModP p m := by
  ext n
  cases n with
  | zero => simp [coeff_θ]
  | succ n =>
    have hr := coeff_rec (m := m) h n
    simp only [coeff_sub, coeff_add, coeff_ofNat_mul, coeff_X_mul, coeff_θ, coeff_legendreModP]
    push_cast at hr ⊢
    linear_combination hr

-- The companion satisfies the same equation with a right-hand side coming from `S`.
private lemma ode_companion (h : 2 * m + 1 = p) :
    4 * θ (θ (logCompanion p m)) - 4 * (X * θ (θ (logCompanion p m))) =
      4 * (X * θ (logCompanion p m)) + X * logCompanion p m - 8 * θ (legendreModP p m) +
        8 * (X * θ (legendreModP p m)) + 4 * (X * legendreModP p m) := by
  ext n
  cases n with
  | zero => simp [coeff_θ]
  | succ n =>
    have hr := coeff_rec (m := m) h n
    have h2 := two_ne_zero' h
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    simp only [coeff_sub, coeff_add, coeff_ofNat_mul, coeff_X_mul, coeff_θ, coeff_legendreModP,
      coeff_logCompanion, logWeight_succ]
    set s0 := ((shiftedLegendre m).coeff n : ZMod p)
    set s1 := ((shiftedLegendre m).coeff (n + 1) : ZMod p)
    set w := logWeight p n
    push_cast at hr ⊢
    have key : (2 * (n : ZMod p) + 1) ^ 2 * s0 *
        (4 * (2 * (n : ZMod p) + 1)⁻¹ - 2 * ((n : ZMod p) + 1)⁻¹) =
        -8 * ((n : ZMod p) + 1) * s1 + 4 * (2 * n + 1) * s0 := by
      by_cases ha : (2 * (n : ZMod p) + 1) = 0
      · have hb : (n + 1 : ZMod p) ≠ 0 := by
          intro hb; apply h2; linear_combination 2 * (2 * hb - ha)
        have h0 : 4 * ((n : ZMod p) + 1) ^ 2 * s1 = 0 := by rw [hr, ha]; ring
        have hs1 : s1 = 0 := by
          rcases mul_eq_zero.mp h0 with h' | h'
          · rcases mul_eq_zero.mp h' with h'' | h''
            · exact absurd h'' h4
            · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h'') hb
          · exact h'
        rw [ha, hs1]; simp
      · have e1 : (2 * (n : ZMod p) + 1) * (2 * (n : ZMod p) + 1)⁻¹ = 1 := mul_inv_cancel₀ ha
        by_cases hb : ((n : ZMod p) + 1) = 0
        · rw [hb, inv_zero]
          linear_combination 4 * (2 * (n : ZMod p) + 1) * s0 * e1
        · have e2 : ((n : ZMod p) + 1) * ((n : ZMod p) + 1)⁻¹ = 1 := mul_inv_cancel₀ hb
          linear_combination 4 * (2 * (n : ZMod p) + 1) * s0 * e1 +
            2 * ((n : ZMod p) + 1)⁻¹ * hr - 8 * ((n : ZMod p) + 1) * s1 * e2
    linear_combination (w + (4 * (2 * (n : ZMod p) + 1)⁻¹ - 2 * ((n : ZMod p) + 1)⁻¹)) * hr + key

private lemma θ_mul (f g : (ZMod p)[X]) : θ (f * g) = θ f * g + f * θ g := by
  simp only [θ, derivative_mul]; ring

private lemma θ_sub (f g : (ZMod p)[X]) : θ (f - g) = θ f - θ g := by
  simp only [θ, derivative_sub]; ring

private lemma θ_add (f g : (ZMod p)[X]) : θ (f + g) = θ f + θ g := by
  simp only [θ, derivative_add]; ring

private lemma θ_one_sub_X : θ (1 - X : (ZMod p)[X]) = -X := by
  simp [θ]

-- The Wronskian identity `(1 - X) (S² + X (S U' - S' U)) = 1 - X^p` modulo `p = 2m + 1`.
public theorem legendre_wronskian (h : 2 * m + 1 = p) :
    (1 - X) * (legendreModP p m ^ 2 + X * (legendreModP p m * derivative (logCompanion p m) -
      derivative (legendreModP p m) * logCompanion p m)) = 1 - X ^ p := by
  set S := legendreModP p m with hSdef
  set U := logCompanion p m with hUdef
  set T := (1 - X) * (S ^ 2 + X * (S * derivative U - derivative S * U)) with hT
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h2 := two_ne_zero' h
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  -- `θ T = 0`, from the two differential equations.
  have hTθ : T = (1 - X) * (S ^ 2 + (S * θ U - U * θ S)) := by
    simp only [hT, θ]; ring
  have hθT : 4 * θ T = 0 := by
    have e1 := ode_legendre (m := m) h
    have e2 := ode_companion (m := m) h
    rw [← hSdef] at e1 e2
    rw [← hUdef] at e2
    rw [hTθ, θ_mul, θ_one_sub_X, θ_add, θ_sub, θ_mul, θ_mul, pow_two, θ_mul]
    linear_combination S * e2 - U * e1
  have hd : derivative T = 0 := by
    have h4' : (4 : (ZMod p)[X]) ≠ 0 := by
      intro h0; apply h4; simpa using congrArg (fun q : (ZMod p)[X] => q.coeff 0) h0
    have := (mul_eq_zero.mp hθT).resolve_left h4'
    exact (mul_eq_zero.mp this).resolve_left X_ne_zero
  -- The degree is at most `p`.
  have hm1 : 1 ≤ m := by have := (Fact.out : p.Prime).two_le; omega
  have hS : S.natDegree ≤ m := by
    rw [hSdef, legendreModP]; exact natDegree_map_le.trans (by simp)
  have hU : U.natDegree ≤ m := by
    rw [hUdef, logCompanion]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [mem_range] at hk; omega
  have hS' := natDegree_derivative_le S
  have hU' := natDegree_derivative_le U
  have h1 : (S * derivative U - derivative S * U).natDegree ≤ 2 * m - 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)
  have h3 : (X * (S * derivative U - derivative S * U)).natDegree ≤ 2 * m :=
    natDegree_mul_le.trans (by have := natDegree_X_le (R := ZMod p); omega)
  have h5 : (S ^ 2 + X * (S * derivative U - derivative S * U)).natDegree ≤ 2 * m :=
    (natDegree_add_le _ _).trans (max_le (natDegree_pow_le.trans (by omega)) h3)
  have h6 : (1 - X : (ZMod p)[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  have hTdeg : T.natDegree ≤ p := natDegree_mul_le.trans (by omega)
  -- So `T` is a polynomial in `X^p` of degree at most one.
  set g := contract p T
  have hgT : expand (ZMod p) p g = T := expand_contract p hd hp0
  have hg : g.natDegree ≤ 1 := by
    have := natDegree_expand p g
    rw [hgT] at this
    have hpos := Nat.pos_of_ne_zero hp0
    by_contra hc
    have : 2 * p ≤ g.natDegree * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hgs := eq_X_add_C_of_natDegree_le_one hg
  have hTs : T = C (g.coeff 1) * X ^ p + C (g.coeff 0) := by
    rw [← hgT, hgs]; simp
  have h0 : T.eval 0 = 1 := by
    have hs0 : S.eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_legendreModP, coeff_shiftedLegendre]; simp
    simp [hT, hs0]
  have h1' : T.eval 1 = 0 := by simp [hT]
  rw [hTs] at h0 h1'
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_pow hp0, mul_zero, zero_add,
    one_pow, mul_one] at h0 h1'
  rw [hTs, h0]
  have : g.coeff 1 = -1 := by linear_combination h1' - h0
  rw [this]; simp; ring

end MathlibExt.NumberTheory.CentralBinomialCubeInternal
