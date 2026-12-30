/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.ShiftedWeights
import Mathlib.Tactic

/-!
# Nonnegative weights from mixtures of rows

Square a nonnegative linear combination of shifted rows and restrict the
input to be coprime to a fixed modulus. The two model estimates extend to
these weights by summing over the two indices in the square.
-/

open Finset Real

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] {k : ℕ}
    (r : I → ℕ) (a : L → ℝ) (U : L → I → Finset (Fin k))

/-- Sum of the model masses over ordered pairs of rows, with coefficients `a u * a v`. -/
@[expose] public def mixMass (B : Finset (Fin k)) : ℝ :=
  ∑ u, ∑ v, a u * a v * shiftMass r B (U u) (U v)

/-- The model mass of each ordered pair weighted by its logarithmic cost
and the coefficient `a u * a v`. -/
@[expose] public def mixCost (B : Finset (Fin k)) : ℝ :=
  ∑ u, ∑ v, a u * a v * (shiftMass r B (U u) (U v) * shiftCost r B (U u) (U v))

variable [∀ i, Fact (r i).Prime] (R W : ℕ) (h : Fin k → ℕ)

/-- For prime moduli indexed by a finite type with decidable equality, square a finite
linear combination of rows and set it to zero on inputs not coprime to `W`. -/
@[expose] public def rowWeight (p n : ℕ) : ℝ :=
  (if n.Coprime W then 1 else 0) * (∑ u, a u * shiftRow r R h (U u) p n) ^ 2

/-- For prime moduli and arbitrary real coefficients, the weight of a finite mixture is
nonnegative at every natural input and step. -/
public lemma rowWeight_nonneg (p n : ℕ) : 0 ≤ rowWeight r a U R W h p n := by
  unfold rowWeight
  split <;> positivity

variable {r a U R W h}

/-- For prime moduli and shifts satisfying `ShiftData` and nonnegative coefficients,
the weight is at most the square of the sum of coefficients times `R⁴`. -/
public theorem rowWeight_le (H : ShiftData r R h) (ha : ∀ u, 0 ≤ a u)
    (U : L → I → Finset (Fin k)) (W p n : ℕ) :
    rowWeight r a U R W h p n ≤ (∑ u, a u) ^ 2 * (R : ℝ) ^ 4 := by
  unfold rowWeight
  split
  · rw [one_mul, show (R : ℝ) ^ 4 = ((R : ℝ) ^ 2) ^ 2 by ring, ← mul_pow, ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [sum_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun u _ => ?_)
    rw [abs_mul, abs_of_nonneg (ha u)]
    exact mul_le_mul_of_nonneg_left (abs_shiftRow_le H (U u) p n) (ha u)
  · rw [zero_mul]
    positivity

private lemma expand_weight (p n : ℕ) :
    rowWeight r a U R W h p n =
      ∑ u, ∑ v, a u * a v * ((if n.Coprime W then 1 else 0) *
        (shiftRow r R h (U u) p n * shiftRow r R h (U v) p n)) := by
  rw [rowWeight, sq, sum_mul_sum]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- For nonnegative coefficients, prime moduli and shifts satisfying `ShiftData`,
and `p` and positive `W` both coprime to each prime modulus, the total weight on
`[1,y]` is at most twice the unconditioned mixture mass times `y φ(W)/W` plus
`2 W R⁸` times the square of the total coefficient. -/
public theorem sum_rowWeight_le (H : ShiftData r R h) (ha : ∀ u, 0 ≤ a u)
    (U : L → I → Finset (Fin k)) (W : ℕ) [NeZero W] (hW : ∀ i, W.Coprime (r i))
    (p y : ℕ) (hp : ∀ i, p.Coprime (r i)) :
    ∑ j ∈ range y, rowWeight r a U R W h p (j + 1) ≤
      2 * y * ((W.totient : ℝ) / W) * mixMass r a U ∅ +
      2 * W * (R : ℝ) ^ 8 * (∑ u, a u) ^ 2 := by
  simp_rw [expand_weight, sum_comm (s := range y) (t := univ (α := L))]
  rw [mixMass, sq (∑ u, a u), sum_mul_sum]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_shiftRow_mul_le H (U u) (U v) W hW p y hp)
    (mul_nonneg (ha u) (ha v))).trans_eq (by ring)

private lemma on_prime {j : Fin k} {p q : ℕ} (hd : W ∣ h j) (hq : q.Coprime W)
    (hle : h j * p ≤ q) : (q - h j * p).Coprime W := by
  rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub hle, Nat.cast_mul,
    (ZMod.natCast_eq_zero_iff _ W).mpr hd, zero_mul, sub_zero, ZMod.isUnit_iff_coprime]
  exact hq

/-- Let the prime moduli exceed `w` and satisfy `ShiftData` with the shifts.
Assume nonnegative coefficients, `W ∣ h j`, all `q ∈ A` coprime to `W`,
and both samples coprime to each prime modulus with `h j * p ≤ q` throughout.
Suppose the sum of `√(exactEnergy f A) √(exactEnergy f P) / √f` over any subset of `(w,R²]`
is at most `E ≥ 0`. If the cost with missing root `j` is at most its mass times `log R / 8`,
the sum over `q ∈ A, p ∈ P` of the weight at step `p` and input `q - h j * p` is at least
`mixMass r a U {j} * (|A| |P| / 4 - 2 E)`. -/
public theorem le_sum_rowWeight (H : ShiftData r R h) (ha : ∀ u, 0 ≤ a u)
    (U : L → I → Finset (Fin k)) (W : ℕ) (P A : Finset ℕ) (j : Fin k)
    (hd : W ∣ h j) (hc : ∀ q ∈ A, q.Coprime W)
    (hP : ∀ p ∈ P, ∀ i, p.Coprime (r i)) (hA : ∀ q ∈ A, ∀ i, q.Coprime (r i))
    (hq : ∀ q ∈ A, ∀ p ∈ P, h j * p ≤ q)
    (w : ℕ) (hw : ∀ i, w < r i) (E : ℝ) (hE : 0 ≤ E)
    (hD : ∀ D : Finset ℕ, (∀ f ∈ D, w < f ∧ f ≤ R ^ 2) →
      ∑ f ∈ D, (√(exactEnergy f A) * √(exactEnergy f P)) / √f ≤ E)
    (hcost : mixCost r a U {j} ≤ mixMass r a U {j} * log R / 8) :
    mixMass r a U {j} * (A.card * (P.card : ℝ) / 4 - 2 * E) ≤
      ∑ q ∈ A, ∑ p ∈ P, rowWeight r a U R W h p (q - h j * p) := by
  let N := A.card * (P.card : ℝ)
  refine le_trans (b := mixMass r a U {j} * (N / 2 - 2 * E) -
    mixCost r a U {j} * (2 * N / log R)) ?_ ?_
  · have hl : 0 < log R := log_pos (by exact_mod_cast H.cutoff)
    refine le_trans ?_ (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hcost
      (by unfold N; positivity : 0 ≤ 2 * N / log R)))
    unfold N
    apply le_of_eq
    field_simp
    ring
  simp_rw [expand_weight, sum_comm (s := P) (t := univ (α := L)),
    sum_comm (s := A) (t := univ (α := L))]
  simp only [mixMass, mixCost, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (le_sum_shiftRow_mul H (U u) (U v) P A j hP hA hq w hw E hE hD)
    (mul_nonneg (ha u) (ha v))).trans_eq ?_)
  · unfold N
    ring
  · simp only [mul_sum]
    refine sum_congr rfl fun q hq' => sum_congr rfl fun p hp => ?_
    rw [ite_eq_left (on_prime hd (hc q hq') (hq q hq' p hp)), one_mul]

end

end MathlibExt.NumberTheory.GapCover
