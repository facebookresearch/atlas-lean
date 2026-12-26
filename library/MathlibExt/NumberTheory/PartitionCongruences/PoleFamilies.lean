/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.FourierCoordinates
import Mathlib.Tactic

/-!
# Constructing the three families

For five and seven use powers of the eta parameter. At eleven start
with the five functions of pole orders two through six, then multiply
by powers of the parameter to obtain every larger order.
-/

open UpperHalfPlane PowerSeries

namespace MathlibExt.PartitionCongruences

variable {S : Subring ℂ} {p m : ℕ} {F : ℕ → ℍ → ℂ} {A : ℕ → ℂ⟦X⟧}

/-- A family has the prescribed pole data at zero and at each allowed positive index. -/
public theorem Family.at_index (h : Family S p F A) (hm : m = 0 ∨ start p ≤ m) :
    Pole S p (degree p m) m (cost p m) (F m) (A m) := by
  rcases hm with rfl | hm
  · simpa [degree, cost, h.zero, h.initial] using (Pole.one (p := p) (S := S))
  · exact h.basis _ hm

/-- Powers of `X * etaUnit p ^ r` for a nonzero level `p`. -/
@[expose] public noncomputable def powers (p : ℕ) [NeZero p] (r m : ℕ) : ℂ⟦X⟧ :=
  (X ^ 1 * etaUnit p ^ r) ^ m

/-- At five the sixth power of the eta quotient generates a family
by taking its successive powers. -/
public theorem family_five (S : Subring ℂ) :
    Family S 5 (fun m ↦ (Eta.quotient 5 ^ 6) ^ m) (powers 5 6) := by
  refine ⟨pow_zero _, pow_zero _, fun m _ ↦ ?_, fun m _ ↦ by simp [width, pow_succ]⟩
  have h := parameter_pole (S := S) (p := 5) (i := 1) (d := 3)
    (by decide) Eta.prime_tables.1 (by decide)
  simpa [degree, cost, powers, Nat.mul_comm] using h.pow m

/-- At seven the fourth power of the eta quotient generates a family
by taking its successive powers. -/
public theorem family_seven (S : Subring ℂ) :
    Family S 7 (fun m ↦ (Eta.quotient 7 ^ 4) ^ m) (powers 7 4) := by
  refine ⟨pow_zero _, pow_zero _, fun m _ ↦ ?_, fun m _ ↦ by simp [width, pow_succ]⟩
  have h := parameter_pole (S := S) (p := 7) (i := 1) (d := 2)
    (by decide) Eta.prime_tables.2.1 (by decide)
  simpa [degree, cost, powers, Nat.mul_comm] using h.pow m

namespace Eleven

/-- Use five initial values at indices two through six. Each further
block multiplies the preceding block by the value at five. Indices
zero and one are assigned one. -/
@[expose] public def blocks {M : Type*} [Monoid M] (x y z t u : M) (m : ℕ) : M :=
  if m < 2 then 1 else
    (match (m - 2) % 5 with
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => t
    | _ => u) * t ^ ((m - 2) / 5)

/-- Increasing an index at least two by five multiplies its value
by the parameter. -/
public theorem blocks_add {M : Type*} [Monoid M] (x y z t u : M) (hm : 2 ≤ m) :
    blocks x y z t u (m + 5) = blocks x y z t u m * t := by
  unfold blocks
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    show (m + 5 - 2) % 5 = (m - 2) % 5 by omega,
    show (m + 5 - 2) / 5 = (m - 2) / 5 + 1 by omega, pow_succ, mul_assoc]

/-- The family of series obtained from the two coordinates and the
explicit series of the parameters of pole orders five and six. -/
@[expose] public noncomputable def series (x y : ℂ⟦X⟧) :=
  blocks x y (x ^ 2 - y) (X ^ 5 * etaUnit 11 ^ 12) sixthSeries

private noncomputable def functions :=
  blocks first second (first ^ 2 - second) (Eta.quotient 11 ^ 12) sixth

private theorem periodic (x y : ℂ⟦X⟧)
    (h : ∀ i, 2 ≤ i → i ≤ 6 → Pole S 11 (degree 11 i) i (cost 11 i)
      (functions i) (series x y i)) : Family S 11 functions (series x y) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i hi
    change 2 ≤ i at hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hl : i ≤ 6
      · exact h i hi hl
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 5 := ⟨i - 5, by omega⟩
      have hj : 2 ≤ j := by omega
      have hd : degree 11 (j + 5) = degree 11 j + 5 := by
        simp only [degree, ↓reduceIte]
        split_ifs <;> omega
      have hc : cost 11 (j + 5) = cost 11 j + 6 := by
        simp only [cost, ↓reduceIte]
        split_ifs <;> omega
      rw [hd, hc, functions, series, blocks_add _ _ _ _ _ hj, blocks_add _ _ _ _ _ hj]
      exact (ih j (by omega) hj).mul (parameter S)
  · intro i hi
    change 2 ≤ i at hi
    change functions (i + 5) = functions i * functions 5
    rw [functions, blocks_add _ _ _ _ _ hi]
    simp [blocks]

/-- A subring containing `1/3000` supports a pole family at eleven.
Its first two positive series obey the displayed scaled equation and
the curve equation. -/
public theorem family (S : Subring ℂ) (hs : (3000 : ℂ)⁻¹ ∈ S) :
    ∃ (x y : ℂ⟦X⟧) (F : ℕ → ℍ → ℂ), Family S 11 F (series x y) ∧
      3000 * (X ^ 2 * x) = (H * G⁻¹) ^ 2 - 24 * X * (H * G⁻¹) - 456 * X ^ 2 -
        25 * (expand 11 (by decide) E * G⁻¹ ^ 2) ∧ equation x y = 0 := by
  obtain ⟨x, y, hx, hy, h2, h3, h4, h6⟩ := basis S hs
  have h5 := parameter S
  refine ⟨x, y, functions, periodic x y ?_, hx, hy⟩
  intro i hi hl
  interval_cases i
  · simpa [functions, series, blocks, cost, degree] using h2
  · simpa [functions, series, blocks, cost, degree] using h3
  · simpa [functions, series, blocks, cost, degree] using h4
  · simpa [functions, series, blocks, cost, degree] using h5
  · simpa [functions, series, blocks, cost, degree] using h6

end Eleven

end MathlibExt.PartitionCongruences
