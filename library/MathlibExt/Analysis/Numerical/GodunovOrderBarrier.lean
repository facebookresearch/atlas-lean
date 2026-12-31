/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Godunov's order barrier for linear monotonicity-preserving schemes

For a finite set of integer offsets, one explicit advection step reads the value at
`j + m` with real coefficient `c m`. A nondecreasing step sequence detects each coefficient
as a difference of two adjacent outputs. Hence preservation of nondecreasing sequences is
equivalent to nonnegativity of the coefficients on the stencil.

Quadratic reproduction means exact transport over a signed Courant displacement `ν`.
Testing the square at `x = ν` with unit mesh gives a sum of nonnegative terms
`c m * (m + ν)^2` equal to zero. All the weight must therefore be at `-ν`.
This proves the integer exception as well as the obstruction at noninteger displacements.

## Main results

* `preservesMonotonicity_iff` characterizes the sign condition.
* `reproducesQuadratics_iff_moments` characterizes reproduction by three moments.
* `order_barrier` recovers the integer Courant number and the exact shift.
* `not_preservesMonotonicity_of_noninteger` rules out simultaneous reproduction and
  monotonicity preservation at every noninteger Courant number.

## References

* [B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*
  (lecture 19, p. 3, Nonlinear Stability)][seibold2009nonlinear]. The informal slide
  motivates the barrier and omits the integer exception. The proof below follows
  the finite-stencil formulation in ATLAS.
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical.GodunovOrderBarrier

/-- One linear update with fixed coefficients `c` on an integer stencil `s`.
The coefficient of offset `m` multiplies the input at `j + m`. -/
noncomputable def update (s : Finset ℤ) (c u : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑ m ∈ s, c m * u (j + m)

/-- Every nondecreasing real sequence on the integer grid remains nondecreasing
after one update. The input may have either sign. -/
def PreservesMonotonicity (s : Finset ℤ) (c : ℤ → ℝ) : Prop :=
  ∀ u : ℤ → ℝ, Monotone u → Monotone (update s c u)

/-- The update transports every quadratic, linear or constant profile exactly
from `x - ν * h` to `x`, for all real locations and mesh sizes. -/
def ReproducesQuadratics (s : Finset ℤ) (c : ℤ → ℝ) (ν : ℝ) : Prop :=
  ∀ a b d x h : ℝ,
    (∑ m ∈ s, c m * (a + b * (x + (m : ℝ) * h) + d * (x + (m : ℝ) * h) ^ 2)) =
      a + b * (x - ν * h) + d * (x - ν * h) ^ 2

/-- The zeroth, first and second moments of the stencil at signed Courant number
`ν`. The offset convention in `update` gives first moment `-ν`. -/
def Moments (s : Finset ℤ) (c : ℤ → ℝ) (ν : ℝ) : Prop :=
  (∑ m ∈ s, c m) = 1 ∧ (∑ m ∈ s, (m : ℝ) * c m) = -ν ∧
    (∑ m ∈ s, (m : ℝ) ^ 2 * c m) = ν ^ 2

/-- For displacement `k`, the stencil contains `-k` with unit weight and all its
other coefficients vanish. Coefficients outside the stencil are irrelevant. -/
def IsShift (s : Finset ℤ) (c : ℤ → ℝ) (k : ℤ) : Prop :=
  -k ∈ s ∧ c (-k) = 1 ∧ ∀ m ∈ s, m ≠ -k → c m = 0

/-- A linear update on any finite integer stencil preserves every nondecreasing
sequence exactly when all its active coefficients are nonnegative. -/
theorem preservesMonotonicity_iff (s : Finset ℤ) (c : ℤ → ℝ) :
    PreservesMonotonicity s c ↔ ∀ m ∈ s, 0 ≤ c m := by
  constructor
  · intro hp m hm
    let u (j : ℤ) : ℝ := if m ≤ j then 1 else 0
    have hu : Monotone u := by
      intro i j hij
      by_cases hi : m ≤ i
      · simp [u, hi, hi.trans hij]
      · by_cases hj : m ≤ j <;> simp [u, hi, hj]
    -- Only the summand at m changes between the outputs at -1 and 0.
    have hinc : update s c u 0 - update s c u (-1) = c m := by
      unfold update
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem m hm]
      · simp [u, show ¬m ≤ -1 + m by omega]
      · intro i _ hne
        simp [u, show m ≤ -1 + i ↔ m ≤ i by omega]
    rw [← hinc]
    exact sub_nonneg.mpr (hp u hu (by decide))
  · intro hc u hu i j hij
    exact Finset.sum_le_sum fun m hm =>
      mul_le_mul_of_nonneg_left (hu (show i + m ≤ j + m by omega)) (hc m hm)

/-- On any finite stencil, exact reproduction of all polynomials of degree at
most two is equivalent to the three moment identities. No sign condition is used. -/
theorem reproducesQuadratics_iff_moments (s : Finset ℤ) (c : ℤ → ℝ) (ν : ℝ) :
    ReproducesQuadratics s c ν ↔ Moments s c ν := by
  constructor
  · intro hq
    refine ⟨?_, ?_, ?_⟩
    · simpa using hq 1 0 0 0 1
    · simpa [mul_comm] using hq 0 1 0 0 1
    · simpa [mul_comm] using hq 0 0 1 0 1
  · rintro ⟨h₀, h₁, h₂⟩ a b d x h
    calc
      _ = ∑ m ∈ s, ((a + b * x + d * x ^ 2) * c m +
          (b * h + 2 * d * x * h) * ((m : ℝ) * c m) +
          d * h ^ 2 * ((m : ℝ) ^ 2 * c m)) := by
        apply Finset.sum_congr rfl
        intro m _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h₀, h₁, h₂]
        ring

variable {s : Finset ℤ} {c : ℤ → ℝ} {k : ℤ} {ν : ℝ}

private lemma sum_of_shift (hs : IsShift s c k) (g : ℤ → ℝ) :
    (∑ m ∈ s, c m * g m) = g (-k) := by
  rw [Finset.sum_eq_single_of_mem (-k) hs.1]
  · rw [hs.2.1, one_mul]
  · intro m hm hne
    rw [hs.2.2 m hm hne, zero_mul]

/-- Unit weight at offset `-k` and zero weight elsewhere on the stencil implement
the exact displacement `k` on every real sequence. -/
theorem IsShift.update_eq (hs : IsShift s c k) (u : ℤ → ℝ) (j : ℤ) :
    update s c u j = u (j - k) := by
  simpa only [update, sub_eq_add_neg] using sum_of_shift hs (fun m => u (j + m))

/-- Exact integer displacements preserve every nondecreasing sequence. -/
theorem IsShift.preservesMonotonicity (hs : IsShift s c k) : PreservesMonotonicity s c := by
  intro u hu i j hij
  rw [hs.update_eq, hs.update_eq]
  exact hu (sub_le_sub_right hij k)

/-- Exact integer displacements reproduce all quadratic profiles at their
corresponding signed Courant number. -/
theorem IsShift.reproducesQuadratics (hs : IsShift s c k) :
    ReproducesQuadratics s c (k : ℝ) := by
  intro a b d x h
  simpa only [Int.cast_neg, neg_mul, sub_eq_add_neg] using
    sum_of_shift hs (fun m => a + b * (x + (m : ℝ) * h) + d * (x + (m : ℝ) * h) ^ 2)

/-- **Godunov's order barrier.** If a linear stencil preserves nondecreasing
sequences and reproduces all quadratics, its Courant number is an integer `k`,
the stencil has sole unit mass at `-k`, and the update reads precisely `u (j - k)`.

Source: [B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*
(lecture 19, p. 3, Nonlinear Stability)][seibold2009nonlinear]. The slide states the
informal barrier and omits the integer exception proved here. -/
theorem order_barrier (hp : PreservesMonotonicity s c) (hq : ReproducesQuadratics s c ν) :
    ∃ k : ℤ, (k : ℝ) = ν ∧ IsShift s c k ∧ ∀ u j, update s c u j = u (j - k) := by
  have hc := (preservesMonotonicity_iff s c).mp hp
  have h₀ := ((reproducesQuadratics_iff_moments s c ν).mp hq).1
  -- The profile x ↦ x² vanishes at the foot of the characteristic for x = ν, h = 1.
  have hvar : (∑ m ∈ s, c m * ((m : ℝ) + ν) ^ 2) = 0 := by
    simpa [add_comm ν] using hq 0 0 1 ν 1
  have hterm : ∀ m ∈ s, c m * ((m : ℝ) + ν) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun m hm =>
      mul_nonneg (hc m hm) (sq_nonneg ((m : ℝ) + ν)))).mp hvar
  have hroot (m : ℤ) (hm : m ∈ s) (hne : c m ≠ 0) : (m : ℝ) + ν = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (hterm m hm)).resolve_left hne)
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₀.trans_ne one_ne_zero)
  have hν := hroot m hm hne
  have hother (i : ℤ) (hi : i ∈ s) (hneq : i ≠ m) : c i = 0 := by
    by_contra h
    have he : (i : ℝ) = m := add_right_cancel ((hroot i hi h).trans hν.symm)
    exact hneq (by exact_mod_cast he)
  have hunit : c m = 1 := (Finset.sum_eq_single_of_mem m hm hother).symm.trans h₀
  have hs : IsShift s c (-m) := by
    rw [IsShift, neg_neg]
    exact ⟨hm, hunit, hother⟩
  refine ⟨-m, ?_, hs, hs.update_eq⟩
  rwa [Int.cast_neg, neg_eq_iff_add_eq_zero]

/-- No finite linear stencil at a noninteger Courant number can reproduce all
quadratic profiles while preserving every nondecreasing sequence. -/
theorem not_preservesMonotonicity_of_noninteger (hν : ∀ k : ℤ, (k : ℝ) ≠ ν)
    (hq : ReproducesQuadratics s c ν) : ¬ PreservesMonotonicity s c := by
  intro hp
  obtain ⟨k, hk, _⟩ := order_barrier hp hq
  exact hν k hk

end MathlibExt.Analysis.Numerical.GodunovOrderBarrier
