/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.ConvergentVectors
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.Determinant
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.InteriorPoints
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.Lame
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.PairedColumns
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.Reflection
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.ConvergentTriangle
public import MathlibExt.Combinatorics.CleanLatticeParallelogramConvergentVecMemQuarters
public import MathlibExt.Combinatorics.CleanLatticeParallelogramConvergentVecDistStrictAnti
public import MathlibExt.Combinatorics.CleanLatticeParallelogramCleanHullIffFib

/-!
# Unimodular equivalences between the parallelograms `P_{b,n}`

`stdCleanParallelogram_unimodularlyEquivalent` shows that `P_{a,n}` is unimodularly equivalent
to `P_{n-a,n}`, `P_{a',n}` and `P_{n-a',n}` when `a a' ≡ 1 (mod n)`. The three maps are explicit:
the shear-reflection `(x, y) ↦ (-x + y + 1, y)`, the map with matrix `[[a', -k], [n, -a]]`
exchanging the two sides (where `a a' = k n + 1`), and their composite.
-/

open MeasureTheory

namespace MetaMathlibExt

@[expose] public section

section Helpers

/-- The reflection `(x, y) ↦ (-x + y + 1, y)` carries `P_{a,n}` onto `P_{n-a,n}`. -/
private theorem image_reflect {a n : ℕ} (han : a ≤ n) :
    unimodularMap !![-1, 1; 0, 1] (1, 0) '' stdCleanParallelogram a n =
      stdCleanParallelogram (n - a) n := by
  ext p
  simp only [stdCleanParallelogram, latticeParallelogram, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, t, hs₀, hs₁, ht₀, ht₁, rfl⟩, rfl⟩
    refine ⟨1 - s, t, by linarith, by linarith, ht₀, ht₁, ?_⟩
    ext
    · simp [unimodularMap, Nat.cast_sub han]
      ring
    · simp [unimodularMap]
  · rintro ⟨s, t, hs₀, hs₁, ht₀, ht₁, rfl⟩
    refine ⟨_, ⟨1 - s, t, by linarith, by linarith, ht₀, ht₁, rfl⟩, ?_⟩
    ext
    · simp [unimodularMap, Nat.cast_sub han]
      ring
    · simp [unimodularMap]

/-- When `a a' = k n + 1`, the matrix `[[a', -k], [n, -a]]` exchanges the two sides of
`P_{a,n}` and `P_{a',n}`. -/
private theorem image_swap {a n ai k : ℕ} (hk : a * ai = k * n + 1) :
    unimodularMap !![(ai : ℤ), -k; n, -a] 0 '' stdCleanParallelogram a n =
      stdCleanParallelogram ai n := by
  have hkR : (a : ℝ) * ai = k * n + 1 := by exact_mod_cast hk
  ext p
  simp only [stdCleanParallelogram, latticeParallelogram, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, t, hs₀, hs₁, ht₀, ht₁, rfl⟩, rfl⟩
    refine ⟨t, s, ht₀, ht₁, hs₀, hs₁, ?_⟩
    ext
    · simp [unimodularMap]
      linear_combination t * hkR
    · simp [unimodularMap]
      ring
  · rintro ⟨s, t, hs₀, hs₁, ht₀, ht₁, rfl⟩
    refine ⟨_, ⟨t, s, ht₀, ht₁, hs₀, hs₁, rfl⟩, ?_⟩
    ext
    · simp [unimodularMap]
      linear_combination s * hkR
    · simp [unimodularMap]
      ring

/-- The composite of the two previous maps carries `P_{a,n}` onto `P_{n-a',n}`. -/
private theorem image_swap_reflect {a n ai k : ℕ} (hain : ai ≤ n) (hk : a * ai = k * n + 1) :
    unimodularMap !![(n : ℤ) - ai, (k : ℤ) - a; n, -a] (1, 0) '' stdCleanParallelogram a n =
      stdCleanParallelogram (n - ai) n := by
  have hkR : (a : ℝ) * ai = k * n + 1 := by exact_mod_cast hk
  ext p
  simp only [stdCleanParallelogram, latticeParallelogram, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, t, hs₀, hs₁, ht₀, ht₁, rfl⟩, rfl⟩
    refine ⟨1 - t, s, by linarith, by linarith, hs₀, hs₁, ?_⟩
    ext
    · simp [unimodularMap, Nat.cast_sub hain]
      linear_combination (-t) * hkR
    · simp [unimodularMap, Nat.cast_sub hain]
      ring
  · rintro ⟨s, t, hs₀, hs₁, ht₀, ht₁, rfl⟩
    refine ⟨_, ⟨t, 1 - s, ht₀, ht₁, by linarith, by linarith, rfl⟩, ?_⟩
    ext
    · simp [unimodularMap, Nat.cast_sub hain]
      linear_combination (s - 1) * hkR
    · simp [unimodularMap, Nat.cast_sub hain]
      ring

end Helpers

/-- **Unimodular equivalences between the parallelograms $P_{b,n}$.** For natural numbers $b$
and $n$ let $P_{b,n}$ be the parallelogram spanned by $(1, 0)$ and $(b, n)$, with vertices
$(0, 0)$, $(1, 0)$, $(b, n)$, $(b + 1, n)$. Let $n$, $a$ and $a'$ be natural numbers with $n > 1$,
$1 \le a < n$, $\gcd(a, n) = 1$, $1 \le a' < n$ and $a a' \equiv 1 \pmod{n}$. Then $P_{a,n}$ is
unimodularly equivalent to each of $P_{n-a,n}$, $P_{a',n}$ and $P_{n-a',n}$.

Source: Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship
between Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10,
Lemma 2 (`integers-2026-A10-lem-2`). -/
public theorem stdCleanParallelogram_unimodularlyEquivalent {a n ai : ℕ} (hn : 1 < n)
    (ha : 1 ≤ a) (han : a < n) (hcop : Nat.Coprime a n) (hai : 1 ≤ ai) (hain : ai < n)
    (hinv : a * ai ≡ 1 [MOD n]) :
    UnimodularlyEquivalent (stdCleanParallelogram a n) (stdCleanParallelogram (n - a) n) ∧
      UnimodularlyEquivalent (stdCleanParallelogram a n) (stdCleanParallelogram ai n) ∧
      UnimodularlyEquivalent (stdCleanParallelogram a n) (stdCleanParallelogram (n - ai) n)
    := by
  have _ := ha
  have _ := hcop
  have _ := hai
  have hk : a * ai = a * ai / n * n + 1 := by
    have hmod : a * ai % n = 1 := (Nat.mod_eq_of_lt hn) ▸ hinv
    have := Nat.div_add_mod (a * ai) n
    rw [hmod] at this
    linarith
  have hkZ : (a : ℤ) * ai = (a * ai / n : ℕ) * n + 1 := by exact_mod_cast hk
  refine ⟨⟨_, _, Or.inr (by simp [Matrix.det_fin_two_of]), image_reflect han.le⟩,
    ⟨_, _, Or.inr ?_, image_swap hk⟩, ⟨_, _, Or.inl ?_, image_swap_reflect hain.le hk⟩⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination -hkZ
  · rw [Matrix.det_fin_two_of]
    linear_combination hkZ

end

end MetaMathlibExt
