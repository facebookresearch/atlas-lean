/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentClass211
import Mathlib.Data.List.Sublists
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for weak ascent sequences avoiding 101, 102, 110 and 201

These tests check membership of a few words of length four, and derive from the
generating-function identity, applied to $S = 1 - 2X C(X)$ with $C$ the Catalan series, that
there are $6$ such words of length three.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 12 (`integers-2025-A80-thm-12`).
-/

/-
`mem_iff` is adapted from facebookresearch/atlas-lean,
MathlibExtTest/Combinatorics/Enumerative/AscentSequenceQuadruplePatternsWeakAscentWilfClass93.lean,
declaration `mem_iff`.
Copyright (c) Meta Platforms, Inc. and affiliates. The source is licensed under its root LICENSE
and lists no individual authors.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace AscentSequenceQuadruplePatternsWeakAscentClass211

open MetaMathlibExt

private abbrev patterns : Finset (List ℕ) := {[1, 0, 1], [1, 0, 2], [1, 1, 0], [2, 0, 1]}

private theorem mem_iff (w : List ℕ) (P : Finset (List ℕ)) (n : ℕ) :
    w ∈ weakAscentAvoiders P n ↔ w.length = n ∧ IsWeakAscentSeq w ∧
      ∀ p ∈ P, ∀ l ∈ w.sublistsLen p.length, ¬ ∀ i < p.length, ∀ j < p.length,
        (l.getD i 0 < l.getD j 0 ↔ p.getD i 0 < p.getD j 0) := by
  simp [weakAscentAvoiders, ContainsPattern, List.mem_sublistsLen, and_imp]

/-- The word `0121` ends with a strictly decreasing tail after its maximum, and `0110` contains
`110`. -/
example : [0, 1, 2, 1] ∈ weakAscentAvoiders patterns 4 ∧
    [0, 1, 1, 0] ∉ weakAscentAvoiders patterns 4 := by
  have ha : IsWeakAscentSeq [0, 1, 2, 1] := by unfold IsWeakAscentSeq; decide
  have hb : IsWeakAscentSeq [0, 1, 1, 0] := by unfold IsWeakAscentSeq; decide
  simp only [mem_iff, ha, hb, true_and]
  decide

private noncomputable def S : PowerSeries ℚ :=
  1 - 2 * PowerSeries.X * PowerSeries.map (Nat.castRingHom ℚ) PowerSeries.catalanSeries

private theorem S_sq : S ^ 2 = 1 - 4 * PowerSeries.X := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, PowerSeries.map_X, map_one] at h
  rw [S]
  linear_combination 4 * PowerSeries.X * h

private theorem S_const : PowerSeries.constantCoeff S = 1 := by
  simp [S]

private theorem coeff_S (n : ℕ) :
    PowerSeries.coeff (n + 1) S = -2 * (catalan n : ℚ) := by
  rw [S, map_sub, mul_assoc, PowerSeries.coeff_one, ite_eq_right (by omega),
    show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map, PowerSeries.catalanSeries_coeff]
  simp

/-- The coefficients of degree at most three of the generating-function identity give six
weak ascent sequences of length three avoiding the four patterns: $000$, $001$, $010$, $011$,
$012$ and $002$. -/
example : (weakAscentAvoiders patterns 3).ncard = 6 := by
  have h := weakAscent_class211_generatingFunction S S_sq S_const
  set a : ℕ → ℚ := fun n => ((weakAscentAvoiders patterns n).ncard : ℚ) with ha
  set F := PowerSeries.mk a
  have hleft : F * (2 * (1 - PowerSeries.X) * (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2)) =
      PowerSeries.C (2 : ℚ) * F - PowerSeries.C (10 : ℚ) * (PowerSeries.X ^ 1 * F) +
        PowerSeries.C (6 : ℚ) * (PowerSeries.X ^ 2 * F) +
        PowerSeries.C (2 : ℚ) * (PowerSeries.X ^ 3 * F) := by
    simp only [map_ofNat]
    ring
  have hright : (2 - 3 * PowerSeries.X - PowerSeries.X ^ 2) * S - PowerSeries.X -
      PowerSeries.X ^ 2 = PowerSeries.C (2 : ℚ) * S - PowerSeries.C (3 : ℚ) *
        (PowerSeries.X ^ 1 * S) - PowerSeries.X ^ 2 * S - PowerSeries.X ^ 1 -
        PowerSeries.X ^ 2 := by
    simp only [map_ofNat]
    ring
  change F * _ = _ at h
  rw [hleft, hright] at h
  have hc (n : ℕ) := congrArg (PowerSeries.coeff n) h
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, F, PowerSeries.coeff_mk] at h0 h1 h2 h3
  norm_num only [ite_true, ite_false, mul_zero, mul_one, add_zero, sub_zero] at h0 h1 h2 h3
  have s0 : PowerSeries.coeff 0 S = 1 := by simpa using S_const
  have s1 := coeff_S 0
  have s2 := coeff_S 1
  have s3 := coeff_S 2
  simp only [catalan_zero, catalan_one, catalan_two, zero_add] at s1 s2 s3
  norm_num at s1 s2 s3
  rw [s0] at h0 h1 h2
  rw [s1] at h1 h2 h3
  rw [s2] at h2 h3
  rw [s3] at h3
  have hq : a 3 = 6 := by linarith
  have : ((weakAscentAvoiders patterns 3).ncard : ℚ) = 6 := hq
  exact_mod_cast this

end AscentSequenceQuadruplePatternsWeakAscentClass211
end MathlibExtTest.Combinatorics.Enumerative
