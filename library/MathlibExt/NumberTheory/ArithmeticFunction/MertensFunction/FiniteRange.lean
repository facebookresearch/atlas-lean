/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.ArithmeticFunction.BalazardBordelles.Tools
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveCore
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveSteps1
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveSteps2
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveSteps3
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveSteps4
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveSteps5
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveSteps6
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveSteps7
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveSteps8
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveSteps9
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveSteps10
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveSteps11
import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveSteps12
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-range bounds for the Mertens function

* `MetaMathlibExt.MertensSieve.abs_mertensSum_le_mul_div_log_of_mem_Ico`: for `685 ≤ u < 2160535`,
  the Mertens function `M(u) = ∑_{1 ≤ n ≤ u} μ(n)` satisfies `|M(u)| ≤ 0.10917 u / log u`, the
  finite-range hypothesis of `MetaMathlibExt.ElMarraki.el_marraki_thm2`;
* `MetaMathlibExt.MertensSieve.abs_mertensSum_le_mul_of_mem_Ico`: for `8192 ≤ u < 2160535`,
  `|M(u)| ≤ 0.0075 u`.

The certificate: the values `μ(n)` for `n < 2160535` are read off a packed sieve by the 232 primes
below `1471`, sixteen bits per integer, and the partial sums `M(n)` are checked by `decide +kernel`
in 19 chained runs (modules `Internal.SieveSteps1` to `Internal.SieveSteps12`).
-/

namespace MetaMathlibExt.MertensSieve

open Internal
open MetaMathlibExt.BalazardBordelles (mertensSum)

private lemma checked_range : Certified 2160534 (-498) := by
  have h := stage1 start
  have h := stage2 h
  have h := stage3 h
  have h := stage4 h
  have h := stage5 h
  have h := stage6 h
  have h := stage7 h
  have h := stage8 h
  have h := stage9 h
  have h := stage10 h
  have h := stage11 h
  exact stage12 h

/-- **El Marraki's bound on a finite range.** For every real `u` with `685 ≤ u < 2160535`, the
Mertens function `M(u) = ∑_{1 ≤ n ≤ u} μ(n)` (`mertensSum`) satisfies
`|M(u)| ≤ 0.10917 u / log u`. This is the finite-range hypothesis `hM_mid` of
`MetaMathlibExt.ElMarraki.el_marraki_thm2` and `MetaMathlibExt.ElMarraki.el_marraki_thm3_cor`.
On this range of `u` it is part of El Marraki's Theorem 2, formalized here.

Source: M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Theorem 2. -/
public theorem abs_mertensSum_le_mul_div_log_of_mem_Ico (u : ℝ) (hu : 685 ≤ u)
    (hb : u < 2160535) : |mertensSum u| ≤ 0.10917 * u / Real.log u := by
  have hu1 : 1 < u := by linarith
  have hlo : 685 ≤ ⌊u⌋₊ := Nat.le_floor (by simpa using hu)
  have hhi : ⌊u⌋₊ < 2160535 := (Nat.floor_lt (by linarith)).mpr (by simpa using hb)
  obtain ⟨j, l, w, hl, hlm, hw, hfit⟩ := checked_range.2 ⌊u⌋₊ (by omega) hlo
  have hlu := (Nat.cast_le (α := ℝ) |>.mpr hlm).trans (Nat.floor_le (by linarith : 0 ≤ u))
  have hlog := Real.log_pos hu1
  have hM : 2 * |mertensSum u| ≤ w := by
    rw [M_eq, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hw
  rw [le_div_iff₀ hlog]
  linarith only [mul_le_mul_of_nonneg_right hM hlog.le, fits_log hl hlu hu1 hfit.1]

/-- **A linear bound on a finite range.** For every real `u` with `8192 ≤ u < 2160535`, the
Mertens function `M(u) = ∑_{1 ≤ n ≤ u} μ(n)` (`mertensSum`) satisfies `|M(u)| ≤ 0.0075 u`. -/
public theorem abs_mertensSum_le_mul_of_mem_Ico (u : ℝ) (hu : 8192 ≤ u)
    (hb : u < 2160535) : |mertensSum u| ≤ 0.0075 * u := by
  have hlo : 8192 ≤ ⌊u⌋₊ := Nat.le_floor (by simpa using hu)
  have hhi : ⌊u⌋₊ < 2160535 := (Nat.floor_lt (by linarith)).mpr (by simpa using hb)
  obtain ⟨_, l, w, _, hlm, hw, _, hfit⟩ := checked_range.2 ⌊u⌋₊ (by omega) (by omega)
  have h := hfit hlo
  have h' : 400 * (M ⌊u⌋₊).natAbs ≤ 3 * ⌊u⌋₊ := by omega
  rw [M_eq, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have ht := (Nat.cast_le (α := ℝ)).mpr h'
  push_cast at ht
  linarith [Nat.floor_le (by linarith : 0 ≤ u)]

end MetaMathlibExt.MertensSieve
