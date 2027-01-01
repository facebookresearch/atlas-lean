/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.EpsteinRemainder
import Mathlib.Data.Int.ModEq

/-!
# The zero-mode character sums at conductors 21 and 33

The complete row sum is a Ramanujan sum. Only two fixed conductors are needed, so it suffices
to verify one period in each variable.
-/

namespace MetaMathlibExt.StarkHeegner

private theorem row_sum_congr {c c' y y' k : ℕ} (hc : c ≡ c' [MOD k]) (hy : y ≡ y' [MOD k]) :
    rowCharacterSum c k y = rowCharacterSum c' k y' := by
  delta rowCharacterSum
  apply Finset.sum_congr rfl
  intro j hj
  apply jacobiSym.mod_left'
  have hY := Int.natCast_modEq_iff.mpr hy
  have hC := Int.natCast_modEq_iff.mpr hc
  exact ((Int.ModEq.refl _).add (hY.mul_left _)).add (hC.mul (hY.pow _))

private def residueSum (m y : ℕ) : ℤ :=
  1 - (if 3 ∣ y then 3 else 0) - (if m ∣ y then (m : ℤ) else 0) +
    (if 3 * m ∣ y then (3 * m : ℤ) else 0)

private theorem residue_table {m : ℕ} (hm : m = 7 ∨ m = 11) :
    ∀ c y : Fin (3 * m), (4 * c.val) % 3 ≠ 1 → (4 * c.val) % m ≠ 1 →
      rowCharacterSum c.val (3 * m) y.val = residueSum m y.val := by
  rcases hm with rfl | rfl <;> decide +kernel

/-- **Complete row character sum at the two conductors.** Take $m\in\{7,11\}$ and $k=3m$.
If neither $3$ nor $m$ divides $4c-1$, the sum of the Jacobi symbols of $j^2+jy+cy^2$ over
$j\bmod k$ is $1-3[3\mid y]-m[m\mid y]+k[k\mid y]$, with brackets denoting indicators.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§§4–5, (17.12) and (17.25))][openmaths2026classnumbersi]. -/
public theorem row_character_sum_two_primes {m c : ℕ} (hm : m = 7 ∨ m = 11)
    (h3 : 4 * c % 3 ≠ 1) (hm' : 4 * c % m ≠ 1) (y : ℕ) :
    rowCharacterSum c (3 * m) y = 1 - (if 3 ∣ y then 3 else 0) -
      (if m ∣ y then (m : ℤ) else 0) + (if 3 * m ∣ y then (3 * m : ℤ) else 0) := by
  let k := 3 * m
  have hk : 0 < k := by rcases hm with rfl | rfl <;> decide
  have hck := (Nat.mod_modEq c k).symm
  have hyk := (Nat.mod_modEq y k).symm
  have h3k : 3 ∣ k := dvd_mul_right _ _
  have hmk : m ∣ k := dvd_mul_left _ _
  have h3r : 4 * (c % k) % 3 ≠ 1 := by rwa [← (hck.of_dvd h3k).mul_left 4]
  have hmr : 4 * (c % k) % m ≠ 1 := by rwa [← (hck.of_dvd hmk).mul_left 4]
  have ht := residue_table hm ⟨c % k, Nat.mod_lt _ hk⟩ ⟨y % k, Nat.mod_lt _ hk⟩ h3r hmr
  rw [row_sum_congr hck hyk, ht]
  simp [residueSum, Nat.dvd_mod_iff h3k, Nat.dvd_mod_iff hmk, Nat.dvd_mod_iff (dvd_refl k), k]

end MetaMathlibExt.StarkHeegner
