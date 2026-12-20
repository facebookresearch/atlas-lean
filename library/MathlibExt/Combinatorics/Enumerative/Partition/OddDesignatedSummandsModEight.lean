/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
public import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct

/-!
# Euler products modulo eight for odd designated-summand partitions

Shared tools for the congruences modulo eight of `PD₂`: Euler products as units of
$(\mathbb Z/8)[[q]]$, their behaviour under $q\mapsto q^2$ and modulo two, reduction to divisors
of eight, and the generating series of arithmetic progressions of `PD₂`.
-/

open PowerSeries

namespace MetaMathlibExt.OddDesignatedSummandsModEight

local notation "S" => (ZMod 8)⟦X⟧
local notation "σ" => expand 2 two_ne_zero (R := ZMod 8)
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 8))

/-- **Euler products are units modulo eight.** For $k>0$, the reduction modulo $8$ of the Euler
product $\prod_{n\ge1}(1-q^{kn})$ is a unit in $(\mathbb Z/8)[[q]]$.

Source: derived here. -/
public theorem isUnit_map_qEulerProduct (k : ℕ) (hk : 0 < k) :
    IsUnit (red (qEulerProduct k)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct hk, map_one]
  exact isUnit_one

/-- **The Euler product as a unit modulo eight.** For $k>0$, `eulerUnit k` is the unit of
$(\mathbb Z/8)[[q]]$ given by the reduction modulo $8$ of $\prod_{n\ge1}(1-q^{kn})$; for $k=0$
it is $1$.

Source: defined here. -/
@[irreducible] public noncomputable def eulerUnit (k : ℕ) : Sˣ :=
  if hk : 0 < k then (isUnit_map_qEulerProduct k hk).unit else 1

/-- **Value of the Euler unit.** For $k>0$, `eulerUnit k` is the reduction modulo $8$ of
$\prod_{n\ge1}(1-q^{kn})$.

Source: derived here. -/
public theorem eulerUnit_val (k : ℕ) (hk : 0 < k) :
    (eulerUnit k : S) = red (qEulerProduct k) := by
  simp only [eulerUnit, dite_eq_left hk, IsUnit.unit_spec]

/-- **Substituting $q^2$ in an Euler unit.** For $k>0$, substituting $q^2$ for $q$ maps
`eulerUnit k` to `eulerUnit (2 * k)`, as units.

Source: derived here. -/
public theorem map_expand_eulerUnit (k : ℕ) (hk : 0 < k) :
    Units.map (σ : S →* S) (eulerUnit k) = eulerUnit (2 * k) := by
  apply Units.ext
  change σ (eulerUnit k : S) = (eulerUnit (2 * k) : S)
  rw [eulerUnit_val k hk, eulerUnit_val (2 * k) (by omega), ← map_expand,
    expand_qEulerProduct 2 k two_ne_zero (by omega)]

/-- **Substituting $q^2$ in an integer power of an Euler unit.** For $k>0$ and every integer
$z$, substituting $q^2$ for $q$ maps `eulerUnit k ^ z` to `eulerUnit (2 * k) ^ z`.

Source: derived here. -/
public theorem expand_eulerUnit_zpow (k : ℕ) (z : ℤ) (hk : 0 < k) :
    σ (↑(eulerUnit k ^ z) : S) = ↑(eulerUnit (2 * k) ^ z) := by
  have h := congrArg (fun u : Sˣ => (u : S))
    ((Units.map (σ : S →* S)).map_zpow (eulerUnit k) z)
  change σ (↑(eulerUnit k ^ z) : S) = ↑((Units.map (σ : S →* S) (eulerUnit k)) ^ z) at h
  simpa only [map_expand_eulerUnit k hk] using h

/-- **Substituting $q^2$ in an Euler unit, as a series.** For $k>0$, substituting $q^2$ for
$q$ maps the series `eulerUnit k` to the series `eulerUnit (2 * k)`.

Source: derived here. -/
public theorem expand_eulerUnit_val (k : ℕ) (hk : 0 < k) :
    σ (eulerUnit k : S) = (eulerUnit (2 * k) : S) := by
  simpa only [zpow_one] using expand_eulerUnit_zpow k 1 hk

/-- **Generating series of an arithmetic progression of $PD_2$ modulo eight.** For natural
numbers $a,b$, `countSeries a b` is $\sum_{n\ge0} PD_2(an+b)\,q^n$ reduced modulo $8$, where
$PD_2$ counts partitions into odd parts with designated summands.

Source: defined here. -/
@[expose] public noncomputable def countSeries (a b : ℕ) : S :=
  red (PowerSeries.mk (fun n => oddDesignatedSummandsCount (a * n + b)))

/-- **Reduction of series modulo a divisor of eight.** For $m\mid 8$, `reduce m hm` is the ring
homomorphism $(\mathbb Z/8)[[q]]\to(\mathbb Z/m)[[q]]$ reducing every coefficient modulo $m$.

Source: defined here. -/
@[expose] public noncomputable def reduce (m : ℕ) (hm : m ∣ 8) : S →+* (ZMod m)⟦X⟧ :=
  PowerSeries.map (ZMod.castHom hm (ZMod m))

/-- **Reducing an Euler unit further.** For $m\mid 8$ and $k>0$, reducing `eulerUnit k` modulo
$m$ gives the reduction modulo $m$ of $\prod_{n\ge1}(1-q^{kn})$.

Source: derived here. -/
public theorem reduce_eulerUnit (m k : ℕ) (hm : m ∣ 8) (hk : 0 < k) :
    reduce m hm (eulerUnit k : S) = PowerSeries.map (Int.castRingHom (ZMod m))
      (qEulerProduct k) := by
  rw [eulerUnit_val k hk]
  ext n
  simp [reduce, coeff_map]

/-- **Squaring an Euler unit modulo two.** For $k>0$, modulo $2$ the square of `eulerUnit k`
equals `eulerUnit (2 * k)`, as units of $(\mathbb Z/2)[[q]]$.

Source: derived here. -/
public theorem eulerUnit_sq_mod_two (k : ℕ) (hk : 0 < k) :
    Units.map (reduce 2 (by decide)).toMonoidHom (eulerUnit k) ^ 2 =
      Units.map (reduce 2 (by decide)).toMonoidHom (eulerUnit (2 * k)) := by
  apply Units.ext
  change (reduce 2 (by decide) (eulerUnit k : S)) ^ 2 =
    reduce 2 (by decide) (eulerUnit (2 * k) : S)
  rw [reduce_eulerUnit 2 k (by decide) hk, reduce_eulerUnit 2 (2 * k) (by decide) (by omega)]
  ext n
  simp only [← map_pow, coeff_map, Int.coe_castRingHom]
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
  simpa [mul_comm k] using qEulerProduct_iterated_primePower_congruence 2 1 k 1 1
    Nat.prime_two hk (by decide) (by decide) (by decide) n

/-- **Agreement modulo two gives agreement of four times modulo eight.** For series $f,g$ over
$\mathbb Z/8$ whose reductions modulo $2$ agree, $4f=4g$.

Source: derived here. -/
public theorem four_mul_eq_of_reduce_two_eq (f g : S)
    (h : reduce 2 (by decide) f = reduce 2 (by decide) g) : 4 * f = 4 * g := by
  ext n
  simp only [coeff_ofNat_mul]
  have hc := congrArg (coeff n) h
  simp only [reduce, coeff_map] at hc
  exact (show ∀ a b : ZMod 8, ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) a =
    ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) b → 4 * a = 4 * b from by decide) _ _ hc

end MetaMathlibExt.OddDesignatedSummandsModEight
