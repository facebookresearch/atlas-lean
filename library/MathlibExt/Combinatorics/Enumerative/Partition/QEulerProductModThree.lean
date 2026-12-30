/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct

/-!
# Euler products and three-dissections modulo three

Cubing a series over $\mathbb{Z}/3\mathbb{Z}$ substitutes $q^3$ for $q$. This triples
the index of an Euler product and lets `slice` recover each summand of a three-dissection.
The units and coefficient extractions come from the proofs in
`PartitionsEvenPartsDistinctPartitionsEvenPartsDistinctMod24Progressions` and
`PondPendCongruencesPendCountTwentySevenMulAddNineteen`.
-/

open PowerSeries

namespace MetaMathlibExt.QEulerProductModThree

@[expose] public section

local notation "R" => (ZMod 3)⟦X⟧

/-- Substitution of $q^3$ for $q$ in power series in $q$ over $\mathbb{Z}/3\mathbb{Z}$. -/
noncomputable abbrev triple : R →ₐ[ZMod 3] R := expand 3 (by decide)

/-- Substitution of $q^2$ for $q$ in power series in $q$ over $\mathbb{Z}/3\mathbb{Z}$. -/
noncomputable abbrev double : R →ₐ[ZMod 3] R := expand 2 (by decide)

/-- For a natural number $k$, the integer Euler product $\prod_{m \ge 1}(1-q^{km})$
in the indeterminate $q$ with coefficients reduced modulo three. -/
noncomputable def euler (k : ℕ) : R := map (Int.castRingHom (ZMod 3)) (qEulerProduct k)

/-- For each positive integer $k$, the Euler product $\prod_{m \ge 1}(1-q^{km})$ in
$(\mathbb{Z}/3\mathbb{Z})[[q]]$ has constant term one. -/
theorem constantCoeff_euler (k : ℕ) (hk : 0 < k) : constantCoeff (euler k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, euler, coeff_map, coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct hk, map_one]

/-- For positive integers $p,k$, the Euler products $f_j(q)=\prod_{m\ge 1}(1-q^{jm})$
modulo three satisfy $f_{pk}(q)=f_k(q^p)$. -/
theorem euler_expand (p k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    euler (p * k) = expand p hp.ne' (euler k) := by
  rw [euler, ← expand_qEulerProduct p k hp.ne' hk.ne', map_expand, euler]

/-- For a positive integer $k$, the Euler products $f_j(q)=\prod_{m\ge 1}(1-q^{jm})$
modulo three satisfy $f_k(q)^3=f_{3k}(q)$. -/
theorem euler_cube (k : ℕ) (hk : 0 < k) : euler k ^ 3 = euler (3 * k) := by
  rw [euler_expand 3 k (by decide) hk]
  simpa only [ZMod.card] using (FiniteField.PowerSeries.expand_card (euler k)).symm

/-- For a positive integer $k$, the unit of $(\mathbb{Z}/3\mathbb{Z})[[q]]$ represented by
$\prod_{m\ge 1}(1-q^{km})$. At $k=0$ take the unit $1$. -/
noncomputable def eulerUnit (k : ℕ) : Rˣ :=
  if hk : 0 < k then
    have h : IsUnit (euler k) := isUnit_iff_constantCoeff.mpr (by simp [constantCoeff_euler k hk])
    h.unit
  else 1

/-- For a positive integer $k$, the series underlying the Euler unit of index $k$ is
$\prod_{m\ge 1}(1-q^{km})$ in $(\mathbb{Z}/3\mathbb{Z})[[q]]$. -/
theorem coe_eulerUnit (k : ℕ) (hk : 0 < k) : (eulerUnit k : R) = euler k := by
  simp [eulerUnit, hk]

/-- For a positive integer $k$, cubing the unit represented by $\prod_{m\ge 1}(1-q^{km})$
in $(\mathbb{Z}/3\mathbb{Z})[[q]]$ gives the unit represented by $\prod_{m\ge 1}(1-q^{3km})$. -/
theorem eulerUnit_cube (k : ℕ) (hk : 0 < k) : eulerUnit k ^ 3 = eulerUnit (3 * k) := by
  apply Units.val_injective
  rw [Units.val_pow_eq_pow_val, coe_eulerUnit k hk, coe_eulerUnit _ (by omega), euler_cube k hk]

/-- For positive integers $p,k$, the substitution $q \mapsto q^p$ in
$(\mathbb{Z}/3\mathbb{Z})[[q]]$ sends the unit represented by $\prod_{m\ge 1}(1-q^{km})$
to the one represented by $\prod_{m\ge 1}(1-q^{pkm})$. -/
theorem eulerUnit_expand (p k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    eulerUnit (p * k) = Units.map (expand p hp.ne').toMonoidHom (eulerUnit k) := by
  apply Units.val_injective
  rw [Units.coe_map, coe_eulerUnit _ (Nat.mul_pos hp hk), coe_eulerUnit k hk,
    euler_expand p k hp hk]
  rfl

/-- For a natural number $r$, the additive map sending a power series $\sum_{n\ge 0} a_n q^n$
over $\mathbb{Z}/3\mathbb{Z}$ to $\sum_{n\ge 0} a_{3n+r} q^n$. -/
noncomputable def slice (r : ℕ) : R →+ R where
  toFun f := mk fun n => coeff (3 * n + r) f
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

/-- For natural numbers $n,r$ and a series over $\mathbb{Z}/3\mathbb{Z}$, coefficient $n$
of the slice at offset $r$ is coefficient $3n+r$ of the original series. -/
theorem coeff_slice (r n : ℕ) (f : R) : coeff n (slice r f) = coeff (3 * n + r) f :=
  coeff_mk n (fun k => coeff (3 * k + r) f)

/-- For natural numbers $r,s<3$ and a power series $f(q)$ over $\mathbb{Z}/3\mathbb{Z}$,
extracting the coefficients at indices $3n+r$ from $q^s f(q^3)$, in order of increasing
$n\ge 0$, gives $f(q)$ if $r=s$ and zero otherwise. -/
theorem slice_shift (r s : ℕ) (f : R) (hr : r < 3) (hs : s < 3) :
    slice r (X ^ s * triple f) = if r = s then f else 0 := by
  by_cases hrs : r = s
  · rw [ite_eq_left hrs]
    subst s
    ext n
    rw [coeff_slice, coeff_X_pow_mul, triple, coeff_expand_mul]
  · rw [ite_eq_right hrs]
    ext n
    rw [coeff_slice, map_zero]
    by_cases hle : s ≤ 3 * n + r
    · have hdiv : ¬ 3 ∣ 3 * n + r - s := by omega
      simp [coeff_X_pow_mul', triple, hle, coeff_expand, hdiv]
    · simp [coeff_X_pow_mul', hle]

end

end MetaMathlibExt.QEulerProductModThree
