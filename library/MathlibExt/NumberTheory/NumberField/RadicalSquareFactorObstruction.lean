/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.FieldSimp

/-!
# An explicit missing integer in a radical power order

A square factor of the radicand makes the penultimate power divided by its prime divisor
integral. Its coefficient in that position of the power basis is not an integer.

## References

* K. Conrad, *Dedekind's index theorem*, discussion after Remark 4.2, p. 8,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf>.
* K. Conrad, *The ring of integers in a radical extension*, Theorem 2.1, p. 1,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/integersradical.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial

/-- **A square-factor obstruction for a radical power order.** If $\alpha^n=a$, where
$\alpha$ has degree $n\ge2$ over the rationals and $p^2$ divides $a$, then
$\alpha^{n-1}/p$ is integral but is not in $\mathbb Z[\alpha]$.

Source: K. Conrad, *Dedekind's index theorem*, discussion following Remark 4.2, p. 8,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf>; see also
*The ring of integers in a radical extension*, Theorem 2.1, p. 1,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/integersradical.pdf>. -/
public theorem radical_square_factor_missing_integer {K : Type*} [Field K] [CharZero K]
    {α : K} {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) {a : ℤ} (hα : α ^ n = a)
    (hd : (minpoly ℚ α).natDegree = n) (ha : (p : ℤ) ^ 2 ∣ a) :
    IsIntegral ℤ (α ^ (n - 1) / p) ∧ α ^ (n - 1) / p ∉ Algebra.adjoin ℤ {α} := by
  obtain ⟨k, rfl⟩ := ha
  have hαi : IsIntegral ℤ α := IsIntegral.of_pow (by omega : 0 < n) (hα ▸ isIntegral_algebraMap)
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  constructor
  · apply IsIntegral.of_pow (by decide : 0 < 2)
    have he : (α ^ (n - 1) / p) ^ 2 = α ^ (n - 2) * k := by
      rw [div_pow]; apply (div_eq_iff (pow_ne_zero _ hp0)).mpr
      rw [← pow_mul, show (n - 1) * 2 = n - 2 + n by omega, pow_add, hα]; push_cast; ring
    rw [he]; exact (hαi.pow _).mul isIntegral_algebraMap
  · intro hm
    let A := Algebra.adjoin ℤ {α}
    let b := Algebra.adjoin.powerBasis' hαi
    have hb : b.dim = n := by
      change (minpoly ℤ α).natDegree = n
      rw [← (minpoly.monic hαi).natDegree_map (algebraMap ℤ ℚ),
        ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hαi, hd]
    let i : Fin b.dim := ⟨n - 1, by omega⟩
    let z : A := ⟨_, hm⟩
    have he : (p : ℤ) • z = b.basis i := by
      apply Subtype.ext; rw [b.basis_eq_pow, Subalgebra.coe_pow]
      have hg : (b.gen : K) = α := by simp [b, Algebra.adjoin.powerBasis'_gen]
      rw [hg, zsmul_eq_mul, Subalgebra.coe_mul, Int.cast_natCast]
      change (p : K) * (α ^ (n - 1) / p) = α ^ (n - 1)
      field_simp
    have hh := congrArg (fun t ↦ b.basis.repr t i) he
    rw [map_smul, Finsupp.smul_apply, b.basis.repr_self_apply, ite_eq_left rfl] at hh
    apply (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    exact ⟨_, hh.symm⟩

end MathlibExt.NumberTheory
