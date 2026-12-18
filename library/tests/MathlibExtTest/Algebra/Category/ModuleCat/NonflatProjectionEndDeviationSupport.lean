/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatShiftEndCoimageSupport

/-!
# Actual projection powers and finite periodic-deviation object support

On the original nonflat integer module (ℤ/8)³, the actual first-coordinate
projection is a nonzero idempotent different from the identity. Its raw
native End powers are nonzero in every degree. The actual periodic difference
p^(n+1)-p^n is nonzero only at degree zero, so its native coimage-object
family has exact support {0}.

The two original families are retained. Finite support is proved for the
actual deviation object family rather than being assigned to the persistent
raw powers. The noncommuting shift/projection products remain those of the
previous original client.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.EndHom
open MathlibExtTest.NonflatShiftEndCoimageSupport

namespace MathlibExtTest.NonflatProjectionEndDeviationSupport

/-- **The actual original projection is idempotent.**
The native End element satisfies \(p^2=p\).

**Context.** The original integer-linear first-coordinate projection
retains its actual map; coordinate evaluation proves the native End product equation.

Source: derived here. -/
theorem projectionEnd_idempotent : projectionEnd * projectionEnd = projectionEnd := by
  apply End.ext
  change projectionMap ≫ projectionMap = projectionMap
  ext x i
  change projectionMap (projectionMap x) i = projectionMap x i
  fin_cases i <;> simp [projectionMap]

/-- **The actual projection is nonzero.**
The original vector \(b_0\) is fixed by the projection and is nonzero.

Source: derived here. -/
theorem projectionEnd_nonzero : projectionEnd ≠ 0 := by
  intro h
  have hv := congrArg (fun e : End M => e.asHom firstBasis) h
  change projectionMap firstBasis = 0 at hv
  have h0 := congrFun hv (0 : Fin 3)
  norm_num [projectionMap, firstBasis] at h0

/-- **The original projection differs from the native identity.**
The actual last-coordinate vector is killed by the projection and fixed
by the identity, so \(p\ne1\).

Source: derived here. -/
theorem projectionEnd_ne_one : projectionEnd ≠ 1 := by
  intro h
  have hv := congrArg (fun e : End M => e.asHom lastBasis) h
  change projectionMap lastBasis = lastBasis at hv
  have h2 := congrFun hv (2 : Fin 3)
  norm_num [projectionMap, lastBasis] at h2

/-- **Every actual positive projection power is the original projection.**
For every \(n\), one has \(p^{n+1}=p\).

**Context.** The native power recurrence and the actual original
idempotency equation prove this, without a periodic-outcome premise.

Source: derived here. -/
theorem projectionEnd_pow_succ (n : ℕ) : projectionEnd ^ (n + 1) = projectionEnd := by
  induction n with
  | zero => rw [pow_one]
  | succ n ih => rw [pow_succ, ih, projectionEnd_idempotent]

/-- **The raw actual projection coimage objects are nonzero in every degree.**
The family \(O_{M,p^n}\) has support all of \(\mathbb N\).

**Context.** Degree zero is the original native identity, and every
positive degree is the actual nonzero projection. No infinite-support premise is supplied.

Source: derived here. -/
theorem actual_projection_power_object_support :
    {n : ℕ | ¬ IsZero (coimageObject M (projectionEnd ^ n))} = Set.univ := by
  apply Set.ext
  intro n
  cases n with
  | zero => simp [diagonal_coimageObject_isZero_iff, identityEnd_nonzero]
  | succ n => simp [diagonal_coimageObject_isZero_iff, projectionEnd_pow_succ,
      projectionEnd_nonzero]

/-- **The original degree-zero periodic deviation is nonzero.**
The actual difference \(p^1-p^0=p-1\) is nonzero.

**Context.** The original projection differs from the native identity;
the difference uses the same native End-ring subtraction.

Source: derived here. -/
theorem projection_deviation_zero_nonzero : projectionEnd ^ 1 - projectionEnd ^ 0 ≠ 0 := by
  rw [pow_one, pow_zero, sub_ne_zero]
  exact projectionEnd_ne_one

/-- **Every actual positive periodic deviation is zero.**
For every \(n\), one has \(p^{(n+1)+1}-p^{n+1}=0\).

**Context.** Both original powers equal the actual projection by its
proved native power recurrence, not by a replacement family definition.

Source: derived here. -/
theorem projection_deviation_succ_zero (n : ℕ) :
    projectionEnd ^ ((n + 1) + 1) - projectionEnd ^ (n + 1) = 0 := by
  rw [projectionEnd_pow_succ, projectionEnd_pow_succ, sub_self]

/-- **The actual periodic-deviation coimage objects have exact support zero.**
For \(D_n=O_{M,p^{n+1}-p^n}\), one has
\(\{n\mid\neg\operatorname{IsZero}(D_n)\}=\{0\}\).

**Context.** The actual degree-zero End difference is nonzero, and
all original positive differences vanish. The quotient module objects are
the native end-Hom coimages, without an expected zero-object factory.

Source: derived here. -/
theorem actual_projection_deviation_object_support :
    {n : ℕ | ¬ IsZero (coimageObject M (projectionEnd ^ (n + 1) - projectionEnd ^ n))} =
      {0} := by
  apply Set.ext
  intro n
  cases n with
  | zero => simp only [Set.mem_setOf_eq, diagonal_coimageObject_isZero_iff,
      projection_deviation_zero_nonzero, Set.mem_singleton_iff, true_iff]
  | succ n => simp only [Set.mem_setOf_eq, diagonal_coimageObject_isZero_iff,
      projection_deviation_succ_zero, not_true_eq_false, Set.mem_singleton_iff,
      Nat.succ_ne_zero]

end MathlibExtTest.NonflatProjectionEndDeviationSupport
