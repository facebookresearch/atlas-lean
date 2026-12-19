/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The two matrix orders defining a standard local Eichler order

Conjugation by the anti-diagonal matrix interchanges the two diagonal entries and exchanges
the off-diagonal entries with opposite powers of the level. This identifies the intersection
inside the split algebra. The rational symbol-algebra predicate `QuaternionAlgebra.IsEichlerOrder`
in `MathlibExt.Algebra.Quaternion.Order` is related, not used here.

## References

* J. Voight, *Quaternion Algebras*, v1.0.7u, Definition 23.4.11 and §23.4.13, p. 374,
  <https://jvoight.github.io/quat-book.pdf>.
-/

namespace MathlibExt.NumberTheory

open Matrix

/-- **Two conjugate matrix orders cut out the local Eichler order.**
For a prime $p$ and a nonnegative integer $e$, put $u=p^e$ and let $w$ have rows $(0,1)$
and $(u,0)$. Let $M$ be the matrices over $\mathbb Q_p$ with all entries in $\mathbb Z_p$.
The order $O$ consists of the elements of $M$ whose lower-left entry is in $u\mathbb Z_p$.
Then $w^2=uI$ for the identity matrix $I$, $O=M\cap w^{-1}Mw$, and $w$ normalizes $O$.

Source: J. Voight, *Quaternion Algebras*, v1.0.7u, Definition 23.4.11 and §23.4.13, p. 374,
<https://jvoight.github.io/quat-book.pdf>. -/
public theorem padic_eichler_intersection (p : ℕ) [Fact p.Prime] (e : ℕ) :
    let u := (p : ℚ_[p])^e
    let w : Matrix (Fin 2) (Fin 2) ℚ_[p] := !![0,1; u,0]
    let M := fun A : Matrix (Fin 2) (Fin 2) ℚ_[p] ↦ ∀ i j, A i j ∈ PadicInt.subring p
    let O := fun A ↦ M A ∧ ∃ t : ℤ_[p], A 1 0 = u * t
    w^2 = u • 1 ∧ (∀ A, O A ↔ M A ∧ M (w⁻¹*A*w)) ∧ (∀ A, O (w⁻¹*A*w) ↔ O A) := by
  intro u w M O
  have hu : u ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have huZ : u ∈ PadicInt.subring p := by
    change (p : ℚ_[p])^e ∈ _
    apply Subring.pow_mem; exact_mod_cast (show ((p : ℤ_[p]) : ℚ_[p]) ∈ _ from (p : ℤ_[p]).property)
  let W : Matrix (Fin 2) (Fin 2) ℚ_[p] := !![0,u⁻¹;1,0]
  have hinv : w⁻¹ = W := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [w,W,Matrix.mul_apply,Fin.sum_univ_succ,hu])
  have formula (A : Matrix (Fin 2) (Fin 2) ℚ_[p]) : w⁻¹*A*w =
      !![A 1 1,u⁻¹ * A 1 0; A 0 1*u,A 0 0] := by
    rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [w,W,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,hu,
        mul_comm,mul_assoc]
  have twice (A : Matrix (Fin 2) (Fin 2) ℚ_[p]) : w⁻¹*(w⁻¹*A*w)*w = A := by
    rw [formula,formula]; ext i j; fin_cases i <;> fin_cases j <;> simp [hu,mul_comm]
  have inter (A) : O A ↔ M A ∧ M (w⁻¹*A*w) := by
    constructor
    · rintro ⟨h,⟨t,ht⟩⟩; refine ⟨h,?_⟩
      rw [formula]; intro i j; fin_cases i <;> fin_cases j
      · exact h 1 1
      · change u⁻¹*A 1 0 ∈ _; simpa [ht,hu,← mul_assoc] using t.property
      · exact (PadicInt.subring p).mul_mem (h 0 1) huZ
      · exact h 0 0
    · rintro ⟨h,h'⟩; rw [formula] at h'
      have hdiv : u⁻¹*A 1 0 ∈ PadicInt.subring p := h' 0 1
      refine ⟨h, ⟨⟨_,hdiv⟩, ?_⟩⟩
      change _ = u*(u⁻¹*A 1 0); rw [← mul_assoc,mul_inv_cancel₀ hu,one_mul]
  refine ⟨?_,inter,fun A ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sq,w,Matrix.mul_apply,Fin.sum_univ_succ]
  · rw [inter,twice,inter A,and_comm]

end MathlibExt.NumberTheory
