/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Hypergeometric terms on integer tails

`IsHypergeometricTerm` uses the recurrence with denominators cleared, so it applies even
when a term vanishes. `IsHypergeometricTerm.Similar` compares two such sequences on the
common part of their domains using a rational function.

## References

* [R. W. Gosper, *Decision procedure for indefinite hypergeometric summation*
  (pp. 40–42)][gosper1978decision] (not read; unverified).
* [M. Petkovšek, H. S. Wilf and D. Zeilberger, *A = B*
  (Ch. 3 and §§5.1–5.2)][petkovsek1996ab] (not read; unverified).
* [M. Kauers and P. Paule, *The Concrete Tetrahedron*
  (Ch. 5)][kauers2011concrete] (not read; unverified).
-/

@[expose] public section

open Polynomial

namespace MetaMathlibExt

variable {K : Type*} [Field K] {k₀ l₀ : ℤ}

/-- A sequence over a field of characteristic zero, indexed by integers starting at `k₀`,
is a **hypergeometric term** if some polynomials `p` and `q`, with `q ≠ 0`, satisfy
`q(k) t(k+1) = p(k) t(k)` and `q(k) ≠ 0` at every index from some `N ≥ k₀` onwards.
The recurrence itself makes sense in any characteristic. We retain `_hchar` to match the
characteristic-zero setting, where distinct integer indices give distinct evaluation points.

Source: [M. Petkovšek, H. S. Wilf and D. Zeilberger, *A = B*
(Ch. 3 and §§5.1–5.2)][petkovsek1996ab] (not read; unverified). -/
def IsHypergeometricTerm [_hchar : CharZero K] (t : Set.Ici k₀ → K) : Prop :=
  ∃ p q : K[X], q ≠ 0 ∧ ∃ N : Set.Ici k₀, ∀ k ≥ N,
    q.eval (k.val : K) ≠ 0 ∧
      q.eval (k.val : K) * t ⟨k.val + 1, Int.le_add_one k.property⟩ = p.eval (k.val : K) * t k

namespace IsHypergeometricTerm

variable [CharZero K]

/-- Two hypergeometric terms over the same characteristic-zero field are **similar** if
neither is identically zero and there is a nonzero rational function `R` such that
`s(k) = R(k) t(k)` at every sufficiently large common index where the reduced denominator
of `R` does not vanish. The starting indices may differ.

Source: [M. Petkovšek, H. S. Wilf and D. Zeilberger, *A = B*
(Ch. 3 and §§5.1–5.2)][petkovsek1996ab] (not read; unverified). -/
def Similar (s : Set.Ici k₀ → K) (t : Set.Ici l₀ → K) : Prop :=
  IsHypergeometricTerm s ∧ IsHypergeometricTerm t ∧ s ≠ 0 ∧ t ≠ 0 ∧
    ∃ R : RatFunc K, R ≠ 0 ∧ ∃ N : ℤ, ∀ k ≥ N, ∀ (hs : k₀ ≤ k) (ht : l₀ ≤ k),
      R.denom.eval (k : K) ≠ 0 → s ⟨k, hs⟩ = R.eval (RingHom.id K) (k : K) * t ⟨k, ht⟩

/-- The zero sequence on any integer tail over a characteristic-zero field is hypergeometric. -/
theorem zero : IsHypergeometricTerm (0 : Set.Ici k₀ → K) := by
  refine ⟨0, 1, one_ne_zero, ⟨k₀, Set.self_mem_Ici⟩, ?_⟩
  intro k _
  simp

/-- For a hypergeometric term over a characteristic-zero field, a single rational function
has no poles past some threshold and gives `t(k+1) / t(k)` there whenever `t(k) ≠ 0`. -/
theorem exists_ratio {t : Set.Ici k₀ → K} (h : IsHypergeometricTerm t) :
    ∃ R : RatFunc K, ∃ N : Set.Ici k₀, ∀ k ≥ N,
      R.denom.eval (k.val : K) ≠ 0 ∧ (t k ≠ 0 →
        t ⟨k.val + 1, Int.le_add_one k.property⟩ / t k = R.eval (RingHom.id K) (k.val : K)) := by
  obtain ⟨p, q, hq, N, hrec⟩ := h
  let R := RatFunc.mk p q
  have hdvd : R.denom ∣ q := (RatFunc.denom_dvd hq).mpr ⟨p, RatFunc.mk_eq_div p q⟩
  refine ⟨R, N, fun k hk ↦ ?_⟩
  obtain ⟨hne, heq⟩ := hrec k hk
  have hd : R.denom.eval (k.val : K) ≠ 0 :=
    fun hz ↦ hne (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hz)
  refine ⟨hd, fun ht ↦ ?_⟩
  calc
    _ = p.eval (k.val : K) / q.eval (k.val : K) :=
      (div_eq_div_iff ht hne).mpr ((mul_comm _ _).trans heq)
    _ = R.eval (RingHom.id K) (k.val : K) := by
      change _ = R.num.eval (k.val : K) / R.denom.eval (k.val : K)
      rw [div_eq_div_iff hne hd, ← eval_mul, ← eval_mul]
      exact congrArg (eval (k.val : K))
        ((RatFunc.num_mul_eq_mul_denom_iff hq).mpr (RatFunc.mk_eq_div p q)).symm

end IsHypergeometricTerm

end MetaMathlibExt
