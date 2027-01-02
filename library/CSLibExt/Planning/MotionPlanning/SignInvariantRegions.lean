/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.RationalPolynomialPredicate
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Polynomial predicates on sign-invariant regions
-/

namespace Cslib.Planning.MotionPlanning.RationalPolynomialPredicate

variable {n : ℕ}

namespace Internal

-- The polynomials occurring in the atoms, counting repeated occurrences only once.
@[expose] public def atomPolynomials :
    RationalPolynomialPredicate n → Finset (MvPolynomial (Fin n) ℚ)
  | .atom p _ => {p}
  | .and φ ψ | .or φ ψ => atomPolynomials φ ∪ atomPolynomials ψ
  | .not φ => atomPolynomials φ

end Internal

private theorem eval_iff_of_sign_eq (φ : RationalPolynomialPredicate n) {x s : Fin n → ℝ}
    (h : ∀ p ∈ Internal.atomPolynomials φ,
      SignType.sign (MvPolynomial.aeval x p) = SignType.sign (MvPolynomial.aeval s p)) :
    eval x φ ↔ eval s φ := by
  induction φ with
  | atom p c =>
    have hp := h p (by simp [Internal.atomPolynomials])
    cases c <;> simp only [eval]
    · rw [← sign_eq_zero_iff, hp, sign_eq_zero_iff]
    · rw [← sign_ne_zero, hp, sign_ne_zero]
    · rw [← sign_eq_neg_one_iff, hp, sign_eq_neg_one_iff]
    · rw [← sign_eq_one_iff, hp, sign_eq_one_iff]
    · rw [← sign_nonpos_iff, hp, sign_nonpos_iff]
    · rw [← sign_nonneg_iff, hp, sign_nonneg_iff]
  | and φ ψ ihφ ihψ =>
    exact and_congr (ihφ fun p hp => h p (Finset.mem_union_left _ hp))
      (ihψ fun p hp => h p (Finset.mem_union_right _ hp))
  | or φ ψ ihφ ihψ =>
    exact or_congr (ihφ fun p hp => h p (Finset.mem_union_left _ hp))
      (ihψ fun p hp => h p (Finset.mem_union_right _ hp))
  | not φ ih => exact not_congr (ih h)

/-- Let `φ` be a quantifier-free rational polynomial predicate on $\mathbb R^n$. Suppose that on
each region of a finite partition into connected regions, every polynomial occurring in an atom
of `φ` has constant sign. At every point of a region, `φ` then has the same truth value as at
any sample point in that region. Connectedness is part of the setting but is not needed for
this implication.

Source: [S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006,
§6.4.1, pp. 285–286, the sign partition after (6.16) and the argument about evaluating the
predicate at one point per region just before §6.4.2][lavalle2006planning]. -/
public lemma eval_iff_of_signInvariant (φ : RationalPolynomialPredicate n)
    (P : Finpartition (Set.univ : Set (Fin n → ℝ)))
    (_hconn : ∀ R ∈ P.parts, IsConnected R)
    (hsign : ∀ R ∈ P.parts, ∀ p ∈ Internal.atomPolynomials φ, ∀ x ∈ R, ∀ y ∈ R,
      SignType.sign (MvPolynomial.aeval x p) = SignType.sign (MvPolynomial.aeval y p))
    {R : Set (Fin n → ℝ)} (hR : R ∈ P.parts) {s : Fin n → ℝ} (hs : s ∈ R) :
    ∀ x ∈ R, eval x φ ↔ eval s φ := by
  intro x hx
  exact eval_iff_of_sign_eq φ fun p hp => hsign R hR p hp x hx s hs

end Cslib.Planning.MotionPlanning.RationalPolynomialPredicate
