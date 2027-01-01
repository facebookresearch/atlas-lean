/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Band
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-! # Length of products of high powers -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric
open scoped commutatorElement

/-- Raising one input to this power reflects commutation. -/
@[expose] public def Reflects (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∀ a b : G, Commute a (b ^ n) → Commute a b

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ A : ℝ} {a b : G} {n m : ℕ}

/-- Swapping two factors preserves the shift of their product for an isometric action. -/
public theorem shift_comm (X : Type*) [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (a b : G) : shift X (a*b) = shift X (b*a) := by
  simpa [mul_assoc] using shift_conj X (b * a) a

private theorem prod_one [Nonempty X] (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (ac : Movers G X A) (rig : ConjRigid G) (hd : 1 ≤ δ) (ha : 0 ≤ A)
    (hn : 100000 ≤ n) (hm : 100000 ≤ m) (rm : Reflects G m) (hab : ¬ Commute a b)
    (hba : m * shift X b ≤ n * shift X a) :
    n * shift X a ≤ 1000000 * (shift X (a^n * b^m) + n * δ + m * δ + A) := by
  obtain ⟨x, hx⟩ := min_vertex v (a^n * b^m)
  have hp := shift_nonneg (X := X) (a^n * b^m)
  have hd₁ := mul_nonneg (Nat.cast_nonneg n) h.nonneg
  have hd₂ := mul_nonneg (Nat.cast_nonneg m) h.nonneg
  by_contra! hlt
  have he : dist ((a⁻¹) ^ n • x) (b ^ m • x) = shift X (a ^ n * b ^ m) := by
    rw [← hx, inv_pow, ← dist_smul (a^n), smul_inv_smul, mv, mul_smul]
  have H := commute_of_power_distance (g := a⁻¹) (f := b) v h ac rig hd x hn hm
    (by rw [shift_inv]; linarith) (by rw [shift_inv]; linarith) (by rw [shift_inv]; linarith)
    (by rw [shift_inv]; exact hba) (by rw [he, shift_inv]; linarith)
  have h' : Commute a⁻¹ b := H.elim id (rm _ _)
  exact hab (by simpa using h'.inv_left)

/-- Control of both scaled shifts by the shift of the product, with additive errors, for
noncommuting roots under the action and power-reflection hypotheses below. -/
public theorem product_lower [Nonempty X] (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (ac : Movers G X A) (rig : ConjRigid G) (hd : 1 ≤ δ) (ha : 0 ≤ A)
    (hn : 100000 ≤ n) (hm : 100000 ≤ m) (rn : Reflects G n) (rm : Reflects G m)
    (hab : ¬ Commute a b) :
    max (n * shift X a) (m * shift X b) ≤
      1000000 * (shift X (a^n * b^m) + n * δ + m * δ + A) := by
  rcases le_total (m * shift X b) (n * shift X a) with he | he
  · rw [max_eq_left he]
    exact prod_one v h ac rig hd ha hn hm rm hab he
  · rw [max_eq_right he, shift_comm X (a^n)]
    have H := prod_one v h ac rig hd ha hm hn rn (fun hh => hab hh.symm) he
    linarith

/-- Control of the first scaled shift by the commutator shift, with additive errors, for
noncommuting roots under the action and power-reflection hypotheses below. -/
public theorem comm_lower [Nonempty X] (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (ac : Movers G X A) (rig : ConjRigid G) (hd : 1 ≤ δ) (ha : 0 ≤ A)
    (hn : 100000 ≤ n) (rn : Reflects G n) (hab : ¬ Commute a b) :
    n * shift X a ≤ 1000000 * (shift X ⁅a^n,b^n⁆ + 2 * n * δ + A) := by
  have hne : ¬ Commute a (b^n * a⁻¹ * (b^n)⁻¹) := by
    intro he
    apply hab
    apply rn
    apply rig
    simpa [mul_assoc] using he.inv_right
  have H := product_lower v h ac rig hd ha hn hn rn rn hne
  rw [conj_pow, inv_pow, ← mul_assoc, ← mul_assoc, ← commutatorElement_def] at H
  exact (le_max_left _ _).trans (H.trans (by linarith))

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
