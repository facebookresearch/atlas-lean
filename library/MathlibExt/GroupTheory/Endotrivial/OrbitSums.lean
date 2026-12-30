/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs

/-!
# Two sums over group actions

For prime p, an invariant function on a finite set with a p-group action sums
in a field of characteristic p to the same value as a constant when they agree
at fixed points.
For a finite group, an invariant function supported on free orbits can
be obtained by summing translates of a function.
-/

@[expose] public section

namespace Endotrivial

variable {G X k : Type*} [Group G] [MulAction G X]

/-- For a prime `p`, a p-group acting on a finite set `X`, and a field of
characteristic `p`, an invariant function taking the value `c` on all fixed
points sums to `|X| c`. This uses `IsPGroup.card_orbit`. -/
theorem sum_fixed_value {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G)
    [Fintype X] [Field k] [CharP k p] (f : X → k) (c : k)
    (hi : ∀ g : G, ∀ x, f (g • x) = f x)
    (hf : ∀ x, (∀ g : G, g • x = x) → f x = c) :
    ∑ x, f x = (Fintype.card X : k) * c := by
  classical
  have h : ∑ x, (f x - c) = 0 := by
    rw [← (MulAction.selfEquivSigmaOrbits G X).symm.sum_comp (fun x => f x - c),
      Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun q _ => ?_
    change ∑ x : MulAction.orbit G q.out, (f x.val - c) = 0
    have he (x : MulAction.orbit G q.out) : f x.val = f q.out := by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp x.2
      rw [← hg, hi]
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    obtain ⟨n, hn⟩ := hp.card_orbit q.out
    rw [Nat.card_eq_fintype_card] at hn
    cases n with
    | zero =>
      have hx := MulAction.mem_fixedPoints_iff_card_orbit_eq_one.mpr (hn.trans (pow_zero p))
      rw [hf q.out hx, sub_self, mul_zero]
    | succ n =>
      rw [hn, pow_succ, Nat.cast_mul, CharP.cast_eq_zero k p, mul_zero, zero_mul]
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sub_eq_zero] using h

/-- For a finite group acting on `X`, any invariant function into an additive
commutative monoid that vanishes at points with nontrivial stabilizer is
a sum of translates of a function on `X`. -/
theorem sum_translates [Fintype G] {A : Type*} [AddCommMonoid A] (f : X → A)
    (hi : ∀ g : G, ∀ x, f (g • x) = f x)
    (hf : ∀ x, ∀ g : G, g ≠ 1 → g • x = x → f x = 0) :
    ∃ b : X → A, ∀ x, ∑ g : G, b (g • x) = f x := by
  classical
  let q : X → MulAction.orbitRel.Quotient G X := Quotient.mk''
  let b (x : X) := if x = (q x).out then f x else 0
  refine ⟨b, fun x => ?_⟩
  have e (g : G) : q (g • x) = q x :=
    Quotient.sound' (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
    (show MulAction.orbitRel G X (q x).out x from Quotient.exact' (Quotient.out_eq' (q x))))
  by_cases h : f x = 0
  · simp [b, hi, h]
  rw [Fintype.sum_eq_single a]
  · unfold b
    rw [e, hi, ite_eq_left ha]
  · intro g hg
    have ne : g • x ≠ (q x).out := by
      intro he
      exact h (hf x (a⁻¹ * g) (fun hc => hg (inv_mul_eq_one.mp hc).symm)
        (by rw [mul_smul, he, ← ha, inv_smul_smul]))
    simp [b, e, ne]

end Endotrivial
