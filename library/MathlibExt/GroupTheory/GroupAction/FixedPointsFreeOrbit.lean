/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fixed points in an orbit of a freely acting subgroup

Let a finite group act on a finite set, let `C` be a subgroup normalised by `τ` that acts
freely, and let `x` be fixed by `τ`. Then the points of the `C`-orbit of `x` fixed by `τ` are in
bijection with the elements of `C` commuting with `τ`: `c • x` is fixed by `τ` exactly when
`τ * c = c * τ`.

## Main results

* `MulAction.card_fixed_mem_orbit_eq_card_commute`
-/

@[expose] public section

namespace MulAction

/-- If `τ` normalises `C`, fixes `x`, and `C` acts freely, then the number of `τ`-fixed points in
the `C`-orbit of `x` equals the number of `c ∈ C` commuting with `τ`. -/
theorem card_fixed_mem_orbit_eq_card_commute
    {G X : Type*} [Group G] [MulAction G X]
    (C : Subgroup G) (τ : G) (x : X)
    (hnormal : ∀ c : C, τ * (c : G) * τ⁻¹ ∈ C)
    (hx : τ • x = x)
    (hfree : ∀ (c : C) (y : X), (c : G) • y = y → c = 1) :
    Nat.card {y : X // τ • y = y ∧ ∃ c : C, (c : G) • x = y} =
      Nat.card {c : C // τ * (c : G) = (c : G) * τ} := by
  classical
  let toFiber :
      {c : C // τ * (c : G) = (c : G) * τ} →
        {y : X // τ • y = y ∧ ∃ c : C, (c : G) • x = y} :=
    fun c =>
      ⟨(c.1 : G) • x, by
        constructor
        · calc
            τ • ((c.1 : G) • x) =
                (τ * (c.1 : G)) • x := by
                  rw [mul_smul]
            _ = ((c.1 : G) * τ) • x := by
                  rw [c.2]
            _ = (c.1 : G) • (τ • x) := by
                  rw [mul_smul]
            _ = (c.1 : G) • x := by
                  rw [hx]
        · exact ⟨c.1, rfl⟩⟩
  have hinjective : Function.Injective toFiber := by
    intro a b hab
    have hab' : (a.1 : G) • x = (b.1 : G) • x :=
      congrArg Subtype.val hab
    let k : C := b.1⁻¹ * a.1
    have hkfix : (k : G) • x = x := by
      calc
        (k : G) • x =
            ((b.1 : G)⁻¹ * (a.1 : G)) • x := by
              rfl
        _ = (b.1 : G)⁻¹ • ((a.1 : G) • x) := by
              rw [mul_smul]
        _ = (b.1 : G)⁻¹ • ((b.1 : G) • x) := by
              rw [hab']
        _ = x := by
              simp
    have hk : k = 1 := hfree k x hkfix
    have habval : a.1 = b.1 := by
      have hmul := congrArg (fun z : C => b.1 * z) hk
      simpa [k] using hmul
    exact Subtype.ext habval
  have hsurjective : Function.Surjective toFiber := by
    intro y
    rcases y.2.2 with ⟨c, hcy⟩
    let c' : C :=
      ⟨τ * (c : G) * τ⁻¹, hnormal c⟩
    have hinvx : τ⁻¹ • x = x := by
      calc
        τ⁻¹ • x = τ⁻¹ • (τ • x) := by
          rw [hx]
        _ = x := by
          simp
    have hc'action : (c' : G) • x = (c : G) • x := by
      calc
        (c' : G) • x =
            (τ * (c : G) * τ⁻¹) • x := by
              rfl
        _ = τ • ((c : G) • (τ⁻¹ • x)) := by
              simp only [mul_smul]
        _ = τ • ((c : G) • x) := by
              rw [hinvx]
        _ = τ • y := by
              rw [hcy]
        _ = y := y.2.1
        _ = (c : G) • x := hcy.symm
    let k : C := c⁻¹ * c'
    have hkfix : (k : G) • x = x := by
      calc
        (k : G) • x =
            ((c : G)⁻¹ * (c' : G)) • x := by
              rfl
        _ = (c : G)⁻¹ • ((c' : G) • x) := by
              rw [mul_smul]
        _ = (c : G)⁻¹ • ((c : G) • x) := by
              rw [hc'action]
        _ = x := by
              simp
    have hk : k = 1 := hfree k x hkfix
    have hc'eq : c' = c := by
      have hmul := congrArg (fun z : C => c * z) hk
      simpa [k] using hmul
    have hconj : τ * (c : G) * τ⁻¹ = (c : G) := by
      simpa [c'] using congrArg (fun z : C => (z : G)) hc'eq
    have hcomm : τ * (c : G) = (c : G) * τ := by
      calc
        τ * (c : G) =
            (τ * (c : G) * τ⁻¹) * τ := by
              simp [mul_assoc]
        _ = (c : G) * τ := by
              rw [hconj]
    refine ⟨⟨c, hcomm⟩, ?_⟩
    apply Subtype.ext
    change (c : G) • x = (y : X)
    exact hcy
  exact
    (Nat.card_congr
      (Equiv.ofBijective toFiber ⟨hinjective, hsurjective⟩)).symm

end MulAction
