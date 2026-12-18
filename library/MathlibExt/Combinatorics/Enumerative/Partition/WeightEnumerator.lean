/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Weight enumerators

The weight enumerator of a weight map `w : α → ℕ` is the integer power series whose coefficient
of `X ^ n` is the number of elements of weight `n` when there are finitely many of them, and `0`
otherwise. When both weight maps have finite fibers, the weight enumerator of a sum of weights on
a product is the product of their weight enumerators, and the weight enumerator of a disjoint
union is their sum. Adding a constant `k` to the weight multiplies the weight enumerator by
`X ^ k`, with no finiteness condition.
-/

namespace MetaMathlibExt.WeightEnumerator

@[expose] public section

open Finset Finset.HasAntidiagonal PowerSeries

/-- The weight enumerator of `w : α → ℕ`: the power series whose coefficient of `X ^ n` is the
number `Nat.card {a // w a = n}` of elements of weight `n`, which is `0` when that fiber is
infinite. -/
noncomputable def enumerator {α : Type*} (w : α → ℕ) : ℤ⟦X⟧ :=
  mk fun n ↦ (Nat.card {a // w a = n} : ℤ)

/-- Every fiber `{a // w a = n}` of the weight map `w : α → ℕ` is finite. -/
def FiniteFibers {α : Type*} (w : α → ℕ) : Prop :=
  ∀ n, Finite {a // w a = n}

/-- The restriction of a weight map with finite fibers to a subtype has finite fibers. -/
theorem finiteFibers_subtype {α : Type*} {w : α → ℕ} (hw : FiniteFibers w)
    (p : α → Prop) : FiniteFibers (fun a : Subtype p ↦ w a.1) := by
  intro n
  let _ := hw n
  exact Finite.of_injective (fun a ↦ (⟨a.1.1, a.2⟩ : {x // w x = n}))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : {x // w x = n} ↦ x.1) h)))

/-- Weight maps that correspond under an equivalence preserving weights have the same weight
enumerator. -/
theorem enumerator_congr {α β : Type*} (u : α → ℕ) (v : β → ℕ)
    (e : α ≃ β) (h : ∀ a, u a = v (e a)) : enumerator u = enumerator v := by
  ext n
  simp only [enumerator, coeff_mk]
  exact_mod_cast Nat.card_congr (e.subtypeEquiv fun a ↦ by rw [h a])

/-- The pairs `(a, b)` with `u a + v b = n` correspond to the triples of a decomposition
`n = i + j` in `antidiagonal n`, an `a` with `u a = i` and a `b` with `v b = j`. -/
def sumFiberEquiv {α β : Type*} (u : α → ℕ) (v : β → ℕ) (n : ℕ) :
    {z : α × β // u z.1 + v z.2 = n} ≃
      (Σ m : antidiagonal n, {a // u a = m.1.1} × {b // v b = m.1.2}) where
  toFun z := ⟨⟨(u z.1.1, v z.1.2), mem_antidiagonal.mpr z.2⟩, ⟨z.1.1, rfl⟩, ⟨z.1.2, rfl⟩⟩
  invFun z := ⟨(z.2.1.1, z.2.2.1), by
    rw [z.2.1.2, z.2.2.2]
    exact mem_antidiagonal.mp z.1.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩
    cases ha
    cases hb
    rfl

/-- For weight maps with finite fibers, the weight enumerator of `(a, b) ↦ u a + v b` on
`α × β` is the product of the weight enumerators of `u` and `v`. -/
theorem enumerator_prod {α β : Type*} {u : α → ℕ} {v : β → ℕ}
    (hu : FiniteFibers u) (hv : FiniteFibers v) :
    enumerator (fun z : α × β ↦ u z.1 + v z.2) = enumerator u * enumerator v := by
  ext n
  let _ (m : antidiagonal n) : Finite ({a // u a = m.1.1} × {b // v b = m.1.2}) :=
    have := hu m.1.1
    have := hv m.1.2
    inferInstance
  rw [coeff_mul]
  simp only [enumerator, coeff_mk]
  rw [Nat.card_congr (sumFiberEquiv u v n), Nat.card_sigma, Nat.cast_sum]
  simp only [Nat.card_prod, Nat.cast_mul]
  exact sum_attach (antidiagonal n) (fun m ↦
    (Nat.card {a // u a = m.1} : ℤ) * (Nat.card {b // v b = m.2} : ℤ))

/-- For weight maps with finite fibers, the weight enumerator of `Sum.elim u v` on `α ⊕ β` is
the sum of the weight enumerators of `u` and `v`. -/
theorem enumerator_sum {α β : Type*} {u : α → ℕ} {v : β → ℕ}
    (hu : FiniteFibers u) (hv : FiniteFibers v) :
    enumerator (Sum.elim u v) = enumerator u + enumerator v := by
  ext n
  let _ := hu n
  let _ := hv n
  let e : {z : α ⊕ β // Sum.elim u v z = n} ≃
      {a // u a = n} ⊕ {b // v b = n} :=
    { toFun := fun ⟨z, hz⟩ ↦ match z with
        | .inl a => .inl ⟨a, hz⟩
        | .inr b => .inr ⟨b, hz⟩
      invFun := fun z ↦ match z with
        | .inl a => ⟨.inl a.1, a.2⟩
        | .inr b => ⟨.inr b.1, b.2⟩
      left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  simp [enumerator, Nat.card_congr e]

/-- For a weight map with finite fibers and a predicate `p`, the weight enumerator is the sum
of the weight enumerators of its restrictions to `p` and to `¬p`. -/
theorem enumerator_split {α : Type*} {w : α → ℕ} (hw : FiniteFibers w)
    (p : α → Prop) :
    enumerator w = enumerator (fun a : Subtype p ↦ w a.1) +
      enumerator (fun a : {a // ¬p a} ↦ w a.1) := by
  classical
  rw [← enumerator_sum (finiteFibers_subtype hw p) (finiteFibers_subtype hw _)]
  exact (enumerator_congr _ _ (Equiv.sumCompl p) (by intro a; cases a <;> rfl)).symm

/-- Adding `k` to every weight multiplies the weight enumerator by `X ^ k`. -/
theorem enumerator_shift {α : Type*} (w : α → ℕ) (k : ℕ) :
    enumerator (fun a ↦ k + w a) = X ^ k * enumerator w := by
  ext n
  rw [coeff_X_pow_mul']
  simp only [enumerator, coeff_mk]
  split_ifs with h
  · have e : {a // k + w a = n} ≃ {a // w a = n - k} :=
      Equiv.subtypeEquivRight fun a ↦ by omega
    rw [Nat.card_congr e]
  · have : IsEmpty {a // k + w a = n} := ⟨fun a ↦ h (by
      have ha : k + w a.1 = n := a.2
      omega)⟩
    simp

/-- On a type with exactly one element, the zero weight map has weight enumerator `1`. -/
theorem enumerator_zero {α : Type*} [Nonempty α] [Subsingleton α] :
    enumerator (fun _ : α ↦ 0) = 1 := by
  ext n
  cases n with
  | zero => simp [enumerator, Nat.card_unique]
  | succ n => simp [enumerator, coeff_one]
end

end MetaMathlibExt.WeightEnumerator
