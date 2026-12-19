/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Original component readers for native strict cone squares

For an actual square `φ ≫ b = a ≫ ψ`, use the native `mappingCone.map`.
The original cone inclusions and projections recover both endpoint maps.
Consequently this native strict-square construction is faithful on endpoint
data, even though its homology maps can lose information.

The degrees remain arbitrary integers. No projective or injective object,
expected cone isomorphism, exact functor or replacement hypothesis is used.
The construction itself, its identity and composition laws are native APIs.

Source: derived here from the native cone component formulas.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex.NativeConeSquare

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {I J I' J' : CochainComplex C ℤ} (φ : I ⟶ J) (ψ : I' ⟶ J')
  (a : I ⟶ I') (b : J ⟶ J') (h : φ ≫ b = a ≫ ψ)

/-- **The native cone square retains the original first inclusion.**

For preadditive `C` with binary biproducts, actual `φ,a,b,ψ,h` above and
`p + (-1) = q`, the first inclusion followed by the actual cone map equals
`a.f p` followed by the target first inclusion. All degrees are integers.

Source: derived here. -/
@[reassoc]
theorem inl_square (p q : ℤ) (hpq : p + (-1) = q) :
    (mappingCone.inl φ).v p q hpq ≫ (mappingCone.map φ ψ a b h).f q =
      a.f p ≫ (mappingCone.inl ψ).v p q hpq := by
  simp [mappingCone.map]

/-- **The native cone square retains the original second inclusion.**

For the same actual square and any integer `q`, the original second inclusion
followed by the cone map is `b.f q` followed by the target second inclusion.

Source: derived here. -/
@[reassoc]
theorem inr_square (q : ℤ) :
    (mappingCone.inr φ).f q ≫ (mappingCone.map φ ψ a b h).f q =
      b.f q ≫ (mappingCone.inr ψ).f q := by
  simp [mappingCone.map]

/-- **The original first cone projection reads the actual left endpoint.**

For `q + 1 = p`, postcomposing the cone map with the target first projection
is the original first projection followed by `a.f p`. No inverse is assumed.

Source: derived here. -/
@[reassoc]
theorem square_fst (q p : ℤ) (hqp : q + 1 = p) :
    (mappingCone.map φ ψ a b h).f q ≫ (mappingCone.fst ψ).1.v q p hqp =
      (mappingCone.fst φ).1.v q p hqp ≫ a.f p := by
  apply (mappingCone.ext_from_iff (φ := φ) p q hqp _ _).2
  constructor
  · simp only [inl_square_assoc, mappingCone.inl_v_fst_v,
      mappingCone.inl_v_fst_v_assoc, Category.comp_id, Category.id_comp]
  · simp only [inr_square_assoc, mappingCone.inr_f_fst_v,
      mappingCone.inr_f_fst_v_assoc, comp_zero, zero_comp]

/-- **The original second cone projection reads the actual right endpoint.**

For every integer `q`, postcomposing the actual cone map with the target
second projection gives the original second projection followed by `b.f q`.

Source: derived here. -/
@[reassoc]
theorem square_snd (q : ℤ) :
    (mappingCone.map φ ψ a b h).f q ≫
        (mappingCone.snd ψ).v q q (add_zero q) =
      (mappingCone.snd φ).v q q (add_zero q) ≫ b.f q := by
  apply (mappingCone.ext_from_iff (φ := φ) (q + 1) q rfl _ _).2
  constructor
  · simp only [inl_square_assoc, mappingCone.inl_v_snd_v,
      mappingCone.inl_v_snd_v_assoc, comp_zero, zero_comp]
  · simp only [inr_square_assoc, mappingCone.inr_f_snd_v,
      mappingCone.inr_f_snd_v_assoc, Category.comp_id, Category.id_comp]

/-- **Original inclusions and projections recover the left endpoint.**

For `q + 1 = p`, the original first inclusion, actual cone map and target
first projection compose to `a.f p`. This is an earned component reader.

Source: derived here. -/
theorem recover_left (q p : ℤ) (hqp : q + 1 = p) :
    ((mappingCone.inl φ).v p q (by rw [← hqp]; simp) ≫
        (mappingCone.map φ ψ a b h).f q) ≫
      (mappingCone.fst ψ).1.v q p hqp = a.f p := by
  rw [inl_square, Category.assoc, mappingCone.inl_v_fst_v, Category.comp_id]

/-- **Original inclusions and projections recover the right endpoint.**

At each integer `q`, the original second inclusion, actual cone map and target
second projection compose to `b.f q`, without a faithful-observer premise.

Source: derived here. -/
theorem recover_right (q : ℤ) :
    ((mappingCone.inr φ).f q ≫ (mappingCone.map φ ψ a b h).f q) ≫
      (mappingCone.snd ψ).v q q (add_zero q) = b.f q := by
  rw [inr_square, Category.assoc, mappingCone.inr_f_snd_v, Category.comp_id]

/-- **Equality of actual native strict cone maps recovers both endpoints.**

For two actual squares with the same `φ,ψ`, their native cone maps are equal
exactly when both endpoint maps are equal. The original component readers
prove this; no faithfulness of a separate functor is assumed.

Source: derived here. -/
theorem square_eq_iff (a' : I ⟶ I') (b' : J ⟶ J')
    (h' : φ ≫ b' = a' ≫ ψ) :
    mappingCone.map φ ψ a b h = mappingCone.map φ ψ a' b' h' ↔
      a = a' ∧ b = b' := by
  constructor
  · intro he
    constructor
    · ext p
      let q := p - 1
      have hqp : q + 1 = p := by dsimp [q]; simp
      have hr := congrArg (fun f : mappingCone φ ⟶ mappingCone ψ =>
        ((mappingCone.inl φ).v p q (by rw [← hqp]; simp) ≫ f.f q) ≫
          (mappingCone.fst ψ).1.v q p hqp) he
      simpa only [recover_left] using hr
    · ext q
      have hr := congrArg (fun f : mappingCone φ ⟶ mappingCone ψ =>
        ((mappingCone.inr φ).f q ≫ f.f q) ≫
          (mappingCone.snd ψ).v q q (add_zero q)) he
      simpa only [recover_right] using hr
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Zero endpoint data give the actual zero cone map.**

The zero maps form an actual square between arbitrary `φ,ψ`; the native
construction sends it to zero. This is a map law, not an object-zero model.

Source: derived here. -/
@[simp]
theorem square_zero :
    mappingCone.map φ ψ 0 0 (by simp) = 0 := by
  ext q
  apply (mappingCone.ext_from_iff (φ := φ) (q + 1) q rfl _ _).2
  constructor <;> simp [mappingCone.map]

/-- **Vanishing of an actual cone square is exactly vanishing of its endpoints.**

Use the same actual square. The original component readers distinguish
structural cone-map vanishing from vanishing after a homology observation.

Source: derived here. -/
theorem square_eq_zero_iff :
    mappingCone.map φ ψ a b h = 0 ↔ a = 0 ∧ b = 0 := by
  simpa only [square_zero] using square_eq_iff φ ψ a b h 0 0 (by simp)

end CochainComplex.NativeConeSquare
