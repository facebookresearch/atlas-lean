/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Tactic.LinearCombination

/-!
# Intersections of `I + (f)` and `I + (g)` for coprime `f`, `g`

In a commutative ring, if `f` and `g` are coprime then `(I + (f)) ∩ (I + (g)) = I + (f g)` for every ideal
`I` (a Chinese-remainder-type identity relative to `I`).

## Main declarations

* `Ideal.sup_span_singleton_inf_sup_span_singleton_of_isCoprime`
-/

@[expose] public section

namespace Ideal

/-- If `f` and `g` are coprime, then `(I ⊔ span {f}) ⊓ (I ⊔ span {g}) = I ⊔ span {f * g}`. -/
theorem sup_span_singleton_inf_sup_span_singleton_of_isCoprime {R : Type*} [CommRing R] (I : Ideal R)
    (f g : R) (hfg : IsCoprime f g) :
    (I ⊔ Ideal.span {f}) ⊓ (I ⊔ Ideal.span {g}) = I ⊔ Ideal.span {f * g} := by
  apply le_antisymm
  · intro x hx
    have hxf := (Submodule.mem_inf.mp hx).1
    have hxg := (Submodule.mem_inf.mp hx).2
    rw [Submodule.mem_sup] at hxf hxg
    obtain ⟨a₁, ha₁, b₁, hb₁, hx1⟩ := hxf
    obtain ⟨a₂, ha₂, b₂, hb₂, hx2⟩ := hxg
    rw [Ideal.mem_span_singleton] at hb₁ hb₂
    obtain ⟨r₁, hr₁⟩ := hb₁
    obtain ⟨r₂, hr₂⟩ := hb₂
    obtain ⟨u, v, huv⟩ := hfg
    have heq1 : x = a₁ + f * r₁ := by rw [← hx1, hr₁]
    have heq2 : x = a₂ + g * r₂ := by rw [← hx2, hr₂]
    rw [Submodule.mem_sup]
    refine ⟨a₂ * (u * f) + a₁ * (v * g), ?_, f * g * (r₂ * u + r₁ * v), ?_, ?_⟩
    · exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha₂) (Ideal.mul_mem_right _ _ ha₁)
    · exact Ideal.mem_span_singleton.mpr ⟨r₂ * u + r₁ * v, rfl⟩
    · linear_combination -v * g * heq1 - u * f * heq2 + x * huv
  · apply sup_le
    · exact le_inf le_sup_left le_sup_left
    · intro x hx
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨c, hc⟩ := hx
      rw [hc]
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · apply Submodule.mem_sup_right
        rw [Ideal.mem_span_singleton]
        exact ⟨g * c, by ring⟩
      · apply Submodule.mem_sup_right
        rw [Ideal.mem_span_singleton]
        exact ⟨f * c, by ring⟩

end Ideal
