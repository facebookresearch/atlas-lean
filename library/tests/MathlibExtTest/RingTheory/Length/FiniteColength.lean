/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Length.FiniteColength

/-!
# Tests for `Submodule.quotientRangeEquivOfInjective`

The fixture is `M = ℤ × ℤ`, its submodule `N = ℤ × 2ℤ` and the injective endomorphism
`f = 2 • id`. The class of `(0, 1)` in `M ⧸ N` is nonzero. The equivalence sends it to the
class of `(0, 2) = f (0, 1)` in `range f ⧸ f(N)`, which is nonzero too, and the inverse
returns the original class.
-/

@[expose] public section

namespace FiniteColengthTest

/-- The submodule `ℤ × 2ℤ` of `ℤ × ℤ`. -/
def N : Submodule ℤ (ℤ × ℤ) := (⊤ : Submodule ℤ ℤ).prod (Ideal.span {(2 : ℤ)})

/-- Multiplication by two on `ℤ × ℤ`. -/
def f : (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ := (2 : ℤ) • LinearMap.id

theorem f_apply (x : ℤ × ℤ) : f x = (2 : ℤ) • x := rfl

theorem f_injective : Function.Injective f := by
  intro x y h
  rw [f_apply, f_apply] at h
  exact smul_right_injective (ℤ × ℤ) two_ne_zero h

theorem f_zero_one : f ((0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (2 : ℤ)) := by
  simp [f_apply]

theorem zero_two_mem_range : ((0 : ℤ), (2 : ℤ)) ∈ LinearMap.range f :=
  ⟨((0 : ℤ), (1 : ℤ)), f_zero_one⟩

theorem zero_one_not_mem : ((0 : ℤ), (1 : ℤ)) ∉ N := by
  simp [N, Submodule.mem_prod, Ideal.mem_span_singleton]

/-- The class of `(0, 1)` in `M ⧸ N` is nonzero. -/
theorem class_zero_one_ne_zero :
    (Submodule.Quotient.mk ((0 : ℤ), (1 : ℤ)) : (ℤ × ℤ) ⧸ N) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  exact zero_one_not_mem

/-- The class of `(0, 2)` in `range f ⧸ f(N)` is nonzero. -/
theorem class_zero_two_ne_zero :
    (Submodule.Quotient.mk ⟨((0 : ℤ), (2 : ℤ)), zero_two_mem_range⟩ :
      LinearMap.range f ⧸ (N.map f).comap (LinearMap.range f).subtype) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  rintro ⟨y, hy, hfy⟩
  have hy01 : y = ((0 : ℤ), (1 : ℤ)) := f_injective (hfy.trans f_zero_one.symm)
  exact zero_one_not_mem (hy01 ▸ hy)

/-- The equivalence sends the class of `(0, 1)` to the class of `(0, 2) = f (0, 1)`. -/
theorem quotientRangeEquivOfInjective_zero_one :
    Submodule.quotientRangeEquivOfInjective N f f_injective
        (Submodule.Quotient.mk ((0 : ℤ), (1 : ℤ))) =
      Submodule.Quotient.mk ⟨((0 : ℤ), (2 : ℤ)), zero_two_mem_range⟩ := by
  simp only [Submodule.quotientRangeEquivOfInjective, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, LinearEquiv.coe_coe]
  exact congrArg Submodule.Quotient.mk (Subtype.ext f_zero_one)

/-- The inverse sends the class of `(0, 2)` back to the class of `(0, 1)`. -/
theorem quotientRangeEquivOfInjective_symm_zero_two :
    (Submodule.quotientRangeEquivOfInjective N f f_injective).symm
        (Submodule.Quotient.mk ⟨((0 : ℤ), (2 : ℤ)), zero_two_mem_range⟩) =
      Submodule.Quotient.mk ((0 : ℤ), (1 : ℤ)) :=
  (LinearEquiv.symm_apply_eq _).2 quotientRangeEquivOfInjective_zero_one.symm

end FiniteColengthTest
