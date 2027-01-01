/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# The dimension of the product of two spaces of functions

Let `A` and `B` be nonzero finite-dimensional spaces of functions on a set, with values in a field.
If the product of a nonzero element of `A` and a nonzero element of `B` is never zero, then the
space spanned by the products has dimension at least `dim A + dim B - 1`
(`Submodule.finrank_add_finrank_le_finrank_mul_add_one`).
-/

public section

open Module

variable {k α : Type*} [Field k]

private theorem finrank_le_finrank_inf_ker_add_one {U : Type*} [AddCommGroup U] [Module k U]
    (Q : Submodule k U) [Module.Finite k Q] (φ : U →ₗ[k] k) :
    finrank k Q ≤ finrank k ↥(Q ⊓ LinearMap.ker φ) + 1 := by
  let g := φ.domRestrict Q
  have h₁ : (LinearMap.ker g).map Q.subtype = Q ⊓ LinearMap.ker φ := by
    ext v
    exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a.property, ha⟩, fun h ↦ ⟨⟨v, h.1⟩, h.2, rfl⟩⟩
  have h₂ : finrank k (LinearMap.range g) ≤ 1 := by simpa using (LinearMap.range g).finrank_le
  rw [← h₁, Submodule.finrank_map_subtype_eq, ← g.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_le_add_left h₂ _

-- Induction on the dimension of a space `W` containing all products. If `a * b` does not vanish at
-- `t`, passing to the functions in `A` and in `W` that vanish at `t` lowers `dim A` by at most one
-- and `dim W` by at least one.
private theorem finrank_add_finrank_le_of_mul_le (A B W : Submodule k (α → k))
    [Module.Finite k A] [Module.Finite k B] [Module.Finite k W] (hA : A ≠ ⊥) (hB : B ≠ ⊥)
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≠ 0 → b ≠ 0 → a * b ≠ 0) (hW : A * B ≤ W) :
    finrank k A + finrank k B ≤ finrank k W + 1 := by
  induction hd : finrank k W using Nat.strong_induction_on generalizing A W with
  | ind d ih =>
    obtain ⟨a, ha, ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
    obtain ⟨b, hb, hb'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
    obtain ⟨t, ht⟩ := Function.ne_iff.mp (h a ha b hb ha' hb')
    let p := (LinearMap.proj t : (α → k) →ₗ[k] k)
    let A' := A ⊓ LinearMap.ker p
    have hdim : finrank k A ≤ finrank k A' + 1 := finrank_le_finrank_inf_ker_add_one A p
    by_cases h0 : A' = ⊥
    · have hle : finrank k B ≤ finrank k W := by
        let g := ((LinearMap.mulLeft k a).domRestrict B).codRestrict W
          (fun b ↦ hW (Submodule.mul_mem_mul ha b.property))
        apply LinearMap.finrank_le_finrank_of_injective (f := g)
        apply LinearMap.ker_eq_bot.mp
        refine eq_bot_iff.mpr fun x hx ↦ Subtype.ext ?_
        exact not_not.mp fun hn ↦ h a ha x x.property ha' hn
          (congrArg Subtype.val (show g x = 0 from hx))
      rw [h0, finrank_bot] at hdim
      omega
    let W' := W ⊓ LinearMap.ker p
    have hlt : W' < W := lt_of_le_not_ge inf_le_left
      (fun h' ↦ ht (h' (hW (Submodule.mul_mem_mul ha hb))).2)
    have hl := (Submodule.finrank_lt_finrank_of_lt hlt).trans_eq hd
    have : Module.Finite k A' := Submodule.finiteDimensional_of_le (show A' ≤ A from inf_le_left)
    have : Module.Finite k W' := Submodule.finiteDimensional_of_le hlt.le
    have hW' : A' * B ≤ W' := by
      refine Submodule.mul_le.mpr fun u hu v hv ↦ ⟨hW (Submodule.mul_mem_mul hu.1 hv), ?_⟩
      change u t * v t = 0
      rw [show u t = 0 from hu.2, zero_mul]
    have := ih _ hl A' W' h0 (fun u hu ↦ h u hu.1) hW' rfl
    omega

/-- **The dimension of a product of spaces of functions.** Let `A` and `B` be nonzero
finite-dimensional spaces of functions on a set `α` with values in a field `k`, such that the
product of a nonzero element of `A` and a nonzero element of `B` is never zero. Then
`dim A + dim B ≤ dim (A * B) + 1`, where `A * B` is the space spanned by the products. -/
theorem Submodule.finrank_add_finrank_le_finrank_mul_add_one (A B : Submodule k (α → k))
    [Module.Finite k A] [Module.Finite k B] (hA : A ≠ ⊥) (hB : B ≠ ⊥)
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≠ 0 → b ≠ 0 → a * b ≠ 0) :
    finrank k A + finrank k B ≤ finrank k ↥(A * B) + 1 := by
  have : Module.Finite k ↥(A * B) := Module.Finite.of_fg
    ((Module.Finite.iff_fg.mp inferInstance).mul (Module.Finite.iff_fg.mp inferInstance))
  exact finrank_add_finrank_le_of_mul_le A B _ hA hB h le_rfl
