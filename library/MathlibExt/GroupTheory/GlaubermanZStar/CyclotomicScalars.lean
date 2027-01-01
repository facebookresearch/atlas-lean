/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.CyclotomicLocal
public import MathlibExt.GroupTheory.BurnsidePaqb.CentralCharacter
import MathlibExt.RepresentationTheory.CharacterRootsOfUnity

/-!
# Integral central scalars over cyclotomic localizations

The trace of a group element is a sum of roots of unity. The class scalar is therefore
in the cyclotomic field, and its known integrality puts it in the ring of integers before
localization. The same coefficient ring works for every subgroup.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open BurnsidePaqb NumberField MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem char_mem_fieldRange [Finite G] {n : ℕ} [NeZero n]
    (ψ : CyclotomicField n ℚ →+* ℂ)
    (ρ : Representation ℂ G V) (g : G) (hg : orderOf g ∣ n) : ρ.character g ∈ ψ.fieldRange := by
  let instG : Fintype G := Fintype.ofFinite G
  obtain ⟨ζ, hζ⟩ := (CyclotomicField.isCyclotomicExtension n ℚ).exists_isPrimitiveRoot
    (Set.mem_singleton n) (NeZero.ne n)
  change LinearMap.trace ℂ V (ρ g) ∈ ψ.fieldRange
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply ψ.fieldRange.multiset_sum_mem
  intro μ hμ
  obtain ⟨j, hj⟩ := hg
  have hm := CharacterTheory.hasEigenvalue_pow_orderOf_eq_one ρ g
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly (ρ g) μ).mpr (Polynomial.isRoot_of_mem_roots hμ))
  obtain ⟨m, _, he⟩ := (hζ.map_of_injective ψ.injective).eq_pow_of_pow_eq_one
    (show μ ^ n = 1 by rw [hj, pow_mul, hm, one_pow])
  exact ⟨ζ ^ m, (map_pow ψ ζ m).trans he⟩

/-- **Integral class scalars in a common cyclotomic field.** Suppose the orders of the elements
of a finite group $G$ divide $n>0$. For any embedding of $K=\mathbb Q(\zeta_n)$ in the
complex numbers, each conjugacy-class scalar of an irreducible complex representation is
the image of an element of the ring of integers of $K$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, (4.30); §11, Corollary 11.16)][dade1971blocknotes]. -/
public theorem exists_integer_class_scalar [Fintype G] {n : ℕ} [NeZero n]
    (ψ : CyclotomicField n ℚ →+* ℂ) (hn : ∀ g : G, orderOf g ∣ n) (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (c : ConjClasses G) : ∃ a : 𝓞 (CyclotomicField n ℚ),
      ψ a.val = centralScalar ρ c := by
  classical
  have hV : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hω := (eq_div_iff hdim).mpr (centralScalar_trace ρ c)
  have hmem : centralScalar ρ c ∈ ψ.fieldRange := by
    rw [hω]
    exact ψ.fieldRange.div_mem (ψ.fieldRange.sum_mem fun g _ ↦ char_mem_fieldRange ψ ρ g (hn g))
      (show (Module.finrank ℂ V : ℂ) ∈ ψ.fieldRange from ⟨_, map_natCast ψ _⟩)
  obtain ⟨a, ha⟩ := hmem
  refine ⟨⟨a, ?_⟩, ha⟩
  apply (isIntegral_algHom_iff (ψ.toIntAlgHom) ψ.injective).mp
  change IsIntegral ℤ (ψ a)
  rw [ha]
  exact centralScalar_isIntegral ρ c

end MathlibExt.GroupTheory.GlaubermanZStar
