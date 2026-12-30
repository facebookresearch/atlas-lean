/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic

/-!
# The rational quotient coefficient sequence
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct nonZeroDivisors
namespace ModuleCat.RationalQuotientTor

abbrev includeInt : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℚ :=
  ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap
abbrev modInt : ModuleCat.of ℤ ℚ ⟶ ModuleCat.of ℤ (AddCircle (1 : ℚ)) :=
  ModuleCat.ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap

def coefficientRow : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk includeInt modInt (by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  change ((z : ℚ) : AddCircle (1 : ℚ)) = 0
  exact (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).mpr ⟨z, by simp⟩)

/-- **Quotienting rational coefficients by the integers gives a short exact sequence.**
The first map from $\mathbb Z$ to $\mathbb Q$ is the ordinary inclusion. The next map sends
a rational number to its residue modulo $\mathbb Z$; its kernel consists exactly of the
integral rational numbers, and it is surjective.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 2, printed p. 267, for the Tor calculation with $\mathbb Q/\mathbb Z$. The
proof of Corollary 3A.7 on the same page gives this short exact coefficient sequence. -/
lemma coefficient_exact : coefficientRow.ShortExact := by
  unfold coefficientRow; apply ModuleCat.shortComplex_shortExact
  · intro x; change (x : AddCircle (1 : ℚ)) = 0 ↔ ∃ z : ℤ, (z : ℚ) = x
    rw [AddCircle.coe_eq_zero_iff]; simp
  · exact (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℚ))
  · exact QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ))

/-- **The kernel of rationalization consists of the torsion elements.** For an arbitrary
abelian group $A$, the element $a\otimes 1$ vanishes in $A\otimes_{\mathbb Z}\mathbb Q$
exactly when some nonzero integer annihilates $a$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 2, printed p. 267, for the torsion identification.
This kernel description for the map into rational coefficients is used in the derivation. -/
lemma tmul_one_zero_iff (A : ModuleCat.{0} ℤ) (a : A) : a ⊗ₜ[ℤ] (1 : ℚ) = 0 ↔
    a ∈ Submodule.torsion ℤ A := by
  have h := IsLocalization.tensorProduct_isLocalizedModule (M := A) ℤ⁰ ℚ
  rw [← (TensorProduct.comm ℤ A ℚ).map_eq_zero_iff, TensorProduct.comm_tmul]
  exact IsLocalizedModule.eq_zero_iff ℤ⁰ (TensorProduct.mk ℤ ℚ A 1)

end ModuleCat.RationalQuotientTor
