/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.StarCollapse.Proper
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic

/-!
# A star-shaped compact set can be collapsed without changing the ambient space
-/

public noncomputable section
open Set Metric NormedSpace Function
open scoped unitInterval
namespace Topology.StarCollapse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {a : E} {A : Set E}

/-- **The quotient collapsing a compact star-shaped set is homeomorphic to the ambient space.**
Let $A$ be a compact subset of a proper real normed space $E$, star-shaped about $a\in A$.
Give $E$ the equivalence relation identifying all of $A$ and no further distinct points. Its
quotient is homeomorphic to $E$, with the class of $A$ sent to $a$ and every other point sent
along the ray from $a$ to radius $d(x,A)$.

Source: Derived here for the planar cases posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.5(1–5), printed p. 120. -/
@[expose]
def quotientHomeomorph (hs : StarConvex ℝ a A) (ha : a ∈ A) (hc : IsCompact A) (s : E → E → Prop)
    (he : ∀ x y, s x y ↔ x = y ∨ x ∈ A ∧ y ∈ A) : Quot s ≃ₜ E :=
  let q : C(E, E) := ⟨radial a A 1, at_time ha 1⟩
  (Homeomorph.Quot.congrRight (r' := (Setoid.ker q).r) fun x y =>
    (he x y).trans (final_fiber hs ha hc.isClosed x y).symm).trans
      (IsQuotientMap.homeomorph (f := q) (proper_quotient hc ha 1).2)

lemma quotient_read (hs : StarConvex ℝ a A) (ha : a ∈ A) (hc : IsCompact A) (s : E → E → Prop)
    (he : ∀ x y, s x y ↔ x = y ∨ x ∈ A ∧ y ∈ A) (x : E) :
    quotientHomeomorph hs ha hc s he (Quot.mk s x) = a + infDist x A • normalize (x - a) := by
  change radial a A 1 x = _; simp [radial, radius]

/-- **Deleting the star-shaped set leaves a space homeomorphic to a punctured ambient space.**
For a compact set $A$ star-shaped about $a\in A$ in a proper real normed space $E$, the
complement $E\setminus A$ is homeomorphic to $E\setminus\{a\}$. The forward map is radial,
with new radius the distance to $A$.

Source: Derived here for the planar cases posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.5(1–5), printed p. 120. -/
@[expose]
def complement (hs : StarConvex ℝ a A) (ha : a ∈ A) (hc : IsCompact A) :
    ↥(Aᶜ : Set E) ≃ₜ ({a}ᶜ : Set E) := by
  let B := ({a}ᶜ : Set E)
  let f := radial a A 1
  have e : Aᶜ = f ⁻¹' B := by ext x; exact not_congr (at_center_iff ha hc.isClosed x).symm
  have q : IsQuotientMap (B.restrictPreimage f) :=
    (proper_quotient hc ha 1).2.restrictPreimage_isOpen isClosed_singleton.isOpen_compl
  have h : Injective (B.restrictPreimage f) := by
    intro x y eq; apply Subtype.ext
    exact injective_off_center hs ha (congrArg Subtype.val eq) x.property
  exact (Homeomorph.setCongr e).trans
    ((isHomeomorph_iff_isQuotientMap_injective.mpr ⟨q, h⟩).homeomorph _)

lemma complement_read (hs : StarConvex ℝ a A) (ha : a ∈ A) (hc : IsCompact A) (x : ↥(Aᶜ : Set E)) :
    (complement hs ha hc x).val = radial a A 1 x.val := rfl

end Topology.StarCollapse
