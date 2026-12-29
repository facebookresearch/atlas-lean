/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Commutator.Basic
public import MathlibExt.GroupTheory.BasicCommutatorEqualityKourovka11Problem20
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The commutator map on the central quotient
-/

namespace MathlibExt.GroupTheory

open BasicCommutatorEqualityKourovka11Problem20Wanted (kcomm)
open scoped commutatorElement

/-- **Commutators depend only on cosets of the center.** For a group $G$ with center $Z$
there is a function $(G/Z) \times (G/Z) \to G'$ into the derived subgroup that sends
$(xZ,yZ)$ to $x^{-1}y^{-1}xy$ for all $x,y \in G$. This is the Kourovka–Hall convention,
which gives `⁅x⁻¹, y⁻¹⁆` in Mathlib's notation.

Source: [A. Odabaş, E. Ö. Uslu and E. Ilgaz, *Isoclinic Crossed Modules with GAP Implementations*
(§3, first diagram, p. 6; Appendix A, calculation for $c_0$, p. 22, with the other commutator
convention) (not read; unverified)][odabas2014isoclinic]. -/
public theorem exists_kcomm_quotient_center (G : Type*) [Group G] :
    ∃ f : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G) → commutator G,
      ∀ x y : G, (f (QuotientGroup.mk x, QuotientGroup.mk y) : G) = kcomm x y := by
  have left {a b : G} (h : (a : G ⧸ Subgroup.center G) = b) (c : G) : ⁅a⁻¹, c⁆ = ⁅b⁻¹, c⁆ :=
    congrArg (fun q : G ⧸ Subgroup.center G =>
      (Subgroup.quotientCenterEmbedding Subgroup.closure_univ q⁻¹ ⟨c, Set.mem_univ c⟩ : G)) h
  refine ⟨fun p => Quotient.liftOn₂ p.1 p.2 (fun a b =>
    ⟨⁅a⁻¹, b⁻¹⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩)
    ?_, ?_⟩
  · intro a b a' b' ha hb
    apply Subtype.ext
    change ⁅a⁻¹, b⁻¹⁆ = ⁅a'⁻¹, b'⁻¹⁆
    rw [left (Quotient.sound ha) b⁻¹, ← commutatorElement_inv, left (Quotient.sound hb) a'⁻¹,
      commutatorElement_inv]
  · intro x y
    change ⁅x⁻¹, y⁻¹⁆ = kcomm x y
    simp only [commutatorElement_def, inv_inv, kcomm]

end MathlibExt.GroupTheory
