/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureSourceReindexing

/-!
# Retract source covers for morphism-property failure profiles

Let \(\Phi_i:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) a
morphism property stable under retracts of arrows. Suppose every source object
\(X\) is a retract of some image \(H(Y)\), with \(H:C'\to C\). The actual
maps \(\iota:X\to H(Y)\), \(\pi:H(Y)\to X\) satisfy
\(\pi\circ\iota=1_X\). Applying each diagram functor gives an actual arrow
retract, so a failure at \(X\) forces a failure at the image object.

Source precomposition therefore preserves the failure support and reflects
uniform bounds and exact degrees. No full, faithful, additive or exactness
hypothesis is imposed on \(H\) or on the diagram functors.

Source: derived here.
-/

@[expose] public noncomputable section

universe uI uJ uC vC uC' vC' uD vD

namespace CategoryTheory.FunctorFamily

variable {I : Type uI} {J : Type uJ}
  {C : Type uC} [Category.{vC} C]
  {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D]

/-- **Retract image covers preserve failure support.** Let
\(\Phi_i:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) stable under
retracts of arrows. For \(H:C'\to C\), suppose every \(X\in C\) has maps
\(\iota:X\to H(Y)\), \(\pi:H(Y)\to X\) with \(\pi\circ\iota=1_X\). The
support of \(\Phi_i\circ H\) equals the original failure support. The mapped
source retract, rather than a presumed property outcome, transfers the witness.

Source: derived here. -/
theorem arrowFailureSupport_precomposition_eq_of_retractCover
    (P : MorphismProperty D) [P.IsStableUnderRetracts] (Φ : I → (C ⥤ Arrow D))
    (H : C' ⥤ C) (hH : ∀ X : C, ∃ Y : C', Nonempty (Retract X (H.obj Y))) :
    arrowFailureSupport P (fun i => H ⋙ Φ i) = arrowFailureSupport P Φ := by
  apply Set.ext
  intro i
  change (∃ Y : C', ¬ P ((Φ i).obj (H.obj Y)).hom) ↔
    ∃ X : C, ¬ P ((Φ i).obj X).hom
  constructor
  · rintro ⟨Y, hY⟩
    exact ⟨H.obj Y, hY⟩
  · rintro ⟨X, hX⟩
    obtain ⟨Y, ⟨h⟩⟩ := hH X
    refine ⟨Y, ?_⟩
    intro hP
    have hmap : RetractArrow ((Φ i).obj X).hom ((Φ i).obj (H.obj Y)).hom := by
      simpa only [RetractArrow, Arrow.mk_eq] using h.map (Φ i)
    exact hX (P.of_retract hmap hP)

/-- **Degree reindexing with retract source covers.** For arrow diagrams
\(\Phi_i:C\to\operatorname{Arr}(D)\), a retract-stable morphism property
\(P\), and \(\rho:J\to I\), suppose \(H:C'\to C\) covers every source object
by an actual retract of an image. The failure support of
\(\Phi_{\rho(j)}\circ H\) is \(\rho^{-1}(\operatorname{Fail}_P(\Phi))\).
Neither the index map nor the source functor needs to be faithful.

Source: derived here. -/
theorem arrowFailureSupport_reindex_precomposition_eq_of_retractCover
    (P : MorphismProperty D) [P.IsStableUnderRetracts] (Φ : I → (C ⥤ Arrow D))
    (ρ : J → I) (H : C' ⥤ C)
    (hH : ∀ X : C, ∃ Y : C', Nonempty (Retract X (H.obj Y))) :
    arrowFailureSupport P (fun j => H ⋙ Φ (ρ j)) =
      ρ ⁻¹' arrowFailureSupport P Φ := by
  rw [arrowFailureSupport_reindex P (fun i => H ⋙ Φ i) ρ,
    arrowFailureSupport_precomposition_eq_of_retractCover P Φ H hH]

namespace ArrowFailure

/-- **Retract covers reflect uniform bounds.** Let \(\Phi_n\) be arrow diagrams
and \(P\) a retract-stable morphism property. If every source object of \(C\)
is an actual retract of an image under \(H:C'\to C\), uniform bounds at every
\(d\) agree between \(\Phi_n\) and \(\Phi_n\circ H\). Each failure witness
is transferred by the mapped source retract.

Source: derived here. -/
theorem holdsAbove_precomposition_iff_of_retractCover
    (P : MorphismProperty D) [P.IsStableUnderRetracts] (Φ : ℕ → (C ⥤ Arrow D))
    (H : C' ⥤ C) (hH : ∀ X : C, ∃ Y : C', Nonempty (Retract X (H.obj Y))) (d : ℕ) :
    HoldsAbove P (fun n => H ⋙ Φ n) d ↔ HoldsAbove P Φ d := by
  rw [holdsAbove_iff_forall_le, holdsAbove_iff_forall_le,
    arrowFailureSupport_precomposition_eq_of_retractCover P Φ H hH]

/-- **Retract covers reflect actual exact failure degrees.** Let \(\Phi_n\)
be arrow diagrams and \(P\) a retract-stable morphism property. If every source
object of \(C\) is a retract of an image under \(H:C'\to C\), exact failure
degree \(d\) is preserved and reflected. The actual arrow retract transfers
the original boundary witness as well as the uniform bound.

Source: derived here. -/
theorem hasDimension_precomposition_iff_of_retractCover
    (P : MorphismProperty D) [P.IsStableUnderRetracts] (Φ : ℕ → (C ⥤ Arrow D))
    (H : C' ⥤ C) (hH : ∀ X : C, ∃ Y : C', Nonempty (Retract X (H.obj Y))) (d : ℕ) :
    HasDimension P (fun n => H ⋙ Φ n) d ↔ HasDimension P Φ d := by
  change (HoldsAbove P (fun n => H ⋙ Φ n) d ∧
      d ∈ arrowFailureSupport P (fun n => H ⋙ Φ n)) ↔
    (HoldsAbove P Φ d ∧ d ∈ arrowFailureSupport P Φ)
  rw [holdsAbove_precomposition_iff_of_retractCover P Φ H hH d,
    arrowFailureSupport_precomposition_eq_of_retractCover P Φ H hH]

end ArrowFailure

end CategoryTheory.FunctorFamily
