/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.SurfaceDeformations
import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.SmallExtensionPair

/-!
# Lifting maps to the Hilbert representative

Pass to a commuting triple with the identity frame matrix. Lift the
triple and use functoriality of reconstruction to identify the reduction
of the new map to the Hilbert scheme. Induction removes the restriction
on the dimension of the kernel.
-/

public section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes.HilbertPointsModel

open CategoryTheory _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 2 X.hom]
    {n : ℕ} (M : HilbertPointsModel X n) (proj : IsProjective X)
    {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

include proj

/-- On a projective smooth surface in characteristic zero over an
algebraically closed field, each map from a finite local test lifts through
a small extension by `SmallExtension.exists_commuting_lift`. -/
private lemma lift_small [Module.Finite k R] [IsLocalRing R] [Module.Finite k S] [IsLocalRing S]
    (r : R →ₐ[k] S) (p : S →ₐ[k] k) (s : SmallExtension r (p.comp r)) (f : testSpec k S ⟶ M.H) :
    ∃ g : testSpec k R ⟶ M.H, testMap r ≫ g = f := by
  obtain ⟨c⟩ := M.nonempty_surfaceChart proj (testMap p ≫ f)
  obtain ⟨t, ⟨u⟩⟩ := c.exists_triple p f rfl 1 (map_one _)
  obtain ⟨w, hw, hc⟩ := SmallExtension.exists_commuting_lift p s t u.represents.commute
    (u.map_eq.symm ▸ c.cyclic)
  have h0 : w.map (p.comp r).toRingHom = c.triple := by
    change (w.map r.toRingHom).map p.toRingHom = _
    rw [hw, u.map_eq]
  obtain ⟨g, T, _, _, ⟨v⟩⟩ := c.exists_deformation (p.comp r) w h0 hc
  exact ⟨g, (v.map_forward u r rfl hw).1⟩

/-- For a projective separated smooth surface over an algebraically closed
field of characteristic zero, maps to its Hilbert representative from
finite local tests lift along surjections of finite local algebras with
pointwise nilpotent kernel, by `induction_nilpotent`. -/
theorem lift_artin [Module.Finite k R] [IsLocalRing R] [IsLocalRing S]
    (r : R →ₐ[k] S) (hr : Function.Surjective r) (hn : ∀ z, r z = 0 → IsNilpotent z)
    (f : testSpec k S ⟶ M.H) : ∃ g : testSpec k R ⟶ M.H, testMap r ≫ g = f := by
  let P {D : Type u} [CommRing D] [Algebra k D] [Module.Finite k D] (a : D →ₐ[k] S) :=
    IsLocalRing D → ∃ g : testSpec k D ⟶ M.H, testMap a ≫ g = f
  refine induction_nilpotent (@P) ?_ ?_ r hr hn inferInstance
  · intro D _ _ _ a he _
    let i := (AlgEquiv.ofBijective a he).symm
    refine ⟨testMap i.toAlgHom ≫ f, ?_⟩
    have ha : a.comp i.toAlgHom = AlgHom.id k S :=
      AlgHom.ext fun y ↦ (AlgEquiv.ofBijective a he).apply_symm_apply y
    rw [← Category.assoc, ← testMap_comp, ha, testMap_id, Category.id_comp]
  · intro C F _ _ _ _ _ _ g q e _ _ s ih hC
    have : Nontrivial F := RingHom.domain_nontrivial g.toRingHom
    have : IsLocalHom q.toRingHom := IsLocalHom.of_surjective _ s.surj
    have : IsLocalRing F := IsLocalRing.of_surjective q.toRingHom s.surj
    obtain ⟨u, hu⟩ := ih this
    obtain ⟨v, hv⟩ := M.lift_small proj q (e.comp g) s u
    exact ⟨v, by rw [testMap_comp, Category.assoc, hv, hu]⟩

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes.HilbertPointsModel
