/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.BundleEpiOpen
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PullbackKernel
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.ExtensionFrames

@[expose] public noncomputable section

/-!
# Kernels of epimorphisms of vector bundles
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentClosure MathlibExt.AlgebraicGeometry.AffineVanishing

open MathlibExt.AlgebraicGeometry.CoherentClosure (appLin)

universe u

private theorem projective_left {R A B C : Type u} [CommRing R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    [Module.Projective R B] [Module.Projective R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hin : Function.Injective f) (hs : Function.Surjective g)
    (he : LinearMap.range f = LinearMap.ker g) : Module.Projective R A := by
  obtain ⟨s, hes⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let p := LinearMap.id - s.comp g
  have hp (x) : p x ∈ LinearMap.range f := by
    rw [he, LinearMap.mem_ker]
    change g (x - s (g x)) = 0
    rw [map_sub, show g (s (g x)) = g x from LinearMap.congr_fun hes (g x), sub_self]
  let e := LinearEquiv.ofInjective f hin
  apply Module.Projective.of_split f (e.symm.toLinearMap.comp (p.codRestrict _ hp))
  ext x
  change e.symm ⟨p (f x), hp (f x)⟩ = x
  apply e.symm_apply_eq.mpr
  apply Subtype.ext
  change f x - s (g (f x)) = f x
  have hx : f x ∈ LinearMap.ker g := he ▸ (show f x ∈ LinearMap.range f from ⟨x, rfl⟩)
  rw [LinearMap.mem_ker] at hx
  rw [hx, map_zero, sub_zero]

variable {X : Scheme.{u}} [IsIntegral X] {P Q : X.Modules} {m n : ℕ}

-- The kernel of a surjection of vector bundles on a locally noetherian integral scheme
-- is a vector bundle of the rank difference.
private theorem kernel_bundle [IsLocallyNoetherian X] (p : P ⟶ Q) [Epi p]
    (hp : IsVectorBundle P m) (hq : IsVectorBundle Q n) : IsVectorBundle (kernel p) (m - n) := by
  have hk := Coh.kernel p (bundleCoh hp) (bundleCoh hq)
  have hqc := (isQuasicoherent_iff _).mpr hk.1
  have hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact p }
  suffices ∃ r, IsVectorBundle (kernel p) r by
    obtain ⟨r, hr⟩ := this
    have he : m = r + n := rank_eq_add_of_shortExact _ hS hr hp hq
    rwa [show m - n = r by omega]
  apply exists_isVectorBundle_of_locally
  intro x
  obtain ⟨U, hxU, _, hu⟩ := hp.exists_basis x
  obtain ⟨V, hxV, _, hv⟩ := hq.exists_basis x
  obtain ⟨W, hW, hxW, hWV⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show x ∈ U ⊓ V from ⟨hxU, hxV⟩)
  have hW : IsAffineOpen W := hW
  obtain ⟨a, -⟩ := hu W (hWV.trans inf_le_left)
  obtain ⟨b, -⟩ := hv W (hWV.trans inf_le_right)
  have := Module.Free.of_basis a
  have := Module.Free.of_basis b
  have hfin := hk.2 W hW
  have hs : Function.Surjective (p.app W) :=
    SectionExt.surjective_of_van hS (acy_of_isAffineOpen _ hqc hW 1 le_rfl)
  have h : Module.Projective Γ(X, W) Γ(kernel p, W) := by
    apply projective_left (appLin (kernel.ι p) W) (appLin p W)
      (SectionExt.injective_app_of_mono _ W) hs
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact congr($(congrArg (fun φ ↦ Scheme.Modules.Hom.app φ W) (kernel.condition p)) u)
    · intro hv
      exact Scheme.Modules.exists_app_eq_of_shortExact hS W v hv
  exact exists_trivial_of_projective _ hqc hW hxW

/-- On a locally noetherian integral scheme, the kernel of an epimorphism from a vector bundle of
rank `a + n` to a vector bundle of rank `n` is a vector bundle of rank `a`. -/
theorem _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.kernel_bundle_of_add
    [IsLocallyNoetherian X] (p : P ⟶ Q) [Epi p]
    (hp : IsVectorBundle P m) (hq : IsVectorBundle Q n) {a : ℕ} (he : m = a + n) :
    IsVectorBundle (kernel p) a := by
  simpa only [he, Nat.add_sub_cancel] using kernel_bundle p hp hq

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
