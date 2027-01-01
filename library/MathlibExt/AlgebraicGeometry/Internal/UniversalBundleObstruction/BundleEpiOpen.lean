/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.VectorBundleEpi
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.UniversalBundleObstructionCyclic
public import Mathlib.RingTheory.Nakayama

@[expose] public noncomputable section

/-!
# Locus of surjectivity for maps of bundles
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.UniversalBundleObstruction
open MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open MathlibExt.AlgebraicGeometry.CoherentClosure (appLin)

universe u
variable {X Y : Scheme.{u}} {P Q : Y.Modules} {r : ℕ}

-- The locus where a map is surjective on sections of all sufficiently small open sets.
def epiOpen (p : P ⟶ Q) : Y.Opens where
  carrier := {y | ∃ O : Y.Opens, y ∈ O ∧ ∀ W ≤ O, Function.Surjective (p.app W)}
  is_open' := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨O, hy, h⟩
    exact ⟨O, fun z hz ↦ ⟨O, hz, h⟩, O.isOpen, hy⟩

private theorem lift_basis (p : P ⟶ Q) {W : Y.Opens}
    (b : Module.Basis (Fin r) Γ(Y, W) Γ(Q, W)) (h : ∀ j, ∃ z, p.app W z = b j) :
    Function.Surjective (p.app W) := by
  choose z hz using h
  intro v
  refine ⟨∑ j, b.repr v j • z j, ?_⟩
  rw [map_sum]
  simp only [Scheme.Modules.Hom.app_smul, hz]
  exact b.sum_repr _

private theorem locally_surj (p : P ⟶ Q) [Epi p] {O : Y.Opens} (e : Fin r → Γ(Q, O))
    (he : StableBundleModuli.Internal.IsFrame (M := Q) e) (y : Y) (hy : y ∈ O) :
    ∃ W ≤ O, y ∈ W ∧ Function.Surjective (p.app W) := by
  have hloc := (Scheme.Modules.Hom.epi_iff_locallySurjective p).mp inferInstance
  choose N hN hyN h using fun i ↦ hloc O (e i) y hy
  choose v hv using h
  let W := O ⊓ ⨅ i, N i
  have hw : W ≤ O := inf_le_left
  have hi (j) : W ≤ N j := inf_le_of_right_le (iInf_le N j)
  have hy' : y ∈ (⨅ i, N i : Y.Opens) := by
    change y ∈ (((⨅ i, N i : Y.Opens)) : Set Y)
    rw [Opens.coe_iInf, Set.mem_iInter]
    exact hyN
  obtain ⟨b, hb⟩ := he W hw
  refine ⟨W, hw, ⟨hy, hy'⟩, lift_basis p b (fun j ↦ ?_)⟩
  refine ⟨P.presheaf.map (homOfLE (hi j)).op (v j), ?_⟩
  rw [ModulesCohomology.app_rs, ModulesCohomology.rs, hv, hb]
  exact ModulesCohomology.res_res _ _ _ _ _

private theorem nakayama_surj {A M N : Type u} [CommRing A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] [Module.Finite A N] (p q : M →ₗ[A] N) (a : A)
    (h : Function.Surjective q) (hp : ∀ v, ∃ z, p v = q v + a • z) :
    ∃ c : A, c-1 ∈ Ideal.span {a} ∧ ∀ x : N, ∃ y, p y = c • x := by
  let I := Ideal.span {a}
  have ht : (⊤ : Submodule A N) ≤ LinearMap.range p ⊔ I • (⊤ : Submodule A N) := by
    intro x _
    obtain ⟨v, rfl⟩ := h x
    obtain ⟨z, hz⟩ := hp v
    exact Submodule.mem_sup.mpr ⟨_, ⟨v, rfl⟩, _, Submodule.smul_mem_smul
      (show a ∈ I from Ideal.subset_span (Set.mem_singleton _))
      (show -z ∈ (⊤ : Submodule A N) from trivial), by rw [hz, smul_neg, add_neg_cancel_right]⟩
  obtain ⟨c, hc, hc'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top : (⊤ : Submodule A N).FG) le_rfl ht
  exact ⟨c, hc, fun x ↦ hc' (Submodule.smul_mem_pointwise_smul x c ⊤ Submodule.mem_top)⟩

-- Perturbing an epimorphism onto a vector bundle by a multiple of a function leaves it surjective
-- near the zero set of that function.
theorem mem_epiOpen_of_perturbation (p q : P ⟶ Q) [Epi q] (hQ : IsVectorBundle Q r)
    (a : Γ(Y, ⊤)) (hp : ∀ (W : Y.Opens) (v : Γ(P, W)), ∃ z : Γ(Q, W),
      p.app W v = q.app W v + Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a • z)
    (y : Y) (hy : y ∉ Y.basicOpen a) : y ∈ epiOpen p := by
  obtain ⟨O, hyO, e, he⟩ := hQ.exists_basis y
  obtain ⟨W, hw, hyw, hs⟩ := locally_surj q e he y hyO
  obtain ⟨b, hb⟩ := he W hw
  have : Module.Finite Γ(Y, W) Γ(Q, W) := Module.Finite.of_basis b
  let a' := Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a
  obtain ⟨c, hc, hc'⟩ := nakayama_surj (appLin p W) (appLin q W) a' hs (hp W)
  have hym : y ∈ Y.basicOpen c := by
    rw [Y.mem_basicOpen _ _ hyw]
    have h0 : Y.presheaf.germ W y hyw a' ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) := by
      change ¬ IsUnit (Y.presheaf.germ W y hyw a')
      rw [Y.mem_basicOpen _ _ trivial] at hy
      unfold a'
      rwa [TopCat.Presheaf.germ_res_apply]
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hc
    have h1 := congrArg (Y.presheaf.germ W y hyw) hd
    rw [map_sub, map_one, map_mul] at h1
    by_contra hn
    apply (IsLocalRing.maximalIdeal.isMaximal (Y.presheaf.stalk y)).ne_top
    apply (Ideal.eq_top_iff_one _).mpr
    have h2 := (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)).sub_mem
      (show Y.presheaf.germ W y hyw c ∈ IsLocalRing.maximalIdeal _ from hn)
      ((IsLocalRing.maximalIdeal (Y.presheaf.stalk y)).mul_mem_right (Y.presheaf.germ W y hyw d) h0)
    rw [← h1, sub_sub_cancel] at h2
    exact h2
  refine ⟨Y.basicOpen c, hym, fun W' hW' ↦ ?_⟩
  have i := hW'.trans (Y.basicOpen_le c)
  obtain ⟨b', hb'⟩ := he W' (i.trans hw)
  apply lift_basis p b'
  intro j
  obtain ⟨v, hv⟩ := hc' (b j)
  have hu : IsUnit (Y.presheaf.map (homOfLE i).op c) := by
    have hu' : IsUnit (Y.presheaf.map (homOfLE (Y.basicOpen_le c)).op c) :=
      Y.toRingedSpace.isUnit_res_basicOpen c
    have hh := hu'.map (Y.presheaf.map (homOfLE hW').op).hom
    exact (ModulesCohomology.res_res' (homOfLE (Y.basicOpen_le c)) (homOfLE hW') (homOfLE i) c) ▸ hh
  obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv'.mp hu
  refine ⟨u • P.presheaf.map (homOfLE i).op v, ?_⟩
  change p.app W v = c • b j at hv
  rw [Scheme.Modules.Hom.app_smul, ModulesCohomology.app_rs, ModulesCohomology.rs, hv,
    Scheme.Modules.map_smul, smul_smul, hu', one_smul, hb, hb']
  exact ModulesCohomology.res_res _ _ _ _ _

-- The pullback of a map is an epimorphism when the image lies in its surjectivity locus.
theorem epi_of_mapsTo_epiOpen (p : P ⟶ Q) (g : X ⟶ Y) (hg : ∀ x, g x ∈ epiOpen p) :
    Epi ((Scheme.Modules.pullback g).map p) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  constructor
  intro Z a b hab
  let a' := adj.homEquiv Q Z a
  let b' := adj.homEquiv Q Z b
  have he : p ≫ a' = p ≫ b' := by
    rw [show p ≫ a' = _ from (adj.homEquiv_naturality_left p a).symm,
      show p ≫ b' = _ from (adj.homEquiv_naturality_left p b).symm, hab]
  apply (adj.homEquiv Q Z).injective
  change a' = b'
  ext W v
  change (a'.app W v : Γ(Z, g ⁻¹ᵁ W)) = (b'.app W v : Γ(Z, g ⁻¹ᵁ W))
  apply TopCat.Presheaf.section_ext (⟨Z.presheaf, Z.isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
  intro x hx
  obtain ⟨O, hxO, hO⟩ := hg x
  have hW : W ⊓ O ≤ W := inf_le_left
  have hx' : x ∈ g ⁻¹ᵁ (W ⊓ O) := ⟨hx, hxO⟩
  obtain ⟨w, hw⟩ := hO (W ⊓ O) inf_le_right (Q.presheaf.map (homOfLE hW).op v)
  have h1 : Z.presheaf.map (homOfLE (g.preimage_mono hW)).op (a'.app W v) =
      Z.presheaf.map (homOfLE (g.preimage_mono hW)).op (b'.app W v) := by
    have ha := ModulesCohomology.app_rs a' hW v
    have hb := ModulesCohomology.app_rs b' hW v
    unfold ModulesCohomology.rs at ha hb
    rw [← hw] at ha hb
    exact ha.symm.trans ((congrArg (fun f ↦ Scheme.Modules.Hom.app f (W ⊓ O) w) he).trans hb)
  exact (TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE (g.preimage_mono hW)) x hx'
    (a'.app W v)).symm.trans ((congrArg (Z.presheaf.germ _ x hx') h1).trans
    (TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE (g.preimage_mono hW)) x hx' (b'.app W v)))

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
