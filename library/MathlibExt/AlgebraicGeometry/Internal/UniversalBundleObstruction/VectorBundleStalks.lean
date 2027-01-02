/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import MathlibExt.AlgebraicGeometry.SphericalTwists.PullbackStalk
public import MathlibExt.AlgebraicGeometry.CurveVectorBundles
public import MathlibExt.AlgebraicGeometry.Modules.LocallyFreeOfRank
public import MathlibExt.AlgebraicGeometry.Modules.PullbackStalk
public import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders

@[expose] public section

/-!
# Stalks of vector bundles and of pullbacks

The germs of a frame of a vector bundle form a basis of each stalk, and the germs of the pullbacks
of finitely many sections whose germs span a stalk span the stalk of the pullback.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory TopologicalSpace
open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)

universe u

-- Finitely many germs of functions at a point are germs of functions on one open neighbourhood.
private theorem exists_common_germ {X : Scheme.{u}} (x : X) {V : X.Opens} (hx : x ∈ V) :
    ∀ {n : ℕ} (g : Fin n → X.presheaf.stalk x), ∃ (W : X.Opens) (hxW : x ∈ W) (_ : W ≤ V)
      (a : Fin n → Γ(X, W)), ∀ i, X.presheaf.germ W x hxW (a i) = g i
  | 0, _ => ⟨V, hx, le_rfl, Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | n + 1, g => by
    obtain ⟨W, hxW, hWV, a, ha⟩ := exists_common_germ x hx (Fin.tail g)
    obtain ⟨W₀, hx₀, a₀, h₀⟩ := X.presheaf.exists_germ_eq (g 0)
    have hx' : x ∈ W ⊓ W₀ := Opens.mem_inf.mpr ⟨hxW, hx₀⟩
    refine ⟨W ⊓ W₀, hx', inf_le_left.trans hWV,
      Fin.cons (X.presheaf.map (homOfLE inf_le_right).op a₀)
        (fun i ↦ X.presheaf.map (homOfLE inf_le_left).op (a i)), fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero]
      rw [TopCat.Presheaf.germ_res_apply, h₀]
    · simp only [Fin.cons_succ]
      rw [TopCat.Presheaf.germ_res_apply, ha j]
      rfl

-- **Germs of a frame.** If sections `e` of a sheaf of modules restrict to a basis over every open
-- subset of `V`, their germs at a point of `V` are linearly independent in the stalk.
private theorem linearIndependent_germ {X : Scheme.{u}} {E : X.Modules} {V : X.Opens} {r : ℕ}
    (e : Fin r → Γ(E, V))
    (he : ∀ (W : X.Opens) (hW : W ≤ V), ∃ b : Module.Basis (Fin r) Γ(X, W) Γ(E, W),
      ∀ i, b i = E.presheaf.map (homOfLE hW).op (e i)) {x : X} (hx : x ∈ V) :
    LinearIndependent (X.presheaf.stalk x) fun i ↦ E.presheaf.germ V x hx (e i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨W, hxW, hWV, a, ha⟩ := exists_common_germ x hx g
  obtain ⟨b, hb⟩ := he W hWV
  have h1 : E.presheaf.germ W x hxW (∑ j, a j • b j) = 0 := by
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hg
    rw [germ_smul, ha j, hb j, TopCat.Presheaf.germ_res_apply]
  obtain ⟨W', hxW', i₁, i₂, h2⟩ := TopCat.Presheaf.germ_eq E.presheaf x hxW hxW _ 0
    (h1.trans (map_zero _).symm)
  rw [map_zero, map_sum] at h2
  obtain ⟨b', hb'⟩ := he W' (i₁.le.trans hWV)
  have h3 : ∑ j, X.presheaf.map i₁.op (a j) • b' j = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h2
    rw [map_smul, hb' j, hb j, ← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl
  have h4 := (Fintype.linearIndependent_iff.mp b'.linearIndependent) _ h3 i
  rw [← ha i, ← TopCat.Presheaf.germ_res_apply X.presheaf i₁ x hxW' (a i), h4, map_zero]

-- The germs of a frame over `V` span the stalk at every point of `V`.
theorem span_germ_eq_top {X : Scheme.{u}} {E : X.Modules} {V : X.Opens} {r : ℕ}
    (e : Fin r → Γ(E, V))
    (he : ∀ (W : X.Opens) (hW : W ≤ V), ∃ b : Module.Basis (Fin r) Γ(X, W) Γ(E, W),
      ∀ i, b i = E.presheaf.map (homOfLE hW).op (e i)) {x : X} (hx : x ∈ V) :
    Submodule.span (X.presheaf.stalk x) (Set.range fun i ↦ E.presheaf.germ V x hx (e i)) = ⊤ := by
  rw [eq_top_iff]
  rintro t -
  obtain ⟨W, hxW, m, rfl⟩ := E.presheaf.exists_germ_eq t
  obtain ⟨b, hb⟩ := he (W ⊓ V) inf_le_right
  have hx' : x ∈ W ⊓ V := Opens.mem_inf.mpr ⟨hxW, hx⟩
  rw [← TopCat.Presheaf.germ_res_apply E.presheaf (homOfLE (inf_le_left : W ⊓ V ≤ W)) x
    hx' m, ← b.sum_repr (E.presheaf.map (homOfLE inf_le_left).op m), map_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [germ_smul, hb j, TopCat.Presheaf.germ_res_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

-- The basis of a stalk of a vector bundle given by the germs of a frame.
noncomputable def stalkBasis {X : Scheme.{u}} {E : X.Modules} {V : X.Opens} {r : ℕ}
    (e : Fin r → Γ(E, V))
    (he : ∀ (W : X.Opens) (hW : W ≤ V), ∃ b : Module.Basis (Fin r) Γ(X, W) Γ(E, W),
      ∀ i, b i = E.presheaf.map (homOfLE hW).op (e i)) {x : X} (hx : x ∈ V) :
    Module.Basis (Fin r) (X.presheaf.stalk x) (E.presheaf.stalk x) :=
  Module.Basis.mk (by exact linearIndependent_germ e he hx) (span_germ_eq_top e he hx).ge

section Pullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)

open MathlibExt.AlgebraicGeometry.PullbackStalk

-- **Germs of pulled-back generators.** If the germs at `f x` of finitely many sections span the
-- stalk, the germs at `x` of their pullbacks span the stalk of the pullback.
theorem span_germ_localPullback_eq_top_of_span (x : X) {U : Y.Opens} (hU : f x ∈ U) {ι : Type*}
    [Finite ι] (s : ι → Γ(M, U))
    (hs : Submodule.span (Y.presheaf.stalk (f x))
      (Set.range fun i ↦ M.presheaf.germ U (f x) hU (s i)) = ⊤) :
    Submodule.span (X.presheaf.stalk x)
      (Set.range fun i ↦ ((pullback f).obj M).presheaf.germ (f ⁻¹ᵁ U) x hU
        (localPullback f M U (s i))) = ⊤ := by
  rw [eq_top_iff, ← span_pullbackStalkMap f x M, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  have hm : m ∈ Submodule.span (Y.presheaf.stalk (f x))
      (Set.range fun i ↦ M.presheaf.germ U (f x) hU (s i)) := hs ▸ Submodule.mem_top
  let := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
  rw [← hc, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [pullbackStalkMap_smul, pullbackStalkMap_germ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Pullback

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
