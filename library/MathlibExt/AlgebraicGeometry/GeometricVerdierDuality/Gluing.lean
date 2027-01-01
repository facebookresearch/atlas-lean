/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.Representation

import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Gluing local traces

## Main results

* `nonempty_rationalConstantSheaf_iso`: the constant sheaf `ℚ` is the sheaf of locally constant
  rational functions.
* `dualizing_iso_of_traces`: compatible isomorphisms `H_c^N(ℚ_U) ≅ ℚ`, for `U` in a basis of open
  sets with `ℚ_U` without cohomology with compact supports in degrees other than `N`, give an
  isomorphism from a dualizing complex to `ℚ[N]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

namespace MathlibExt.AlgebraicGeometry.GeometricVerdierDuality

open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.BettiRealization
open MathlibExt.AlgebraicGeometry.CompactSupportBetti
open MathlibExt.Topology.Sheaves

attribute [local instance] HasDerivedCategory.standard

variable {Z : TopCat.{0}}

/-- The constant sheaf `ℚ` on a topological space is isomorphic to the sheaf of locally constant
rational functions. -/
theorem nonempty_rationalConstantSheaf_iso (Z : TopCat.{0}) :
    Nonempty (rationalConstantSheaf Z ≅ constOn (Set.univ : Set Z)) := by
  let one : (constOn (Set.univ : Set Z)).obj.obj (op ⊤) := oneOn (⊤ : Opens Z)
  let adj := constantSheafAdj (Opens.grothendieckTopology Z) (ModuleCat.{0} ℚ)
    (isTerminalTop (α := Opens Z))
  let ev := (sheafSections (Opens.grothendieckTopology Z) (ModuleCat.{0} ℚ)).obj (op ⊤)
  let p : ModuleCat.of ℚ ℚ ⟶ ev.obj (constOn (Set.univ : Set Z)) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ one)
  have hp : ∀ F : RationalSheaf Z, Function.Bijective
      fun φ : constOn (Set.univ : Set Z) ⟶ F => p ≫ ev.map φ := fun F => ?_
  · exact ⟨(adj.corepresentableBy (ModuleCat.of ℚ ℚ)).uniqueUpToIso
      { homEquiv := fun {F} => Equiv.ofBijective _ (hp F)
        homEquiv_comp := fun g f => by
          change p ≫ ev.map (f ≫ g) = (p ≫ ev.map f) ≫ ev.map g
          rw [Functor.map_comp, Category.assoc] }⟩
  refine ⟨fun φ ψ h => ?_, fun q => ?_⟩
  · apply constOn_hom_ext_of_open (U := (⊤ : Opens Z))
    have h₁ : (φ.hom.app (op ⊤)).hom ((1 : ℚ) • one) = (ψ.hom.app (op ⊤)).hom ((1 : ℚ) • one) :=
      ConcreteCategory.congr_hom h (1 : ℚ)
    rwa [one_smul] at h₁
  · obtain ⟨φ, hφ⟩ := exists_constOn_hom (U := (⊤ : Opens Z)) (F := F) (q.hom (1 : ℚ))
    refine ⟨φ, ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have h₁ : (φ.hom.app (op ⊤)).hom ((1 : ℚ) • one) = q.hom (1 : ℚ) := by
      rw [one_smul]; exact hφ
    exact h₁

private theorem constOnMap_one {U V : Opens Z} (h : V ≤ U) (c : Compat (V : Set Z) (U : Set Z)) :
    ((constOnMap c).hom.app (op V)).hom (oneOn V) =
      (constOn (U : Set Z)).obj.map (homOfLE h).op (oneOn U) := by
  apply Subtype.ext
  funext x
  exact Set.indicator_of_mem (show x ∈ {y : V | y.1 ∈ (U : Set Z)} from h x.2) _

/-- Let `U i` be a family of open sets which form a basis of the topology, and write `ℚ_U` for the
constant sheaf on an open set `U` extended by zero. Suppose that the sheaves `ℚ_{U i}` have
cohomology with compact supports only in degree `N`, and let `t i` be bijective linear forms
`H_c^N(ℚ_{U i}) → ℚ`. Suppose moreover that every point of `U i ∩ U j` lies in some
`U k ⊆ U i ∩ U j` such that `t i` and `t j` agree on the classes extended by zero from `U k`. Then
every dualizing complex is isomorphic to `ℚ[N]`. -/
theorem dualizing_iso_of_traces (D : DualizingComplex Z) (N : ℕ) {ι : Type*} (U : ι → Opens Z)
    (hB : Opens.IsBasis (Set.range U))
    (hv : ∀ i, ∀ m : ℕ, m ≠ N → Subsingleton (HcOn m (U i : Set Z)))
    (t : ∀ i, HcOn N (U i : Set Z) →ₗ[ℚ] ℚ) (ht : ∀ i, Function.Bijective (t i))
    (hc : ∀ i j, ∀ x ∈ U i, x ∈ U j → ∃ k, x ∈ U k ∧ ∃ (hi : U k ≤ U i) (hj : U k ≤ U j),
      ∀ α : HcOn N (U k : Set Z),
        t i (hcOnMap N (Compat.of_subset_isOpen (U k).isOpen hi) α) =
          t j (hcOnMap N (Compat.of_subset_isOpen (U k).isOpen hj) α)) :
    Nonempty (D.obj ≅ (rationalUnit Z)⟦(N : ℤ)⟧) := by
  obtain ⟨L, ⟨e⟩, θ, hθ⟩ := exists_dualizing_sheaf D hB N (by
    rintro _ ⟨i, rfl⟩ m hm
    exact hv i m hm)
  choose σ hσ using fun i => (hθ (constOn (U i : Set Z))).2 (ModuleCat.ofHom (t i))
  obtain ⟨s, hs⟩ : ∃ s : ∀ i, L.obj.obj (op (U i)),
      ∀ i, ((σ i).hom.app (op (U i))).hom (oneOn (U i)) = s i := ⟨_, fun _ => rfl⟩
  have hres : ∀ i, ∀ V : Opens Z, ∀ h : V ≤ U i, ∀ c : Compat (V : Set Z) (U i : Set Z),
      (((constOnMap c) ≫ σ i).hom.app (op V)).hom (oneOn V) = L.obj.map (homOfLE h).op (s i) := by
    intro i V h c
    have h₁ := congrArg ((σ i).hom.app (op V)).hom (constOnMap_one h c)
    rw [← hs i]
    exact h₁.trans (ConcreteCategory.congr_hom ((σ i).hom.naturality (homOfLE h).op) (oneOn (U i)))
  have hagree : ∀ i j, ∀ x ∈ U i, x ∈ U j → ∃ k, x ∈ U k ∧ ∃ (hi : U k ≤ U i) (hj : U k ≤ U j),
      L.obj.map (homOfLE hi).op (s i) = L.obj.map (homOfLE hj).op (s j) := by
    intro i j x hxi hxj
    obtain ⟨k, hxk, hi, hj, hk⟩ := hc i j x hxi hxj
    refine ⟨k, hxk, hi, hj, ?_⟩
    rw [← hres i _ hi (Compat.of_subset_isOpen (U k).isOpen hi),
      ← hres j _ hj (Compat.of_subset_isOpen (U k).isOpen hj)]
    have : constOnMap (Compat.of_subset_isOpen (U k).isOpen hi) ≫ σ i =
        constOnMap (Compat.of_subset_isOpen (U k).isOpen hj) ≫ σ j := by
      apply (hθ _).1
      change (Hc Z N).map _ ≫ θ = (Hc Z N).map _ ≫ θ
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
      have hσi : (Hc Z N).map (σ i) ≫ θ = ModuleCat.ofHom (t i) := hσ i
      have hσj : (Hc Z N).map (σ j) ≫ θ = ModuleCat.ofHom (t j) := hσ j
      rw [hσi, hσj]
      ext α
      exact hk α
    rw [this]
  obtain ⟨g, hg⟩ : ∃ g : L.obj.obj (op ⊤), ∀ i,
      L.obj.map (homOfLE (le_top : U i ≤ ⊤)).op g = s i := by
    refine (TopCat.Sheaf.existsUnique_gluing' L U ⊤ (fun i => homOfLE le_top) (fun x _ => ?_) s
      fun i j => ?_).exists
    · obtain ⟨_, ⟨i, rfl⟩, hxi, _⟩ :=
        Opens.isBasis_iff_nbhd.1 hB (show x ∈ (⊤ : Opens Z) from trivial)
      exact Opens.mem_iSup.2 ⟨i, hxi⟩
    · choose k hk hki hkj hkk using fun x (hx : x ∈ U i ⊓ U j) => hagree i j x hx.1 hx.2
      refine TopCat.Sheaf.eq_of_locally_eq' L (fun x : ↥(U i ⊓ U j) => U (k x.1 x.2)) (U i ⊓ U j)
        (fun x => homOfLE (le_inf (hki x.1 x.2) (hkj x.1 x.2)))
        (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hk x hx⟩) _ _ fun x => ?_
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← L.obj.map_comp,
        ← L.obj.map_comp]
      exact hkk x.1 x.2
  obtain ⟨ψ, hψ⟩ := exists_constOn_hom (U := (⊤ : Opens Z)) g
  have hψ' : ∀ (V : Opens Z) (c : ℚ), (ψ.hom.app (op V)).hom
      (c • (constOn ((⊤ : Opens Z) : Set Z)).obj.map (homOfLE (le_top : V ≤ ⊤)).op (oneOn ⊤)) =
        c • L.obj.map (homOfLE (le_top : V ≤ ⊤)).op g := by
    intro V c
    rw [map_smul]
    congr 1
    refine (ConcreteCategory.congr_hom (ψ.hom.naturality (homOfLE (le_top : V ≤ ⊤)).op)
      (oneOn ⊤)).trans ?_
    exact congrArg (L.obj.map (homOfLE (le_top : V ≤ ⊤)).op) hψ
  have hbasis : ∀ (V : Opens Z), ∀ x ∈ V, ∃ i, x ∈ U i ∧ U i ≤ V := by
    intro V x hx
    obtain ⟨_, ⟨i, rfl⟩, hxi, hi⟩ := Opens.isBasis_iff_nbhd.1 hB hx
    exact ⟨i, hxi, hi⟩
  have hs0 : ∀ i, s i ≠ 0 := by
    intro i h
    have h₁ : σ i = 0 := constOn_hom_ext_of_open ((hs i).trans h)
    have h₂ : ModuleCat.ofHom (t i) = 0 := by
      rw [← hσ i, h₁]
      change (Hc Z N).map 0 ≫ θ = 0
      rw [Functor.map_zero, zero_comp]
    obtain ⟨α, hα⟩ := (ht i).2 1
    have h₃ : t i α = 0 := ConcreteCategory.congr_hom h₂ α
    exact one_ne_zero (hα.symm.trans h₃)
  have hinj : ∀ (V : (Opens Z)ᵒᵖ), Function.Injective (ψ.hom.app V).hom := by
    intro V
    refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    let f' : constOnSections ((⊤ : Opens Z) : Set Z) V.unop := f
    apply Subtype.ext
    funext x
    change f'.1 x = 0
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (f'.2.2 x)
    obtain ⟨i, hxi, hi⟩ := hbasis (⟨W, hWo⟩ ⊓ V.unop) x.1 ⟨hxW, x.2⟩
    have h₁ : (constOn ((⊤ : Opens Z) : Set Z)).obj.map (homOfLE (hi.trans inf_le_right)).op f =
        f'.1 x • (constOn ((⊤ : Opens Z) : Set Z)).obj.map
          (homOfLE (le_top : U i ≤ ⊤)).op (oneOn ⊤) := by
      apply Subtype.ext
      funext y
      exact (hW y.1 (hi y.2).1 (hi y.2).2 trivial).trans (mul_one _).symm
    have h₂ := ConcreteCategory.congr_hom
      (ψ.hom.naturality (homOfLE (hi.trans inf_le_right : U i ≤ V.unop)).op) f
    have h₃ : f'.1 x • s i = 0 := by
      rw [← hg i, ← hψ' (U i) (f'.1 x), ← h₁]
      refine h₂.trans ?_
      exact (congrArg (L.obj.map (homOfLE (hi.trans inf_le_right : U i ≤ V.unop)).op) hf).trans
        (map_zero (L.obj.map (homOfLE (hi.trans inf_le_right : U i ≤ V.unop)).op).hom)
    exact (smul_eq_zero.1 h₃).resolve_right (hs0 i)
  have hmono : Mono ψ := ⟨fun {T} a b hab => by
    apply Sheaf.hom_ext
    ext V x
    apply hinj V
    exact congrArg (fun k : T ⟶ L => (k.hom.app V).hom x) hab⟩
  have hepi : Epi ψ := by
    have : Sheaf.IsLocallySurjective ψ := by
      refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun V x' x hx => ?_
      obtain ⟨i, hxi, hi⟩ := hbasis V x hx
      obtain ⟨τ, hτ⟩ := exists_constOn_hom (L.obj.map (homOfLE hi).op x')
      obtain ⟨α₀, hα₀⟩ := (ht i).2 1
      let c : ℚ := ((Hc Z N).map τ ≫ θ).hom α₀
      have h₁ : τ = c • σ i := by
        apply (hθ _).1
        change (Hc Z N).map τ ≫ θ = (Hc Z N).map (c • σ i) ≫ θ
        have h₂ : (Hc Z N).map (c • σ i) = c • (Hc Z N).map (σ i) :=
          map_rat_smul (Hc Z N).mapAddHom c (σ i)
        have h₃ : (Hc Z N).map (σ i) ≫ θ = ModuleCat.ofHom (t i) := hσ i
        rw [h₂, Linear.smul_comp, h₃]
        ext α
        have h₄ : α = t i α • α₀ := (ht i).1 (by rw [map_smul, hα₀, smul_eq_mul, mul_one])
        have h₅ : ((Hc Z N).map τ ≫ θ).hom α = t i α • c := by
          conv_lhs => rw [h₄]
          exact map_smul ((Hc Z N).map τ ≫ θ).hom (t i α) α₀
        refine h₅.trans ?_
        change t i α * c = c * t i α
        exact mul_comm _ _
      refine ⟨U i, hi, ⟨c • (constOn ((⊤ : Opens Z) : Set Z)).obj.map
        (homOfLE (le_top : U i ≤ ⊤)).op (oneOn ⊤), ?_⟩, hxi⟩
      refine (hψ' (U i) c).trans ?_
      rw [hg i]
      refine Eq.trans ?_ hτ
      rw [h₁, ← hs i]
      rfl
    exact Sheaf.epi_of_isLocallySurjective _
  have : IsIso ψ := isIso_of_mono_of_epi ψ
  obtain ⟨q⟩ := nonempty_rationalConstantSheaf_iso Z
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor (RationalSheaf Z) 0 ⋙
    shiftFunctor (DerivedCategory (RationalSheaf Z)) (N : ℤ)).mapIso ((asIso ψ).symm ≪≫ q.symm)⟩

end MathlibExt.AlgebraicGeometry.GeometricVerdierDuality
