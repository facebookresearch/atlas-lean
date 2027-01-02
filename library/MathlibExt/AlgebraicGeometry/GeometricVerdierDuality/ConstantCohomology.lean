/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.CompactCohomology
public import MathlibExt.Topology.Sheaves.ConstantOn

/-!
# Cohomology with compact supports of constant sheaves on locally closed subsets

For a subset `A` of a topological space, `HcOn n A` is the cohomology with compact supports in
degree `n` of the sheaf `ℚ_A`.

## Main results

* `hcOn_exact₁`, `hcOn_exact₂`: exactness in the long exact sequence of a closed subset of a
  locally closed subset.
* `hcOn_eq_zero_of_cover`: a criterion for the vanishing of a class on the union of two closed
  subsets.
* `exists_compact_forall_constOn` and `exists_open_forall_constOn`: classes vanish near infinity
  and, in positive degrees, on small compact subsets.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

namespace MathlibExt.AlgebraicGeometry.GeometricVerdierDuality

open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.CompactSupportBetti
open MathlibExt.Topology.Sheaves

variable {Y Y' : TopCat.{0}}

/-- Cohomology with compact supports in degree `n` of the constant sheaf `ℚ_A` on `A` extended by
zero. -/
abbrev HcOn (n : ℕ) (A : Set Y) : ModuleCat.{0} ℚ := (Hc Y n).obj (constOn A)

/-- Let `A ∩ B` be open in `B` and closed in `A`. This is the map from the cohomology with compact
supports of `ℚ_A` to that of `ℚ_B` induced by multiplication by the indicator function of `B`:
restriction when `B` is a closed subset of `A`, and extension by zero when `A` is an open subset of
`B`. -/
def hcOnMap (n : ℕ) {A B : Set Y} (h : Compat A B) : HcOn n A →ₗ[ℚ] HcOn n B :=
  ((Hc Y n).map (constOnMap h)).hom

/-- Let `Compat A B`, `Compat B C` and `Compat A C` hold and let `A ∩ C ⊆ B`. The maps
`H_cⁿ(ℚ_A) ⟶ H_cⁿ(ℚ_B)` and `H_cⁿ(ℚ_B) ⟶ H_cⁿ(ℚ_C)` given by `hcOnMap` compose to the map
`H_cⁿ(ℚ_A) ⟶ H_cⁿ(ℚ_C)` given by `hcOnMap`, where `ℚ_A` is the constant sheaf on `A` extended by
zero. -/
theorem hcOnMap_comp (n : ℕ) {A B C : Set Y} (h₁ : Compat A B) (h₂ : Compat B C)
    (h₃ : Compat A C) (h : A ∩ C ⊆ B) (α : HcOn n A) :
    hcOnMap n h₂ (hcOnMap n h₁ α) = hcOnMap n h₃ α := by
  have h₄ := congrArg (fun k => (Hc Y n).map k α) (constOnMap_comp h₁ h₂ h₃ h)
  exact (ConcreteCategory.congr_hom
    ((Hc Y n).map_comp (constOnMap h₁) (constOnMap h₂)) α).symm.trans h₄

/-- The map `H_cⁿ(ℚ_A) ⟶ H_cⁿ(ℚ_A)` given by `hcOnMap` is the identity, where `ℚ_A` is the constant
sheaf on `A` extended by zero. -/
theorem hcOnMap_id (n : ℕ) {A : Set Y} (h : Compat A A) (α : HcOn n A) : hcOnMap n h α = α := by
  have := congrArg (fun k => (Hc Y n).map k α) (constOnMap_id h)
  exact this.trans (ConcreteCategory.congr_hom ((Hc Y n).map_id (constOn A)) α)

/-- Let `Compat A B`, `Compat B C` and `Compat A C` hold and let `A ∩ C ⊆ B`. If the maps
`H_cⁿ(ℚ_A) ⟶ H_cⁿ(ℚ_B)` and `H_cⁿ(ℚ_B) ⟶ H_cⁿ(ℚ_C)` given by `hcOnMap` are bijective, so is the map
`H_cⁿ(ℚ_A) ⟶ H_cⁿ(ℚ_C)` given by `hcOnMap`, where `ℚ_A` is the constant sheaf on `A` extended by
zero. -/
theorem hcOnMap_bijective_comp (n : ℕ) {A B C : Set Y} (h₁ : Compat A B) (h₂ : Compat B C)
    (h₃ : Compat A C) (h : A ∩ C ⊆ B) (hb₁ : Function.Bijective (hcOnMap n h₁))
    (hb₂ : Function.Bijective (hcOnMap n h₂)) : Function.Bijective (hcOnMap n h₃) := by
  have : ⇑(hcOnMap n h₃) = hcOnMap n h₂ ∘ hcOnMap n h₁ :=
    funext fun α => (hcOnMap_comp n h₁ h₂ h₃ h α).symm
  rw [this]
  exact hb₂.comp hb₁

/-- The short exact sequence `0 ⟶ ℚ_{A \ Z} ⟶ ℚ_A ⟶ ℚ_{A ∩ Z} ⟶ 0` of constant sheaves extended by
zero, for a closed subset `Z` and a locally closed subset `A`. -/
def constOnSequence {A Z : Set Y} (hZ : IsClosed Z) (hA : IsLocallyClosed A) :
    ShortComplex.ShortExactSequences (RationalSheaf Y) :=
  ⟨constOnShortComplex A hZ, constOnShortComplex_shortExact hZ hA⟩

/-- The connecting map in cohomology with compact supports of the short exact sequence
`0 ⟶ ℚ_{A \ Z} ⟶ ℚ_A ⟶ ℚ_{A ∩ Z} ⟶ 0` of constant sheaves extended by zero, for a closed subset `Z`
and a locally closed subset `A`. -/
def hcOnδ (n : ℕ) {A Z : Set Y} (hZ : IsClosed Z) (hA : IsLocallyClosed A) :
    HcOn n (A ∩ Z) →ₗ[ℚ] HcOn (n + 1) (A ∩ Zᶜ) :=
  (hcδ n (constOnSequence hZ hA)).hom

section Exact

variable {A Z : Set Y} (hZ : IsClosed Z) (hA : IsLocallyClosed A) (n : ℕ)

include hA in
/-- Let `A` be a locally closed and `Z` a closed subset, and consider the cohomology with compact
supports of the constant sheaf `ℚ` on subsets extended by zero. A class of degree `n` on `A` which
restricts to zero on `A ∩ Z` is the extension by zero of a class on `A \ Z`. -/
theorem hcOn_exact₂ (y : HcOn n A) (hy : hcOnMap n (Compat.of_isClosed (A := A) hZ) y = 0) :
    ∃ x, hcOnMap n (Compat.of_isOpen (A := A) hZ.isOpen_compl) x = y :=
  hc_exact₂ n (constOnSequence hZ hA) y hy

private theorem hcOn_exact₃ (z : HcOn n (A ∩ Z)) (hz : hcOnδ n hZ hA z = 0) :
    ∃ y, hcOnMap n (Compat.of_isClosed (A := A) hZ) y = z :=
  hc_exact₃ n (constOnSequence hZ hA) z hz

/-- Let `A` be a locally closed and `Z` a closed subset, and consider the cohomology with compact
supports of the constant sheaf `ℚ` on subsets extended by zero. A class of degree `n + 1` on `A \ Z`
whose extension by zero to `A` vanishes is the image of a class of degree `n` on `A ∩ Z` under the
connecting map. -/
theorem hcOn_exact₁ (x : HcOn (n + 1) (A ∩ Zᶜ))
    (hx : hcOnMap (n + 1) (Compat.of_isOpen (A := A) hZ.isOpen_compl) x = 0) :
    ∃ z, hcOnδ n hZ hA z = x :=
  hc_exact₁ n (constOnSequence hZ hA) x hx

private theorem hcOnδ_map (y : HcOn n A) :
    hcOnδ n hZ hA (hcOnMap n (Compat.of_isClosed (A := A) hZ) y) = 0 :=
  hcδ_map_g n (constOnSequence hZ hA) y

include hA in
private theorem hcOnMap_map (x : HcOn n (A ∩ Zᶜ)) :
    hcOnMap n (Compat.of_isClosed (A := A) hZ)
      (hcOnMap n (Compat.of_isOpen (A := A) hZ.isOpen_compl) x) = 0 :=
  hc_map_f_map_g n (constOnSequence hZ hA) x

include hA in
/-- Let `A` be a locally closed and `Z` a closed subset. In degree zero, extension by zero from
`A \ Z` to `A` is injective on the cohomology with compact supports of the constant sheaf `ℚ`. -/
theorem hcOnMap_zero_injective :
    Function.Injective (hcOnMap 0 (Compat.of_isOpen (A := A) hZ.isOpen_compl)) := by
  have := (compactDelta Y).monoZero (constOnSequence hZ hA)
  exact (ModuleCat.mono_iff_injective _).1 this

end Exact

/-- Let `A` be a locally closed subset and `Z' ⊆ Z` closed subsets, and consider the cohomology with
compact supports of the constant sheaf `ℚ` on subsets extended by zero. Restriction from `A ∩ Z` to
`A ∩ Z'` followed by the connecting map for `Z'` is the connecting map for `Z` followed by extension
by zero from `A \ Z` to `A \ Z'`. -/
theorem hcOnδ_naturality (n : ℕ) {A Z Z' : Set Y} (hZ : IsClosed Z) (hZ' : IsClosed Z')
    (hA : IsLocallyClosed A) (hZZ : Z' ⊆ Z) (h₁ : Compat (A ∩ Zᶜ) (A ∩ Z'ᶜ))
    (h₃ : Compat (A ∩ Z) (A ∩ Z')) (z : HcOn n (A ∩ Z)) :
    hcOnδ n hZ' hA (hcOnMap n h₃ z) = hcOnMap (n + 1) h₁ (hcOnδ n hZ hA z) := by
  have hd₁ : Compat (A ∩ Zᶜ) A := Compat.of_isOpen hZ.isOpen_compl
  have hd₃ : Compat A (A ∩ Z') := Compat.of_isClosed hZ'
  let φ : constOnSequence hZ hA ⟶ constOnSequence hZ' hA := ObjectProperty.homMk
    { τ₁ := constOnMap h₁
      τ₂ := 𝟙 _
      τ₃ := constOnMap h₃
      comm₁₂ := (constOnMap_comp h₁ (Compat.of_isOpen hZ'.isOpen_compl) hd₁
        (fun _ hx => ⟨hx.1.1, fun h => hx.1.2 (hZZ h)⟩)).trans (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans (constOnMap_comp (Compat.of_isClosed hZ) h₃ hd₃
        (fun _ hx => ⟨hx.1, hZZ hx.2.2⟩)).symm }
  exact ConcreteCategory.congr_hom (hcδ_naturality n φ) z

/-- The condition on a subset `A` that the constant sheaf `ℚ` on `A` extended by zero has no
cohomology with compact supports in any degree. -/
def IsHcTrivial (A : Set Y) : Prop := ∀ n, Subsingleton (HcOn n A)

section TwoOfThree

variable {A Z : Set Y} (hZ : IsClosed Z) (hA : IsLocallyClosed A)

include hA in
/-- Let `A` be a locally closed and `Z` a closed subset. If restriction from `A` to `A ∩ Z` is
bijective on the cohomology with compact supports of the constant sheaf `ℚ` in all degrees, then the
constant sheaf `ℚ` on `A \ Z` extended by zero has no cohomology with compact supports. -/
theorem isHcTrivial_diff
    (h : ∀ n, Function.Bijective (hcOnMap n (Compat.of_isClosed (A := A) hZ))) :
    IsHcTrivial (A ∩ Zᶜ) := by
  intro n
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h₁ : hcOnMap n (Compat.of_isOpen (A := A) hZ.isOpen_compl) x = 0 :=
    (h n).1 ((hcOnMap_map hZ hA n x).trans (map_zero _).symm)
  cases n with
  | zero => exact hcOnMap_zero_injective hZ hA (h₁.trans (map_zero _).symm)
  | succ n =>
    obtain ⟨z, rfl⟩ := hcOn_exact₁ hZ hA n x h₁
    obtain ⟨y, rfl⟩ := (h n).2 z
    exact hcOnδ_map hZ hA n y

include hZ hA in
/-- Let `A` be a locally closed and `Z` a closed subset. If the constant sheaves `ℚ` on `A` and on
`A ∩ Z` extended by zero have no cohomology with compact supports, neither has the constant sheaf
`ℚ` on `A \ Z` extended by zero. -/
theorem IsHcTrivial.diff (h₁ : IsHcTrivial A) (h₂ : IsHcTrivial (A ∩ Z)) :
    IsHcTrivial (A ∩ Zᶜ) :=
  isHcTrivial_diff hZ hA fun n =>
    have := h₁ n
    have := h₂ n
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

include hA in
/-- Let `A` be a locally closed and `Z` a closed subset. If the constant sheaf `ℚ` on `A ∩ Z`
extended by zero has no cohomology with compact supports, extension by zero from `A \ Z` to `A` is
bijective on the cohomology with compact supports of the constant sheaf `ℚ`. -/
theorem IsHcTrivial.bijective_extend (h : IsHcTrivial (A ∩ Z)) (n : ℕ) :
    Function.Bijective (hcOnMap n (Compat.of_isOpen (A := A) hZ.isOpen_compl)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · cases n with
    | zero => exact hcOnMap_zero_injective hZ hA (hx.trans (map_zero _).symm)
    | succ n =>
      obtain ⟨z, rfl⟩ := hcOn_exact₁ hZ hA n x hx
      have := h n
      rw [Subsingleton.elim z 0, map_zero]
  · have := h n
    exact hcOn_exact₂ hZ hA n y (Subsingleton.elim _ _)

/-- Let `A` be a locally closed and `Z` a closed subset. If the constant sheaf `ℚ` on `A` extended
by zero has no cohomology with compact supports, the connecting map from the cohomology with compact
supports of `ℚ_{A ∩ Z}` to that of `ℚ_{A \ Z}` is bijective. -/
theorem IsHcTrivial.bijective_δ (h : IsHcTrivial A) (n : ℕ) :
    Function.Bijective (hcOnδ n hZ hA) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := hcOn_exact₃ hZ hA n z hz
    have := h n
    rw [Subsingleton.elim y 0, map_zero]
  · have := h (n + 1)
    exact hcOn_exact₁ hZ hA n x (Subsingleton.elim _ _)

include hA hZ in
/-- Let `A` be a locally closed and `Z` a closed subset. If the constant sheaf `ℚ` on `A` extended
by zero has no cohomology with compact supports, the constant sheaf `ℚ` on `A \ Z` extended by zero
has none in degree zero. -/
theorem IsHcTrivial.zero_diff (h : IsHcTrivial A) : Subsingleton (HcOn 0 (A ∩ Zᶜ)) :=
  have := h 0
  (hcOnMap_zero_injective hZ hA).subsingleton

end TwoOfThree

/-- Let `A ⊆ Z₁ ∪ Z₂` be locally closed, with `Z₁` and `Z₂` closed, and consider the cohomology with
compact supports of the constant sheaf `ℚ` on subsets extended by zero. Suppose that every class of
degree `n` on `A ∩ Z₂ ∩ Z₁` is the restriction of a class on `A ∩ Z₂`. Then a class of degree
`n + 1` on `A` which restricts to zero on `A ∩ Z₁` and on `A ∩ Z₂` vanishes. -/
theorem hcOn_eq_zero_of_cover {A Z₁ Z₂ : Set Y} (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂)
    (hA : IsLocallyClosed A) (hc : A ⊆ Z₁ ∪ Z₂) (n : ℕ)
    (hs : Function.Surjective (hcOnMap n (Compat.of_isClosed (A := A ∩ Z₂) hZ₁)))
    (α : HcOn (n + 1) A) (h₁ : hcOnMap (n + 1) (Compat.of_isClosed (A := A) hZ₁) α = 0)
    (h₂ : hcOnMap (n + 1) (Compat.of_isClosed (A := A) hZ₂) α = 0) : α = 0 := by
  obtain ⟨β, rfl⟩ := hcOn_exact₂ hZ₁ hA (n + 1) α h₁
  have hA₂ : IsLocallyClosed (A ∩ Z₂) := hA.inter hZ₂.isLocallyClosed
  have e : A ∩ Z₂ ∩ Z₁ᶜ = A ∩ Z₁ᶜ := by
    ext x
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, (hc h.1).resolve_left h.2⟩, h.2⟩
  have hk : Compat (A ∩ Z₁ᶜ) (A ∩ Z₂ ∩ Z₁ᶜ) := by
    rw [e]
    exact ⟨fun _ _ _ => .of_forall fun _ h => h, fun _ h h' => absurd h h'⟩
  have hk' : Compat (A ∩ Z₂ ∩ Z₁ᶜ) (A ∩ Z₁ᶜ) := by
    rw [e]
    exact ⟨fun _ _ _ => .of_forall fun _ h => h, fun _ h h' => absurd h h'⟩
  have hkk : Compat (A ∩ Z₁ᶜ) (A ∩ Z₁ᶜ) :=
    ⟨fun _ _ _ => .of_forall fun _ h => h, fun _ h h' => absurd h h'⟩
  have hd : Compat (A ∩ Z₁ᶜ) (A ∩ Z₂) :=
    { open_right := fun x hx _ => by
        filter_upwards [hZ₁.isOpen_compl.mem_nhds hx.2] with y hy h
        exact ⟨h.1, hy⟩
      closed_left := fun x hx h => absurd ⟨hx.1, (hc hx.1).resolve_left hx.2⟩ h }
  have h₃ : hcOnMap (n + 1) (Compat.of_isOpen (A := A ∩ Z₂) hZ₁.isOpen_compl)
      (hcOnMap (n + 1) hk β) = 0 := by
    rw [hcOnMap_comp (n + 1) _ _ hd (by rw [e]; exact Set.inter_subset_left), ← h₂]
    exact (hcOnMap_comp (n + 1) _ _ hd (fun x hx => hx.1.1) β).symm
  obtain ⟨γ, hγ⟩ := hcOn_exact₁ hZ₁ hA₂ n _ h₃
  obtain ⟨y, rfl⟩ := hs γ
  rw [hcOnδ_map] at hγ
  have h₄ : β = 0 := by
    rw [← hcOnMap_id (n + 1) hkk β, ← hcOnMap_comp (n + 1) hk hk' hkk (by rw [e]; exact
      Set.inter_subset_left) β, ← hγ, map_zero]
  rw [h₄, map_zero]

/-! ### Vanishing on small closed subsets and near infinity -/

/-- For a closed subset `C`, the constant sheaf `ℚ` on `C` extended by zero is isomorphic to the
direct image of the sheaf of locally constant rational functions on the subspace `C`. -/
def constOnClosedIso {C : Set Y} (hC : IsClosed C) :
    constOn C ≅ (directImage (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of C ⟶ Y)).obj (constOn Set.univ) :=
  eqToIso (congrArg constOn (by simp)) ≪≫
    (constOnPushforwardIso (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of C ⟶ Y)
      hC.isClosedEmbedding_subtypeVal Set.univ).symm

/-- For every class with compact supports of a rational sheaf `F` there is a closed compact set `Q`
such that, for every closed set `C` disjoint from `Q`, all morphisms from `F` to the constant sheaf
on `C` extended by zero map the class to zero. -/
theorem exists_compact_forall_constOn (n : ℕ) {F : RationalSheaf Y} (α : (Hc Y n).obj F) :
    ∃ Q : Set Y, IsCompact Q ∧ IsClosed Q ∧ ∀ C : Set Y, IsClosed C → Disjoint C Q →
      ∀ a : F ⟶ constOn C, (Hc Y n).map a α = 0 := by
  obtain ⟨Q, hQ, hQc, h⟩ := exists_compact_forall_map_eq_zero n α
  refine ⟨Q, hQ, hQc, fun C hC hCQ a => ?_⟩
  have h₁ := h (TopCat.of C) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    hC.isClosedEmbedding_subtypeVal (fun c => Set.disjoint_left.1 hCQ c.2) _
      (a ≫ (constOnClosedIso hC).hom)
  have h₂ : Function.Injective ((Hc Y n).map (constOnClosedIso hC).hom) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1
  apply h₂
  rw [map_zero]
  exact (ConcreteCategory.congr_hom ((Hc Y n).map_comp a (constOnClosedIso hC).hom) α).symm.trans h₁

/-- For every class with compact supports of positive degree of a rational sheaf `F`, every point
has an open neighbourhood `V` such that, for every closed compact set `C ⊆ V`, all morphisms from
`F` to the constant sheaf on `C` extended by zero map the class to zero. -/
theorem exists_open_forall_constOn (n : ℕ) {F : RationalSheaf Y} (α : (Hc Y (n + 1)).obj F)
    (x : Y) : ∃ V : Set Y, IsOpen V ∧ x ∈ V ∧ ∀ C : Set Y, IsClosed C → IsCompact C → C ⊆ V →
      ∀ a : F ⟶ constOn C, (Hc Y (n + 1)).map a α = 0 := by
  obtain ⟨V, hxV, h⟩ := exists_open_forall_map_eq_zero n α x
  refine ⟨V, V.isOpen, hxV, fun C hC hCc hCV a => ?_⟩
  have : CompactSpace (TopCat.of C) := isCompact_iff_compactSpace.1 hCc
  have h₁ := h (TopCat.of C) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    hC.isClosedEmbedding_subtypeVal (fun c => hCV c.2) _ (a ≫ (constOnClosedIso hC).hom)
  have h₂ : Function.Injective ((Hc Y (n + 1)).map (constOnClosedIso hC).hom) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1
  apply h₂
  rw [map_zero]
  exact (ConcreteCategory.congr_hom ((Hc Y (n + 1)).map_comp a (constOnClosedIso hC).hom)
    α).symm.trans h₁

/-! ### Degree zero -/

/-- The value at the point `x` of the locally constant function on `A`, extended by zero, attached
to a class of degree zero in the cohomology with compact supports of the constant sheaf on `A`
extended by zero. -/
def hcOnZeroValue {A : Set Y} (α : HcOn 0 A) (x : Y) : ℚ :=
  ((hcZeroSection α).1 : constOnSections A ⊤).1 ⟨x, trivial⟩

/-- For classes `α` and `β` of degree zero in the cohomology with compact supports of the constant
sheaf on `A` extended by zero, the value of `α + β` at a point is the sum of the values of `α` and
`β`. -/
theorem hcOnZeroValue_add {A : Set Y} (α β : HcOn 0 A) (x : Y) :
    hcOnZeroValue (α + β) x = hcOnZeroValue α x + hcOnZeroValue β x :=
  congrArg (fun s : compactSections (constOn A) => (s.1 : constOnSections A ⊤).1 ⟨x, trivial⟩)
    (map_add ((hcZeroIso Y).hom.app (constOn A)).hom α β)

/-- For a rational number `r` and a class `α` of degree zero in the cohomology with compact supports
of the constant sheaf on `A` extended by zero, the value of `r • α` at a point is `r` times the
value of `α`. -/
theorem hcOnZeroValue_smul {A : Set Y} (r : ℚ) (α : HcOn 0 A) (x : Y) :
    hcOnZeroValue (r • α) x = r • hcOnZeroValue α x :=
  congrArg (fun s : compactSections (constOn A) => (s.1 : constOnSections A ⊤).1 ⟨x, trivial⟩)
    (map_smul ((hcZeroIso Y).hom.app (constOn A)).hom r α)

private theorem hcOnZeroValue_isConstOn {A : Set Y} (α : HcOn 0 A) :
    IsConstOn A (fun x : (⊤ : Opens Y) => hcOnZeroValue α x.1) :=
  ((hcZeroSection α).1 : constOnSections A ⊤).2

/-- Two classes of degree zero in the cohomology with compact supports of the constant sheaf on `A`
extended by zero are equal if they have the same value at every point of `A`. -/
theorem hcOnZeroValue_ext {A : Set Y} {α β : HcOn 0 A}
    (h : ∀ x ∈ A, hcOnZeroValue α x = hcOnZeroValue β x) : α = β := by
  apply hcZeroSection_injective
  apply Subtype.ext
  apply Subtype.ext
  funext x
  by_cases hx : x.1 ∈ A
  · exact h x.1 hx
  · exact ((hcOnZeroValue_isConstOn α).1 x hx).trans ((hcOnZeroValue_isConstOn β).1 x hx).symm

/-- Let `A ∩ B` be open in `B` and closed in `A`, and let `α` be a class of degree zero in the
cohomology with compact supports of the constant sheaf on `A` extended by zero. At every point of
`B`, the image of `α` under `hcOnMap` has the same value as `α`. -/
theorem hcOnZeroValue_map {A B : Set Y} (h : Compat A B) (α : HcOn 0 A) (x : Y) (hx : x ∈ B) :
    hcOnZeroValue (hcOnMap 0 h α) x = hcOnZeroValue α x := by
  have h₁ := hcZeroSection_map (constOnMap h) α
  have h₂ : hcOnZeroValue (hcOnMap 0 h α) x =
      Set.indicator {y : (⊤ : Opens Y) | y.1 ∈ B} (fun y => hcOnZeroValue α y.1) ⟨x, trivial⟩ :=
    congrArg (fun s : compactSections (constOn B) =>
      (s.1 : constOnSections B ⊤).1 ⟨x, trivial⟩) h₁
  rw [h₂]
  exact Set.indicator_of_mem (show (⟨x, trivial⟩ : (⊤ : Opens Y)) ∈
    {y : (⊤ : Opens Y) | y.1 ∈ B} from hx) _

/-- If `A` is preconnected, a class of degree zero in the cohomology with compact supports of the
constant sheaf on `A` extended by zero has the same value at all points of `A`. -/
theorem hcOnZeroValue_eq {A : Set Y} (hA : IsPreconnected A) (α : HcOn 0 A) {x y : Y}
    (hx : x ∈ A) (hy : y ∈ A) : hcOnZeroValue α x = hcOnZeroValue α y :=
  hA.induction₂ (fun x y => hcOnZeroValue α x = hcOnZeroValue α y)
    (fun x _ => eventually_nhdsWithin_iff.2 <| by
      filter_upwards [(hcOnZeroValue_isConstOn α).2 ⟨x, trivial⟩] with y h hyA
      exact (h trivial hyA).symm)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hx hy

/-- For a closed compact subset `C` and a rational number `c`, there is a class of degree zero in
the cohomology with compact supports of the constant sheaf on `C` extended by zero which has the
value `c` at every point of `C`. -/
theorem exists_hcOnZeroValue_eq {C : Set Y} (hC : IsClosed C) (hCc : IsCompact C) (c : ℚ) :
    ∃ α : HcOn 0 C, ∀ x ∈ C, hcOnZeroValue α x = c := by
  let s : constOnSections C (⊤ : Opens Y) :=
    ⟨fun x => Set.indicator C (fun _ => c) x.1, isConstOn_indicator_const
      (fun x _ hx => hC.isOpen_compl.mem_nhds hx) c⟩
  have hs : s ∈ compactSections (constOn C) := by
    refine (mem_compactSections_iff (constOn C) s).2 ?_
    refine hCc.of_isClosed_subset (isClosed_germSupport _ _) fun x hx => by_contra fun hxC => ?_
    refine (notMem_germSupport_iff (constOn C) s x).2
      ⟨⟨Cᶜ, hC.isOpen_compl⟩, hxC, Subtype.ext (funext fun y => ?_)⟩ hx
    change Set.indicator C (fun _ => c) y.1 = 0
    exact Set.indicator_of_notMem y.2 _
  obtain ⟨α, hα⟩ := hcZeroSection_surjective (F := constOn C) ⟨s, hs⟩
  refine ⟨α, fun x hx => ?_⟩
  have h : hcOnZeroValue α x = Set.indicator C (fun _ => c) x :=
    congrArg (fun s : compactSections (constOn C) =>
      (s.1 : constOnSections C ⊤).1 ⟨x, trivial⟩) hα
  rw [h, Set.indicator_of_mem hx]

end MathlibExt.AlgebraicGeometry.GeometricVerdierDuality
