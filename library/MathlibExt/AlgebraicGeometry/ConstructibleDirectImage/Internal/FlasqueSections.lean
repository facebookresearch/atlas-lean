/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.SoftComplex
public import MathlibExt.AlgebraicGeometry.PerverseSheaves
public import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Compactly supported sections of a complex of flasque sheaves

The global sections with compact support of a complex `J` of flasque sheaves of vector spaces on
a space `Z` form a soft complex `ofFlasque J`.

On a locally compact Hausdorff space, the stalk cohomology of `ofFlasque J` is finite dimensional
and locally constant along an embedded subspace `T` exactly when the cohomology sheaves of `J`
restrict to finite-rank local systems on `T` (`locConst_ofFlasque_iff`). For a proper map `f`, the
direct image with proper supports of `ofFlasque J` is related in the same way to the direct image
`f_* J` (`locConst_map_ofFlasque_iff`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology Set Filter
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

namespace MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal

variable {k : Type} [Field k]

section CompactSupport

variable {Z W : TopCat.{0}}

section Support

variable (F : TopCat.Sheaf (ModuleCat.{0} k) Z)

/- The stalk of a sheaf of vector spaces. -/
private abbrev stalkAt (z : Z) : ModuleCat.{0} k :=
  TopCat.Presheaf.stalk (C := ModuleCat.{0} k) F.obj z

/- The germ at a point of a section, as a linear map. -/
private def germₗ {U : Opens Z} (z : Z) (hz : z ∈ U) : F.obj.obj (op U) →ₗ[k] stalkAt F z :=
  (TopCat.Presheaf.germ F.obj U z hz).hom

/- The restriction of sections, as a linear map. -/
private def resₗ {U V : Opens Z} (h : U ≤ V) : F.obj.obj (op V) →ₗ[k] F.obj.obj (op U) :=
  (F.obj.map (homOfLE h).op).hom

variable {F}

private theorem germₗ_resₗ {U V : Opens Z} (h : U ≤ V) (z : Z) (hz : z ∈ U) (s : F.obj.obj (op V)) :
    germₗ F z hz (resₗ F h s) = germₗ F z (h hz) s :=
  TopCat.Presheaf.germ_res_apply F.obj (homOfLE h) z hz s

private theorem section_ext {U : Opens Z} {s t : F.obj.obj (op U)}
    (h : ∀ z (hz : z ∈ U), germₗ F z hz s = germₗ F z hz t) : s = t :=
  TopCat.Presheaf.section_ext F U s t h

private theorem exists_germₗ {z : Z} (t : stalkAt F z) :
    ∃ (U : Opens Z) (hz : z ∈ U) (s : F.obj.obj (op U)), germₗ F z hz s = t := by
  obtain ⟨U, hz, s, hs⟩ := TopCat.Presheaf.exists_germ_eq F.obj t
  exact ⟨U, hz, s, hs⟩

/- Sections with the same germ at a point agree near this point. -/
private theorem exists_resₗ_eq {U V : Opens Z} {z : Z} (hU : z ∈ U) (hV : z ∈ V)
    (s : F.obj.obj (op U)) (t : F.obj.obj (op V)) (h : germₗ F z hU s = germₗ F z hV t) :
    ∃ (O : Opens Z) (_ : z ∈ O) (h₁ : O ≤ U) (h₂ : O ≤ V), resₗ F h₁ s = resₗ F h₂ t := by
  obtain ⟨O, hO, i, j, e⟩ := TopCat.Presheaf.germ_eq F.obj z hU hV s t h
  exact ⟨O, hO, i.le, j.le, e⟩

/- Sections with the same germ at a point have the same germs at the nearby points. -/
private theorem eventually_germₗ_eq {U V : Opens Z} {z : Z} (hU : z ∈ U) (hV : z ∈ V)
    (s : F.obj.obj (op U)) (t : F.obj.obj (op V)) (h : germₗ F z hU s = germₗ F z hV t) :
    ∀ᶠ z' in 𝓝 z, ∀ (h₁ : z' ∈ U) (h₂ : z' ∈ V), germₗ F z' h₁ s = germₗ F z' h₂ t := by
  obtain ⟨O, hO, h₁, h₂, e⟩ := exists_resₗ_eq hU hV s t h
  filter_upwards [O.isOpen.mem_nhds hO] with z' hz' _ _
  rw [← germₗ_resₗ h₁ z' hz', ← germₗ_resₗ h₂ z' hz', e]

/- Two sections agreeing on the intersection of their domains glue. -/
private theorem exists_glue_sections {U V : Opens Z} (s : F.obj.obj (op U)) (t : F.obj.obj (op V))
    (h : ∀ z (h₁ : z ∈ U) (h₂ : z ∈ V), germₗ F z h₁ s = germₗ F z h₂ t) :
    ∃ r : F.obj.obj (op (U ⊔ V)), resₗ F le_sup_left r = s ∧ resₗ F le_sup_right r = t := by
  let O : Bool → Opens Z := fun b ↦ Bool.rec V U b
  let sf : ∀ b, F.obj.obj (op (O b)) := fun b ↦ Bool.rec t s b
  have hc : TopCat.Presheaf.IsCompatible F.obj O sf := by
    intro a b
    refine TopCat.Presheaf.section_ext F _ _ _ fun z hz ↦ ?_
    change germₗ F z hz (resₗ F inf_le_left (sf a)) = germₗ F z hz (resₗ F inf_le_right (sf b))
    rw [germₗ_resₗ, germₗ_resₗ]
    cases a <;> cases b
    · rfl
    · exact (h z hz.2 hz.1).symm
    · exact h z hz.1 hz.2
    · rfl
  have iO : ∀ b, O b ⟶ U ⊔ V := fun b ↦ homOfLE (by cases b; exacts [le_sup_right, le_sup_left])
  obtain ⟨r, hr, -⟩ := F.existsUnique_gluing' O (U ⊔ V) iO
    (sup_le (le_iSup O true) (le_iSup O false)) sf hc
  exact ⟨r, hr true, hr false⟩

/- Two sections of a flasque sheaf agreeing on the intersection of their domains extend to a
global section. -/
private theorem exists_global_section [F.IsFlasque] {U V : Opens Z} (s : F.obj.obj (op U))
    (t : F.obj.obj (op V)) (h : ∀ z (h₁ : z ∈ U) (h₂ : z ∈ V), germₗ F z h₁ s = germₗ F z h₂ t) :
    ∃ r : F.obj.obj (op ⊤), (∀ z (hz : z ∈ U), germₗ F z (Opens.mem_top z) r = germₗ F z hz s) ∧
      ∀ z (hz : z ∈ V), germₗ F z (Opens.mem_top z) r = germₗ F z hz t := by
  obtain ⟨r, hs, ht⟩ := exists_glue_sections s t h
  obtain ⟨r', rfl⟩ := (ModuleCat.epi_iff_surjective (F.obj.map (homOfLE le_top).op)).mp
    inferInstance r
  refine ⟨r', fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← hs, germₗ_resₗ]
    exact (germₗ_resₗ le_top z (le_sup_left (a := U) (b := V) hz) r').symm
  · rw [← ht, germₗ_resₗ]
    exact (germₗ_resₗ le_top z (le_sup_right (a := U) (b := V) hz) r').symm

/- The support of a global section. -/
private def sectionSupp (s : F.obj.obj (op ⊤)) : Set Z := {z | germₗ F z (Opens.mem_top z) s ≠ 0}

private theorem mem_sectionSupp {s : F.obj.obj (op ⊤)} {z : Z} :
    z ∈ sectionSupp s ↔ germₗ F z (Opens.mem_top z) s ≠ 0 := Iff.rfl

private theorem notMem_sectionSupp {s : F.obj.obj (op ⊤)} {z : Z} :
    z ∉ sectionSupp s ↔ germₗ F z (Opens.mem_top z) s = 0 := not_not

private theorem isClosed_sectionSupp (s : F.obj.obj (op ⊤)) : IsClosed (sectionSupp s) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  have h : germₗ F z (Opens.mem_top z) s = germₗ F (U := ⊤) z (Opens.mem_top z) 0 := by
    rw [map_zero]
    exact notMem_sectionSupp.mp hz
  filter_upwards [eventually_germₗ_eq _ _ _ _ h] with z' h'
  refine notMem_sectionSupp.mpr ?_
  rw [h' (Opens.mem_top z') (Opens.mem_top z'), map_zero]

private theorem sectionSupp_zero : sectionSupp (0 : F.obj.obj (op ⊤)) = ∅ := by
  ext z
  simp only [mem_sectionSupp, map_zero, ne_eq, not_true_eq_false, mem_empty_iff_false]

private theorem sectionSupp_add (s t : F.obj.obj (op ⊤)) :
    sectionSupp (s + t) ⊆ sectionSupp s ∪ sectionSupp t := by
  intro z hz
  by_contra h
  rw [mem_union, not_or, notMem_sectionSupp, notMem_sectionSupp] at h
  exact hz (by rw [map_add, h.1, h.2, add_zero])

private theorem sectionSupp_smul (c : k) (s : F.obj.obj (op ⊤)) :
    sectionSupp (c • s) ⊆ sectionSupp s := by
  intro z hz h
  exact hz (by rw [map_smul, h, smul_zero])

/- The value of a morphism of sheaves on global sections, as a linear map. -/
private def mapₗ {F G : TopCat.Sheaf (ModuleCat.{0} k) Z} (φ : F ⟶ G) (U : Opens Z) :
    F.obj.obj (op U) →ₗ[k] G.obj.obj (op U) := (φ.hom.app (op U)).hom

/- The value of a morphism of sheaves on stalks, as a linear map. -/
private def stalkMapₗ {F G : TopCat.Sheaf (ModuleCat.{0} k) Z} (φ : F ⟶ G) (z : Z) :
    stalkAt F z →ₗ[k] stalkAt G z :=
  ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) z).map φ.hom).hom

private theorem germₗ_mapₗ {F G : TopCat.Sheaf (ModuleCat.{0} k) Z} (φ : F ⟶ G) {U : Opens Z}
    (z : Z) (hz : z ∈ U) (s : F.obj.obj (op U)) :
    germₗ G z hz (mapₗ φ U s) = stalkMapₗ φ z (germₗ F z hz s) :=
  (TopCat.Presheaf.stalkFunctor_map_germ_apply U z hz φ.hom s).symm

private theorem sectionSupp_mapₗ {F G : TopCat.Sheaf (ModuleCat.{0} k) Z} (φ : F ⟶ G)
    (s : F.obj.obj (op ⊤)) : sectionSupp (mapₗ φ ⊤ s) ⊆ sectionSupp s := by
  intro z hz h
  exact hz (by rw [germₗ_mapₗ, h, map_zero])

variable (F) in
/- The global sections with compact support. -/
private def compactSections : Submodule k (F.obj.obj (op ⊤)) where
  carrier := {s | IsCompact (sectionSupp s)}
  zero_mem' := by
    change IsCompact (sectionSupp (0 : F.obj.obj (op ⊤)))
    rw [sectionSupp_zero]
    exact isCompact_empty
  add_mem' {s t} hs ht :=
    (hs.union ht).of_isClosed_subset (isClosed_sectionSupp _) (sectionSupp_add s t)
  smul_mem' c s hs := hs.of_isClosed_subset (isClosed_sectionSupp _) (sectionSupp_smul c s)

/- Every germ of a flasque sheaf on a locally compact Hausdorff space is the germ of a global
section with compact support. -/
private theorem exists_compactSection_germ [T2Space Z] [LocallyCompactSpace Z] [F.IsFlasque] {z : Z}
    (t : stalkAt F z) : ∃ s ∈ compactSections F, germₗ F z (Opens.mem_top z) s = t := by
  obtain ⟨U, hz, s, rfl⟩ := exists_germₗ t
  obtain ⟨K, hK, hzK, hKU⟩ := exists_compact_subset U.isOpen hz
  let O : Opens Z := ⟨interior K, isOpen_interior⟩
  let O' : Opens Z := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  obtain ⟨r, h₁, h₂⟩ := exists_global_section (U := O) (V := O')
    (resₗ F (fun x hx ↦ hKU (interior_subset hx)) s) 0
    fun x hx hx' ↦ (hx' (interior_subset hx)).elim
  refine ⟨r, hK.of_isClosed_subset (isClosed_sectionSupp r) fun x hx ↦ ?_, ?_⟩
  · by_contra hxK
    exact hx (by rw [h₂ x hxK, map_zero])
  · rw [h₁ z hzK, germₗ_resₗ]

end Support

variable (J : CochainComplex (TopCat.Sheaf (ModuleCat.{0} k) Z) ℤ)

/-- The compactly supported global sections of a complex of flasque sheaves. -/
public def ofFlasque [∀ j, (J.X j).IsFlasque] : SoftComplex k Z where
  X j := compactSections (J.X j)
  d i j := (mapₗ (J.d i j) ⊤).restrict fun s hs ↦
    IsCompact.of_isClosed_subset hs (isClosed_sectionSupp _) (sectionSupp_mapₗ _ s)
  d_comp_d i j l s := by
    refine Subtype.ext ?_
    change mapₗ (J.d j l) ⊤ (mapₗ (J.d i j) ⊤ s.1) = 0
    have h : mapₗ (J.d i j ≫ J.d j l) ⊤ s.1 = 0 := by
      rw [J.d_comp_d]
      rfl
    exact h
  supp s := sectionSupp s.1
  isCompact_supp s := s.2
  supp_zero j := sectionSupp_zero
  supp_add s t := sectionSupp_add s.1 t.1
  supp_smul c s := sectionSupp_smul c s.1
  supp_d i j s := sectionSupp_mapₗ _ s.1
  cut {j} s P Q hP hQ h := by
    have hs := isClosed_sectionSupp s.1
    obtain ⟨v, h₁, h₂⟩ := exists_global_section (F := J.X j) (U := ⟨P, hP⟩)
      (V := ⟨Q ∪ (sectionSupp s.1)ᶜ, hQ.union hs.isOpen_compl⟩) (resₗ _ le_top s.1) 0
      fun z hz hz' ↦ by
        rw [germₗ_resₗ, map_zero]
        by_contra h0
        exact hz'.elim (fun hz' ↦ Set.disjoint_left.mp h ⟨h0, hz⟩ hz') fun hz' ↦ hz' h0
    have hv : sectionSupp v ⊆ sectionSupp s.1 := fun z hz ↦ by
      by_contra h0
      exact hz (by rw [h₂ z (Or.inr h0), map_zero])
    refine ⟨⟨v, s.2.of_isClosed_subset (isClosed_sectionSupp v) hv⟩, hv, ?_, ?_⟩
    · refine Set.disjoint_left.mpr fun z hz hz' ↦ hz ?_
      change germₗ (J.X j) z (Opens.mem_top z) (s.1 - v) = 0
      rw [map_sub, h₁ z hz', germₗ_resₗ, sub_self]
    · exact Set.disjoint_left.mpr fun z hz hz' ↦ hz (by rw [h₂ z (Or.inl hz'), map_zero])

/- The soft complex `Γ` consists of the compactly supported global sections of the complex of
sheaves `J`, with their supports. -/
private structure SoftComplex.Represents (Γ : SoftComplex k Z) where
  /- The global sections given by the elements of the soft complex. -/
  sec : ∀ j, Γ.X j →ₗ[k] (J.X j).obj.obj (op ⊤)
  sec_d : ∀ i j s, sec j (Γ.d i j s) = mapₗ (J.d i j) ⊤ (sec i s)
  supp_eq : ∀ {j} (s : Γ.X j), Γ.supp s = sectionSupp (sec j s)
  exists_sec : ∀ {j}, ∀ r ∈ compactSections (J.X j), ∃ s, sec j s = r

/- A complex of flasque sheaves is represented by its compactly supported global sections. -/
private def represents_ofFlasque [∀ j, (J.X j).IsFlasque] : (ofFlasque J).Represents J where
  sec j := (compactSections (J.X j)).subtype
  sec_d _ _ _ := rfl
  supp_eq _ := rfl
  exists_sec r hr := ⟨⟨r, hr⟩, rfl⟩

namespace SoftComplex.Represents

variable {J} {Γ : SoftComplex k Z} (h : Γ.Represents J)

include h in
private theorem mem_van_singleton {j : ℤ} {z : Z} {s : Γ.X j} :
    s ∈ Γ.van j {z} ↔ germₗ (J.X j) z (Opens.mem_top z) (h.sec j s) = 0 := by
  change Disjoint (Γ.supp s) {z} ↔ _
  rw [Set.disjoint_singleton_right, h.supp_eq]
  exact notMem_sectionSupp

include h in
private theorem exists_germ [T2Space Z] [LocallyCompactSpace Z] {j : ℤ} [(J.X j).IsFlasque] {z : Z}
    (t : stalkAt (J.X j) z) : ∃ s : Γ.X j, germₗ (J.X j) z (Opens.mem_top z) (h.sec j s) = t := by
  obtain ⟨r, hr, rfl⟩ := exists_compactSection_germ t
  obtain ⟨s, rfl⟩ := h.exists_sec r hr
  exact ⟨s, rfl⟩

end SoftComplex.Represents

section Pushforward

variable (F : TopCat.Sheaf (ModuleCat.{0} k) Z) (f : Z ⟶ W)

/- A section over the preimage of an open set, as a section of the direct image. -/
private def pushSection (O : Opens W) : F.obj.obj (op ((Opens.map f).obj O)) →ₗ[k]
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) f).obj F).obj.obj (op O) := LinearMap.id

variable {F}

private theorem germₗ_pushSection_eq_zero {O : Opens W} (z : Z) (hz : f z ∈ O)
    {s : F.obj.obj (op ((Opens.map f).obj O))}
    (h : germₗ _ (f z) hz (pushSection F f O s) = 0) : germₗ F z hz s = 0 := by
  have h1 := congrArg (fun φ ↦ φ.hom s)
    (TopCat.Presheaf.stalkPushforward_germ (ModuleCat.{0} k) f F.obj O z hz)
  refine h1.symm.trans ?_
  change (TopCat.Presheaf.stalkPushforward (ModuleCat.{0} k) f F.obj z).hom
    (germₗ _ (f z) hz (pushSection F f O s)) = 0
  rw [h]
  exact map_zero _

/- For a closed map, the support of a section of the direct image is the image of its support. -/
private theorem sectionSupp_pushSection (hf : IsClosedMap f) (s : F.obj.obj (op ⊤)) :
    sectionSupp (pushSection F f ⊤ s) = f '' sectionSupp s := by
  ext w
  constructor
  · intro hw
    by_contra h0
    let O : Opens W := ⟨(f '' sectionSupp s)ᶜ, (hf _ (isClosed_sectionSupp s)).isOpen_compl⟩
    refine hw ?_
    have h1 : resₗ _ (le_top (a := O)) (pushSection F f ⊤ s) = 0 := by
      have h2 : resₗ F (le_top (a := (Opens.map f).obj O)) s = 0 := by
        refine section_ext fun z hz ↦ ?_
        rw [map_zero, germₗ_resₗ]
        by_contra h
        exact hz ⟨z, h, rfl⟩
      exact congrArg (pushSection F f O) h2
    rw [← germₗ_resₗ (le_top (a := O)) w h0, h1, map_zero]
  · rintro ⟨z, hz, rfl⟩ h0
    exact hz (germₗ_pushSection_eq_zero (O := ⊤) f z (Opens.mem_top (f z)) h0)

variable {J} {Γ : SoftComplex k Z}

/- Direct image under a proper map: the same sections, with the images of the supports. -/
private def SoftComplex.Represents.map (h : Γ.Represents J) (hf : IsProperMap f)
    [(TopCat.Sheaf.pushforward (ModuleCat.{0} k) f).Additive] : (Γ.map f hf.continuous).Represents
      (((TopCat.Sheaf.pushforward (ModuleCat.{0} k) f).mapHomologicalComplex _).obj J) where
  sec j := (pushSection (J.X j) f ⊤).comp (h.sec j)
  sec_d i j s := congrArg (pushSection (J.X j) f ⊤) (h.sec_d i j s)
  supp_eq {j} s := by
    refine Eq.trans ?_ (sectionSupp_pushSection f hf.isClosedMap (h.sec j s)).symm
    change f '' Γ.supp s = _
    rw [h.supp_eq]
  exists_sec {j} r hr := by
    obtain ⟨r, rfl⟩ : ∃ r₀ : (J.X j).obj.obj (op ⊤), pushSection (J.X j) f ⊤ r₀ = r := ⟨r, rfl⟩
    have hr' : IsCompact (sectionSupp (pushSection (J.X j) f ⊤ r)) := hr
    rw [sectionSupp_pushSection f hf.isClosedMap] at hr'
    obtain ⟨s, rfl⟩ := h.exists_sec r ((hf.isCompact_preimage hr').of_isClosed_subset
      (isClosed_sectionSupp _) (subset_preimage_image f _))
    exact ⟨s, rfl⟩

end Pushforward

end CompactSupport

section Homology

section Cycles

variable {C : Type*} [Category* C] [Abelian C] (G : C ⥤ ModuleCat.{0} k)
  (J : CochainComplex C ℤ) (j : ℤ)

private theorem map_iCycles_injective [PreservesFiniteLimits G] :
    Function.Injective (G.map (J.iCycles j)).hom :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

private theorem exists_cycle [G.PreservesZeroMorphisms] [PreservesFiniteLimits G]
    (x : G.obj (J.X j)) (hx : (G.map (J.d j (j + 1))).hom x = 0) :
    ∃ c : G.obj (J.cycles j), (G.map (J.iCycles j)).hom c = x := by
  let S : ShortComplex C := .mk (J.iCycles j) (J.d j (j + 1)) (J.iCycles_d j (j + 1))
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S
    (J.cyclesIsKernel j (j + 1) (CochainComplex.next ℤ j))
  have : Mono S.f := inferInstanceAs (Mono (J.iCycles j))
  exact (ShortComplex.moduleCat_exact_iff _).mp
    (hS.map_of_mono_of_preservesKernel G inferInstance inferInstance) x hx

private theorem exists_boundary [G.PreservesZeroMorphisms] [PreservesFiniteColimits G]
    (c : G.obj (J.cycles j)) (hc : (G.map (J.homologyπ j)).hom c = 0) :
    ∃ t : G.obj (J.X (j - 1)), (G.map (J.toCycles (j - 1) j)).hom t = c := by
  let S : ShortComplex C := .mk (J.toCycles (j - 1) j) (J.homologyπ j)
    (J.toCycles_comp_homologyπ (j - 1) j)
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (J.homologyIsCokernel (j - 1) j (CochainComplex.prev ℤ j))
  have : Epi S.g := inferInstanceAs (Epi (J.homologyπ j))
  exact (ShortComplex.moduleCat_exact_iff _).mp
    (hS.map_of_epi_of_preservesCokernel G inferInstance inferInstance) c hc

private theorem map_homologyπ_surjective [PreservesFiniteColimits G] :
    Function.Surjective (G.map (J.homologyπ j)).hom :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

end Cycles

/- For a point of the subset, local constancy means that a finite-dimensional space of sections
gives a basis of the stalks at the nearby points of the subset. -/
private theorem StalkSystem.isLocSys_iff {B : Type} [TopologicalSpace B] {H : StalkSystem k B}
    {S : Set B} {b₀ : B} (hb₀ : b₀ ∈ S) : H.IsLocSys S b₀ ↔
      ∃ E : Submodule k H.M, FiniteDimensional k E ∧ E ≤ H.Z b₀ ∧
        ∀ᶠ b in 𝓝[S] b₀, E ⊓ H.N b ≤ ⊥ ∧ H.Z b ≤ E ⊔ H.N b := by
  constructor
  · intro h
    obtain ⟨E, hE, hEZ, hsurj⟩ := h.coSurj
    obtain ⟨E', hE'⟩ := Submodule.exists_isCompl ((E ⊓ H.N b₀).comap E.subtype)
    refine ⟨E'.map E.subtype, inferInstance, (Submodule.map_subtype_le E E').trans hEZ, ?_⟩
    have h1 : ∀ᶠ b in 𝓝 b₀, E ⊓ H.N b₀ ≤ H.N b :=
      have : FiniteDimensional k ↥(E ⊓ H.N b₀) := Submodule.finiteDimensional_inf_left _ _
      eventually_le_of_open (H.open_N b₀) _ inf_le_right
    filter_upwards [h.coInj E hE hEZ, hsurj, mem_nhdsWithin_of_mem_nhds h1] with b hinj hsurj h1
    constructor
    · rintro _ ⟨⟨e, he, rfl⟩, hN⟩
      have h2 : e ∈ (E ⊓ H.N b₀).comap E.subtype ⊓ E' := ⟨⟨e.2, hinj ⟨e.2, hN⟩⟩, he⟩
      rw [hE'.inf_eq_bot, Submodule.mem_bot] at h2
      rw [h2, map_zero]
      exact zero_mem _
    · refine hsurj.trans (sup_le (fun e he ↦ ?_) le_sup_right)
      obtain ⟨a, ha, b', hb', hab⟩ := Submodule.mem_sup.mp
        (hE'.sup_eq_top.ge (Submodule.mem_top (x := (⟨e, he⟩ : E))))
      refine Submodule.mem_sup.mpr ⟨b', ⟨b', hb', rfl⟩, a, h1 ha, ?_⟩
      rw [add_comm]
      exact congrArg Subtype.val hab
  · rintro ⟨E, hE, hEZ, h⟩
    refine ⟨fun E₂ hE₂ hE₂Z ↦ ?_, E, hE, hEZ, h.mono fun b hb ↦ hb.2⟩
    have h₀ := h.self_of_nhdsWithin hb₀
    let R : Submodule k (H.M × H.M) :=
      { carrier := {p | p.2 ∈ E ∧ p.1 - p.2 ∈ H.N b₀}
        zero_mem' := ⟨zero_mem _, by simp⟩
        add_mem' := fun {p q} hp hq ↦ ⟨add_mem hp.1 hq.1, by
          have := add_mem hp.2 hq.2
          rwa [sub_add_sub_comm] at this⟩
        smul_mem' := fun c p hp ↦ ⟨Submodule.smul_mem _ c hp.1, by
          have := Submodule.smul_mem _ c hp.2
          rwa [smul_sub] at this⟩ }
    obtain ⟨ε, hε⟩ := exists_linearMap_of_rel R E₂ fun m hm ↦ by
      obtain ⟨e, he, n, hn, rfl⟩ := Submodule.mem_sup.mp (h₀.2 (hE₂Z hm))
      exact ⟨e, he, by simpa using hn⟩
    have h2 : ∀ᶠ b in 𝓝 b₀, LinearMap.range (E₂.subtype - ε) ≤ H.N b :=
      eventually_le_of_open (H.open_N b₀) _ (by rintro _ ⟨e, rfl⟩; exact (hε e).2)
    filter_upwards [h, mem_nhdsWithin_of_mem_nhds h2] with b hb h2 e he
    have h3 : ε ⟨e, he.1⟩ ∈ H.N b := by
      have := sub_mem he.2 (h2 ⟨⟨e, he.1⟩, rfl⟩)
      simpa using this
    have h4 : ε ⟨e, he.1⟩ = 0 := (Submodule.mem_bot k).mp (hb.1 ⟨(hε ⟨e, he.1⟩).1, h3⟩)
    have h5 := (hε ⟨e, he.1⟩).2
    change e - ε ⟨e, he.1⟩ ∈ _ at h5
    rwa [h4, sub_zero] at h5

variable {Z : TopCat.{0}} {J : CochainComplex (TopCat.Sheaf (ModuleCat.{0} k) Z) ℤ}

/- The stalk functor on sheaves of vector spaces. -/
private abbrev stalkF (k : Type) [Field k] {Z : TopCat.{0}} (z : Z) :
    TopCat.Sheaf (ModuleCat.{0} k) Z ⥤ ModuleCat.{0} k :=
  TopCat.Sheaf.forget (ModuleCat.{0} k) Z ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) z

/- The functor of sections over an open set on sheaves of vector spaces. -/
private abbrev sectionF (k : Type) [Field k] {Z : TopCat.{0}} (U : Opens Z) :
    TopCat.Sheaf (ModuleCat.{0} k) Z ⥤ ModuleCat.{0} k :=
  TopCat.Sheaf.forget (ModuleCat.{0} k) Z ⋙ (evaluation _ _).obj (op U)

private instance instPreservesZeroMorphismsSectionF (U : Opens Z) :
    (sectionF k U).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩

private instance instPreservesFiniteLimitsSectionF (U : Opens Z) :
    PreservesFiniteLimits (sectionF k U) :=
  have : PreservesFiniteLimits (TopCat.Sheaf.forget (ModuleCat.{0} k) Z) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf (Opens.grothendieckTopology Z) _))
  have : PreservesFiniteLimits ((evaluation (Opens Z)ᵒᵖ (ModuleCat.{0} k)).obj (op U)) :=
    ⟨fun _ _ _ ↦ evaluation_preservesLimitsOfShape _⟩
  comp_preservesFiniteLimits _ _

private theorem stalkMapₗ_comp {F G H : TopCat.Sheaf (ModuleCat.{0} k) Z} (φ : F ⟶ G)
    (ψ : G ⟶ H) (z : Z) (x : stalkAt F z) :
    stalkMapₗ (φ ≫ ψ) z x = stalkMapₗ ψ z (stalkMapₗ φ z x) :=
  congrArg (fun φ ↦ φ.hom x) ((stalkF k z).map_comp φ ψ)

private theorem stalkMapₗ_zero (F G : TopCat.Sheaf (ModuleCat.{0} k) Z) (z : Z) (x : stalkAt F z) :
    stalkMapₗ (0 : F ⟶ G) z x = 0 :=
  congrArg (fun φ : stalkAt F z ⟶ stalkAt G z ↦ φ.hom x) ((stalkF k z).map_zero F G)

/- Near the point `t`, the sheaf `F` has a finite-dimensional space of sections which is a basis
of its stalks along the map `i`. -/
private def FrameAt {T : Type} [TopologicalSpace T] (F : TopCat.Sheaf (ModuleCat.{0} k) Z)
    (i : T → Z) (t : T) : Prop :=
  ∃ (U : Opens Z) (V : ModuleCat.{0} k) (_ : FiniteDimensional k V)
    (e : V →ₗ[k] F.obj.obj (op U)), ∀ᶠ u in 𝓝 t, ∃ h : i u ∈ U,
      Function.Bijective (germₗ F (i u) h ∘ₗ e)

namespace SoftComplex.Represents

variable {Γ : SoftComplex k Z} (h : Γ.Represents J)

/- The section `s` defines the element `u` of the stalk of the cohomology sheaf. -/
private def IsClass {j : ℤ} (z : Z) (s : Γ.X j) (u : stalkAt (J.homology j) z) : Prop :=
  ∃ c : stalkAt (J.cycles j) z,
    stalkMapₗ (J.iCycles j) z c = germₗ (J.X j) z (Opens.mem_top z) (h.sec j s) ∧
      stalkMapₗ (J.homologyπ j) z c = u

variable {h} {j : ℤ} {z : Z} {s s' : Γ.X j} {u u' : stalkAt (J.homology j) z}

private theorem IsClass.add (hs : h.IsClass z s u) (hs' : h.IsClass z s' u') :
    h.IsClass z (s + s') (u + u') := by
  obtain ⟨c, h₁, h₂⟩ := hs
  obtain ⟨c', h₁', h₂'⟩ := hs'
  exact ⟨c + c', by rw [map_add, map_add, map_add, h₁, h₁'], by rw [map_add, h₂, h₂']⟩

private theorem IsClass.smul (a : k) (hs : h.IsClass z s u) : h.IsClass z (a • s) (a • u) := by
  obtain ⟨c, h₁, h₂⟩ := hs
  exact ⟨a • c, by rw [map_smul, map_smul, map_smul, h₁], by rw [map_smul, h₂]⟩

private theorem IsClass.sub (hs : h.IsClass z s u) (hs' : h.IsClass z s' u') :
    h.IsClass z (s - s') (u - u') := by
  have := hs.add (hs'.smul (-1))
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this

private theorem isClass_zero : h.IsClass z (0 : Γ.X j) 0 :=
  ⟨0, by rw [map_zero, map_zero, map_zero], map_zero _⟩

variable [T2Space Z]

private theorem mem_Z_iff : s ∈ (Γ.stalks.sys j).Z z ↔
    stalkMapₗ (J.d j (j + 1)) z (germₗ (J.X j) z (Opens.mem_top z) (h.sec j s)) = 0 := by
  change Γ.d j (j + 1) s ∈ Γ.van (j + 1) {z} ↔ _
  rw [h.mem_van_singleton, h.sec_d, germₗ_mapₗ]

private theorem mem_N_iff [LocallyCompactSpace Z] [∀ j, (J.X j).IsFlasque] :
    s ∈ (Γ.stalks.sys j).N z ↔ ∃ t : stalkAt (J.X (j - 1)) z, stalkMapₗ (J.d (j - 1) j) z t =
      germₗ (J.X j) z (Opens.mem_top z) (h.sec j s) := by
  rw [Γ.stalks.mem_N (sub_add_cancel j 1)]
  have key (t : Γ.X (j - 1)) : s - Γ.d (j - 1) j t ∈ Γ.van j {z} ↔ stalkMapₗ (J.d (j - 1) j) z
      (germₗ (J.X (j - 1)) z (Opens.mem_top z) (h.sec (j - 1) t)) =
      germₗ (J.X j) z (Opens.mem_top z) (h.sec j s) := by
    rw [h.mem_van_singleton, map_sub, map_sub, h.sec_d, germₗ_mapₗ, sub_eq_zero]
    exact eq_comm
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, (key t).mp ht⟩
  · rintro ⟨t, ht⟩
    obtain ⟨t, rfl⟩ := h.exists_germ t
    exact ⟨t, (key t).mpr ht⟩

private theorem IsClass.mem_Z (hs : h.IsClass z s u) : s ∈ (Γ.stalks.sys j).Z z := by
  obtain ⟨c, h₁, -⟩ := hs
  rw [h.mem_Z_iff, ← h₁, ← stalkMapₗ_comp, J.iCycles_d, stalkMapₗ_zero]

variable (h) in
private theorem exists_isClass (hs : s ∈ (Γ.stalks.sys j).Z z) : ∃ u, h.IsClass z s u := by
  obtain ⟨c, hc⟩ := exists_cycle (stalkF k z) J j
    (germₗ (J.X j) z (Opens.mem_top z) (h.sec j s)) (h.mem_Z_iff.mp hs)
  exact ⟨_, c, hc, rfl⟩

variable [LocallyCompactSpace Z] [∀ j, (J.X j).IsFlasque]

private theorem IsClass.eq_zero_iff (hs : h.IsClass z s u) : u = 0 ↔ s ∈ (Γ.stalks.sys j).N z := by
  obtain ⟨c, h₁, rfl⟩ := hs
  rw [h.mem_N_iff]
  constructor
  · intro h0
    obtain ⟨t, rfl⟩ : ∃ t : stalkAt (J.X (j - 1)) z, stalkMapₗ (J.toCycles (j - 1) j) z t = c :=
      exists_boundary (stalkF k z) J j c h0
    exact ⟨t, by rw [← h₁, ← stalkMapₗ_comp, J.toCycles_i]⟩
  · rintro ⟨t, ht⟩
    have h2 : c = stalkMapₗ (J.toCycles (j - 1) j) z t := by
      refine map_iCycles_injective (stalkF k z) J j (h₁.trans (ht.symm.trans ?_))
      change _ = stalkMapₗ (J.iCycles j) z (stalkMapₗ (J.toCycles (j - 1) j) z t)
      rw [← stalkMapₗ_comp, J.toCycles_i]
    rw [h2, ← stalkMapₗ_comp, J.toCycles_comp_homologyπ, stalkMapₗ_zero]

private theorem IsClass.unique (hs : h.IsClass z s u) (hs' : h.IsClass z s u') : u = u' := by
  have := hs.sub hs'
  rw [sub_self] at this
  exact sub_eq_zero.mp (this.eq_zero_iff.mpr (zero_mem _))

variable (h) in
private theorem isClass_zero_of_mem_N (hs : s ∈ (Γ.stalks.sys j).N z) : h.IsClass z s 0 := by
  obtain ⟨u, hu⟩ := h.exists_isClass ((Γ.stalks.sys j).le z hs)
  obtain rfl := hu.eq_zero_iff.mpr hs
  exact hu

variable (h) in
private theorem exists_isClass_of_stalk (u : stalkAt (J.homology j) z) :
    ∃ s : Γ.X j, h.IsClass z s u := by
  obtain ⟨c, rfl⟩ := map_homologyπ_surjective (stalkF k z) J j u
  obtain ⟨s, hs⟩ := h.exists_germ (stalkMapₗ (J.iCycles j) z c)
  exact ⟨s, c, hs.symm, rfl⟩

omit [LocallyCompactSpace Z] [∀ j, (J.X j).IsFlasque] in
variable (h) in
/- Sections which are closed over an open set define sections of the cohomology sheaf. -/
private theorem exists_classMap (U : Opens Z) (E : Submodule k (Γ.X j))
    (hE : ∀ z ∈ U, E ≤ (Γ.stalks.sys j).Z z) :
    ∃ c : E →ₗ[k] (J.homology j).obj.obj (op U), ∀ z (hz : z ∈ U) (e : E),
      h.IsClass z e.1 (germₗ (J.homology j) z hz (c e)) := by
  let f : (J.cycles j).obj.obj (op U) →ₗ[k] (J.X j).obj.obj (op U) := mapₗ (J.iCycles j) U
  let g : E →ₗ[k] (J.X j).obj.obj (op U) := resₗ (J.X j) le_top ∘ₗ h.sec j ∘ₗ E.subtype
  have hf : Function.Injective f := map_iCycles_injective (sectionF k U) J j
  have hg (e : E) : g e ∈ LinearMap.range f := by
    refine exists_cycle (sectionF k U) J j (g e) ?_
    change mapₗ (J.d j (j + 1)) U (g e) = 0
    refine section_ext fun z hz ↦ ?_
    rw [map_zero, germₗ_mapₗ]
    change stalkMapₗ _ z (germₗ _ z hz (resₗ _ le_top (h.sec j e.1))) = 0
    rw [germₗ_resₗ]
    exact h.mem_Z_iff.mp (hE z hz e.2)
  let c : E →ₗ[k] (J.cycles j).obj.obj (op U) :=
    (LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ g.codRestrict _ hg
  have hc (e : E) : f (c e) = g e := by
    have := LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective f hf) ⟨g e, hg e⟩
    exact congrArg Subtype.val this
  refine ⟨mapₗ (J.homologyπ j) U ∘ₗ c, fun z hz e ↦ ⟨germₗ _ z hz (c e), ?_, ?_⟩⟩
  · rw [← germₗ_mapₗ]
    change germₗ _ z hz (f (c e)) = _
    rw [hc]
    exact germₗ_resₗ le_top z hz _
  · exact (germₗ_mapₗ (J.homologyπ j) z hz (c e)).symm

/- To represent a section of the cohomology sheaf is an open condition on the point. -/
private theorem IsClass.eventually {U : Opens Z} (hz : z ∈ U) (σ : (J.homology j).obj.obj (op U))
    (hs : h.IsClass z s (germₗ _ z hz σ)) :
    ∀ᶠ z' in 𝓝 z, ∀ hz' : z' ∈ U, h.IsClass z' s (germₗ _ z' hz' σ) := by
  obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.mp ((Γ.stalks.sys j).open_Z z s hs.mem_Z)
  obtain ⟨c, hc⟩ := h.exists_classMap ⟨O, hOo⟩ (k ∙ s) fun z' hz' ↦
    (Submodule.span_singleton_le_iff_mem _ _).mpr (hO z' hz')
  let s₀ : (k ∙ s : Submodule k (Γ.X j)) := ⟨s, Submodule.mem_span_singleton_self s⟩
  filter_upwards [eventually_germₗ_eq hzO hz (c s₀) σ ((hc z hzO s₀).unique hs),
    hOo.mem_nhds hzO] with z' h1 h2 hz'
  rw [← h1 h2 hz']
  exact hc z' h2 s₀

/- The stalk cohomology of a soft complex representing a complex of flasque sheaves is finite
dimensional and locally constant along an embedded subspace near `i t` exactly when the cohomology
sheaves have frames along it at `t`. -/
private theorem locConst_iff (h : Γ.Represents J) {T : Type} [TopologicalSpace T] {i : T → Z}
    (hi : IsEmbedding i) (t : T) :
    Γ.LocConst (range i) (i t) ↔ ∀ j, FrameAt (J.homology j) i t := by
  refine forall_congr' fun j ↦ ?_
  rw [StalkSystem.isLocSys_iff (mem_range_self t), ← hi.isInducing.map_nhds_eq]
  constructor
  · rintro ⟨E, hE, hEZ, hev⟩
    have h1 : ∀ᶠ z in 𝓝 (i t), E ≤ (Γ.stalks.sys j).Z z :=
      eventually_le_of_open ((Γ.stalks.sys j).open_Z (i t)) E hEZ
    obtain ⟨O, hO, hOo, htO⟩ := eventually_nhds_iff.mp h1
    obtain ⟨c, hc⟩ := h.exists_classMap ⟨O, hOo⟩ E hO
    refine ⟨⟨O, hOo⟩, .of k E, hE, c, ?_⟩
    filter_upwards [hev, hi.continuous.continuousAt.eventually (hOo.mem_nhds htO)] with u hu huO
    refine ⟨huO, (injective_iff_map_eq_zero _).mpr fun e he ↦ ?_, fun v ↦ ?_⟩
    · exact Subtype.ext ((Submodule.mem_bot k).mp (hu.1 ⟨e.2, (hc _ huO e).eq_zero_iff.mp he⟩))
    · obtain ⟨s, hs⟩ := h.exists_isClass_of_stalk v
      obtain ⟨e, he, n, hn, rfl⟩ := Submodule.mem_sup.mp (hu.2 hs.mem_Z)
      refine ⟨⟨e, he⟩, ?_⟩
      have h2 := (hc _ huO ⟨e, he⟩).add (h.isClass_zero_of_mem_N hn)
      rw [add_zero] at h2
      exact h2.unique hs
  · rintro ⟨U, V, hV, e, hev⟩
    obtain ⟨htU, -⟩ := hev.self_of_nhds
    let R : Submodule k (V × Γ.X j) :=
      { carrier := {p | h.IsClass (i t) p.2 (germₗ _ (i t) htU (e p.1))}
        zero_mem' := by
          change h.IsClass (i t) (0 : Γ.X j) (germₗ _ (i t) htU (e 0))
          rw [map_zero, map_zero]
          exact isClass_zero
        add_mem' := fun {p q} hp hq ↦ by
          change h.IsClass (i t) (p.2 + q.2) (germₗ _ (i t) htU (e (p.1 + q.1)))
          rw [map_add, map_add]
          exact IsClass.add hp hq
        smul_mem' := fun a p hp ↦ by
          change h.IsClass (i t) (a • p.2) (germₗ _ (i t) htU (e (a • p.1)))
          rw [map_smul, map_smul]
          exact IsClass.smul a hp }
    obtain ⟨ε', hε'⟩ := exists_linearMap_of_rel R ⊤ fun v _ ↦
      h.exists_isClass_of_stalk (germₗ _ (i t) htU (e v))
    let ε : V →ₗ[k] Γ.X j := ε' ∘ₗ Submodule.topEquiv.symm.toLinearMap
    have hε (v : V) : h.IsClass (i t) (ε v) (germₗ _ (i t) htU (e v)) := hε' ⟨v, trivial⟩
    let P (z : Z) : Submodule k V :=
      { carrier := {v | ∀ hz : z ∈ U, h.IsClass z (ε v) (germₗ _ z hz (e v))}
        zero_mem' := fun hz ↦ by
          rw [map_zero, map_zero, map_zero]
          exact isClass_zero
        add_mem' := fun {p q} hp hq hz ↦ by
          rw [map_add, map_add, map_add]
          exact IsClass.add (hp hz) (hq hz)
        smul_mem' := fun a p hp hz ↦ by
          rw [map_smul, map_smul, map_smul]
          exact IsClass.smul a (hp hz) }
    have hP : ∀ᶠ z in 𝓝 (i t), ⊤ ≤ P z :=
      eventually_le_of_open (W := P) (fun v _ ↦ (hε v).eventually htU (e v)) ⊤ fun v _ _ ↦ hε v
    refine ⟨LinearMap.range ε, inferInstance, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact (hε v).mem_Z
    have hP' : ∀ᶠ u in 𝓝 t, ⊤ ≤ P (i u) := hi.continuous.continuousAt.eventually hP
    rw [eventually_map]
    filter_upwards [hev, hP'] with u ⟨huU, hu⟩ huP
    have hcl (v : V) : h.IsClass (i u) (ε v) (germₗ _ (i u) huU (e v)) := huP trivial huU
    constructor
    · rintro _ ⟨⟨v, rfl⟩, hv⟩
      have h0 : v = 0 := hu.1 (((hcl v).eq_zero_iff.mpr hv).trans (map_zero _).symm)
      rw [h0, map_zero]
      exact zero_mem _
    · intro s hs
      obtain ⟨w, hw⟩ := h.exists_isClass hs
      obtain ⟨v, rfl⟩ := hu.2 w
      refine Submodule.mem_sup.mpr ⟨ε v, ⟨v, rfl⟩, s - ε v, ?_, by abel⟩
      exact (hw.sub (hcl v)).eq_zero_iff.mp (sub_self _)

/- The stalk cohomology of the soft complex vanishes in degrees greater than `c` exactly when the
stalks of the cohomology sheaves do. -/
private theorem vanishAt_iff (h : Γ.Represents J) (c : ℤ) (z : Z) :
    Γ.stalks.VanishAt c z ↔ ∀ j, c < j → Subsingleton (stalkAt (J.homology j) z) := by
  refine forall_congr' fun j ↦ forall_congr' fun _ ↦ ⟨fun hZ ↦ ?_, fun hs s hsZ ↦ ?_⟩
  · refine subsingleton_of_forall_eq 0 fun u ↦ ?_
    obtain ⟨s, hs⟩ := h.exists_isClass_of_stalk u
    exact hs.eq_zero_iff.mpr (hZ hs.mem_Z)
  · obtain ⟨u, hu⟩ := h.exists_isClass hsZ
    exact hu.eq_zero_iff.mp (Subsingleton.elim _ _)

end SoftComplex.Represents

end Homology

section LocalSystems

variable {T Z : TopCat.{0}} (i : T ⟶ Z)

section InverseImage

variable {F : CoefficientSheaf k Z} {G : CoefficientSheaf k T}
  (η : F ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} k) i).obj G)

/- The map `F_{i t} ⟶ G_t` induced by a morphism `η : F ⟶ i_* G`: the map of `η` on stalks at `i t`,
followed by the canonical map `(i_* G)_{i t} ⟶ G_t`. -/
private def toStalk (t : T) : stalkAt F (i t) →ₗ[k] stalkAt G t :=
  (TopCat.Presheaf.stalkPushforward (ModuleCat.{0} k) i G.obj t).hom ∘ₗ stalkMapₗ η (i t)

/- A section over an open set, as a section of the inverse image. -/
private def pullSection (U : Opens Z) :
    F.obj.obj (op U) →ₗ[k] G.obj.obj (op ((Opens.map i).obj U)) :=
  mapₗ η U

private theorem toStalk_germₗ {U : Opens Z} (t : T) (h : i t ∈ U) (s : F.obj.obj (op U)) :
    toStalk i η t (germₗ F (i t) h s) =
      germₗ G (U := (Opens.map i).obj U) t h (pullSection i η U s) := by
  change (TopCat.Presheaf.stalkPushforward (ModuleCat.{0} k) i G.obj t).hom
    (stalkMapₗ η (i t) (germₗ F (i t) h s)) = _
  rw [← germₗ_mapₗ]
  exact congrArg (fun φ ↦ φ.hom (mapₗ η U s))
    (TopCat.Presheaf.stalkPushforward_germ (ModuleCat.{0} k) i G.obj U t h)

/- The morphism `η : F ⟶ i_* G` identifies `G` with the inverse image of `F`: the induced map
`F_{i t} ⟶ G_t` is bijective for every `t`. -/
private def IsInverseImage : Prop := ∀ t, Function.Bijective (toStalk i η t)

variable {i η}

/- Frames of an inverse image can be taken among the sections of the original sheaf. -/
private theorem IsInverseImage.frameAt_iff (hη : IsInverseImage i η) (t : T) :
    FrameAt G id t ↔ FrameAt F i t := by
  constructor
  · rintro ⟨U, V, hV, e, hev⟩
    obtain ⟨htU, -⟩ := hev.self_of_nhds
    let b := Module.finBasis k V
    have h1 (a) : ∃ (W : Opens Z) (hW : i t ∈ W) (s : F.obj.obj (op W)),
        toStalk i η t (germₗ F (i t) hW s) = germₗ G t htU (e (b a)) := by
      obtain ⟨x, hx⟩ := (hη t).2 (germₗ G t htU (e (b a)))
      obtain ⟨W, hW, s, rfl⟩ := exists_germₗ x
      exact ⟨W, hW, s, hx⟩
    choose W hW s hs using h1
    have h2 : ∀ᶠ z in 𝓝 (i t), ∀ a, z ∈ W a :=
      eventually_all.mpr fun a ↦ (W a).isOpen.mem_nhds (hW a)
    obtain ⟨O, hO, hOo, htO⟩ := eventually_nhds_iff.mp h2
    let O : Opens Z := ⟨O, hOo⟩
    have hOW (a) : O ≤ W a := fun z hz ↦ hO z hz a
    let e' : V →ₗ[k] F.obj.obj (op O) := b.constr k fun a ↦ resₗ F (hOW a) (s a)
    have he' (a) : germₗ G (U := (Opens.map i).obj O) t htO (pullSection i η O (e' (b a))) =
        germₗ G t htU (e (b a)) := by
      refine (toStalk_germₗ i η t htO (e' (b a))).symm.trans ?_
      rw [b.constr_basis, germₗ_resₗ]
      exact hs a
    have h3 : ∀ᶠ u in 𝓝 t, ∀ a, ∀ (h₁ : i u ∈ O) (h₂ : u ∈ U),
        germₗ G (U := (Opens.map i).obj O) u h₁ (pullSection i η O (e' (b a))) =
          germₗ G u h₂ (e (b a)) :=
      eventually_all.mpr fun a ↦ eventually_germₗ_eq (U := (Opens.map i).obj O) htO htU _ _ (he' a)
    refine ⟨O, V, hV, e', ?_⟩
    filter_upwards [hev, h3, i.hom.continuous.continuousAt.eventually (hOo.mem_nhds htO)]
      with u ⟨huU, hu⟩ h3 huO
    refine ⟨huO, ?_⟩
    have h4 : toStalk i η u ∘ₗ germₗ F (i u) huO ∘ₗ e' = germₗ G u huU ∘ₗ e := by
      refine b.ext fun a ↦ ?_
      change toStalk i η u (germₗ F (i u) huO (e' (b a))) = _
      rw [toStalk_germₗ]
      exact h3 a huO huU
    refine (Function.Bijective.of_comp_iff' (hη u) _).mp ?_
    change Function.Bijective (toStalk i η u ∘ₗ germₗ F (i u) huO ∘ₗ e')
    rw [h4]
    exact hu
  · rintro ⟨U, V, hV, e, hev⟩
    refine ⟨(Opens.map i).obj U, V, hV, pullSection i η U ∘ₗ e, hev.mono fun u ⟨huU, hu⟩ ↦
      ⟨huU, ?_⟩⟩
    have h4 : germₗ G (U := (Opens.map i).obj U) u huU ∘ₗ pullSection i η U ∘ₗ e =
        toStalk i η u ∘ₗ germₗ F (i u) huU ∘ₗ e :=
      LinearMap.ext fun v ↦ (toStalk_germₗ i η u huU (e v)).symm
    change Function.Bijective (germₗ G (U := (Opens.map i).obj U) u huU ∘ₗ pullSection i η U ∘ₗ e)
    rw [h4]
    exact (hη u).comp hu

private theorem toStalk_comp {G' : CoefficientSheaf k T} (e : G ⟶ G') (t : T) :
    toStalk i (η ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} k) i).map e) t =
      stalkMapₗ e t ∘ₗ toStalk i η t := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨U, hU, s, rfl⟩ := exists_germₗ x
  rw [LinearMap.comp_apply, toStalk_germₗ, toStalk_germₗ]
  exact germₗ_mapₗ e (U := (Opens.map i).obj U) t hU (pullSection i η U s)

/- If `η` is the unit of the inverse image of presheaves followed by the direct image of a morphism
bijective on stalks, then the induced maps `F_{i t} ⟶ G_t` are bijective. -/
private theorem isInverseImage_of_presheaf
    (a : (TopCat.Presheaf.pullback (ModuleCat.{0} k) i).obj F.obj ⟶ G.obj)
    (ha : ∀ t, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) t).map a))
    (h : η.hom = (TopCat.Presheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i).unit.app
      F.obj ≫ (TopCat.Presheaf.pushforward (ModuleCat.{0} k) i).map a) : IsInverseImage i η := by
  intro t
  let θ := TopCat.Presheaf.stalkPullbackIso (ModuleCat.{0} k) i F.obj t
  let α := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) t).map a
  have h2 : ⇑(toStalk i η t) = α.hom ∘ θ.hom.hom := by
    funext x
    obtain ⟨U, hU, s, rfl⟩ := exists_germₗ x
    rw [toStalk_germₗ]
    have h3 := congrArg (fun φ ↦ φ.hom s)
      (TopCat.Presheaf.germ_stalkPullbackHom (ModuleCat.{0} k) i F.obj t U hU)
    refine Eq.trans ?_ (congrArg α.hom h3).symm
    refine Eq.trans ?_ (TopCat.Presheaf.stalkFunctor_map_germ_apply ((Opens.map i).obj U) t hU a
      _).symm
    refine congrArg (germₗ G (U := (Opens.map i).obj U) t hU) ?_
    change (η.hom.app (op U)).hom s = _
    rw [h]
    rfl
  rw [h2]
  have := ha t
  exact (ConcreteCategory.bijective_of_isIso α).comp (ConcreteCategory.bijective_of_isIso θ.hom)

variable (i F)

/- For the unit `F ⟶ i_* i⁻¹ F` of the adjunction between inverse and direct images, the composite
`F_{i t} ⟶ (i_* i⁻¹ F)_{i t} ⟶ (i⁻¹ F)_t` is bijective for every `t`. -/
private theorem isInverseImage_unit : IsInverseImage i
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i).unit.app F) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i
  let adj' := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map i)
    (ModuleCat.{0} k) (Opens.grothendieckTopology Z) (Opens.grothendieckTopology T)
  let G := (TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj F
  let G' : CoefficientSheaf k T := (Functor.sheafPullbackConstruction.sheafPullback (Opens.map i)
    (ModuleCat.{0} k) (Opens.grothendieckTopology Z) (Opens.grothendieckTopology T)).obj F
  let η : F ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} k) i).obj G := adj.unit.app F
  let η' : F ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} k) i).obj G' := adj'.unit.app F
  let e : G ⟶ G' := (adj.leftAdjointUniq adj').hom.app F
  have he (t : T) : Function.Bijective (stalkMapₗ e t) :=
    ConcreteCategory.bijective_of_isIso ((stalkF k t).map e)
  have h3 : IsInverseImage i η' := by
    refine isInverseImage_of_presheaf (toSheafify (Opens.grothendieckTopology T) _)
      (fun t ↦ TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso t (ModuleCat.{0} k) _) ?_
    let L := Functor.sheafPullbackConstruction.sheafPullback (Opens.map i)
      (ModuleCat.{0} k) (Opens.grothendieckTopology Z) (Opens.grothendieckTopology T)
    let c := ((Opens.map i).op.lanAdjunction (ModuleCat.{0} k)).comp
      (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat.{0} k))
    have h1 := Adjunction.map_restrictFullyFaithful_unit_app (L := L)
      (R := TopCat.Sheaf.pushforward (ModuleCat.{0} k) i) c
      (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} k))
      (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _) F
    have h2 : c.unit.app F.obj = (TopCat.Presheaf.pullbackPushforwardAdjunction
        (ModuleCat.{0} k) i).unit.app F.obj ≫ (TopCat.Presheaf.pushforward (ModuleCat.{0} k) i).map
          (toSheafify (Opens.grothendieckTopology T) _) := Adjunction.comp_unit_app _ _ _
    refine (h1.trans (Eq.trans ?_ (Category.comp_id (c.unit.app F.obj)))).trans h2
    exact congrArg (c.unit.app F.obj ≫ ·) ((Category.comp_id _).trans rfl)
  intro t
  have h4 : toStalk i η' t = stalkMapₗ e t ∘ₗ toStalk i η t := by
    rw [← toStalk_comp]
    exact congrArg (fun η ↦ toStalk i η t) (adj.unit_leftAdjointUniq_hom_app adj' F).symm
  have h5 := h3 t
  rw [h4] at h5
  exact (Function.Bijective.of_comp_iff' (he t) _).mp h5

end InverseImage

section Constant

variable (k) (T) in
/- The constant sheaf on a space. -/
private abbrev constSheaf (V : ModuleCat.{0} k) : CoefficientSheaf k T :=
  (constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{0} k)).obj V

variable (T) in
/- The constant sections of a constant sheaf. -/
private def constSections (V : ModuleCat.{0} k) : V →ₗ[k] (constSheaf k T V).obj.obj (op ⊤) :=
  ((toSheafify (Opens.grothendieckTopology T) ((Functor.const (Opens T)ᵒᵖ).obj V)).app (op ⊤)).hom

/- The constant sections are a basis of the stalks of a constant sheaf. -/
private theorem bijective_germₗ_constSections (V : ModuleCat.{0} k) (t : T) :
    Function.Bijective (germₗ (constSheaf k T V) t (Opens.mem_top t) ∘ₗ constSections T V) := by
  let P : TopCat.Presheaf (ModuleCat.{0} k) T := (Functor.const (Opens T)ᵒᵖ).obj V
  let α := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) t).map
    (toSheafify (Opens.grothendieckTopology T) P)
  have : IsIso α := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso t (ModuleCat.{0} k) P
  have h1 : Function.Bijective (TopCat.Presheaf.germ P ⊤ t (Opens.mem_top t)).hom := by
    constructor
    · intro v w h
      obtain ⟨W, hW, a, b, e⟩ := TopCat.Presheaf.germ_eq P t (Opens.mem_top t) (Opens.mem_top t)
        v w h
      exact e
    · intro x
      obtain ⟨U, hU, v, rfl⟩ := TopCat.Presheaf.exists_germ_eq P x
      exact ⟨v, (TopCat.Presheaf.germ_res_apply P (homOfLE le_top) t hU v).symm⟩
  have h2 : ⇑(germₗ (constSheaf k T V) t (Opens.mem_top t) ∘ₗ constSections T V) =
      α.hom ∘ (TopCat.Presheaf.germ P ⊤ t (Opens.mem_top t)).hom := by
    funext v
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (F := P) ⊤ t (Opens.mem_top t)
      (toSheafify (Opens.grothendieckTopology T) P) v).symm
  rw [h2]
  exact (ConcreteCategory.bijective_of_isIso α).comp h1

/- A sheaf is isomorphic to the constant sheaf of `V` when it has a frame over the whole space
indexed by `V`. -/
private theorem nonempty_iso_constSheaf_iff (G : CoefficientSheaf k T) (V : ModuleCat.{0} k) :
    Nonempty (G ≅ constSheaf k T V) ↔ ∃ e : V →ₗ[k] G.obj.obj (op ⊤),
      ∀ t, Function.Bijective (germₗ G t (Opens.mem_top t) ∘ₗ e) := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨mapₗ φ.inv ⊤ ∘ₗ constSections T V, fun t ↦ ?_⟩
    have h1 : Function.Bijective (stalkMapₗ φ.inv t) :=
      ConcreteCategory.bijective_of_isIso ((stalkF k t).map φ.inv)
    have h2 : germₗ G t (Opens.mem_top t) ∘ₗ mapₗ φ.inv ⊤ ∘ₗ constSections T V =
        stalkMapₗ φ.inv t ∘ₗ germₗ (constSheaf k T V) t (Opens.mem_top t) ∘ₗ constSections T V :=
      LinearMap.ext fun v ↦ germₗ_mapₗ φ.inv t (Opens.mem_top t) _
    rw [h2]
    exact h1.comp (bijective_germₗ_constSections V t)
  · rintro ⟨e, he⟩
    let adj := constantSheafAdj (Opens.grothendieckTopology T) (ModuleCat.{0} k)
      (isTerminalTop (α := Opens T))
    let φ : constSheaf k T V ⟶ G := (adj.homEquiv V G).symm (ModuleCat.ofHom e)
    have h1 : mapₗ φ ⊤ ∘ₗ constSections T V = e := by
      have h2 : adj.homEquiv V G φ = ModuleCat.ofHom e := Equiv.apply_symm_apply _ _
      rw [adj.homEquiv_unit] at h2
      have h3 : adj.unit.app V = ModuleCat.ofHom (constSections T V) :=
        (Adjunction.comp_unit_app _ _ V).trans (Category.id_comp _)
      rw [h3] at h2
      exact congrArg (fun φ ↦ φ.hom) h2
    have h2 (t : T) : Function.Bijective (stalkMapₗ φ t) := by
      have h3 : stalkMapₗ φ t ∘ₗ germₗ (constSheaf k T V) t (Opens.mem_top t) ∘ₗ constSections T V =
          germₗ G t (Opens.mem_top t) ∘ₗ e := by
        rw [← h1]
        exact LinearMap.ext fun v ↦ (germₗ_mapₗ φ t (Opens.mem_top t) _).symm
      have h4 := he t
      rw [← h3] at h4
      exact (Function.Bijective.of_comp_iff _ (bijective_germₗ_constSections V t)).mp h4
    have h3 : IsIso φ := by
      have h4 (t : T) : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) t).map φ.hom) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr (h2 t)
      exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso φ
    exact ⟨(asIso φ).symm⟩

end Constant

/- A sheaf is a finite-rank local system exactly when, near every point, it has a
finite-dimensional space of sections which is a basis of the stalks. -/
private theorem isFiniteRankLocalSystem_iff_frameAt (G : CoefficientSheaf k T) :
    IsFiniteRankLocalSystem k T G ↔ ∀ t, FrameAt G id t := by
  refine forall_congr' fun t ↦ ⟨?_, ?_⟩
  · rintro ⟨U, htU, V, hV, hφ⟩
    obtain ⟨e, he⟩ := (nonempty_iso_constSheaf_iff _ V).mp hφ
    have h1 : FrameAt ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (openInclusion T U)).obj G) id
        (⟨t, htU⟩ : U) :=
      ⟨⊤, V, hV, e, Eventually.of_forall fun u ↦ ⟨Opens.mem_top u, he u⟩⟩
    obtain ⟨O, W, hW, e', h2⟩ := ((isInverseImage_unit (openInclusion T U) G).frameAt_iff _).mp h1
    refine ⟨O, W, hW, e', ?_⟩
    have h3 := U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨t, htU⟩
    rw [← h3, eventually_map]
    exact h2
  · rintro ⟨U, V, hV, e, hev⟩
    obtain ⟨O, hO, hOo, htO⟩ := eventually_nhds_iff.mp hev
    let O : Opens T := ⟨O, hOo⟩
    refine ⟨O, htO, V, hV, (nonempty_iso_constSheaf_iff _ V).mpr ?_⟩
    let j := openInclusion T O
    let η := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) j).unit.app G
    have hle : (⊤ : Opens O) ≤ (Opens.map j).obj U := fun u _ ↦ (hO u.1 u.2).1
    refine ⟨resₗ _ hle ∘ₗ pullSection j η U ∘ₗ e, fun u ↦ ?_⟩
    obtain ⟨huU, hu⟩ := hO u.1 u.2
    have h1 : germₗ ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).obj G) u (Opens.mem_top u) ∘ₗ
        resₗ _ hle ∘ₗ pullSection j η U ∘ₗ e = toStalk j η u ∘ₗ germₗ G (j u) huU ∘ₗ e := by
      refine LinearMap.ext fun v ↦ ?_
      exact (germₗ_resₗ hle u (Opens.mem_top u) _).trans (toStalk_germₗ j η u huU (e v)).symm
    rw [h1]
    exact (isInverseImage_unit j G u).comp hu

/- The inverse image of a sheaf is a finite-rank local system exactly when the sheaf has frames
along the map. -/
private theorem isFiniteRankLocalSystem_pullback_iff (F : CoefficientSheaf k Z) :
    IsFiniteRankLocalSystem k T ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj F) ↔
      ∀ t, FrameAt F i t :=
  (isFiniteRankLocalSystem_iff_frameAt _).trans
    (forall_congr' fun t ↦ (isInverseImage_unit i F).frameAt_iff t)

end LocalSystems

section Interface

variable {T Z W : TopCat.{0}} (J : CochainComplex (CoefficientSheaf k Z) ℤ)
  [∀ j, (J.X j).IsFlasque]

private theorem locConst_iff_isFiniteRankLocalSystem [T2Space Z] [LocallyCompactSpace Z]
    {J : CochainComplex (CoefficientSheaf k Z) ℤ} [∀ j, (J.X j).IsFlasque] {Γ : SoftComplex k Z}
    (h : Γ.Represents J) (i : T ⟶ Z) (hi : IsEmbedding i) :
    (∀ t, Γ.LocConst (range i) (i t)) ↔ ∀ j, IsFiniteRankLocalSystem k T
      ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj (J.homology j)) :=
  ((forall_congr' fun t ↦ h.locConst_iff hi t).trans forall_comm).trans
    (forall_congr' fun j ↦ (isFiniteRankLocalSystem_pullback_iff i (J.homology j)).symm)

/-- For a complex `J` of flasque sheaves on a locally compact Hausdorff space, the stalk cohomology
of `ofFlasque J` is finite dimensional and locally constant along an embedded subspace exactly when
the cohomology sheaves of `J` restrict to finite-rank local systems on it. -/
public theorem locConst_ofFlasque_iff [T2Space Z] [LocallyCompactSpace Z] (i : T ⟶ Z)
    (hi : IsEmbedding i) :
    (∀ t, (ofFlasque J).LocConst (range i) (i t)) ↔ ∀ j, IsFiniteRankLocalSystem k T
      ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj (J.homology j)) :=
  locConst_iff_isFiniteRankLocalSystem (represents_ofFlasque J) i hi

/-- On a locally compact Hausdorff space, the stalk cohomology of the compactly supported sections
vanishes in degrees greater than `c` if the cohomology sheaves do. -/
public theorem vanishAt_ofFlasque [T2Space Z] [LocallyCompactSpace Z] {c : ℤ}
    (h : ∀ j, c < j → IsZero (J.homology j)) (z : Z) : (ofFlasque J).stalks.VanishAt c z :=
  ((represents_ofFlasque J).vanishAt_iff c z).mpr fun j hj ↦
    ModuleCat.subsingleton_of_isZero ((stalkF k z).map_isZero (h j hj))

variable (f : Z ⟶ W) (hf : IsProperMap f) [T2Space W] [LocallyCompactSpace W]

/-- For a proper map `f` to a locally compact Hausdorff space, the comparison of
`locConst_ofFlasque_iff` holds between the direct image with proper supports of the compactly
supported sections and the direct image of the complex. -/
public theorem locConst_map_ofFlasque_iff (i : T ⟶ W) (hi : IsEmbedding i) :
    (∀ t, ((ofFlasque J).map f hf.continuous).LocConst (range i) (i t)) ↔
      ∀ j, IsFiniteRankLocalSystem k T ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj
        ((((TopCat.Sheaf.pushforward (ModuleCat.{0} k) f).mapHomologicalComplex _).obj
          J).homology j)) :=
  have (j : ℤ) : (((TopCat.Sheaf.pushforward (ModuleCat.{0} k) f).mapHomologicalComplex
      (.up ℤ)).obj J).X j |>.IsFlasque :=
    TopCat.Sheaf.IsFlasque.pushforward_isFlasque (J.X j) f
  locConst_iff_isFiniteRankLocalSystem ((represents_ofFlasque J).map f hf) i hi

/-- For a proper map `f` to a locally compact Hausdorff space, the cohomology sheaves of the direct
image of the complex vanish in degrees greater than `c` if the stalk cohomology of the direct image
with proper supports does. -/
public theorem isZero_homology_of_vanishAt_map {c : ℤ}
    (h : ∀ w, ((ofFlasque J).map f hf.continuous).stalks.VanishAt c w) (j : ℤ) (hj : c < j) :
    IsZero ((((TopCat.Sheaf.pushforward (ModuleCat.{0} k) f).mapHomologicalComplex _).obj
      J).homology j) := by
  have (j : ℤ) : (((TopCat.Sheaf.pushforward (ModuleCat.{0} k) f).mapHomologicalComplex
      (.up ℤ)).obj J).X j |>.IsFlasque :=
    TopCat.Sheaf.IsFlasque.pushforward_isFlasque (J.X j) f
  refine (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr fun w ↦ ?_
  have := (((represents_ofFlasque J).map f hf).vanishAt_iff c w).mp (h w) j hj
  exact ModuleCat.isZero_of_subsingleton (stalkAt _ w)

end Interface

end MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal
