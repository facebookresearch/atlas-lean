/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.Functors

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Generator.Sheaf
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.UnitInterval

/-!
# Exactness of complexes of sheaves near a compact set

Let `F ⟶ G ⟶ H` be maps of sheaves of modules on a topological space `X` and `K` a subset of `X`.
They are *exact near* `K` if every section of `G` over an open neighbourhood of `K` that is killed
in `H` comes from a section of `F` over a smaller open neighbourhood of `K`.

## Main definitions

* `LiftsNear f z K`: the section `z` is in the image of `f` over some open neighbourhood of `K`.
* `ExactNear f g K`: exactness of `F ⟶ G ⟶ H` near `K`.

## Main results

Let `E ⟶ F ⟶ G ⟶ H` be maps of sheaves of modules on a Hausdorff space such that `E` is flasque and
the composite `E ⟶ F ⟶ G` is zero.

* `LiftsNear.union` and `ExactNear.union`: the Mayer–Vietoris property for two compact sets.
* `exactNear_of_slices`: exactness near the level sets of a continuous real function on a compact
  set gives exactness near that compact set.

For complexes and short complexes of sheaves of modules:

* `exactNear_of_finite_fibres`: a complex of flasque sheaves on a Hausdorff space that is exact in
  all degrees greater than `e` is exact, in all degrees greater than `e + r`, near every compact
  set on which some `r` continuous real functions have finite joint level sets.
* `exactNear_singleton`: an exact short complex of sheaves is exact near every point.
* `exact_stalk_pushforward`: along a closed map, exactness near a fibre gives exactness of the
  direct image on the stalk.
* `isFlasque_of_injective`: an injective sheaf of modules is flasque.
-/

public section

open CategoryTheory Limits Opposite TopCat TopologicalSpace

universe u

namespace MathlibExt.Topology.Sheaves

variable {k : Type u} [Ring k] {X : TopCat.{u}}

/-- Let `f : F ⟶ G` be a map of sheaves of modules on a topological space `X`, `z` a section of `G`
over an open set `U` and `K` a subset of `X`. `LiftsNear f z K` says that there are an open set
`V ⊆ U` containing `K` and a section of `F` over `V` whose image under `f` is the restriction of `z`
to `V`. -/
def LiftsNear {F G : TopCat.Sheaf (ModuleCat.{u} k) X} (f : F ⟶ G) {U : Opens X}
    (z : G.obj.obj (op U)) (K : Set X) : Prop :=
  ∃ (V : Opens X) (hV : V ≤ U), K ⊆ V ∧
    ∃ w : F.obj.obj (op V), f.hom.app (op V) w = G.obj.map (homOfLE hV).op z

/-- Let `f : F ⟶ G` and `g : G ⟶ H` be maps of sheaves of modules on a topological space `X` and `K`
a subset of `X`. `ExactNear f g K` says that every section `z` of `G` over an open set `U`
containing `K` with `g z = 0` is, over some open set `V ⊆ U` containing `K`, the image under `f` of
a section of `F`. -/
def ExactNear {F G H : TopCat.Sheaf (ModuleCat.{u} k) X} (f : F ⟶ G) (g : G ⟶ H) (K : Set X) :
    Prop :=
  ∀ U : Opens X, K ⊆ U → ∀ z : G.obj.obj (op U), g.hom.app (op U) z = 0 → LiftsNear f z K

section Sections

variable (F G : TopCat.Sheaf (ModuleCat.{u} k) X)

private theorem map_map' {U V W : Opens X} (a : op U ⟶ op V) (b : op V ⟶ op W) (c : op U ⟶ op W)
    (x : F.obj.obj (op U)) : F.obj.map b (F.obj.map a x) = F.obj.map c x := by
  rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp]
  rfl

private theorem map_map {U V W : Opens X} (h : V ≤ U) (h' : W ≤ V) (x : F.obj.obj (op U)) :
    F.obj.map (homOfLE h').op (F.obj.map (homOfLE h).op x) =
      F.obj.map (homOfLE (h'.trans h)).op x :=
  map_map' F _ _ _ x

variable {F G} in
private theorem app_map (f : F ⟶ G) {U V : Opens X} (h : V ≤ U) (x : F.obj.obj (op U)) :
    f.hom.app (op V) (F.obj.map (homOfLE h).op x) =
      G.obj.map (homOfLE h).op (f.hom.app (op U) x) :=
  NatTrans.naturality_apply f.hom (homOfLE h).op x

variable {F G} in
private theorem app_comp_eq_zero {H : TopCat.Sheaf (ModuleCat.{u} k) X} {f : F ⟶ G} {g : G ⟶ H}
    (h : f ≫ g = 0) (U : Opens X) (x : F.obj.obj (op U)) :
    g.hom.app (op U) (f.hom.app (op U) x) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom,
    h]
  rfl

/-- Two sections that agree on the overlap glue. -/
private theorem exists_glue {U V : Opens X} (s : F.obj.obj (op U)) (t : F.obj.obj (op V))
    (h : F.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s =
      F.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op t) :
    ∃ r : F.obj.obj (op (U ⊔ V)),
      F.obj.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op r = s ∧
        F.obj.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op r = t := by
  let W : Bool → Opens X := fun b ↦ cond b U V
  let sf : ∀ b, F.obj.obj (op (W b)) := fun b ↦ match b with
    | true => s
    | false => t
  have hle : ∀ b, W b ≤ U ⊔ V := by
    rintro (_ | _)
    exacts [le_sup_right, le_sup_left]
  obtain ⟨r, hr, -⟩ := F.existsUnique_gluing' W (U ⊔ V) (fun b ↦ homOfLE (hle b))
    (sup_le (le_iSup W true) (le_iSup W false)) sf (by
      rintro (_ | _) (_ | _)
      · rfl
      · have h' := congrArg (F.obj.map (homOfLE (le_inf inf_le_right inf_le_left :
          V ⊓ U ≤ U ⊓ V)).op) h
        rw [map_map, map_map] at h'
        exact h'.symm
      · exact h
      · rfl)
  exact ⟨r, hr true, hr false⟩

private theorem eq_of_map_eq {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (hW : W ≤ U ⊔ V)
    {s t : F.obj.obj (op W)} (h₁ : F.obj.map (homOfLE hU).op s = F.obj.map (homOfLE hU).op t)
    (h₂ : F.obj.map (homOfLE hV).op s = F.obj.map (homOfLE hV).op t) : s = t :=
  F.eq_of_locally_eq₂ _ _ hW s t h₁ h₂

private theorem eq_of_bot (s t : F.obj.obj (op (⊥ : Opens X))) : s = t := by
  refine F.eq_of_locally_eq' (fun i : PEmpty.{1} ↦ i.elim) ⊥ (fun i ↦ i.elim) bot_le s t
    fun i ↦ i.elim

private theorem exists_map_eq [F.IsFlasque] {U V : Opens X} (h : V ≤ U)
    (x : F.obj.obj (op V)) : ∃ y : F.obj.obj (op U), F.obj.map (homOfLE h).op y = x :=
  (ModuleCat.epi_iff_surjective _).mp (Presheaf.IsFlasque.epi (F := F.obj) (homOfLE h).op) x

end Sections

section Gluing

variable {E F G H : TopCat.Sheaf (ModuleCat.{u} k) X}

theorem liftsNear_iff {f : F ⟶ G} {U : Opens X} {z : G.obj.obj (op U)} {K : Set X} :
    LiftsNear f z K ↔ ∃ (V : Opens X) (hV : V ≤ U), K ⊆ V ∧
      ∃ w : F.obj.obj (op V), f.hom.app (op V) w = G.obj.map (homOfLE hV).op z :=
  Iff.rfl

theorem LiftsNear.mono {f : F ⟶ G} {U : Opens X} {z : G.obj.obj (op U)} {K L : Set X}
    (h : LiftsNear f z K) (hL : L ⊆ K) : LiftsNear f z L := by
  obtain ⟨V, hV, hK, hw⟩ := h
  exact ⟨V, hV, hL.trans hK, hw⟩

/-- If the section `z` of `G` lifts along `f : F ⟶ G` near `K`, then it lifts near some open set
containing `K`. -/
theorem LiftsNear.exists_open {f : F ⟶ G} {U : Opens X} {z : G.obj.obj (op U)} {K : Set X}
    (h : LiftsNear f z K) : ∃ V : Opens X, K ⊆ V ∧ V ≤ U ∧ LiftsNear f z (V : Set X) := by
  obtain ⟨V, hV, hK, hw⟩ := h
  exact ⟨V, hK, hV, V, hV, subset_rfl, hw⟩

theorem exactNear_iff {f : F ⟶ G} {g : G ⟶ H} {K : Set X} :
    ExactNear f g K ↔ ∀ U : Opens X, K ⊆ U → ∀ z : G.obj.obj (op U),
      g.hom.app (op U) z = 0 → LiftsNear f z K :=
  Iff.rfl

theorem exactNear_empty (f : F ⟶ G) (g : G ⟶ H) : ExactNear f g ∅ :=
  fun _ _ _ _ ↦ ⟨⊥, bot_le, Set.empty_subset _, 0, eq_of_bot G _ _⟩

/-- **Mayer–Vietoris near compact sets.** Let `e : E ⟶ F` and `f : F ⟶ G` be maps of sheaves of
modules on a Hausdorff space with `e ≫ f = 0` and `E` flasque, and let `K₁` and `K₂` be compact
sets such that `e` and `f` are exact near `K₁ ∩ K₂`. If a section of `G` lifts to `F` near `K₁` and
near `K₂`, then it lifts to `F` near `K₁ ∪ K₂`. -/
theorem LiftsNear.union [T2Space X] {e : E ⟶ F} {f : F ⟶ G} (hef : e ≫ f = 0) [E.IsFlasque]
    {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) {U : Opens X}
    {z : G.obj.obj (op U)} (h₁ : LiftsNear f z K₁) (h₂ : LiftsNear f z K₂)
    (h₁₂ : ExactNear e f (K₁ ∩ K₂)) : LiftsNear f z (K₁ ∪ K₂) := by
  obtain ⟨V₁, hV₁, hKV₁, w₁, hw₁⟩ := h₁
  obtain ⟨V₂, hV₂, hKV₂, w₂, hw₂⟩ := h₂
  -- the two lifts differ by a section coming from `E` on a neighbourhood `V₃` of `K₁ ∩ K₂`
  obtain ⟨V₃, hV₃, hKV₃, v, hv⟩ := h₁₂ (V₁ ⊓ V₂) (Set.inter_subset_inter hKV₁ hKV₂)
    (F.obj.map (homOfLE inf_le_left).op w₁ - F.obj.map (homOfLE inf_le_right).op w₂) (by
      rw [map_sub, app_map, app_map, hw₁, hw₂, map_map, map_map, sub_self])
  -- which extends to `V₂`, since `E` is flasque
  obtain ⟨v', hv'⟩ := exists_map_eq E (hV₃.trans inf_le_right) v
  -- the compact sets `K₁ \ V₃` and `K₂ \ V₃` have disjoint neighbourhoods
  obtain ⟨O₁, O₂, hO₁, hO₂, hKO₁, hKO₂, hO⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hK₁.diff V₃.isOpen) (hK₂.diff V₃.isOpen)
      (Set.disjoint_left.mpr fun x hx hx' ↦ hx.2 (hKV₃ ⟨hx.1, hx'.1⟩))
  let W₁ : Opens X := (V₁ ⊓ ⟨O₁, hO₁⟩) ⊔ V₃
  let W₂ : Opens X := (V₂ ⊓ ⟨O₂, hO₂⟩) ⊔ V₃
  have hW₁ : W₁ ≤ V₁ := sup_le inf_le_left (hV₃.trans inf_le_left)
  have hW₂ : W₂ ≤ V₂ := sup_le inf_le_left (hV₃.trans inf_le_right)
  have hW : W₁ ⊓ W₂ ≤ V₃ := by
    rintro x ⟨hx₁, hx₂⟩
    rcases hx₁ with hx₁ | hx₁
    · rcases hx₂ with hx₂ | hx₂
      · exact (Set.disjoint_left.mp hO hx₁.2 hx₂.2).elim
      · exact hx₂
    · exact hx₁
  have hKW₁ : K₁ ⊆ W₁ := fun x hx ↦ by
    by_cases hx₃ : x ∈ V₃
    · exact Or.inr hx₃
    · exact Or.inl ⟨hKV₁ hx, hKO₁ ⟨hx, hx₃⟩⟩
  have hKW₂ : K₂ ⊆ W₂ := fun x hx ↦ by
    by_cases hx₃ : x ∈ V₃
    · exact Or.inr hx₃
    · exact Or.inl ⟨hKV₂ hx, hKO₂ ⟨hx, hx₃⟩⟩
  -- so the corrected lifts glue
  have key : F.obj.map (homOfLE (hW.trans (hV₃.trans inf_le_left))).op w₁ =
      F.obj.map (homOfLE (hW.trans (hV₃.trans inf_le_right))).op
        (w₂ + e.hom.app (op V₂) v') := by
    have h := congrArg (F.obj.map (homOfLE hW).op) hv
    rw [← hv', app_map, map_map, map_map, map_sub, map_map, map_map] at h
    rw [map_add, h, add_sub_cancel]
  obtain ⟨w, hw, hw'⟩ := exists_glue F (F.obj.map (homOfLE hW₁).op w₁)
    (F.obj.map (homOfLE hW₂).op (w₂ + e.hom.app (op V₂) v')) (by
      rw [map_map, map_map]
      exact key)
  refine ⟨W₁ ⊔ W₂, sup_le (hW₁.trans hV₁) (hW₂.trans hV₂),
    Set.union_subset (hKW₁.trans (le_sup_left : W₁ ≤ W₁ ⊔ W₂))
      (hKW₂.trans (le_sup_right : W₂ ≤ W₁ ⊔ W₂)), w, ?_⟩
  refine eq_of_map_eq G le_sup_left le_sup_right le_rfl ?_ ?_
  · rw [← app_map, hw, app_map, hw₁, map_map, map_map]
  · rw [← app_map, hw', app_map, map_add, app_comp_eq_zero hef, add_zero, hw₂, map_map, map_map]

/-- Let `e : E ⟶ F`, `f : F ⟶ G` and `g : G ⟶ H` be maps of sheaves of modules on a Hausdorff space
with `e ≫ f = 0` and `E` flasque. If `f` and `g` are exact near two compact sets, and `e` and `f`
are exact near their intersection, then `f` and `g` are exact near their union. -/
theorem ExactNear.union [T2Space X] {e : E ⟶ F} {f : F ⟶ G} {g : G ⟶ H} (hef : e ≫ f = 0)
    [E.IsFlasque] {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (h₁ : ExactNear f g K₁) (h₂ : ExactNear f g K₂) (h₁₂ : ExactNear e f (K₁ ∩ K₂)) :
    ExactNear f g (K₁ ∪ K₂) := fun U hU z hz ↦
  LiftsNear.union hef hK₁ hK₂ (h₁ U (Set.subset_union_left.trans hU) z hz)
    (h₂ U (Set.subset_union_right.trans hU) z hz) h₁₂

/-- Let `e : E ⟶ F`, `f : F ⟶ G` and `g : G ⟶ H` be maps of sheaves of modules on a Hausdorff space
with `e ≫ f = 0` and `E` flasque. If `f` and `g` are exact near every point, then they are exact
near every finite set. -/
theorem exactNear_of_finite [T2Space X] {e : E ⟶ F} {f : F ⟶ G} {g : G ⟶ H} (hef : e ≫ f = 0)
    [E.IsFlasque] {K : Set X} (hK : K.Finite) (h : ∀ x, ExactNear f g {x}) :
    ExactNear f g K := by
  induction K, hK using Set.Finite.induction_on with
  | empty => exact exactNear_empty f g
  | @insert x K hx hK ih =>
    rw [Set.insert_eq]
    refine ExactNear.union hef isCompact_singleton hK.isCompact (h x) ih ?_
    rw [Set.singleton_inter_eq_empty.mpr hx]
    exact exactNear_empty e f

/-- **Slicing by a real function.** Let `e : E ⟶ F`, `f : F ⟶ G` and `g : G ⟶ H` be maps of sheaves
of modules on a Hausdorff space with `e ≫ f = 0` and `E` flasque, and let `t` be a real function
that is continuous on a compact set `K`. If `f` and `g`, and also `e` and `f`, are exact near
`{x ∈ K | t x = c}` for every real number `c`, then `f` and `g` are exact near `K`. -/
theorem exactNear_of_slices [T2Space X] {e : E ⟶ F} {f : F ⟶ G} {g : G ⟶ H} (hef : e ≫ f = 0)
    [E.IsFlasque] {K : Set X} (hK : IsCompact K) {t : X → ℝ} (ht : ContinuousOn t K)
    (h : ∀ c, ExactNear f g (K ∩ t ⁻¹' {c})) (h' : ∀ c, ExactNear e f (K ∩ t ⁻¹' {c})) :
    ExactNear f g K := by
  intro U hU z hz
  -- the section lifts near the part of `K` over a neighbourhood of each value of `t`
  have hslice (c : ℝ) : ∃ J : Set ℝ, IsOpen J ∧ c ∈ J ∧ LiftsNear f z (K ∩ t ⁻¹' J) := by
    obtain ⟨V, hV, -, hlift⟩ := (h c U (Set.inter_subset_left.trans hU) z hz).exists_open
    refine ⟨(t '' (K \ V))ᶜ, ?_, ?_, hlift.mono ?_⟩
    · exact ((hK.diff V.isOpen).image_of_continuousOn
        (ht.mono Set.sdiff_subset)).isClosed.isOpen_compl
    · rintro ⟨x, ⟨hxK, hxV⟩, hxc⟩
      exact hxV (hV ⟨hxK, hxc⟩)
    · rintro x ⟨hxK, hxJ⟩
      by_contra hxV
      exact hxJ ⟨x, ⟨hxK, hxV⟩, rfl⟩
  choose J hJo hcJ hJ using hslice
  obtain ⟨r, hr⟩ := (hK.image_of_continuousOn ht).isBounded.subset_closedBall 0
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hr
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact exactNear_empty f g U hU z hz
  have hr0 : -r ≤ r := (hr ⟨x₀, hx₀, rfl⟩).1.trans (hr ⟨x₀, hx₀, rfl⟩).2
  -- cut the range of `t` into finitely many intervals over which the section lifts
  obtain ⟨s, hs0, hsm, ⟨m, hm⟩, hs⟩ := exists_monotone_Icc_subset_open_cover_Icc hr0
    (c := fun c ↦ Subtype.val ⁻¹' J c) (fun c ↦ (hJo c).preimage continuous_subtype_val)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hcJ x⟩
  have hcpt (p q : ℝ) : IsCompact (K ∩ t ⁻¹' Set.Icc p q) :=
    hK.of_isClosed_subset (ht.preimage_isClosed_of_isClosed hK.isClosed isClosed_Icc)
      Set.inter_subset_left
  have key (n : ℕ) : LiftsNear f z (K ∩ t ⁻¹' Set.Icc (-r) (s n)) := by
    induction n with
    | zero =>
      refine (hJ (-r)).mono ?_
      rintro x ⟨hxK, hx⟩
      have hx' : t x = -r := le_antisymm (hx.2.trans_eq hs0) hx.1
      exact ⟨hxK, by rw [Set.mem_preimage, hx']; exact hcJ _⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := hs n
      have h₂ : LiftsNear f z (K ∩ t ⁻¹' Set.Icc (s n : ℝ) (s (n + 1))) := by
        refine (hJ c).mono ?_
        rintro x ⟨hxK, hx⟩
        exact ⟨hxK, hc (a := ⟨t x, hr ⟨x, hxK, rfl⟩⟩) hx⟩
      refine (LiftsNear.union hef (hcpt _ _) (hcpt _ _) ih h₂ ?_).mono ?_
      · have heq : K ∩ t ⁻¹' Set.Icc (-r) (s n) ∩ (K ∩ t ⁻¹' Set.Icc (s n : ℝ) (s (n + 1))) =
            K ∩ t ⁻¹' {(s n : ℝ)} := by
          ext x
          constructor
          · rintro ⟨⟨hxK, hx⟩, -, hx'⟩
            exact ⟨hxK, le_antisymm hx.2 hx'.1⟩
          · rintro ⟨hxK, hx⟩
            have hx' : t x = s n := hx
            exact ⟨⟨hxK, by rw [Set.mem_preimage, hx']; exact ⟨(s n).2.1, le_rfl⟩⟩,
              hxK, by rw [Set.mem_preimage, hx']; exact ⟨le_rfl, hsm n.le_succ⟩⟩
        rw [heq]
        exact h' _
      · rintro x ⟨hxK, hx⟩
        rcases le_total (t x) (s n) with hxs | hxs
        · exact Or.inl ⟨hxK, hx.1, hxs⟩
        · exact Or.inr ⟨hxK, hxs, hx.2⟩
  refine (key m).mono fun x hx ↦ ⟨hx, ?_⟩
  rw [hm m le_rfl]
  exact hr ⟨x, hx, rfl⟩

end Gluing

section Stalks

/-- An exact short complex of sheaves of modules is exact near every point. -/
theorem exactNear_singleton {S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} k) X)} (hS : S.Exact)
    (x : X) : ExactNear S.f S.g {x} := by
  intro U hU z hz
  have hx : x ∈ U := hU rfl
  have hS' := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS x
  rw [ShortComplex.moduleCat_exact_iff] at hS'
  obtain ⟨t, ht⟩ := hS' (S.X₂.presheaf.germ U x hx z)
    ((Presheaf.stalkFunctor_map_germ_apply U x hx S.g.hom z).trans
      ((congrArg _ hz).trans (map_zero _)))
  obtain ⟨V, hxV, w, rfl⟩ := Presheaf.exists_germ_eq S.X₁.presheaf t
  have ht' : S.X₂.presheaf.germ V x hxV (S.f.hom.app (op V) w) = S.X₂.presheaf.germ U x hx z :=
    (Presheaf.stalkFunctor_map_germ_apply V x hxV S.f.hom w).symm.trans ht
  obtain ⟨V', hxV', iV, iU, h⟩ := Presheaf.germ_eq S.X₂.presheaf x hxV hx _ _ ht'
  refine ⟨V', iU.le, Set.singleton_subset_iff.mpr hxV', S.X₁.obj.map iV.op w, ?_⟩
  exact (NatTrans.naturality_apply S.f.hom iV.op w).trans h

/-- **Stalks of direct images along a closed map.** Let `f : X ⟶ Y` be a closed continuous map, `S`
a short complex of sheaves of modules on `X` and `y` a point of `Y`. If `S` is exact near the fibre
`f ⁻¹' {y}`, then the stalk at `y` of the direct image of `S` is an exact short complex of
modules. -/
theorem exact_stalk_pushforward {Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsClosedMap f)
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} k) X)) (y : Y)
    (h : ExactNear S.f S.g (f ⁻¹' {y})) :
    ((S.map (Sheaf.pushforward (ModuleCat.{u} k) f)).map
      (Sheaf.forget (ModuleCat.{u} k) Y ⋙ Presheaf.stalkFunctor (ModuleCat.{u} k) y)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro t ht
  let T := S.map (Sheaf.pushforward (ModuleCat.{u} k) f)
  obtain ⟨V, hyV, z, rfl⟩ := Presheaf.exists_germ_eq T.X₂.presheaf t
  -- after shrinking the neighbourhood of `y`, the section is killed by the second map
  have ht' : T.X₃.presheaf.germ V y hyV (T.g.hom.app (op V) z) = T.X₃.presheaf.germ V y hyV 0 := by
    rw [map_zero]
    exact (Presheaf.stalkFunctor_map_germ_apply V y hyV T.g.hom z).symm.trans ht
  obtain ⟨V₁, hyV₁, i, i', hz⟩ := Presheaf.germ_eq T.X₃.presheaf y hyV hyV _ _ ht'
  obtain ⟨V₂, hV₂, hfV₂, w, hw⟩ := h ((Opens.map f).obj V₁)
    (fun x hx ↦ by
      have hx' : f x = y := hx
      change f x ∈ V₁
      rwa [hx']) (T.X₂.obj.map i.op z)
    ((NatTrans.naturality_apply T.g.hom i.op z).trans (hz.trans (map_zero _)))
  -- a closed map has saturated neighbourhoods of its fibres
  let V₃ : Opens Y := V₁ ⊓ ⟨(f '' (V₂ : Set X)ᶜ)ᶜ, (hf _ V₂.isOpen.isClosed_compl).isOpen_compl⟩
  have hyV₃ : y ∈ V₃ := by
    refine ⟨hyV₁, ?_⟩
    rintro ⟨x, hx, hxy⟩
    exact hx (hfV₂ hxy)
  have hV₃ : (Opens.map f).obj V₃ ≤ V₂ := fun x hx ↦ by
    by_contra hx'
    exact hx.2 ⟨x, hx', rfl⟩
  refine ⟨T.X₁.presheaf.germ V₃ y hyV₃ (S.X₁.obj.map (homOfLE hV₃).op w), ?_⟩
  refine (Presheaf.stalkFunctor_map_germ_apply V₃ y hyV₃ T.f.hom _).trans ?_
  refine Presheaf.germ_ext T.X₂.presheaf V₃ hyV₃ (𝟙 _) (homOfLE inf_le_left ≫ i) ?_
  have h₁ : T.f.hom.app (op V₃) (S.X₁.obj.map (homOfLE hV₃).op w) =
      S.X₂.obj.map (homOfLE hV₃).op (S.f.hom.app (op V₂) w) :=
    NatTrans.naturality_apply S.f.hom (homOfLE hV₃).op w
  rw [h₁, hw]
  exact ((map_map' S.X₂ _ _ (homOfLE hV₃).op _).trans (map_map' S.X₂ _ _
    ((Opens.map f).map (homOfLE inf_le_left)).op _)).trans (map_map' S.X₂ _ _ _ _)

end Stalks

section FiniteFibres

/-- A complex of sheaves of modules that is exact in degree `j` is exact there near every point. -/
theorem exactNear_singleton_of_exactAt
    (I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ) {i j l : ℤ} (hij : i + 1 = j)
    (hjl : j + 1 = l) (h : I.ExactAt j) (x : X) : ExactNear (I.d i j) (I.d j l) {x} :=
  exactNear_singleton (S := I.sc' i j l) ((I.exactAt_iff' i j l
    ((ComplexShape.up ℤ).prev_eq' hij) ((ComplexShape.up ℤ).next_eq' hjl)).mp h) x

/-- **Dimension bound near a compact set.** Let `I` be a complex of flasque sheaves of modules on
a Hausdorff space that is exact in all degrees greater than `e`. Let `K` be a compact set and `t a`,
for `a` in a finite set `s`, real functions that are continuous on `K` and whose joint level sets
`{x ∈ K | ∀ a ∈ s, t a x = c a}` are all finite. Then `I` is exact near `K` in all degrees `j`
greater than `e + s.card`. -/
theorem exactNear_of_finite_fibres [T2Space X]
    (I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ) (hI : ∀ i, (I.X i).IsFlasque)
    {e : ℤ} (hex : ∀ i, e < i → I.ExactAt i) {ι : Type*} (s : Finset ι) (t : ι → X → ℝ)
    {K : Set X} (hK : IsCompact K) (ht : ∀ a ∈ s, ContinuousOn (t a) K)
    (hfin : ∀ c : ι → ℝ, {x ∈ K | ∀ a ∈ s, t a x = c a}.Finite) {i j l : ℤ} (hij : i + 1 = j)
    (hjl : j + 1 = l) (hj : e + s.card < j) : ExactNear (I.d i j) (I.d j l) K := by
  classical
  induction s using Finset.induction_on generalizing K i j l with
  | empty =>
    have hK' : K.Finite := (hfin 0).subset fun x hx ↦ ⟨hx, by simp⟩
    have := hI (i - 1)
    refine exactNear_of_finite (I.d_comp_d (i - 1) i j) hK' fun x ↦ ?_
    exact exactNear_singleton_of_exactAt I hij hjl (hex j (by simpa using hj)) x
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hj
    push_cast at hj
    have := hI (i - 1)
    have hta := ht a (Finset.mem_insert_self a s)
    have hKc (c : ℝ) : IsCompact (K ∩ t a ⁻¹' {c}) :=
      hK.of_isClosed_subset (hta.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
        Set.inter_subset_left
    have htc (c : ℝ) : ∀ b ∈ s, ContinuousOn (t b) (K ∩ t a ⁻¹' {c}) := fun b hb ↦
      (ht b (Finset.mem_insert_of_mem hb)).mono Set.inter_subset_left
    have hfinc (c : ℝ) (c' : ι → ℝ) :
        {x ∈ K ∩ t a ⁻¹' {c} | ∀ b ∈ s, t b x = c' b}.Finite := by
      refine (hfin (Function.update c' a c)).subset ?_
      rintro x ⟨⟨hxK, hxc⟩, hx⟩
      refine ⟨hxK, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [Function.update_self]
        exact hxc
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hb ha)]
        exact hx b hb
    refine exactNear_of_slices (I.d_comp_d (i - 1) i j) hK hta (fun c ↦ ?_) fun c ↦ ?_
    · exact ih (hKc c) (htc c) (hfinc c) hij hjl (by omega)
    · exact ih (hKc c) (htc c) (hfinc c) (by omega) hij (by omega)

end FiniteFibres

section Flasque

/-- Sections of a presheaf over an open set correspond to maps out of the free presheaf on it. Under
this correspondence, restriction from `U` to `V` is composition with the map of free presheaves
induced by the inclusion of `V` in `U`. -/
private theorem freeYonedaHomEquiv_symm_map {A : Type*} [Category* A] [HasCoproducts.{u} A] {M : A}
    {P : (Opens X)ᵒᵖ ⥤ A} {U V : Opens X} (i : V ⟶ U) (g : M ⟶ P.obj (op U)) :
    CategoryTheory.Presheaf.freeYonedaHomEquiv.symm (g ≫ P.map i.op) =
      Functor.whiskerRight (yoneda.map i) (sigmaConst.obj M) ≫
        CategoryTheory.Presheaf.freeYonedaHomEquiv.symm g := by
  ext W
  refine Sigma.hom_ext _ _ fun φ ↦ ?_
  let ψ : (yoneda.obj U).obj W := (yoneda.map i).app W φ
  have h₁ : Sigma.ι (fun _ : (yoneda.obj V).obj W ↦ M) φ ≫
      (sigmaConst.obj M).map ((yoneda.map i).app W) =
        Sigma.ι (fun _ : (yoneda.obj U).obj W ↦ M) ψ :=
    (Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)
  have h₂ : (g ≫ P.map i.op) ≫ P.map (Quiver.Hom.op φ) = g ≫ P.map (Quiver.Hom.op ψ) := by
    rw [Category.assoc, ← P.map_comp]
    rfl
  refine (Sigma.ι_comp_desc _ _).trans (h₂.trans ?_)
  refine (Sigma.ι_comp_desc (fun ψ : (yoneda.obj U).obj W ↦ g ≫ P.map (Quiver.Hom.op ψ))
    ψ).symm.trans ?_
  rw [← h₁, Category.assoc]
  rfl

/-- An injective sheaf of modules over a ring, on any topological space, is flasque. -/
theorem isFlasque_of_injective (F : TopCat.Sheaf (ModuleCat.{u} k) X) [Injective F] :
    F.IsFlasque where
  epi {U V} i := by
    -- `injective_isFlasque` is the case of sheaves of abelian groups; it does not give this one,
    -- since an injective module over a ring need not be injective as an abelian group
    let M : ModuleCat.{u} k := ModuleCat.of k k
    -- sections are represented by the free sheaves on open sets
    let j : CategoryTheory.Presheaf.freeYoneda V.unop M ⟶
        CategoryTheory.Presheaf.freeYoneda U.unop M :=
      Functor.whiskerRight (yoneda.map i.unop) (sigmaConst.obj M)
    have hj : Mono j := inferInstanceAs
      (Mono (Functor.whiskerRight (yoneda.map i.unop) (sigmaConst.obj M)))
    let S := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)
    let adj := sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{u} k)
    have hSj : Mono (S.map j) := inferInstance
    rw [ModuleCat.epi_iff_surjective]
    intro x
    let a : M ⟶ F.obj.obj (op V.unop) := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
    let b := CategoryTheory.Presheaf.freeYonedaHomEquiv.symm a
    let c : S.obj (CategoryTheory.Presheaf.freeYoneda U.unop M) ⟶ F :=
      Injective.factorThru ((adj.homEquiv _ _).symm b) (S.map j)
    let d : CategoryTheory.Presheaf.freeYoneda U.unop M ⟶ F.obj := adj.homEquiv _ _ c
    have hd : j ≫ d = b := by
      change j ≫ adj.homEquiv _ _ c = b
      rw [← Adjunction.homEquiv_naturality_left, Injective.comp_factorThru, Equiv.apply_symm_apply]
    have ha : CategoryTheory.Presheaf.freeYonedaHomEquiv d ≫ F.obj.map i.unop.op = a := by
      apply CategoryTheory.Presheaf.freeYonedaHomEquiv.symm.injective
      rw [freeYonedaHomEquiv_symm_map, Equiv.symm_apply_apply]
      exact hd
    refine ⟨CategoryTheory.Presheaf.freeYonedaHomEquiv d (1 : k), ?_⟩
    refine (ConcreteCategory.congr_hom ha (1 : k)).trans ?_
    exact one_smul k x

end Flasque

end MathlibExt.Topology.Sheaves
