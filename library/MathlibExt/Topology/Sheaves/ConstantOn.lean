/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Topology.Sheaves.Abelian

import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# The constant sheaf on a subset, extended by zero

For a subset `A` of a topological space `Y`, the sheaf `ℚ_A` has as sections over an open set `U`
the rational functions on `U` which vanish off `A` and are locally constant along `A`.

## Main definitions

* `MathlibExt.Topology.Sheaves.constOn A`: the sheaf `ℚ_A`.
* `MathlibExt.Topology.Sheaves.Compat A B`: the intersection `A ∩ B` is open in `B` and closed
  in `A`.
* `MathlibExt.Topology.Sheaves.constOnMap`: the morphism `ℚ_A ⟶ ℚ_B` given, when `Compat A B`
  holds, by multiplication with the indicator function of `B`.
* `MathlibExt.Topology.Sheaves.constOnPushforwardIso`: the isomorphism `f_* ℚ_A ≅ ℚ_{f(A)}` for a
  closed embedding `f`.

## Main results

* `MathlibExt.Topology.Sheaves.constOnShortComplex_shortExact`: the exact sequence
  `0 ⟶ ℚ_{A \ Z} ⟶ ℚ_A ⟶ ℚ_{A ∩ Z} ⟶ 0` for `A` locally closed and `Z` closed.
* `MathlibExt.Topology.Sheaves.exists_constOn_hom` and
  `MathlibExt.Topology.Sheaves.constOn_hom_ext_of_open`: for an open set `U`, evaluation at the
  constant section `1` identifies the morphisms `ℚ_U ⟶ F` with the sections of `F` over `U`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Topology
open Topology

namespace MathlibExt.Topology.Sheaves

variable {Y : TopCat.{0}}

/-- The condition on a rational function `f` on an open set `U` that it vanishes off `A` and that
every point `x` of `U` has a neighbourhood in which `f` takes the value `f x` at all points
of `A`. -/
def IsConstOn (A : Set Y) {U : Opens Y} (f : U → ℚ) : Prop :=
  (∀ x : U, x.1 ∉ A → f x = 0) ∧
    ∀ x : U, ∀ᶠ y in 𝓝 x.1, ∀ hy : y ∈ U, y ∈ A → f ⟨y, hy⟩ = f x

/-- The rational vector space of the functions `f` on `U` with `IsConstOn A f`. -/
def constOnSections (A : Set Y) (U : Opens Y) : Submodule ℚ (U → ℚ) where
  carrier := {f | IsConstOn A f}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => .of_forall fun _ _ _ => rfl⟩
  add_mem' {f g} hf hg := ⟨fun x hx => by simp [hf.1 x hx, hg.1 x hx], fun x => by
    filter_upwards [hf.2 x, hg.2 x] with y h₁ h₂ hy hA
    simp [h₁ hy hA, h₂ hy hA]⟩
  smul_mem' r f hf := ⟨fun x hx => by simp [hf.1 x hx], fun x => by
    filter_upwards [hf.2 x] with y h₁ hy hA
    simp [h₁ hy hA]⟩

/-- If a rational function on an open set `U` vanishes off `A` and is locally constant along `A`,
its restriction to an open set `V ⊆ U` has the same two properties. -/
theorem IsConstOn.restrict {A : Set Y} {U V : Opens Y} (h : V ≤ U) {f : U → ℚ}
    (hf : IsConstOn A f) : IsConstOn A (fun x : V => f ⟨x.1, h x.2⟩) :=
  ⟨fun x hx => hf.1 ⟨x.1, h x.2⟩ hx, fun x => by
    filter_upwards [hf.2 ⟨x.1, h x.2⟩] with y h₁ hy hA
    exact h₁ (h hy) hA⟩

/-- The presheaf whose sections over `U` are the functions `f` on `U` with `IsConstOn A f`. -/
def constOnPresheaf (A : Set Y) : TopCat.Presheaf (ModuleCat.{0} ℚ) Y where
  obj U := ModuleCat.of ℚ (constOnSections A U.unop)
  map i := ModuleCat.ofHom
    { toFun f := ⟨fun x => f.1 ⟨x.1, i.unop.le x.2⟩, f.2.restrict i.unop.le⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The presheaf of the rational functions which vanish off `A` and are locally constant along `A`
is a sheaf. -/
theorem constOnPresheaf_isSheaf (A : Set Y) : (constOnPresheaf A).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcomp
  have hc : ∀ (i j : ι) (x : Y) (hi : x ∈ U i) (hj : x ∈ U j),
      (sf i).1 ⟨x, hi⟩ = (sf j).1 ⟨x, hj⟩ := fun i j x hi hj =>
    congrFun (congrArg Subtype.val (hcomp i j)) ⟨x, ⟨hi, hj⟩⟩
  have hex : ∀ x : ↥(iSup U), ∃ i, (x : Y) ∈ U i := fun x => Opens.mem_iSup.mp x.2
  choose idx hidx using hex
  refine ⟨⟨fun x => (sf (idx x)).1 ⟨x.1, hidx x⟩, fun x hx => (sf (idx x)).2.1 _ hx, fun x => ?_⟩,
    fun i => ?_, fun s hs => ?_⟩
  · filter_upwards [(sf (idx x)).2.2 ⟨x.1, hidx x⟩, (U (idx x)).isOpen.mem_nhds (hidx x)]
      with y h₁ hyU hy hA
    exact (hc _ _ _ _ _).trans (h₁ hyU hA)
  · apply Subtype.ext
    funext x
    exact hc _ _ _ _ _
  · apply Subtype.ext
    funext x
    exact congrFun (congrArg Subtype.val (hs (idx x))) ⟨x.1, hidx x⟩

/-- The constant sheaf `ℚ_A` on a subset `A`, extended by zero: its sections over an open set `U`
are the rational functions `f` on `U` with `IsConstOn A f`, that is, which vanish off `A` and are
locally constant along `A`. -/
def constOn (A : Set Y) : TopCat.Sheaf (ModuleCat.{0} ℚ) Y :=
  ⟨constOnPresheaf A, constOnPresheaf_isSheaf A⟩

/-- The condition on two subsets that `A ∩ B` is open in `B` and closed in `A`. Under it,
multiplication by the indicator function of `B` maps the constant sheaf on `A` extended by zero to
the constant sheaf on `B` extended by zero. -/
structure Compat (A B : Set Y) : Prop where
  /-- The intersection `A ∩ B` is open in `B`. -/
  open_right : ∀ x ∈ A, x ∈ B → ∀ᶠ y in 𝓝 x, y ∈ B → y ∈ A
  /-- The intersection `A ∩ B` is closed in `A`. -/
  closed_left : ∀ x ∈ A, x ∉ B → ∀ᶠ y in 𝓝 x, y ∈ B → y ∉ A

/-- For a subset `A` and a closed subset `Z`, the intersection of `A` and `A ∩ Z` is open in `A ∩ Z`
and closed in `A`, that is, `Compat A (A ∩ Z)` holds. -/
theorem Compat.of_isClosed {A Z : Set Y} (hZ : IsClosed Z) : Compat A (A ∩ Z) where
  open_right _ _ _ := .of_forall fun _ h => h.1
  closed_left x hx hx' := by
    filter_upwards [hZ.isOpen_compl.mem_nhds (fun h => hx' ⟨hx, h⟩)] with y hy h
    exact absurd h.2 hy

/-- For a closed subset `C` contained in `A`, the intersection of `A` and `C` is open in `C` and
closed in `A`, that is, `Compat A C` holds. -/
theorem Compat.of_subset_isClosed {A C : Set Y} (hC : IsClosed C) (h : C ⊆ A) : Compat A C where
  open_right _ _ _ := .of_forall fun _ hy => h hy
  closed_left x _ hx := by
    filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy hyC
    exact absurd hyC hy

/-- For an open subset `O` contained in `A`, the intersection of `O` and `A` is open in `A` and
closed in `O`, that is, `Compat O A` holds. -/
theorem Compat.of_subset_isOpen {A O : Set Y} (hO : IsOpen O) (h : O ⊆ A) : Compat O A where
  open_right _ hx _ := by
    filter_upwards [hO.mem_nhds hx] with y hy _
    exact hy
  closed_left _ hx hx' := absurd (h hx) hx'

/-- For a subset `A` and an open subset `O`, the intersection of `A ∩ O` and `A` is open in `A` and
closed in `A ∩ O`, that is, `Compat (A ∩ O) A` holds. -/
theorem Compat.of_isOpen {A O : Set Y} (hO : IsOpen O) : Compat (A ∩ O) A where
  open_right x hx _ := by
    filter_upwards [hO.mem_nhds hx.2] with y hy h
    exact ⟨h, hy⟩
  closed_left _ hx hx' := absurd hx.1 hx'

/-- Let `A ∩ B` be open in `B` and closed in `A`. If a rational function on an open set vanishes off
`A` and is locally constant along `A`, its product with the indicator function of `B` vanishes off
`B` and is locally constant along `B`. -/
theorem IsConstOn.indicator {A B : Set Y} (h : Compat A B) {U : Opens Y} {f : U → ℚ}
    (hf : IsConstOn A f) : IsConstOn B (Set.indicator {y : U | y.1 ∈ B} f) := by
  refine ⟨fun x hx => Set.indicator_of_notMem (show x ∉ {y : U | y.1 ∈ B} from hx) _, fun x => ?_⟩
  by_cases hxA : x.1 ∈ A
  · by_cases hxB : x.1 ∈ B
    · filter_upwards [hf.2 x, h.open_right x.1 hxA hxB] with y h₁ h₂ hy hB
      rw [Set.indicator_of_mem (show (⟨y, hy⟩ : U) ∈ {y : U | y.1 ∈ B} from hB),
        Set.indicator_of_mem (show x ∈ {y : U | y.1 ∈ B} from hxB)]
      exact h₁ hy (h₂ hB)
    · filter_upwards [h.closed_left x.1 hxA hxB] with y h₂ hy hB
      rw [Set.indicator_of_mem (show (⟨y, hy⟩ : U) ∈ {y : U | y.1 ∈ B} from hB),
        Set.indicator_of_notMem (show x ∉ {y : U | y.1 ∈ B} from hxB)]
      exact hf.1 _ (h₂ hB)
  · have hx0 : f x = 0 := hf.1 x hxA
    have hx0' : Set.indicator {y : U | y.1 ∈ B} f x = 0 := by
      by_cases hxB : x ∈ {y : U | y.1 ∈ B}
      · rw [Set.indicator_of_mem hxB, hx0]
      · exact Set.indicator_of_notMem hxB _
    filter_upwards [hf.2 x] with y h₁ hy hB
    rw [hx0', Set.indicator_of_mem (show (⟨y, hy⟩ : U) ∈ {y : U | y.1 ∈ B} from hB)]
    by_cases hyA : y ∈ A
    · rw [h₁ hy hyA, hx0]
    · exact hf.1 _ hyA

/-- Let `A ∩ B` be open in `B` and closed in `A`. This is the morphism `ℚ_A ⟶ ℚ_B` between the
constant sheaves on `A` and `B` extended by zero given by multiplication by the indicator function
of `B`. It is the restriction when `B` is a closed subset of `A`, and the extension by zero when `A`
is an open subset of `B`. -/
def constOnMap {A B : Set Y} (h : Compat A B) : constOn A ⟶ constOn B :=
  ⟨{ app U := ModuleCat.ofHom
      { toFun f := ⟨Set.indicator {y : U.unop | y.1 ∈ B} f.1, f.2.indicator h⟩
        map_add' _ _ := Subtype.ext (Set.indicator_add _ _ _)
        map_smul' r f := Subtype.ext (Set.indicator_const_smul {y : U.unop | y.1 ∈ B} r f.1) }
     naturality _ _ _ := rfl }⟩

private theorem constOn_hom_ext {A B : Set Y} {g g' : constOn A ⟶ constOn B}
    (h : ∀ (U : (Opens Y)ᵒᵖ) (f : constOnSections A U.unop) (x : U.unop),
      ((g.hom.app U).hom f).1 x = ((g'.hom.app U).hom f).1 x) : g = g' := by
  apply Sheaf.hom_ext
  ext U f
  exact Subtype.ext (funext (h U f))

/-- Let `Compat A B`, `Compat B C` and `Compat A C` hold and let `A ∩ C ⊆ B`. The morphisms
`ℚ_A ⟶ ℚ_B` and `ℚ_B ⟶ ℚ_C` given by `constOnMap` compose to the morphism `ℚ_A ⟶ ℚ_C` given by
`constOnMap`, where `ℚ_A` is the constant sheaf on `A` extended by zero. -/
theorem constOnMap_comp {A B C : Set Y} (h₁ : Compat A B) (h₂ : Compat B C) (h₃ : Compat A C)
    (h : A ∩ C ⊆ B) : constOnMap h₁ ≫ constOnMap h₂ = constOnMap h₃ := by
  apply constOn_hom_ext
  intro U f x
  change Set.indicator {y : U.unop | y.1 ∈ C} (Set.indicator {y : U.unop | y.1 ∈ B} f.1) x =
    Set.indicator {y : U.unop | y.1 ∈ C} f.1 x
  by_cases hC : x ∈ {y : U.unop | y.1 ∈ C}
  · rw [Set.indicator_of_mem hC, Set.indicator_of_mem hC]
    by_cases hB : x ∈ {y : U.unop | y.1 ∈ B}
    · rw [Set.indicator_of_mem hB]
    · rw [Set.indicator_of_notMem hB]
      exact (f.2.1 x fun hA => hB (h ⟨hA, hC⟩)).symm
  · rw [Set.indicator_of_notMem hC, Set.indicator_of_notMem hC]

/-- Let `Compat A B` and `Compat B C` hold. If `A ∩ B ∩ C` is empty, the composition of the
morphisms `ℚ_A ⟶ ℚ_B` and `ℚ_B ⟶ ℚ_C` given by `constOnMap` is zero, where `ℚ_A` is the constant
sheaf on `A` extended by zero. -/
theorem constOnMap_comp_eq_zero {A B C : Set Y} (h₁ : Compat A B) (h₂ : Compat B C)
    (h : A ∩ B ∩ C = ∅) : constOnMap h₁ ≫ constOnMap h₂ = 0 := by
  apply constOn_hom_ext
  intro U f x
  change Set.indicator {y : U.unop | y.1 ∈ C} (Set.indicator {y : U.unop | y.1 ∈ B} f.1) x = 0
  by_cases hC : x ∈ {y : U.unop | y.1 ∈ C}
  · rw [Set.indicator_of_mem hC]
    by_cases hB : x ∈ {y : U.unop | y.1 ∈ B}
    · rw [Set.indicator_of_mem hB]
      refine f.2.1 x fun hA => ?_
      have : x.1 ∈ A ∩ B ∩ C := ⟨⟨hA, hB⟩, hC⟩
      rw [h] at this
      exact this
    · rw [Set.indicator_of_notMem hB]
  · rw [Set.indicator_of_notMem hC]

/-- The morphism `ℚ_A ⟶ ℚ_A` given by `constOnMap` is the identity, where `ℚ_A` is the constant
sheaf on `A` extended by zero. -/
theorem constOnMap_id {A : Set Y} (h : Compat A A) : constOnMap h = 𝟙 (constOn A) := by
  apply constOn_hom_ext
  intro U f x
  change Set.indicator {y : U.unop | y.1 ∈ A} f.1 x = f.1 x
  by_cases hA : x ∈ {y : U.unop | y.1 ∈ A}
  · rw [Set.indicator_of_mem hA]
  · rw [Set.indicator_of_notMem hA]
    exact (f.2.1 x hA).symm

/-! ### The short exact sequence of a closed subset -/

/-- The complex `ℚ_{A \ Z} ⟶ ℚ_A ⟶ ℚ_{A ∩ Z}` of constant sheaves extended by zero, for a closed
subset `Z`: the first morphism is the extension by zero and the second one the restriction. -/
def constOnShortComplex (A : Set Y) {Z : Set Y} (hZ : IsClosed Z) :
    ShortComplex (TopCat.Sheaf (ModuleCat.{0} ℚ) Y) :=
  ShortComplex.mk (constOnMap (Compat.of_isOpen (A := A) hZ.isOpen_compl))
    (constOnMap (Compat.of_isClosed (A := A) hZ))
    (constOnMap_comp_eq_zero _ _ (by ext x; simp; tauto))

/-- If a rational function on an open set vanishes off `A`, is locally constant along `A` and is
zero at the points of `A ∩ Z`, it vanishes off `A \ Z` and is locally constant along `A \ Z`. -/
theorem IsConstOn.of_vanishing {A Z : Set Y} {U : Opens Y} {f : U → ℚ}
    (hf : IsConstOn A f) (h0 : ∀ x : U, x.1 ∈ A ∩ Z → f x = 0) : IsConstOn (A ∩ Zᶜ) f := by
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · by_cases hA : x.1 ∈ A
    · exact h0 x ⟨hA, by_contra fun h => hx ⟨hA, h⟩⟩
    · exact hf.1 x hA
  · filter_upwards [hf.2 x] with y h₁ hy hA
    exact h₁ hy hA.1

/-- For a closed subset `Z`, a morphism to `ℚ_A` whose composition with the restriction
`ℚ_A ⟶ ℚ_{A ∩ Z}` vanishes factors through `ℚ_{A \ Z}`. -/
def constOnLift {A Z : Set Y} (hZ : IsClosed Z) {T : TopCat.Sheaf (ModuleCat.{0} ℚ) Y}
    (k : T ⟶ constOn A) (hk : k ≫ constOnMap (Compat.of_isClosed (A := A) hZ) = 0) :
    T ⟶ constOn (A ∩ Zᶜ) :=
  have h (U : (Opens Y)ᵒᵖ) (s : T.obj.obj U) (x : U.unop) (hx : x.1 ∈ A ∩ Z) :
      ((k.hom.app U).hom s).1 x = 0 := by
    have h₁ := congrArg (fun g : T ⟶ constOn (A ∩ Z) => ((g.hom.app U).hom s).1 x) hk
    change Set.indicator {y : U.unop | y.1 ∈ A ∩ Z} ((k.hom.app U).hom s).1 x = 0 at h₁
    rwa [Set.indicator_of_mem (show x ∈ {y : U.unop | y.1 ∈ A ∩ Z} from hx)] at h₁
  ⟨{ app U := ModuleCat.ofHom
      { toFun s := ⟨((k.hom.app U).hom s).1, ((k.hom.app U).hom s).2.of_vanishing (h U s)⟩
        map_add' a b := Subtype.ext (congrArg (fun z : constOnSections A U.unop => z.1)
          ((k.hom.app U).hom.map_add a b))
        map_smul' r a := Subtype.ext (congrArg (fun z : constOnSections A U.unop => z.1)
          ((k.hom.app U).hom.map_smul r a)) }
     naturality U V i := by
      ext s
      exact Subtype.ext (congrArg (fun z : constOnSections A V.unop => z.1)
        (congrArg (fun g : T.obj.obj U ⟶ (constOnPresheaf A).obj V => g.hom s)
          (k.hom.naturality i))) }⟩

private theorem constOnLift_comp {A Z : Set Y} (hZ : IsClosed Z)
    {T : TopCat.Sheaf (ModuleCat.{0} ℚ) Y} (k : T ⟶ constOn A)
    (hk : k ≫ constOnMap (Compat.of_isClosed (A := A) hZ) = 0) :
    constOnLift hZ k hk ≫ constOnMap (Compat.of_isOpen (A := A) hZ.isOpen_compl) = k := by
  apply Sheaf.hom_ext
  ext U s
  apply Subtype.ext
  funext x
  change Set.indicator {y : U.unop | y.1 ∈ A} ((k.hom.app U).hom s).1 x = _
  by_cases hA : x ∈ {y : U.unop | y.1 ∈ A}
  · rw [Set.indicator_of_mem hA]
  · rw [Set.indicator_of_notMem hA]
    exact (((k.hom.app U).hom s).2.1 x hA).symm

private theorem constOnMap_mono {A O : Set Y} (hO : IsOpen O) :
    Mono (constOnMap (Compat.of_isOpen (A := A) hO)) where
  right_cancellation {T} g g' h := by
    apply Sheaf.hom_ext
    ext U s
    apply Subtype.ext
    funext x
    have h₁ := congrArg (fun g : T ⟶ constOn A => ((g.hom.app U).hom s).1 x) h
    change Set.indicator {y : U.unop | y.1 ∈ A} ((g.hom.app U).hom s).1 x =
      Set.indicator {y : U.unop | y.1 ∈ A} ((g'.hom.app U).hom s).1 x at h₁
    by_cases hA : x ∈ {y : U.unop | y.1 ∈ A}
    · rwa [Set.indicator_of_mem hA, Set.indicator_of_mem hA] at h₁
    · exact (((g.hom.app U).hom s).2.1 x fun h => hA h.1).trans
        (((g'.hom.app U).hom s).2.1 x fun h => hA h.1).symm

/-- Let `U` be an open set such that every point of `U` outside `A` has a neighbourhood which does
not meet `A`, and let `c` be a rational number. The function on `U` with value `c` at the points of
`A` and zero elsewhere vanishes off `A` and is locally constant along `A`. -/
theorem isConstOn_indicator_const {A : Set Y} {U : Opens Y}
    (h : ∀ x ∈ U, x ∉ A → ∀ᶠ y in 𝓝 x, y ∉ A) (c : ℚ) :
    IsConstOn A (fun x : U => Set.indicator A (fun _ => c) x.1) := by
  refine ⟨fun x hx => Set.indicator_of_notMem hx _, fun x => ?_⟩
  by_cases hA : x.1 ∈ A
  · refine .of_forall fun y hy hyA => ?_
    change Set.indicator A (fun _ => c) y = Set.indicator A (fun _ => c) x.1
    rw [Set.indicator_of_mem hyA, Set.indicator_of_mem hA]
  · filter_upwards [h x.1 x.2 hA] with y h₁ _ hyA
    exact absurd hyA h₁

private theorem constOnMap_epi {A Z : Set Y} (hZ : IsClosed Z) (hA : IsLocallyClosed A) :
    Epi (constOnMap (Compat.of_isClosed (A := A) hZ)) := by
  have : Sheaf.IsLocallySurjective (constOnMap (Compat.of_isClosed (A := A) hZ)) := by
    refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun U t x hx => ?_
    obtain ⟨O, C, hO, hC, rfl⟩ := hA
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (t.2.2 ⟨x, hx⟩)
    by_cases hxA : x ∈ O ∩ C
    · let V : Opens Y := ⟨W ∩ O, hWo.inter hO⟩ ⊓ U
      refine ⟨V, inf_le_right, ⟨⟨fun y => Set.indicator (O ∩ C) (fun _ => t.1 ⟨x, hx⟩) y.1,
        isConstOn_indicator_const (fun y hy hyA => ?_) _⟩, ?_⟩, ⟨⟨hxW, hxA.1⟩, hx⟩⟩
      · filter_upwards [hC.isOpen_compl.mem_nhds (fun h => hyA ⟨hy.1.2, h⟩)] with z hz h
        exact hz h.2
      · apply Subtype.ext
        funext y
        change Set.indicator {y : V | y.1 ∈ O ∩ C ∩ Z}
          (fun y : V => Set.indicator (O ∩ C) (fun _ => t.1 ⟨x, hx⟩) y.1) y = t.1 ⟨y.1, y.2.2⟩
        by_cases hy : y.1 ∈ O ∩ C ∩ Z
        · rw [Set.indicator_of_mem (show y ∈ {y : V | y.1 ∈ O ∩ C ∩ Z} from hy),
            Set.indicator_of_mem hy.1]
          exact (hW y.1 y.2.1.1 y.2.2 hy).symm
        · rw [Set.indicator_of_notMem (show y ∉ {y : V | y.1 ∈ O ∩ C ∩ Z} from hy)]
          exact (t.2.1 _ hy).symm
    · let V : Opens Y := ⟨W, hWo⟩ ⊓ U
      refine ⟨V, inf_le_right, ⟨0, ?_⟩, ⟨hxW, hx⟩⟩
      apply Subtype.ext
      funext y
      change Set.indicator {y : V | y.1 ∈ O ∩ C ∩ Z} (fun _ => 0) y = t.1 ⟨y.1, y.2.2⟩
      rw [Set.indicator_zero]
      by_cases hy : y.1 ∈ O ∩ C ∩ Z
      · exact ((hW y.1 y.2.1 y.2.2 hy).trans (t.2.1 _ fun h => hxA h.1)).symm
      · exact (t.2.1 _ hy).symm
  exact Sheaf.epi_of_isLocallySurjective _

/-- For a locally closed subset `A` and a closed subset `Z`, the sequence
`0 ⟶ ℚ_{A \ Z} ⟶ ℚ_A ⟶ ℚ_{A ∩ Z} ⟶ 0` of constant sheaves extended by zero is exact. -/
theorem constOnShortComplex_shortExact {A Z : Set Y} (hZ : IsClosed Z) (hA : IsLocallyClosed A) :
    (constOnShortComplex A hZ).ShortExact := by
  have : Mono (constOnShortComplex A hZ).f := constOnMap_mono (A := A) hZ.isOpen_compl
  exact
    { exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _
        fun k hk => ⟨constOnLift hZ k hk, constOnLift_comp hZ k hk⟩)
      mono_f := constOnMap_mono hZ.isOpen_compl
      epi_g := constOnMap_epi hZ hA }

/-! ### Morphisms out of `ℚ_U` for an open set `U` -/

/-- The constant section `1` over an open set `U` of the constant sheaf `ℚ_U` on `U` extended by
zero. -/
def oneOn (U : Opens Y) : constOnSections (U : Set Y) U :=
  ⟨fun _ => 1, fun x hx => absurd x.2 hx, fun _ => .of_forall fun _ _ _ => rfl⟩

/-- The constants on `V` allowed in the presheaf generated by an open set `U`: all of `ℚ` if
`V ≤ U`, and zero otherwise. -/
private def openConstants (U V : Opens Y) : Submodule ℚ ℚ where
  carrier := {c | V ≤ U ∨ c = 0}
  zero_mem' := Or.inr rfl
  add_mem' := by
    rintro a b (h | rfl) (h' | rfl)
    exacts [Or.inl h, Or.inl h, Or.inl h', Or.inr (add_zero 0)]
  smul_mem' := by
    rintro r a (h | rfl)
    exacts [Or.inl h, Or.inr (smul_zero r)]

/-- The presheaf generated by one section over an open set `U`. -/
private def openConstantsPresheaf (U : Opens Y) : TopCat.Presheaf (ModuleCat.{0} ℚ) Y where
  obj V := ModuleCat.of ℚ (openConstants U V.unop)
  map i := ModuleCat.ofHom
    { toFun c := ⟨c.1, c.2.imp_left fun h => i.unop.le.trans h⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison of the presheaf generated by one section over `U` with `ℚ_U`. -/
private def openConstantsMap (U : Opens Y) :
    openConstantsPresheaf U ⟶ constOnPresheaf (U : Set Y) where
  app _ := ModuleCat.ofHom
    { toFun c := ⟨fun _ => c.1, fun x hx => c.2.resolve_left fun h => hx (h x.2),
        fun _ => .of_forall fun _ _ _ => rfl⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  naturality _ _ _ := rfl

private theorem isLocallyInjective_openConstantsMap (U : Opens Y) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) (openConstantsMap U) where
  equalizerSieve_mem {_} a b h := by
    intro x hx
    have hab : a = b := Subtype.ext (congrFun (congrArg Subtype.val h) ⟨x, hx⟩)
    subst hab
    exact ⟨_, 𝟙 _, by simp, hx⟩

private theorem isLocallySurjective_openConstantsMap (U : Opens Y) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) (openConstantsMap U) := by
  refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun V t x hx => ?_
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (t.2.2 ⟨x, hx⟩)
  by_cases hxU : x ∈ U
  · refine ⟨⟨W, hWo⟩ ⊓ V ⊓ U, inf_le_left.trans inf_le_right,
      ⟨⟨t.1 ⟨x, hx⟩, Or.inl inf_le_right⟩, ?_⟩, ⟨⟨hxW, hx⟩, hxU⟩⟩
    apply Subtype.ext
    funext y
    exact (hW y.1 y.2.1.1 y.2.1.2 y.2.2).symm
  · refine ⟨⟨W, hWo⟩ ⊓ V, inf_le_right, ⟨0, ?_⟩, ⟨hxW, hx⟩⟩
    apply Subtype.ext
    funext y
    change 0 = t.1 ⟨y.1, y.2.2⟩
    by_cases hy : y.1 ∈ U
    · exact ((hW y.1 y.2.1 y.2.2 hy).trans (t.2.1 _ hxU)).symm
    · exact (t.2.1 _ hy).symm

/-- The morphism of presheaves determined by a section over `U`. -/
private def openConstantsDesc {U : Opens Y} {F : TopCat.Presheaf (ModuleCat.{0} ℚ) Y}
    (s : F.obj (op U)) : openConstantsPresheaf U ⟶ F := by
  classical
  exact
  { app V := ModuleCat.ofHom
      { toFun c := if h : V.unop ≤ U then c.1 • F.map (homOfLE h).op s else 0
        map_add' a b := by
          split_ifs
          · exact add_smul _ _ _
          · exact (add_zero _).symm
        map_smul' r a := by
          split_ifs
          · exact mul_smul _ _ _
          · exact (smul_zero _).symm }
    naturality V W i := by
      ext c
      change (if h : W.unop ≤ U then c.1 • F.map (homOfLE h).op s else 0) =
        F.map i (if h : V.unop ≤ U then c.1 • F.map (homOfLE h).op s else 0)
      by_cases h : V.unop ≤ U
      · rw [dite_eq_left h, dite_eq_left (i.unop.le.trans h), map_smul,
          ← ConcreteCategory.comp_apply, ← F.map_comp]
        rfl
      · rw [dite_eq_right h, map_zero, c.2.resolve_left h]
        split_ifs
        · exact zero_smul _ _
        · rfl }

private theorem openConstantsMap_mem_W (U : Opens Y) :
    (Opens.grothendieckTopology Y).W (openConstantsMap U) := by
  have := isLocallyInjective_openConstantsMap U
  have := isLocallySurjective_openConstantsMap U
  exact (Opens.grothendieckTopology Y).W_of_isLocallyBijective _

/-- Let `U` be an open set and `ℚ_U` the constant sheaf on `U` extended by zero. A morphism from
`ℚ_U` to a sheaf `F` of rational vector spaces is determined by the image of the constant section
`1` over `U`. -/
theorem constOn_hom_ext_of_open {U : Opens Y} {F : TopCat.Sheaf (ModuleCat.{0} ℚ) Y}
    {φ ψ : constOn (U : Set Y) ⟶ F}
    (h : (φ.hom.app (op U)).hom (oneOn U) = (ψ.hom.app (op U)).hom (oneOn U)) : φ = ψ := by
  apply Sheaf.hom_ext
  apply (openConstantsMap_mem_W U F.obj F.property).1
  have key (χ : constOn (U : Set Y) ⟶ F) (V : (Opens Y)ᵒᵖ) (c : openConstants U V.unop)
      (hV : V.unop ≤ U) : (openConstantsMap U ≫ χ.hom).app V c =
        c.1 • F.obj.map (homOfLE hV).op ((χ.hom.app (op U)).hom (oneOn U)) := by
    have h₁ := ConcreteCategory.congr_hom (χ.hom.naturality (homOfLE hV).op) (oneOn U)
    refine Eq.trans ?_ (congrArg (c.1 • ·) h₁)
    change (χ.hom.app V).hom _ = c.1 • (χ.hom.app V).hom _
    rw [← map_smul]
    refine congrArg (χ.hom.app V).hom (Subtype.ext (funext fun x => ?_))
    exact (mul_one _).symm
  ext V c
  by_cases hV : V.unop ≤ U
  · exact (key φ V c hV).trans ((congrArg (fun z => c.1 • F.obj.map (homOfLE hV).op z) h).trans
      (key ψ V c hV).symm)
  · have hc : c = 0 := Subtype.ext (c.2.resolve_left hV)
    rw [hc, map_zero, map_zero]

/-- Let `U` be an open set and `ℚ_U` the constant sheaf on `U` extended by zero. Every section over
`U` of a sheaf `F` of rational vector spaces is the image of the constant section `1` under a
morphism `ℚ_U ⟶ F`. -/
theorem exists_constOn_hom {U : Opens Y} {F : TopCat.Sheaf (ModuleCat.{0} ℚ) Y}
    (s : F.obj.obj (op U)) :
    ∃ φ : constOn (U : Set Y) ⟶ F, (φ.hom.app (op U)).hom (oneOn U) = s := by
  obtain ⟨g, hg⟩ := (openConstantsMap_mem_W U F.obj F.property).2 (openConstantsDesc s)
  refine ⟨⟨g⟩, ?_⟩
  let c : openConstants U U := ⟨1, Or.inl le_rfl⟩
  have h₁ : (((openConstantsMap U ≫ g).app (op U)).hom c) =
      ((openConstantsDesc s).app (op U)).hom c := by
    rw [← hg]
  refine Eq.trans h₁ ?_
  classical
  change (if h : U ≤ U then (1 : ℚ) • F.obj.map (homOfLE h).op s else 0) = s
  rw [dite_eq_left le_rfl, one_smul]
  exact ConcreteCategory.congr_hom (F.obj.map_id (op U)) s

/-! ### Closed embeddings -/

section ClosedEmbedding

variable {Y' : TopCat.{0}} (f : Y ⟶ Y') (hf : IsClosedEmbedding f)

/-- The function on `V` which vanishes off the range of `f` and takes the value `g(y)` at
`f(y)`. -/
private def extendSection {V : Opens Y'} (g : (Opens.map f).obj V → ℚ) : V → ℚ := by
  classical
  exact fun z => if h : ∃ y : Y, f y = z.1 then
    g ⟨h.choose, show f h.choose ∈ V by rw [h.choose_spec]; exact z.2⟩ else 0

include hf in
private theorem extendSection_apply {V : Opens Y'} (g : (Opens.map f).obj V → ℚ)
    (y : (Opens.map f).obj V) : extendSection f g ⟨f y.1, y.2⟩ = g y := by
  have h : ∃ y' : Y, f y' = f y.1 := ⟨y.1, rfl⟩
  unfold extendSection
  rw [dite_eq_left h]
  exact congrArg g (Subtype.ext (hf.injective h.choose_spec))

private theorem extendSection_of_notMem {V : Opens Y'} (g : (Opens.map f).obj V → ℚ)
    (z : V) (hz : z.1 ∉ Set.range f) : extendSection f g z = 0 := by
  unfold extendSection
  exact dite_eq_right hz

include hf in
private theorem IsConstOn.extend {A : Set Y} {V : Opens Y'} {g : (Opens.map f).obj V → ℚ}
    (hg : IsConstOn A g) : IsConstOn (f '' A) (extendSection f g) := by
  refine ⟨fun z hz => ?_, fun z => ?_⟩
  · by_cases h : z.1 ∈ Set.range f
    · obtain ⟨y, hy⟩ := h
      obtain ⟨z, hzV⟩ := z
      subst hy
      refine (extendSection_apply f hf g ⟨y, hzV⟩).trans (hg.1 _ fun hA => hz ⟨y, hA, rfl⟩)
    · exact extendSection_of_notMem f g z h
  · by_cases h : z.1 ∈ Set.range f
    · obtain ⟨y, hy⟩ := h
      obtain ⟨z, hzV⟩ := z
      subst hy
      have h₁ := hg.2 ⟨y, hzV⟩
      rw [hf.isInducing.nhds_eq_comap, Filter.eventually_comap] at h₁
      filter_upwards [h₁] with w hw hwV hwA
      obtain ⟨a, haA, rfl⟩ := hwA
      exact ((extendSection_apply f hf g ⟨a, hwV⟩).trans (hw a rfl hwV haA)).trans
        (extendSection_apply f hf g ⟨y, hzV⟩).symm
    · filter_upwards [hf.isClosed_range.isOpen_compl.mem_nhds h] with w hw _ hwA
      exact absurd (Set.image_subset_range _ _ hwA) hw

/-- Let `f` be an injective continuous map. If a rational function `g` on an open set `V` vanishes
off `f(A)` and is locally constant along `f(A)`, the function `g ∘ f` on `f⁻¹(V)` vanishes off `A`
and is locally constant along `A`. -/
theorem IsConstOn.comp {A : Set Y} {V : Opens Y'} {g : V → ℚ} (hinj : Function.Injective f)
    (hg : IsConstOn (f '' A) g) :
    IsConstOn A (fun y : (Opens.map f).obj V => g ⟨f y.1, y.2⟩) := by
  refine ⟨fun y hy => hg.1 _ fun h => hy ?_, fun y => ?_⟩
  · obtain ⟨a, ha, hay⟩ := h
    exact hinj hay ▸ ha
  · filter_upwards [f.hom.continuous.tendsto y.1 (hg.2 ⟨f y.1, y.2⟩)] with a ha haV haA
    exact ha haV ⟨a, haA, rfl⟩

/-- For an injective continuous map `f`, the morphism `ℚ_{f(A)} ⟶ f_* ℚ_A` between constant sheaves
extended by zero given by composition of functions with `f`. -/
def constOnToPushforward (hinj : Function.Injective f) (A : Set Y) :
    constOn (f '' A) ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) f).obj (constOn A) :=
  ⟨{ app V := ModuleCat.ofHom (X := constOnSections (f '' A) V.unop)
      (Y := constOnSections A ((Opens.map f).obj V.unop))
      { toFun g := ⟨fun y => g.1 ⟨f y.1, y.2⟩, g.2.comp f hinj⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
     naturality _ _ _ := rfl }⟩

include hf in
/-- For a closed embedding `f`, the morphism `ℚ_{f(A)} ⟶ f_* ℚ_A` between constant sheaves extended
by zero given by composition of functions with `f` is an isomorphism. -/
theorem isIso_constOnToPushforward (A : Set Y) :
    IsIso (constOnToPushforward f hf.injective A) := by
  have h (V : (Opens Y')ᵒᵖ) : IsIso ((constOnToPushforward f hf.injective A).hom.app V) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun g g' h => ?_, fun g => ?_⟩
    · apply Subtype.ext
      funext z
      by_cases hz : z.1 ∈ Set.range f
      · obtain ⟨y, hy⟩ := hz
        obtain ⟨z, hzV⟩ := z
        subst hy
        exact congrFun (congrArg (fun k : constOnSections A ((Opens.map f).obj V.unop) => k.1) h)
          ⟨y, hzV⟩
      · have hz' : z.1 ∉ f '' A := fun h => hz (Set.image_subset_range _ _ h)
        exact (g.2.1 z hz').trans (g'.2.1 z hz').symm
    · refine ⟨⟨extendSection f g.1, g.2.extend f hf⟩, Subtype.ext (funext fun y => ?_)⟩
      exact extendSection_apply f hf g.1 y
  have h' : ∀ V, IsIso (((sheafToPresheaf _ _).map
    (constOnToPushforward f hf.injective A)).app V) := h
  have : IsIso ((sheafToPresheaf _ _).map (constOnToPushforward f hf.injective A)) :=
    NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

/-- For a closed embedding `f`, the direct image of the constant sheaf on `A` extended by zero is
isomorphic to the constant sheaf on `f(A)` extended by zero. -/
def constOnPushforwardIso (A : Set Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) f).obj (constOn A) ≅ constOn (f '' A) :=
  letI := isIso_constOnToPushforward f hf A
  (asIso (constOnToPushforward f hf.injective A)).symm

private theorem constOnPushforwardIso_comp (A : Set Y) :
    (constOnPushforwardIso f hf A).hom ≫ constOnToPushforward f hf.injective A = 𝟙 _ :=
  letI := isIso_constOnToPushforward f hf A
  (asIso (constOnToPushforward f hf.injective A)).inv_hom_id

private theorem constOnPushforwardIso_apply (A : Set Y) (V : (Opens Y')ᵒᵖ)
    (s : constOnSections A ((Opens.map f).obj V.unop)) (y : (Opens.map f).obj V.unop) :
    (((constOnPushforwardIso f hf A).hom.hom.app V).hom s : constOnSections (f '' A) V.unop).1
      ⟨f y.1, y.2⟩ = s.1 y := by
  have h := congrArg (fun k : (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) f).obj (constOn A) ⟶
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) f).obj (constOn A) =>
      ((k.hom.app V).hom s : constOnSections A ((Opens.map f).obj V.unop)).1 y)
    (constOnPushforwardIso_comp f hf A)
  exact h

/-- For closed embeddings `f` and `g`, the morphism `(g ∘ f)_* ℚ_A ⟶ ℚ_C` obtained through
`g_* ℚ_B` is the one obtained from `(g ∘ f)_* ℚ_A ≅ ℚ_{g(f(A))}`, if `g(f(A)) ∩ C` lies in
`g(B)`. -/
theorem pushforwardIso_comp_map {Y'' : TopCat.{0}} {g : Y' ⟶ Y''} (hg : IsClosedEmbedding g)
    (hfg : IsClosedEmbedding (f ≫ g)) {A : Set Y} {B : Set Y'} {C : Set Y''}
    (h₁ : Compat (f '' A) B) (h₂ : Compat (g '' B) C) (h₃ : Compat ((f ≫ g) '' A) C)
    (h : (f ≫ g) '' A ∩ C ⊆ g '' B) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) g).map
        ((constOnPushforwardIso f hf A).hom ≫ constOnMap h₁) ≫
      (constOnPushforwardIso g hg B).hom ≫ constOnMap h₂ =
    (show (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) g).obj
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) f).obj (constOn A)) ⟶ constOn C from
      (constOnPushforwardIso (f ≫ g) hfg A).hom ≫ constOnMap h₃) := by
  apply Sheaf.hom_ext
  ext V s
  apply Subtype.ext
  funext z
  let s₀ : constOnSections A ((Opens.map (f ≫ g)).obj V.unop) := s
  let s₁ : constOnSections (f '' A) ((Opens.map g).obj V.unop) :=
    ((constOnPushforwardIso f hf A).hom.hom.app (op ((Opens.map g).obj V.unop))).hom s₀
  let s₂ : constOnSections B ((Opens.map g).obj V.unop) :=
    ((constOnMap h₁).hom.app (op ((Opens.map g).obj V.unop))).hom s₁
  let s₃ : constOnSections (g '' B) V.unop :=
    ((constOnPushforwardIso g hg B).hom.hom.app V).hom s₂
  let t : constOnSections ((f ≫ g) '' A) V.unop :=
    ((constOnPushforwardIso (f ≫ g) hfg A).hom.hom.app V).hom s₀
  change Set.indicator {z : V.unop | z.1 ∈ C} s₃.1 z = Set.indicator {z : V.unop | z.1 ∈ C} t.1 z
  by_cases hzC : z ∈ {z : V.unop | z.1 ∈ C}
  · rw [Set.indicator_of_mem hzC, Set.indicator_of_mem hzC]
    obtain ⟨z, hzV⟩ := z
    by_cases hzA : z ∈ (f ≫ g) '' A
    · obtain ⟨y', hy'B, hy'⟩ := h ⟨hzA, hzC⟩
      obtain ⟨y, hyA, hy⟩ := hzA
      subst hy
      obtain rfl : y' = f y := hg.injective hy'
      have e₁ : t.1 ⟨(f ≫ g) y, hzV⟩ = s₀.1 ⟨y, hzV⟩ :=
        constOnPushforwardIso_apply (f ≫ g) hfg A V s₀ ⟨y, hzV⟩
      have e₂ : s₃.1 ⟨(f ≫ g) y, hzV⟩ = s₂.1 ⟨f y, hzV⟩ :=
        constOnPushforwardIso_apply g hg B V s₂ ⟨f y, hzV⟩
      have e₃ : s₂.1 ⟨f y, hzV⟩ = s₁.1 ⟨f y, hzV⟩ :=
        Set.indicator_of_mem (show (⟨f y, hzV⟩ : (Opens.map g).obj V.unop) ∈
          {y : (Opens.map g).obj V.unop | y.1 ∈ B} from hy'B) _
      have e₄ : s₁.1 ⟨f y, hzV⟩ = s₀.1 ⟨y, hzV⟩ :=
        constOnPushforwardIso_apply f hf A (op ((Opens.map g).obj V.unop)) s₀ ⟨y, hzV⟩
      rw [e₁, e₂, e₃, e₄]
    · rw [t.2.1 ⟨z, hzV⟩ hzA]
      by_cases hzB : z ∈ g '' B
      · obtain ⟨y', hy'B, rfl⟩ := hzB
        have e₂ : s₃.1 ⟨g y', hzV⟩ = s₂.1 ⟨y', hzV⟩ :=
          constOnPushforwardIso_apply g hg B V s₂ ⟨y', hzV⟩
        have e₃ : s₂.1 ⟨y', hzV⟩ = s₁.1 ⟨y', hzV⟩ :=
          Set.indicator_of_mem (show (⟨y', hzV⟩ : (Opens.map g).obj V.unop) ∈
            {y : (Opens.map g).obj V.unop | y.1 ∈ B} from hy'B) _
        rw [e₂, e₃]
        refine s₁.2.1 ⟨y', hzV⟩ fun hA => hzA ?_
        obtain ⟨y, hy, hyy⟩ := hA
        exact ⟨y, hy, congrArg g hyy⟩
      · exact s₃.2.1 ⟨z, hzV⟩ hzB
  · rw [Set.indicator_of_notMem hzC, Set.indicator_of_notMem hzC]

end ClosedEmbedding

end MathlibExt.Topology.Sheaves
