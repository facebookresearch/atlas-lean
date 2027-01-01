/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.SubspaceSpecialisation
public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.ExpandingSpaces
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public noncomputable section

/-!
# Limits of linear maps modulo a moving subspace
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open Module MathlibExt.RingTheory.Specialisation.Internal

universe u
variable {k K ι V B N : Type u} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  [AddCommGroup B] [Module k B] [Module K B] [IsScalarTower k K B]
  [AddCommGroup N] [Module k N]

omit [IsScalarTower k K V] in
-- Limits of linear maps modulo subspaces extend across the span over the larger field.
theorem exists_extension_mod_limit (L : ScalarLimit k ι) (P : Submodule k V)
    (hP : Submodule.span K (P : Set V) = ⊤) (R : ι → Submodule K B)
    (g : ι → V →ₗ[K] B) (E : P →ₗ[k] B)
    (h : ∀ x : P, ∃ y : ι → B, (∀ i, y i + g i x.val ∈ R i) ∧ L.Tends y (E x)) :
    ∃ F : V →ₗ[K] B, ∀ x : P, E x - F x.val ∈ L.limitK R := by
  let S : Submodule K (V × B) :=
    { carrier := {z | ∃ y : ι → B, (∀ i, y i + g i z.1 ∈ R i) ∧ L.Tends y z.2}
      zero_mem' := ⟨fun _ ↦ 0, fun i ↦ by simp, .const _⟩
      add_mem' := by
        rintro a b ⟨y, hy, ht⟩ ⟨z, hz, hu⟩
        refine ⟨_, ?_, ht.add hu⟩
        intro i
        simp only [Prod.fst_add, map_add, add_add_add_comm (y i) (z i)]
        exact (R i).add_mem (hy i) (hz i)
      smul_mem' := by
        rintro a b ⟨y, hy, ht⟩
        refine ⟨_, ?_, ht.smulK a⟩
        intro i
        simp only [Prod.smul_fst, map_smul, ← smul_add]
        exact (R i).smul_mem _ (hy i) }
  let π := (LinearMap.fst K V B).domRestrict S
  have hπ : LinearMap.range π = ⊤ := by
    apply top_unique
    rw [← hP]
    refine Submodule.span_le.mpr (fun v hv ↦ ?_)
    exact ⟨⟨(v, E ⟨v, hv⟩), h ⟨v, hv⟩⟩, rfl⟩
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective π hπ
  let F := (LinearMap.snd K V B).comp (S.subtype.comp s)
  refine ⟨F, fun x ↦ ?_⟩
  have h1 : (x.val, E x) ∈ S := h x
  have h2 : (x.val, F x.val) ∈ S := by
    have he : (s x.val).val = (x.val, F x.val) := Prod.ext (LinearMap.congr_fun hs x.val) rfl
    exact he ▸ (s x.val).property
  have h3 : (0, E x - F x.val) ∈ S := by
    simpa only [Prod.mk_sub_mk, sub_self] using S.sub_mem h1 h2
  obtain ⟨y, hy, ht⟩ := h3
  exact ⟨y, fun i ↦ by simpa using hy i, ht⟩

variable {P : Submodule k V}

-- A family of approximate columns, evaluated on the prescribed generating subspace.
def onSections (P : Submodule k V) (J : N →ₗ[k] V →ₗ[K] B) : N →ₗ[k] P →ₗ[k] B where
  toFun w := ((J w).restrictScalars k).domRestrict P
  map_add' u v := by ext x; simp
  map_smul' a u := by ext x; simp

-- Subspace of directions for which every approximate column lands in the given subspace.
def directions (P : Submodule k V) (U : Submodule k B) (J : N →ₗ[k] V →ₗ[K] B) :
    Submodule k N where
  carrier := {w | ∀ x : P, J w x.val ∈ U}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro w z hw hz x
    rw [map_add, LinearMap.add_apply]
    exact U.add_mem (hw x) (hz x)
  smul_mem' := by
    intro c w hw x
    rw [map_smul, LinearMap.smul_apply]
    exact U.smul_mem c (hw x)

-- The simultaneous rescaling of lifts and displacement from the approximate columns.
def rescale (P : Submodule k V) (U : Submodule k B) (J : N →ₗ[k] V →ₗ[K] B) (a : k) :
    ((P →ₗ[k] U) × N) →ₗ[k] ((P →ₗ[k] B) × N) where
  toFun x := (U.subtype.comp x.1 - onSections P J x.2, a • x.2)
  map_add' x y := by
    ext v <;> simp [smul_add, add_sub_add_comm]
  map_smul' c x := by
    ext v <;> simp [smul_sub, smul_comm a c]

private theorem rescale_injective (U : Submodule k B) (J : N →ₗ[k] V →ₗ[K] B)
    {a : k} (ha : a ≠ 0) : Function.Injective (rescale P U J a) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  rintro ⟨f, w⟩ h
  have h0 : (U.subtype.comp f - onSections P J w, a • w) = 0 := h
  have hw : w = 0 := (smul_eq_zero.mp (show a • w = 0 from congrArg Prod.snd h0)).resolve_left ha
  subst w
  simp only [map_zero, sub_zero, Prod.mk_eq_zero] at h0
  refine Prod.ext ?_ rfl
  change f = 0
  ext x
  exact LinearMap.congr_fun h0.1 x

variable [FiniteDimensional k P] [FiniteDimensional k N]

private theorem ker_rescale_dim (U : Submodule k B) [FiniteDimensional k U]
    (J : N →ₗ[k] V →ₗ[K] B) :
    finrank k (directions P U J) ≤ finrank k (LinearMap.ker (rescale P U J 0)) := by
  let W := directions P U J
  let g : W →ₗ[k] ((P →ₗ[k] U) × N) :=
    { toFun := fun w ↦ ((onSections P J w.val).codRestrict U w.property, w.val)
      map_add' := by
        intro x y
        refine Prod.ext ?_ rfl
        ext v
        simp
        rfl
      map_smul' := by
        intro c x
        refine Prod.ext ?_ rfl
        ext v
        simp
        rfl }
  have hg : ∀ w, g w ∈ LinearMap.ker (rescale P U J 0) := by
    intro w
    rw [LinearMap.mem_ker]
    refine Prod.ext ?_ (zero_smul k w.val)
    exact sub_eq_zero.mpr rfl
  let g' := g.codRestrict _ hg
  have hin : Function.Injective g' := by
    intro w v he
    exact Subtype.ext (congrArg (fun z : LinearMap.ker (rescale P U J 0) ↦ z.val.2) he)
  exact LinearMap.finrank_le_finrank_of_injective hin

omit [FiniteDimensional k P] [FiniteDimensional k N] in
private theorem range_rescale_aux {D U : Submodule k B} (h : U ≤ D)
    {J : N →ₗ[k] V →ₗ[K] B} (hJ : ∀ w, ∀ x : P, J w x.val ∈ D) (a : k) :
    LinearMap.range (rescale P U J a) ≤
      LinearMap.range (rescale P D (0 : N →ₗ[k] V →ₗ[K] B) 1) := by
  rintro _ ⟨⟨f, w⟩, rfl⟩
  let E := U.subtype.comp f - onSections P J w
  let f' := E.codRestrict D (fun x ↦ D.sub_mem (h (f x).property) (hJ w x))
  refine ⟨(f', a • w), Prod.ext ?_ (one_smul k _)⟩
  change D.subtype.comp f' - onSections P 0 (a • w) = E
  have he : onSections P (0 : N →ₗ[k] V →ₗ[K] B) (a • w) = 0 := by ext; simp [onSections]
  rw [he, sub_zero]
  rfl

-- Space of simultaneous limits of the approximate columns and their discrepancies.
def displacements (L : ScalarLimit k ι) (P : Submodule k V) (U : ι → Submodule k B)
    (J : ι → N →ₗ[k] V →ₗ[K] B) (a : ι → k) : Submodule k ((P →ₗ[k] B) × N) :=
  L.limit (fun i ↦ LinearMap.range (rescale P (U i) (J i) (a i)))

omit [FiniteDimensional k P] [FiniteDimensional k N] in
-- Extracting the two components of a limiting displacement.
theorem displacements_mem {L : ScalarLimit k ι} {U : ι → Submodule k B}
    {J : ι → N →ₗ[k] V →ₗ[K] B} {a : ι → k} {E : P →ₗ[k] B} {w : N}
    (h : (E, w) ∈ displacements L P U J a) :
    ∃ (v : ι → N) (F : ι → P →ₗ[k] B), L.Tends (fun i ↦ a i • v i) w ∧
      (∀ x, L.Tends (fun i ↦ F i x) (E x)) ∧
      (∀ i, ∀ x : P, F i x + J i (v i) x.val ∈ U i) := by
  obtain ⟨z, hz, ht⟩ := h
  choose p hp using hz
  let F := fun i ↦ (z i).1
  refine ⟨fun i ↦ (p i).2, F, ?_, fun x ↦ ?_, fun i x ↦ ?_⟩
  · have he : (fun i ↦ a i • (p i).2) = fun i ↦ (z i).2 :=
      funext fun i ↦ congrArg Prod.snd (hp i)
    rw [he]
    exact ht.map (LinearMap.snd k _ _)
  · let eval : (P →ₗ[k] B) →ₗ[k] B := LinearMap.applyₗ x
    exact ht.map (eval.comp (LinearMap.fst k _ _))
  · change (z i).1 x + _ ∈ U i
    rw [← hp]
    change ((p i).1 x).val - J i (p i).2 x.val + J i (p i).2 x.val ∈ U i
    rw [sub_add_cancel]
    exact ((p i).1 x).property

-- If the vertical displacements are the trivial ones, every direction lifts for nonzero `a i`, when
-- the `U i` lie in a fixed finite-dimensional subspace and have dimension at least that of their
-- limit, and limiting displacements have limiting directions.
theorem directions_lift (L : ScalarLimit k ι) (U : ι → Submodule k B) (D : Submodule k B)
    [FiniteDimensional k D] (hD : ∀ i, U i ≤ D)
    (J : ι → N →ₗ[k] V →ₗ[K] B) (J₀ : N →ₗ[k] V →ₗ[K] B)
    (hJ : ∀ i w, ∀ x : P, J i w x.val ∈ D) (a : ι → k) (ha : ∀ i, a i ≠ 0)
    (hdim : ∀ i, finrank k (L.limit U) ≤ finrank k (U i))
    (hdir : ∀ E w, (E, w) ∈ displacements L P U J a → w ∈ directions P (L.limit U) J₀)
    (hvert : ∀ E, (E, 0) ∈ displacements L P U J a →
      ∃ w, ∀ x : P, E x + J₀ w x.val ∈ L.limit U) :
    ∀ w ∈ directions P (L.limit U) J₀, ∃ E, (E, w) ∈ displacements L P U J a := by
  let M := displacements L P U J a
  let X := L.limit U
  let W := directions P X J₀
  let A := rescale P X J₀ 0
  let p := LinearMap.snd k (P →ₗ[k] B) N
  have : FiniteDimensional k X := Submodule.finiteDimensional_of_le (L.limit_le hD)
  have hle := fun i ↦ range_rescale_aux (hD i) (hJ i) (a i)
  have : FiniteDimensional k M := Submodule.finiteDimensional_of_le (L.limit_le hle)
  have hm : finrank k ((P →ₗ[k] X) × N) ≤ finrank k M := by
    refine L.le_finrank_limit hle _ (fun i ↦ ?_)
    have : FiniteDimensional k (U i) := Submodule.finiteDimensional_of_le (hD i)
    rw [LinearMap.finrank_range_of_inj (rescale_injective _ _ (ha i)), finrank_prod, finrank_prod,
      finrank_linearMap, finrank_linearMap]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hdim i)) le_rfl
  have hv : M ⊓ LinearMap.ker p ≤ LinearMap.range A := by
    rintro ⟨E, w⟩ ⟨hm', hw⟩
    change w = 0 at hw
    subst w
    obtain ⟨v, hv⟩ := hvert E hm'
    let f := (E + onSections P J₀ v).codRestrict X hv
    refine ⟨(f, v), Prod.ext ?_ (zero_smul k _)⟩
    change E + onSections P J₀ v - onSections P J₀ v = E
    exact add_sub_cancel_right _ _
  have hp : M.map p ≤ W := by
    rintro _ ⟨⟨E, w⟩, h, rfl⟩
    exact hdir E w h
  have he : M.map p = W := by
    apply Submodule.eq_of_le_of_finrank_le hp
    have h1 := map_inf_ker_dim M p
    have h2 := A.finrank_range_add_finrank_ker
    have h3 : finrank k W ≤ finrank k (LinearMap.ker A) := ker_rescale_dim X J₀
    have h4 := Submodule.finrank_mono hv
    omega
  intro w hw
  obtain ⟨⟨E, v⟩, hE, hv⟩ := (show w ∈ M.map p by rw [he]; exact hw)
  exact ⟨E, (show v = w from hv) ▸ hE⟩

end MathlibExt.LinearAlgebra.SectionPencil.Internal
