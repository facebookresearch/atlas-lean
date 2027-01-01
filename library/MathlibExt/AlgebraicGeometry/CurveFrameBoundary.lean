/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
public import MathlibExt.Topology.KrullDimensionOne
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Frames away from finitely many points on a curve

Choose disjoint frame neighborhoods meeting every component. On an affine
neighborhood of each remaining point, prime avoidance and shrinking make the
punctured neighborhood a single basic open. No regularity is needed.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Set
open AlgebraicGeometry.Scheme.Modules

namespace MathlibExt.AlgebraicGeometry.CurveFrameBoundary

open CoherentCurveLinearSeries

universe u

section Topology

variable {Y : Type u} [TopologicalSpace Y] [NoetherianSpace Y]

private lemma meets {U : Set Y} (h : Dense U) (Z : irreducibleComponents Y) :
    ∃ y ∈ Z.val, y ∈ U := by
  obtain ⟨W, ho, hn, hw⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ Z.property
  obtain ⟨y, hy, hy'⟩ := h.inter_open_nonempty W ho hn
  exact ⟨y, hw hy, hy'⟩

omit [NoetherianSpace Y] in
private lemma dense_of_meets {U : Set Y} (ho : IsOpen U)
    (h : ∀ Z : irreducibleComponents Y, ∃ y ∈ Z.val, y ∈ U) : Dense U := by
  intro y
  let Z : irreducibleComponents Y := ⟨_, irreducibleComponent_mem_irreducibleComponents y⟩
  obtain ⟨z, hz, hz'⟩ := h Z
  exact closure_mono inter_subset_right
    (subset_closure_inter_of_isPreirreducible_of_isOpen Z.property.1.2 ho
      ⟨z, hz, hz'⟩ mem_irreducibleComponent)

private lemma finite_compl [T0Space Y] (hd : topologicalKrullDim Y ≤ 1)
    {U : Set Y} (ho : IsOpen U) (h : Dense U) :
    Uᶜ.Finite ∧ ∀ y ∉ U, IsClosed ({y} : Set Y) := by
  have small (Z : irreducibleComponents Y) :
      (Z.val ∩ Uᶜ).Finite ∧ ∀ y ∈ Z.val, y ∉ U → IsClosed ({y} : Set Y) := by
    have : IrreducibleSpace Z.val := Subtype.irreducibleSpace Z.property.1
    have hdim := (topologicalKrullDim_subspace_le Y Z.val).trans hd
    obtain ⟨z, hz, hzu⟩ := meets h Z
    have hf := finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one hdim
      (ho.isClosed_compl.preimage continuous_subtype_val) (fun he ↦
        (show (⟨z, hz⟩ : Z.val) ∈ Subtype.val ⁻¹' Uᶜ from he.symm ▸ mem_univ _) hzu)
    refine ⟨(hf.image Subtype.val).subset (fun y hy ↦ ⟨⟨y, hy.1⟩, hy.2, rfl⟩), ?_⟩
    intro y hy hyu
    rcases isClosed_singleton_or_isGenericPoint_of_topologicalKrullDim_le_one hdim
        ⟨y, hy⟩ with hc | hg
    · have e := (isClosed_of_mem_irreducibleComponents _ Z.property).isClosedEmbedding_subtypeVal
      simpa using e.isClosedMap _ hc
    · exact (hyu ((hg.mem_open_set_iff (ho.preimage continuous_subtype_val)).mpr
        ⟨⟨z, hz⟩, trivial, hzu⟩)).elim
  have : Finite (irreducibleComponents Y) := NoetherianSpace.finite_irreducibleComponents
  refine ⟨(Set.finite_iUnion fun Z ↦ (small Z).1).subset ?_, ?_⟩
  · intro y hy
    exact mem_iUnion.mpr ⟨⟨_, irreducibleComponent_mem_irreducibleComponents y⟩,
      mem_irreducibleComponent, hy⟩
  · intro y hy
    exact (small ⟨_, irreducibleComponent_mem_irreducibleComponents y⟩).2 y
      mem_irreducibleComponent hy

omit [NoetherianSpace Y] in
private lemma open_away {S : Set Y} (hf : S.Finite)
    (hc : ∀ y ∈ S, IsClosed ({y} : Set Y)) (x : Y) : IsOpen (S \ {x})ᶜ := by
  have h := (hf.sdiff (t := {x})).isClosed_biUnion (f := fun y ↦ {y}) fun y hy ↦ hc y hy.1
  rw [Set.biUnion_of_singleton] at h
  exact h.isOpen_compl

end Topology

variable {X : Scheme.{u}} {L M : X.Modules} {U V : X.Opens}

private lemma dense_basicOpen [NoetherianSpace X] (hu : Dense (U : Set X))
    (hv : IsAffineOpen V) (x : V) (hx : x.val ∉ U) :
    ∃ s : Γ(X, V), x.val ∉ X.basicOpen s ∧
      Dense ((Subtype.val : V → X) ⁻¹' (X.basicOpen s : Set X)) := by
  have : NoetherianSpace ↥V := V.isOpen.isOpenEmbedding_subtypeVal.isInducing.noetherianSpace
  have h := hu.preimage V.isOpen.isOpenMap_subtype_val
  choose y hy hyu using meets h
  have : Finite (irreducibleComponents ↥V) :=
    NoetherianSpace.finite_irreducibleComponents (α := ↥V)
  let S := Set.range y
  let p (z : V) := (hv.primeIdealOf z).asIdeal
  have hn : ¬ (p x : Set Γ(X, V)) ⊆ ⋃ z ∈ S, (p z : Set Γ(X, V)) := by
    rw [Ideal.subset_union_prime_finite (Set.finite_range y) x x
      (fun z _ _ _ ↦ (hv.primeIdealOf z).isPrime)]
    rintro ⟨_, ⟨Z, rfl⟩, hl⟩
    obtain ⟨t, ht, hm⟩ := hv.exists_basicOpen_le (V := U) ⟨_, hyu Z⟩ (y Z).property
    apply (hv.mem_basicOpen_iff_notMem_primeIdealOf (y Z) t).mp hm
    apply hl
    by_contra h'
    exact hx (ht ((hv.mem_basicOpen_iff_notMem_primeIdealOf x t).mpr h'))
  obtain ⟨s, hs, hn⟩ := Set.not_subset.mp hn
  refine ⟨s, fun h' ↦ (hv.mem_basicOpen_iff_notMem_primeIdealOf x s).mp h' hs,
    dense_of_meets ((X.basicOpen s).isOpen.preimage continuous_subtype_val) fun Z ↦
      ⟨y Z, hy Z, (hv.mem_basicOpen_iff_notMem_primeIdealOf (y Z) s).mpr ?_⟩⟩
  exact fun hz ↦ hn (mem_biUnion (mem_range_self Z) hz)

private lemma puncture [NoetherianSpace X] (hd : topologicalKrullDim X ≤ 1)
    (hu : Dense (U : Set X)) (hv : IsAffineOpen V) (x : V) (hx : x.val ∉ U) :
    ∃ W : X.Opens, W ≤ V ∧ x.val ∈ W ∧ IsAffineOpen W ∧
      ∃ s : Γ(X, W), ∀ y ∈ W, y ∈ X.basicOpen s ↔ y ≠ x.val := by
  obtain ⟨s, hs, hD⟩ := dense_basicOpen hu hv x hx
  have : NoetherianSpace ↥V := V.isOpen.isOpenEmbedding_subtypeVal.isInducing.noetherianSpace
  obtain ⟨hf, hc⟩ := finite_compl ((topologicalKrullDim_subspace_le X V).trans hd)
    ((X.basicOpen s).isOpen.preimage continuous_subtype_val) hD
  let D : Set V := (Subtype.val ⁻¹' (X.basicOpen s : Set X))ᶜ
  have ho : IsOpen (Subtype.val '' (D \ {x})ᶜ) :=
    V.isOpen.isOpenMap_subtype_val _ (open_away hf hc x)
  have hxD : x.val ∈ Subtype.val '' (D \ {x})ᶜ := ⟨x, fun h ↦ h.2 rfl, rfl⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxD ho
  have hWV : W ≤ V := fun y hy ↦ by
    obtain ⟨z, _, rfl⟩ := hle hy
    exact z.property
  refine ⟨W, hWV, hxW, hW, X.presheaf.map (homOfLE hWV).op s, ?_⟩
  intro y hy
  rw [Scheme.basicOpen_res]
  constructor
  · rintro h rfl
    exact hs h.2
  · intro hn
    obtain ⟨z, hz, rfl⟩ := hle hy
    exact ⟨hy, by by_contra h; exact hz ⟨h, fun he ↦ hn (congrArg Subtype.val he)⟩⟩

private lemma frame_near (hL : IsLineBundle L) (x : X) :
    ∃ W : X.Opens, x ∈ W ∧ ∃ s : Γ(L, W), IsFrameOn s W := by
  obtain ⟨W, hx, ⟨e⟩⟩ := hL x
  exact ⟨W, hx, exists_isFrameOn_of_pullback_iso_unit W e⟩

private lemma frames_near (hL : IsLineBundle L) (hM : IsLineBundle M) (x : X)
    (hx : x ∈ U) :
    ∃ W : X.Opens, W ≤ U ∧ x ∈ W ∧ IsAffineOpen W ∧
      (∃ s : Γ(L, W), IsFrameOn s W) ∧ ∃ t : Γ(M, W), IsFrameOn t W := by
  obtain ⟨V, hv, s, hs⟩ := frame_near hL x
  obtain ⟨V', hv', t, ht⟩ := frame_near hM x
  have hi : x ∈ U ⊓ V ⊓ V' := ⟨⟨hx, hv⟩, hv'⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hi (U ⊓ V ⊓ V').isOpen
  have h₁ : W ≤ V := fun _ h ↦ (hle h).1.2
  have h₂ : W ≤ V' := fun _ h ↦ (hle h).2
  exact ⟨W, fun _ h ↦ (hle h).1.1, hxW, hW, ⟨_, (hs.map (homOfLE h₁)).mono h₁⟩,
    ⟨_, (ht.map (homOfLE h₂)).mono h₂⟩⟩

private lemma disjoint_glue {ι : Type u} (W : ι → X.Opens)
    (hd : ∀ i j, i ≠ j → W i ⊓ W j = ⊥)
    (hs : ∀ i, ∃ s : Γ(L, W i), IsFrameOn s (W i)) :
    ∃ s : Γ(L, iSup W), IsFrameOn s (iSup W) := by
  choose s h using hs
  let F : TopCat.Sheaf Ab X.carrier := ⟨L.presheaf, L.isSheaf⟩
  have hempty {V : X.Opens} (he : V = ⊥) : Subsingleton Γ(L, V) := by
    subst V
    have hz : (1 : Γ(X, ⊥)) = 0 := Subsingleton.elim _ _
    exact ⟨fun a b ↦ by
      calc
        a = (1 : Γ(X, ⊥)) • a := (one_smul _ _).symm
        _ = (1 : Γ(X, ⊥)) • b := by rw [hz, zero_smul, zero_smul]
        _ = b := one_smul _ _⟩
  have hc : TopCat.Presheaf.IsCompatible F.obj W s := by
    intro i j
    by_cases hij : i = j
    · subst j; rfl
    · exact (hempty (hd i j hij)).elim _ _
  obtain ⟨a, ha, -⟩ := F.existsUnique_gluing' W (iSup W) (fun i ↦ homOfLE (le_iSup W i))
    le_rfl s hc
  refine ⟨a, fun V hv _ ↦ ?_⟩
  let D := fun i ↦ V ⊓ W i
  have hcov : V ≤ iSup D := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hv hx)
    exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩
  let b : Γ(L, V) := L.presheaf.map (homOfLE hv).op a
  have hb (i) : Function.Bijective (fun g : Γ(X, D i) ↦
      g • L.presheaf.map (homOfLE (inf_le_left : D i ≤ V)).op b) := by
    have e : L.presheaf.map (homOfLE (inf_le_left : D i ≤ V)).op b =
        L.presheaf.map (homOfLE (inf_le_right : D i ≤ W i)).op (s i) := by
      rw [← ha i]
      dsimp only [b, F]
      rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
        ← L.presheaf.map_comp, ← L.presheaf.map_comp]
      rfl
    simp only [e]
    exact h i inf_le_right inf_le_right
  constructor
  · intro r t hrt
    apply X.sheaf.eq_of_locally_eq' D V (fun i ↦ homOfLE inf_le_left) hcov
    intro i
    apply (hb i).injective
    have e := congrArg (fun z : Γ(L, V) ↦
      L.presheaf.map (homOfLE (inf_le_left : D i ≤ V)).op z) hrt
    dsimp only at e
    rw [L.map_smul, L.map_smul] at e
    exact e
  · intro y
    choose r hr using fun i ↦ (hb i).surjective
      (L.presheaf.map (homOfLE (inf_le_left : D i ≤ V)).op y)
    have hc' : TopCat.Presheaf.IsCompatible X.presheaf D r := by
      intro i j
      by_cases hij : i = j
      · subst j; rfl
      · have he : D i ⊓ D j = ⊥ := by
          apply bot_unique
          rw [← hd i j hij]
          exact inf_le_inf inf_le_right inf_le_right
        have : Subsingleton Γ(X, D i ⊓ D j) := by rw [he]; infer_instance
        exact this.elim _ _
    obtain ⟨g, hg, -⟩ := X.sheaf.existsUnique_gluing' D V (fun i ↦ homOfLE inf_le_left)
      hcov r hc'
    change Γ(X, V) at g
    refine ⟨g, F.eq_of_locally_eq' D V (fun i ↦ homOfLE inf_le_left) hcov _ _ ?_⟩
    intro i
    change L.presheaf.map (homOfLE (inf_le_left : D i ≤ V)).op ((g : Γ(X, V)) • b) = _
    have e : X.presheaf.map (homOfLE (inf_le_left : D i ≤ V)).op g = r i := hg i
    rw [L.map_smul, e]
    exact hr i

private lemma dense_frames [NoetherianSpace X] (hL : IsLineBundle L) (hM : IsLineBundle M) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ (∃ s : Γ(L, U), IsFrameOn s U) ∧
      ∃ t : Γ(M, U), IsFrameOn t U := by
  have charts (Z : irreducibleComponents X) :
      ∃ W : X.Opens, (W : Set X) ⊆ Z.val ∧ (W : Set X).Nonempty ∧
        (∃ s : Γ(L, W), IsFrameOn s W) ∧ ∃ t : Γ(M, W), IsFrameOn t W := by
    obtain ⟨O, ho, ⟨x, hx⟩, hz⟩ :=
      NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ Z.property
    obtain ⟨W, hw, hxW, _, hs⟩ := frames_near hL hM x (U := ⟨O, ho⟩) hx
    exact ⟨W, fun _ h ↦ hz (hw h), ⟨x, hxW⟩, hs⟩
  choose W hw hn hs ht using charts
  have hd (i j : irreducibleComponents X) (hij : i ≠ j) : W i ⊓ W j = ⊥ := by
    apply bot_unique
    intro x hx
    have hle : i.val ⊆ j.val :=
      (subset_closure_inter_of_isPreirreducible_of_isOpen i.property.1.2
        (W j).isOpen ⟨x, hw i hx.1, hx.2⟩).trans
        (closure_minimal (inter_subset_right.trans (hw j))
          (isClosed_of_mem_irreducibleComponents _ j.property))
    exact (hij (Subtype.ext (le_antisymm hle (i.property.2 j.property.1 hle)))).elim
  refine ⟨iSup W, dense_of_meets (iSup W).isOpen ?_, disjoint_glue W hd hs,
    disjoint_glue W hd ht⟩
  intro Z
  obtain ⟨x, hx⟩ := hn Z
  exact ⟨x, hw Z hx, Opens.mem_iSup.mpr ⟨Z, hx⟩⟩

/-- An open with finite complement, and one affine neighborhood for each
omitted point, meeting the open in a principal puncture. -/
structure Cover (X : Scheme.{u}) where
  /-- The common frame domain. -/
  U : X.Opens
  /-- There are only finitely many boundary points. -/
  finite : (U : Set X)ᶜ.Finite
  /-- A chart at each boundary point. -/
  V : ↥((U : Set X)ᶜ) → X.Opens
  mem : ∀ x, x.val ∈ V x
  affine : ∀ x, IsAffineOpen (V x)
  isolate : ∀ x, ∀ y ∈ V x, y ∉ U → y = x.val
  /-- A local equation for the puncture, possibly a zero divisor. -/
  s : ∀ x, Γ(X, V x)
  basic : ∀ x, X.basicOpen (s x) = V x ⊓ U

/-- On a scheme with Noetherian underlying space of dimension at most one,
two line bundles admit simultaneous frames off a finite boundary and on the
affine charts at that boundary. -/
theorem exists_cover [NoetherianSpace X] (hd : topologicalKrullDim X ≤ 1)
    (hL : IsLineBundle L) (hM : IsLineBundle M) :
    ∃ D : Cover X, (∃ a : Γ(L, D.U), IsFrameOn a D.U) ∧
      (∃ b : Γ(M, D.U), IsFrameOn b D.U) ∧
      (∀ x, ∃ a : Γ(L, D.V x), IsFrameOn a (D.V x)) ∧
      ∀ x, ∃ b : Γ(M, D.V x), IsFrameOn b (D.V x) := by
  obtain ⟨U, hu, ha, hb⟩ := dense_frames hL hM
  obtain ⟨hf, hc⟩ := finite_compl hd U.isOpen hu
  have aux (x : ↥((U : Set X)ᶜ)) :
      ∃ V : X.Opens, x.val ∈ V ∧ IsAffineOpen V ∧ (∀ y ∈ V, y ∉ U → y = x.val) ∧
        (∃ s : Γ(X, V), X.basicOpen s = V ⊓ U) ∧ (∃ a : Γ(L, V), IsFrameOn a V) ∧
        ∃ b : Γ(M, V), IsFrameOn b V := by
    let O : X.Opens := ⟨_, open_away hf hc x.val⟩
    obtain ⟨W, hw, hx, hW, ⟨a, hA⟩, b, hB⟩ :=
      frames_near hL hM x.val (U := O) (fun h ↦ h.2 rfl)
    obtain ⟨V, hv, hxV, hV, s, hs⟩ := puncture hd hu hW ⟨_, hx⟩ x.property
    have hi (y : X) (hy : y ∈ V) (h : y ∉ U) : y = x.val :=
      Classical.byContradiction fun hn ↦ hw (hv hy) ⟨h, hn⟩
    refine ⟨V, hxV, hV, hi, ⟨s, ?_⟩, ⟨_, (hA.map (homOfLE hv)).mono hv⟩,
      ⟨_, (hB.map (homOfLE hv)).mono hv⟩⟩
    ext y
    constructor
    · intro h
      have hy := X.basicOpen_le s h
      exact ⟨hy, Classical.byContradiction fun hn ↦ (hs y hy).mp h (hi y hy hn)⟩
    · intro h
      exact (hs y h.1).mpr (fun he ↦ x.property (he ▸ h.2))
  choose V hm hv hi hs hl hr using aux
  choose s he using hs
  exact ⟨⟨U, hf, V, hm, hv, hi, s, he⟩, ha, hb, hl, hr⟩

end MathlibExt.AlgebraicGeometry.CurveFrameBoundary
