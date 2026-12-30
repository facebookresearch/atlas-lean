/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.TopCat.PushoutOpenComplement
public import Mathlib.AlgebraicTopology.SingularSet
import MathlibExt.AlgebraicTopology.SingularSet.Simplex
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Coproducts, pushouts and sequences of T₁ spaces

Coproducts of closed embeddings are closed embeddings and coproducts of T₁ spaces are T₁ spaces. A
pushout of T₁ spaces is a T₁ space when one of its maps is a closed embedding. If `X` is the colimit
of a sequence of T₁ spaces whose maps to `X` are embeddings, then every compact subset of `X` lies
in a stage, and the singular simplicial set of `X` is the colimit of those of the stages.
-/

public section

open CategoryTheory Limits Topology

universe w u

namespace TopCat

section Coproduct

variable {J : Type w} {K L : J → TopCat.{u}} {c₁ : Cofan K} {c₂ : Cofan L}

private noncomputable def typesCofan {F : J → TopCat.{u}} {c : Cofan F} (hc : IsColimit c) :
    IsColimit (Cofan.mk ((forget TopCat).obj c.pt) fun j => (forget TopCat).map (c.inj j)) :=
  isColimitCofanMkObjOfIsColimit (forget TopCat) _ _ (hc.ofIsoColimit (Cofan.ext (Iso.refl _)))

/-- A coproduct of closed embeddings is a closed embedding. -/
theorem isClosedEmbedding_of_cofan (h₁ : IsColimit c₁) (h₂ : IsColimit c₂) {i : ∀ j, K j ⟶ L j}
    (m : c₁.pt ⟶ c₂.pt) (hm : ∀ j, c₁.inj j ≫ m = i j ≫ c₂.inj j)
    (hi : ∀ j, IsClosedEmbedding (i j)) : IsClosedEmbedding m := by
  have hw (j : J) (y : K j) : m (c₁.inj j y) = c₂.inj j (i j y) :=
    ConcreteCategory.congr_hom (hm j) y
  have key {j j' : J} {x : K j} {y : L j'} (h : m (c₁.inj j x) = c₂.inj j' y) :
      ∃ x' : K j', i j' x' = y ∧ c₁.inj j' x' = c₁.inj j x := by
    rw [hw] at h
    obtain rfl : j = j' := Cofan.eq_of_inj_apply_eq_of_isColimit (typesCofan h₂) _ _ h
    exact ⟨x, Cofan.inj_injective_of_isColimit (typesCofan h₂) j h, rfl⟩
  refine .of_continuous_injective_isClosedMap m.hom.continuous ?_ ?_
  · intro x y h
    obtain ⟨j, x, rfl⟩ := Cofan.inj_jointly_surjective_of_isColimit (typesCofan h₁) x
    obtain ⟨j', y, rfl⟩ := Cofan.inj_jointly_surjective_of_isColimit (typesCofan h₁) y
    obtain ⟨x', hx', hx⟩ := key (h.trans (hw j' y))
    exact hx.symm.trans (congrArg _ ((hi j').injective hx'))
  · intro S hS
    rw [isClosed_iff_of_isColimit c₂ h₂]
    rintro ⟨j⟩
    have : c₂.inj j ⁻¹' (m '' S) = i j '' (c₁.inj j ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨j', x, rfl⟩ := Cofan.inj_jointly_surjective_of_isColimit (typesCofan h₁) x
        obtain ⟨x', rfl, hx'⟩ := key h
        exact ⟨x', (Set.mem_preimage.2 (hx' ▸ hx)), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, hx, hw j x⟩
    exact this ▸ (hi j).isClosedMap _ (hS.preimage (c₁.inj j).hom.continuous)

/-- A coproduct of T₁ spaces is a T₁ space. -/
theorem t1Space_of_cofan (h : IsColimit c₂) (hL : ∀ j, T1Space (L j)) : T1Space c₂.pt := by
  refine ⟨fun x => ?_⟩
  rw [isClosed_iff_of_isColimit c₂ h]
  rintro ⟨j⟩
  exact (Set.subsingleton_singleton.preimage
    (Cofan.inj_injective_of_isColimit (typesCofan h) j)).isClosed

end Coproduct

/-- Let `Y` be a pushout of T₁ spaces `A` and `L`. If `A ⟶ Y` is a closed embedding, then `Y` is a
T₁ space. -/
theorem t1Space_of_isPushout {K L A Y : TopCat.{u}} {a : K ⟶ A} {i : K ⟶ L} {r : A ⟶ Y}
    {b : L ⟶ Y} (sq : IsPushout a i r b) (hr : IsClosedEmbedding r) [T1Space A] [T1Space L] :
    T1Space Y := by
  have hT := (sq.map (forget TopCat)).isColimit
  have old (x : A) : IsClosed {r x} := by
    rw [← Set.image_singleton]
    exact hr.isClosedMap _ isClosed_singleton
  refine ⟨fun y => ?_⟩
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := Types.eq_or_eq_of_isPushout (sq.map (forget TopCat)) y
  · exact old x
  · change IsClosed {b x}
    by_cases hx : x ∈ Set.range i
    · obtain ⟨z, rfl⟩ := hx
      rw [show b (i z) = r (a z) from (ConcreteCategory.congr_hom sq.w z).symm]
      exact old _
    · rw [← (isQuotientMap_sumElim_of_isPushout sq).isClosed_preimage, isClosed_sum_iff]
      constructor
      · convert isClosed_empty
        exact Set.eq_empty_of_forall_notMem fun z hz =>
          Types.pushoutCocone_inl_ne_inr_of_notMem_range_of_isColimit hT hx hz
      · convert isClosed_singleton (x := x)
        ext z
        exact ⟨fun hz => (Types.pushoutCocone_inr_eq_inr_of_notMem_range_of_isColimit hT hx
          (Eq.symm hz)).symm, fun hz => congrArg _ hz⟩

/-- Let `X` be the colimit of a sequence of T₁ spaces whose maps to `X` are injective. Then every
compact subset of `X` lies in the image of a stage. -/
theorem exists_subset_range_of_isCompact {D : ℕ ⥤ TopCat.{u}} {c : Cocone D} (hc : IsColimit c)
    (hD : ∀ n, T1Space (D.obj n)) (hι : ∀ n, Function.Injective (c.ι.app n)) {K : Set c.pt}
    (hK : IsCompact K) : ∃ n, K ⊆ Set.range (c.ι.app n) := by
  by_contra! h
  choose x hxK hx using fun n => Set.not_subset.1 (h n)
  have mono {k m : ℕ} (hkm : k ≤ m) (z : D.obj k) : c.ι.app k z ∈ Set.range (c.ι.app m) :=
    ⟨D.map (homOfLE hkm) z, ConcreteCategory.congr_hom (c.w (homOfLE hkm)) z⟩
  let C (n : ℕ) : Set c.pt := x '' Set.Ici n
  have hC (n : ℕ) : IsClosed (C n) := by
    rw [isClosed_iff_of_isColimit c hc]
    intro k
    have := hD k
    refine Set.Finite.isClosed (((Set.finite_Iio k).image x).preimage (hι k).injOn |>.subset ?_)
    rintro z ⟨m, _, hz⟩
    exact ⟨m, lt_of_not_ge fun hkm => hx m (hz ▸ mono hkm z), hz⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => (C n)ᶜ) (fun n => (hC n).isOpen_compl)
    (fun y _ => by
      obtain ⟨k, z, rfl⟩ := Types.jointly_surjective _ (isColimitOfPreserves (forget TopCat) hc) y
      refine Set.mem_iUnion.2 ⟨k, ?_⟩
      rintro ⟨m, hkm, hz⟩
      exact hx m (hz ▸ mono hkm z))
    (directed_of_isDirected_le fun n m hnm =>
      Set.compl_subset_compl.2 (Set.image_mono (Set.Ici_subset_Ici.2 hnm)))
  exact hn (hxK n) ⟨n, Set.mem_Ici.2 le_rfl, rfl⟩

/-- Let `X` be the colimit of a sequence of T₁ spaces whose maps to `X` are embeddings. Then the
singular simplicial set of `X` is the colimit of those of the stages. -/
theorem nonempty_isColimit_toSSet_mapCocone {D : ℕ ⥤ TopCat.{u}} {c : Cocone D} (hc : IsColimit c)
    (hD : ∀ n, T1Space (D.obj n)) (hι : ∀ n, IsEmbedding (c.ι.app n)) :
    Nonempty (IsColimit (toSSet.mapCocone c)) := by
  refine ⟨evaluationJointlyReflectsColimits _ fun m => ?_⟩
  apply Types.FilteredColimit.isColimitOf'
  · intro σ
    let f := c.pt.toSSetObjEquiv m σ
    obtain ⟨n, hn⟩ := exists_subset_range_of_isCompact hc hD (fun n => (hι n).injective)
      (isCompact_range f.continuous)
    let e := (hι n).toHomeomorph
    let g : C(_, D.obj n) := ⟨fun x => e.symm ⟨f x, hn ⟨x, rfl⟩⟩,
      e.symm.continuous.comp (f.continuous.subtype_mk _)⟩
    have hg (x) : c.ι.app n (g x) = f x := congrArg Subtype.val (e.apply_symm_apply ⟨f x, _⟩)
    refine ⟨n, ((D.obj n).toSSetObjEquiv m).symm g, ?_⟩
    apply (c.pt.toSSetObjEquiv m).injective
    ext x
    refine (hg x).symm.trans ?_
    change _ = c.pt.toSSetObjEquiv m ((TopCat.toSSet.map (c.ι.app n)).app m
      (((D.obj n).toSSetObjEquiv m).symm g)) x
    rw [TopCat.toSSetObjEquiv_map_apply, Equiv.apply_symm_apply]
  · intro n x y h
    refine ⟨n, 𝟙 n, ?_⟩
    have e : x = y := by
      apply ((D.obj n).toSSetObjEquiv m).injective
      ext t
      exact (hι n).injective (congrArg (fun σ => c.pt.toSSetObjEquiv m σ t) h)
    rw [e]

end TopCat
