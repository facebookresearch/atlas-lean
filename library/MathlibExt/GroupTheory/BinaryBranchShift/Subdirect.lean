/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.FiniteIndexModels
public import MathlibExt.GroupTheory.BinaryBranchShift.NormalIndex

/-!
# Adjoining a coordinate to a subgroup

Consider a subgroup projecting onto both factors of a product, with second factor the
full binary group. The second projection of the kernel of the first projection is
normal. If nontrivial, it has finite index, giving a finite-index inclusion in the
product. Otherwise the first projection suffices. For a tame second projection we can
iterate this argument after restricting to the root stabilizer.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Subgroup MonoidHom

variable {A B C : Type} [Group A] [Group B] [Group C]

private lemma product_index (f : A →* B) (g : A →* C) (hf : Function.Surjective f)
    [(f.ker.map g).FiniteIndex] : (f.prod g).range.FiniteIndex := by
  let N := f.ker.map g
  let r (x : C ⧸ N) : B × C := (1, x.out)
  apply finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective (fun x => QuotientGroup.mk (r x))
  intro q
  obtain ⟨⟨b, c⟩, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, rfl⟩ := hf b
  let z : C ⧸ N := QuotientGroup.mk (c * (g a)⁻¹)
  have hz : z.out⁻¹ * (c * (g a)⁻¹) ∈ N := QuotientGroup.eq.mp z.out_eq
  obtain ⟨t, ht, he⟩ := hz
  refine ⟨z, QuotientGroup.eq.mpr ⟨t * a, Prod.ext ?_ ?_⟩⟩
  · change f (t * a) = (1 : B)⁻¹ * f a
    simp [mem_ker.mp ht]
  · change g (t * a) = z.out⁻¹ * c
    rw [map_mul, he, ← mul_assoc, inv_mul_cancel_right]

private lemma model_full (f : A →* B) (g : A →* Γ) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (hi : Function.Injective (f.prod g))
    (hm : Model B) : Model A := by
  have hn : (f.ker.map g).Normal := Subgroup.Normal.map inferInstance g hg
  by_cases hnz : ∃ x ∈ f.ker.map g, x ≠ 1
  · obtain ⟨x, hx, hx1⟩ := hnz
    have : (f.ker.map g).FiniteIndex := normal_index hx hx1
    have he : Embeds (f.prod g) := ⟨hi, product_index f g hf⟩
    exact he.model_iff.mpr (hm.prod model_binary)
  have he : Embeds f := by
    refine ⟨(ker_eq_bot_iff f).mp (bot_unique ?_), by rw [range_eq_top.mpr hf]; infer_instance⟩
    intro x hx
    have h : g x = 1 := by_contra fun h => hnz ⟨g x, ⟨x, hx, rfl⟩, h⟩
    exact mem_bot.mpr (hi (Prod.ext ((mem_ker.mp hx).trans (map_one f).symm)
      (h.trans (map_one g).symm)))
  exact he.model_iff.mpr hm

private lemma model_finite (f : A →* B) (g : A →* Γ) (hf : Function.Surjective f)
    [Finite g.range] (hi : Function.Injective (f.prod g)) (hm : Model B) : Model A := by
  have : g.ker.FiniteIndex := finiteIndex_iff.mpr (by rw [index_ker]; exact Nat.card_pos.ne')
  have he : Embeds (f.comp g.ker.subtype) := by
    refine ⟨?_, by rw [range_comp, range_subtype]; exact FiniteIndex.map_of_surjective _ hf⟩
    intro x y h
    exact Subtype.ext (hi (Prod.ext h ((mem_ker.mp x.property).trans
      (mem_ker.mp y.property).symm)))
  exact (embeds_subtype g.ker).model_iff.mp (he.model_iff.mpr hm)

private def Extension (H : Subgroup Γ) : Prop :=
  ∀ {A B : Type} [Group A] [Group B] (f : A →* B) (g : A →* Γ),
    Function.Surjective f → g.range = H → Function.Injective (f.prod g) → Model B → Model A

private lemma model_image {H : Subgroup Γ} (h : Extension H) (f : A →* B) (g : A →* Γ)
    (hg : g.range = H) (hm : Model f.range) : Model (f.prod g).range := by
  let D := (f.prod g).range
  let p : D →* B := (MonoidHom.fst B Γ).comp D.subtype
  let q : D →* Γ := (MonoidHom.snd B Γ).comp D.subtype
  have hp : p.range = f.range := by
    ext x
    constructor
    · rintro ⟨⟨_, a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(f.prod g).rangeRestrict a, rfl⟩
  apply h p.rangeRestrict q p.rangeRestrict_surjective _ _ (hp.symm ▸ hm)
  · rw [← hg]
    ext x
    constructor
    · rintro ⟨⟨_, a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(f.prod g).rangeRestrict a, rfl⟩
  · intro x y he
    have hh := congrArg Prod.snd he
    exact Subtype.ext (Prod.ext (congrArg Subtype.val (congrArg Prod.fst he))
      hh)

private theorem extension {H : Subgroup Γ} (h : Tame H) : Extension H := by
  induction h with
  | small K =>
    intro A B _ _ f g hf hg hi hm
    have : Finite g.range := by rw [hg]; infer_instance
    exact model_finite f g hf hi hm
  | top =>
    intro A B _ _ f g hf hg hi hm
    exact model_full f g hf (range_eq_top.mp hg) hi hm
  | @join K _ ih =>
    intro A B _ _ f g hf hg hi hm
    let D := fixers.comap g
    let u := f.comp D.subtype
    let v : D →* fixers := (g.comp D.subtype).codRestrict fixers (fun x => x.property)
    let w (i : Bool) := (projection i).comp v
    have hw (i : Bool) : (w i).range = child K i := by
      rw [← hg]
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨g a, ⟨a, rfl⟩, a.property, rfl⟩
      · rintro ⟨_, ⟨a, rfl⟩, ha, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩
    have hu : u.range.FiniteIndex := by
      unfold u
      rw [range_comp, range_subtype]
      exact FiniteIndex.map_of_surjective _ hf
    have hm' := model_image (ih false) u _ (hw false) ((embeds_subtype u.range).model_iff.mpr hm)
    let j := u.prod (w false)
    apply (embeds_subtype D).model_iff.mp
    apply ih true j.rangeRestrict _ j.rangeRestrict_surjective (hw true) _ hm'
    intro x y he
    have he' : j x = j y := congrArg Subtype.val (congrArg Prod.fst he)
    have hev : v x = v y :=
      pair_injective (Prod.ext (congrArg Prod.snd he')
        (show w true x = w true y from congrArg Prod.snd he))
    exact Subtype.ext (hi (Prod.ext (show u x = u y from congrArg Prod.fst he')
      (congrArg Subtype.val hev)))

/-- Adjoining a coordinate with tame image preserves existence of a model for the range. -/
theorem model_step (f : A →* B) (g : A →* Γ) (hf : Model f.range) (hg : Tame g.range) :
    Model (f.prod g).range := model_image (extension hg) f g rfl hf

/-- Jointly injective coordinates with a model for the first range and a tame second
range give a model for the domain. -/
theorem model_of_pair (f : A →* B) (g : A →* Γ) (hf : Model f.range) (hg : Tame g.range)
    (hi : Function.Injective (f.prod g)) : Model A := by
  apply extension hg f.rangeRestrict g f.rangeRestrict_surjective rfl _ hf
  intro x y he
  exact hi (Prod.ext (congrArg Subtype.val (congrArg Prod.fst he))
    (show g x = g y from congrArg Prod.snd he))

end MathlibExt.GroupTheory.BinaryBranchShift
