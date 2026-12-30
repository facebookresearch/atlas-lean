/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FittingClass.Radical

/-!
# The Lockett upper star

For a Fitting class `X` with a finite member and a finite group `G`, the radical of the upper
star in `G` is the projection of the `X`-radical of `G × G` onto its first factor. These projected
radicals respect direct products.

## References

* [S. Reifferscheid, *On the theory of Fitting classes of finite soluble groups*
  (Theorems 1.2.9–1.2.10)][reifferscheid2002fitting].
-/

@[expose] public section

open Subgroup Function
open MathlibExt.GroupTheory.FittingClassWithoutInjectorKourovka12Problem96Wanted

namespace MathlibExt.GroupTheory.FittingClass

variable {X : GroupClass}

private theorem normalRangeProd {A B C D : Type} [Group A] [Group B] [Group C] [Group D]
    (f : A →* C) (g : B →* D) (hf : f.range.Normal) (hg : g.range.Normal) :
    (f.prodMap g).range.Normal := by
  rw [MonoidHom.range_prodMap]
  exact Subgroup.prod_normal _ _

private theorem normalRangeEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    e.toMonoidHom.range.Normal := by
  rw [e.toMonoidHom.range_eq_top_of_surjective e.surjective]
  infer_instance

private theorem mem_rad_equiv {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    (fit : IsFitting X) (ne : NonemptyFinite X) (e : A ≃* B) {a : A} (ha : a ∈ radical X A) :
    e a ∈ radical X B := (mem_rad_embed fit ne _ e.injective (normalRangeEquiv e)).mpr ha

private theorem inl_normal (A B : Type) [Group A] [Group B] : (MonoidHom.inl A B).range.Normal := by
  have he : (MonoidHom.inl A B).range = (MonoidHom.snd A B).ker := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨_, h⟩
      exact (congrArg Prod.snd h).symm
    · change b = 1 → _
      rintro rfl
      exact ⟨a, rfl⟩
  rw [he]
  infer_instance

private theorem ident_normal (A : Type) [Group A] : (MonoidHom.id A).range.Normal := by
  rw [MonoidHom.range_eq_top_of_surjective _ (fun a ↦ ⟨a, rfl⟩)]
  infer_instance

/-- The first projection of the radical of the square. -/
def upperRad (X : GroupClass) (A : Type) [Group A] : Subgroup A :=
  (radical X (A × A)).map (MonoidHom.fst A A)

private theorem anti_of_pair (fit : IsFitting X) (ne : NonemptyFinite X) {A B : Type}
    [Group A] [Group B] [Finite A] [Finite B] {a : A} {b : B} (h : (a, b) ∈ radical X (A × B)) :
    (a, a⁻¹) ∈ radical X (A × A) := by
  let i := (MonoidHom.inl A A).prodMap (MonoidHom.id B)
  have hi : Injective i := fun _ _ he ↦ Prod.ext (congrArg (fun x ↦ x.1.1) he)
    (congrArg (Prod.snd : (A × A) × B → B) he)
  have h1 : ((a, 1), b) ∈ radical X ((A × A) × B) :=
    (mem_rad_embed fit ne i hi (normalRangeProd _ _ (inl_normal A A) (ident_normal B))).mpr h
  let s := (MulEquiv.prodComm : A × A ≃* A × A).prodCongr (MulEquiv.refl B)
  have h2 : ((1, a), b) ∈ radical X ((A × A) × B) := mem_rad_equiv fit ne s h1
  apply (mem_rad_embed fit ne (MonoidHom.inl (A × A) B) (fun _ _ e ↦ congrArg Prod.fst e)
    (inl_normal _ _)).mp
  simpa [MonoidHom.inl] using (radical X ((A × A) × B)).mul_mem h1 ((radical X _).inv_mem h2)

/-- An element lies in the projected radical exactly when the pair with its inverse is radical. -/
theorem mem_upper (fit : IsFitting X) (ne : NonemptyFinite X) {A : Type} [Group A] [Finite A]
    {a : A} : a ∈ upperRad X A ↔ (a, a⁻¹) ∈ radical X (A × A) := by
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    exact anti_of_pair fit ne h
  · exact fun h ↦ ⟨_, h, rfl⟩

/-- The projected radical commutes with restriction to normally embedded subgroups. -/
theorem mem_upper_embed (fit : IsFitting X) (ne : NonemptyFinite X) {A B : Type}
    [Group A] [Group B] [Finite A] [Finite B] (f : A →* B) (hf : Injective f) (hn : f.range.Normal)
    {a : A} : f a ∈ upperRad X B ↔ a ∈ upperRad X A := by
  rw [mem_upper fit ne, mem_upper fit ne, ← map_inv]
  exact mem_rad_embed fit ne (f.prodMap f) (fun _ _ he ↦
    Prod.ext (hf (congrArg (Prod.fst : B × B → B) he)) (hf (congrArg (Prod.snd : B × B → B) he)))
    (normalRangeProd _ _ hn hn) (a := (a, a⁻¹))

/-- The projection of the characteristic radical of the square is normal. -/
instance upperNormal (X : GroupClass) (G : Type) [Group G] : (upperRad X G).Normal :=
  (inferInstance : (radical X (G × G)).Normal).map _ (fun a ↦ ⟨(a, 1), rfl⟩)

private theorem fst_upper (fit : IsFitting X) (ne : NonemptyFinite X) {A B : Type}
    [Group A] [Group B] [Finite A] [Finite B] {x : A × B} (h : x ∈ upperRad X (A × B)) :
    x.1 ∈ upperRad X A := by
  obtain ⟨⟨x, y⟩, hy, rfl⟩ := h
  let e : (A × B) × (A × B) ≃* A × (B × (A × B)) := MulEquiv.prodAssoc
  apply (mem_upper fit ne).mpr
  exact anti_of_pair fit ne (b := (x.2, y)) (mem_rad_equiv fit ne e hy)

/-- The projected radical respects direct products. -/
theorem upper_prod (fit : IsFitting X) (ne : NonemptyFinite X) (A B : Type)
    [Group A] [Group B] [Finite A] [Finite B] :
    upperRad X (A × B) = (upperRad X A).prod (upperRad X B) := by
  let s : A × B ≃* B × A := MulEquiv.prodComm
  have swap (a : A × B) :=
    mem_upper_embed fit ne s.toMonoidHom s.injective (normalRangeEquiv s) (a := a)
  ext x
  constructor
  · intro hx
    exact ⟨fst_upper fit ne hx, fst_upper fit ne ((swap x).mpr hx)⟩
  · rintro ⟨ha, hb⟩
    have h (U V : Type) [Group U] [Group V] [Finite U] [Finite V] (u : U) (hu : u ∈ upperRad X U) :
        (u, 1) ∈ upperRad X (U × V) :=
      (mem_upper_embed fit ne (MonoidHom.inl U V) (fun _ _ he ↦ congrArg Prod.fst he)
        (inl_normal U V)).mpr hu
    have hb' : ((1 : A), x.2) ∈ upperRad X (A × B) := (swap _).mp (h B A _ hb)
    simpa using (upperRad X (A × B)).mul_mem (h A B _ ha) hb'

/-- The ordinary radical is contained in the projected radical. -/
theorem radical_le_upper (fit : IsFitting X) (ne : NonemptyFinite X) (G : Type) [Group G]
    [Finite G] :
    radical X G ≤ upperRad X G := by
  intro a ha
  exact ⟨(a, 1), (mem_rad_embed fit ne (MonoidHom.inl G G) (fun _ _ he ↦ congrArg Prod.fst he)
    (inl_normal G G)).mpr ha, rfl⟩

open scoped commutatorElement

/-- If the radical of the square projects onto the group, the radical contains the derived
subgroup. -/
theorem derived_le_of_upper_top (fit : IsFitting X) (ne : NonemptyFinite X) (G : Type)
    [Group G] [Finite G] (full : upperRad X G = ⊤) : commutator G ≤ radical X G := by
  apply commutator_le.mpr
  intro a _ b _
  have ha := (mem_upper fit ne).mp (show a ∈ upperRad X G by rw [full]; trivial)
  apply (mem_rad_embed fit ne (MonoidHom.inl G G) (fun _ _ he ↦ congrArg Prod.fst he)
    (inl_normal G G)).mp
  have hn := (inferInstance : (radical X (G × G)).Normal).conj_mem _ ha (b, 1)
  have hh := (radical X (G × G)).mul_mem ha ((radical X _).inv_mem hn)
  simpa [commutatorElement_def, mul_assoc] using hh

/-- Maximality of the radical in the square forces maximality for full projections in the group. -/
theorem upperMax {G : Type} [Group G] [Finite G]
    (fit : IsFitting X) (ne : NonemptyFinite X)
    (hmax : IsXMaximalIn X (radical X (G × G)) ⊤)
    (V : Subgroup G) (hv : upperRad X G ≤ V) (hfull : upperRad X V = ⊤) : V ≤ upperRad X G := by
  let R := radical X (G × G)
  let S := radical X (V × V)
  let f := V.subtype.prodMap V.subtype
  have hf : Injective f := fun _ _ he ↦ Prod.ext (Subtype.ext (congrArg (Prod.fst : G × G → G) he))
    (Subtype.ext (congrArg (Prod.snd : G × G → G) he))
  have hr : X.mem R := contains_rad fit ne _
  have hle : R ≤ f.range := by
    rintro ⟨a, b⟩ h
    have hb : (b, a) ∈ R := mem_rad_equiv fit ne (MulEquiv.prodComm : G × G ≃* G × G) h
    exact ⟨(⟨a, hv ⟨(a, b), h, rfl⟩⟩, ⟨b, hv ⟨(b, a), hb, rfl⟩⟩), rfl⟩
  have hr' : X.mem (R.comap f) := by
    let g := f.subgroupComap R
    have hg : Surjective g := by
      rintro ⟨a, ha⟩
      obtain ⟨b, rfl⟩ := hle ha
      exact ⟨⟨b, ha⟩, rfl⟩
    exact X.iso _ _ (MulEquiv.ofBijective g ⟨f.subgroupComap_injective R hf, hg⟩).symm hr
  have hrs : R ≤ S.map f := by
    intro a ha
    obtain ⟨b, rfl⟩ := hle ha
    exact ⟨b, le_radical (N := R.comap f) inferInstance hr' ha, rfl⟩
  have hsx : X.mem (S.map f) := X.iso _ _ (S.equivMapOfInjective f hf) (contains_rad fit ne _)
  have he : R = S.map f := hrs.eq_of_not_lt fun hlt ↦
    hmax.2.2 _ hlt le_top hsx
  intro a ha
  have hp := (mem_upper fit ne).mp (show (⟨a, ha⟩ : V) ∈ upperRad X V by rw [hfull]; trivial)
  apply (mem_upper fit ne).mpr
  change (a, a⁻¹) ∈ R
  rw [he]
  exact ⟨_, hp, rfl⟩

/-- An isomorphism carries projected radicals to projected radicals. -/
theorem mem_upper_equiv (fit : IsFitting X) (ne : NonemptyFinite X) {A B : Type}
    [Group A] [Group B] [Finite A] [Finite B] (e : A ≃* B) {a : A} :
    e a ∈ upperRad X B ↔ a ∈ upperRad X A :=
  mem_upper_embed fit ne e.toMonoidHom e.injective (normalRangeEquiv e)

/-- Full projection on a normally embedded group is equivalent to inclusion of its image. -/
theorem upper_full_embed (fit : IsFitting X) (ne : NonemptyFinite X) {A B : Type}
    [Group A] [Group B] [Finite A]
    [Finite B] (f : A →* B) (hf : Injective f) (hn : f.range.Normal) :
    upperRad X A = ⊤ ↔ f.range ≤ upperRad X B := by
  rw [eq_top_iff]
  constructor
  · rintro ha _ ⟨a, rfl⟩
    exact (mem_upper_embed fit ne f hf hn (a := a)).mpr (ha trivial)
  · intro hb a _
    exact (mem_upper_embed fit ne f hf hn (a := a)).mp (hb ⟨a, rfl⟩)

/-- Full projection is invariant under isomorphism. -/
theorem upper_full_equiv (fit : IsFitting X) (ne : NonemptyFinite X) {A B : Type}
    [Group A] [Group B] [Finite A] [Finite B] (e : A ≃* B) :
    upperRad X A = ⊤ ↔ upperRad X B = ⊤ := by
  rw [upper_full_embed fit ne e.toMonoidHom e.injective (normalRangeEquiv e),
    e.toMonoidHom.range_eq_top_of_surjective e.surjective, top_le_iff]

/-- A normal subgroup has full projection precisely when it lies in the ambient projected
radical. -/
theorem upper_full_subgroup (fit : IsFitting X) (ne : NonemptyFinite X) {A : Type}
    [Group A] [Finite A] {N : Subgroup A} [N.Normal] : upperRad X N = ⊤ ↔ N ≤ upperRad X A := by
  have hn : N.subtype.range.Normal := by rw [N.range_subtype]; infer_instance
  rw [upper_full_embed fit ne N.subtype N.subtype_injective hn, N.range_subtype]

/-- The upper-star Fitting class on finite groups. -/
def upperClass (fit : IsFitting X) (ne : NonemptyFinite X) : GroupClass where
  mem G _ := Finite G ∧ upperRad X G = ⊤
  iso _ _ _ _ e := fun ⟨ha, h⟩ ↦ by
    have hb := Finite.of_equiv _ e.toEquiv
    exact ⟨hb, (upper_full_equiv fit ne e).mp h⟩

/-- The upper-star class is closed under normal subgroups and their products. -/
theorem upper_fitting (fit : IsFitting X) (ne : NonemptyFinite X) :
    IsFitting (upperClass fit ne) := by
  constructor
  · intro G _ _ N _ h
    exact ⟨inferInstance, (upper_full_subgroup fit ne (N := N)).mpr (h.2 ▸ le_top)⟩
  · intro G _ _ N K _ _ hN hK
    exact ⟨inferInstance, (upper_full_subgroup fit ne (N := N ⊔ K)).mpr
      (sup_le ((upper_full_subgroup fit ne).mp hN.2) ((upper_full_subgroup fit ne).mp hK.2))⟩

/-- The radical for the upper-star class is the projected radical of the original class. -/
theorem radical_upper (fit : IsFitting X) (ne : NonemptyFinite X) (G : Type) [Group G] [Finite G] :
    radical (upperClass fit ne) G = upperRad X G := by
  refine le_antisymm (sSup_le ?_) (le_radical inferInstance ⟨inferInstance, ?_⟩)
  · rintro N ⟨hN, hm⟩
    exact (upper_full_subgroup fit ne (N := N)).mp hm.2
  · exact (upper_full_subgroup fit ne).mpr le_rfl

/-- Every finite member of the class has full projection. -/
theorem full_of_mem (fit : IsFitting X) (ne : NonemptyFinite X) {G : Type} [Group G] [Finite G]
    (hg : X.mem G) : upperRad X G = ⊤ := top_unique <|
  (le_radical normal_top (X.iso _ _ topEquiv.symm hg)).trans (radical_le_upper fit ne G)

end MathlibExt.GroupTheory.FittingClass
