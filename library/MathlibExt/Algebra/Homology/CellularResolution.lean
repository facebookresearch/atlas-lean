/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.AdaptedClass
public import MathlibExt.Algebra.Homology.TrivialCofibration
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Functorial cellular resolutions of complexes

Cochain complexes that are cellular for a small family of objects of a Grothendieck abelian category
(`Cell`), and a functorial resolution of every cochain complex by a cellular one (`res`, `ρ`). The
resolution is a quasi-isomorphism when the family detects epimorphisms (`quasiIso_ρ`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MorphismProperty CochainComplex CochainComplex.HomComplex
open scoped ZeroObject

namespace MathlibExt.CellularResolution

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type w} (G : ι → C)

-- The spheres.
abbrev sph (p : ι × ℤ) : CochainComplex C ℤ := (CochainComplex.singleFunctor C p.2).obj (G p.1)

-- The generating cellular morphisms.
def cof (p : ι × ℤ) : sph G p ⟶ mappingCone (𝟙 (sph G p)) := mappingCone.inr (𝟙 _)

instance instMonoCof (p : ι × ℤ) : Mono (cof G p) := by
  apply HomologicalComplex.mono_of_mono_f
  intro j
  have hs : IsSplitMono ((mappingCone.inr (𝟙 (sph G p))).f j) := IsSplitMono.mk' ⟨
    (mappingCone.snd (𝟙 (sph G p))).v j j (add_zero j), by simp⟩
  exact inferInstanceAs (Mono ((mappingCone.inr (𝟙 (sph G p))).f j))

-- The generating class.
abbrev gens : MorphismProperty (CochainComplex C ℤ) := ofHoms (cof G)

-- The lifting property in terms of components.
lemma exists_lift_of_rlp {E B : CochainComplex C ℤ} {p : E ⟶ B} (hp : (gens G).rlp p) (i : ι)
    (n : ℤ) (a : G i ⟶ E.X (n + 1)) (b : G i ⟶ B.X n) (ha : a ≫ E.d (n + 1) (n + 2) = 0)
    (hab : a ≫ p.f (n + 1) = b ≫ B.d n (n + 1)) :
    ∃ e : G i ⟶ E.X n, e ≫ E.d n (n + 1) = a ∧ e ≫ p.f n = b := by
  let S := sph G (i, n + 1)
  let φ : S ⟶ E := HomologicalComplex.mkHomFromSingle a (fun k hk => by
    obtain rfl : k = n + 2 := by
      have : n + 1 + 1 = k := hk
      omega
    exact ha)
  let α : Cochain S B (-1) := Cochain.fromSingleMk b (by omega : n + 1 + (-1) = n)
  have hα : δ (-1) 0 α = Cochain.ofHom (𝟙 S ≫ φ ≫ p) := by
    rw [Category.id_comp, Cochain.δ_fromSingleMk b _ 0 (n + 1) (by omega)]
    apply (Cochain.fromSingleEquiv (show n + 1 + 0 = n + 1 by omega)).injective
    rw [Cochain.fromSingleEquiv_fromSingleMk, Cochain.fromSingleEquiv_apply, Cochain.ofHom_v,
      HomologicalComplex.comp_f]
    have h1 : φ.f (n + 1) = _ := HomologicalComplex.mkHomFromSingle_f _ _
    rw [h1, Category.assoc, Iso.inv_hom_id_assoc, hab]
  let ψ : mappingCone (𝟙 S) ⟶ B := mappingCone.desc (𝟙 S) α (φ ≫ p) hα
  have sq : CommSq φ (cof G (i, n + 1)) p ψ := ⟨(mappingCone.inr_desc _ _ _ _).symm⟩
  have := hp _ (ofHoms.mk (i, n + 1))
  let l := sq.lift
  have h1 : cof G (i, n + 1) ≫ l = φ := sq.fac_left
  have h2 : l ≫ p = ψ := sq.fac_right
  let s := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (n + 1) (G i)).inv
  refine ⟨s ≫ (mappingCone.inl (𝟙 S)).v (n + 1) n (by omega) ≫ l.f n, ?_, ?_⟩
  · have h3 := mappingCone.inl_v_d (𝟙 S) (n + 1) n (n + 2) (by omega) (by omega)
    have h4 : S.d (n + 1) (n + 2) = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
    rw [h4, zero_comp, sub_zero, HomologicalComplex.id_f, Category.id_comp] at h3
    have h5 : φ.f (n + 1) = _ := HomologicalComplex.mkHomFromSingle_f _ _
    have h6 := HomologicalComplex.congr_hom h1 (n + 1)
    rw [HomologicalComplex.comp_f] at h6
    rw [Category.assoc, Category.assoc, l.comm, reassoc_of% h3]
    refine (congrArg (s ≫ ·) h6).trans ?_
    rw [h5, Iso.inv_hom_id_assoc]
  · have h3 := HomologicalComplex.congr_hom h2 n
    rw [HomologicalComplex.comp_f] at h3
    rw [Category.assoc, Category.assoc, h3, mappingCone.inl_v_desc_f, Cochain.fromSingleMk_v,
      Iso.inv_hom_id_assoc]

variable {G} in
-- The lifting property from components.
lemma rlp_of_exists_lift {E B : CochainComplex C ℤ} {p : E ⟶ B}
    (h : ∀ (i : ι) (n : ℤ) (a : G i ⟶ E.X (n + 1)) (b : G i ⟶ B.X n),
      a ≫ E.d (n + 1) (n + 2) = 0 → a ≫ p.f (n + 1) = b ≫ B.d n (n + 1) →
      ∃ e : G i ⟶ E.X n, e ≫ E.d n (n + 1) = a ∧ e ≫ p.f n = b) : (gens G).rlp p := by
  rintro _ _ _ ⟨⟨i, m⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨fun {u v} sq => ?_⟩
  let S := sph G (i, n + 1)
  change S ⟶ E at u
  change mappingCone (𝟙 S) ⟶ B at v
  have hw : u ≫ p = mappingCone.inr (𝟙 S) ≫ v := sq.w
  let s := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (n + 1) (G i)
  have hS : ∀ k l, S.d k l = 0 := fun k l => HomologicalComplex.single_obj_d _ _ _ _ _
  obtain ⟨e, he₁, he₂⟩ := h i n (s.inv ≫ u.f (n + 1))
    (s.inv ≫ (mappingCone.inl (𝟙 S)).v (n + 1) n (by omega) ≫ v.f n) (by
      rw [Category.assoc, u.comm, hS, zero_comp, comp_zero]) (by
      have h1 := mappingCone.inl_v_d (𝟙 S) (n + 1) n (n + 2) (by omega) (by omega)
      rw [hS, zero_comp, sub_zero, HomologicalComplex.id_f, Category.id_comp] at h1
      have h2 := HomologicalComplex.congr_hom hw (n + 1)
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h2
      rw [Category.assoc, Category.assoc, Category.assoc, v.comm, reassoc_of% h1]
      exact congrArg (s.inv ≫ ·) h2)
  let α : Cochain S E (-1) := Cochain.fromSingleMk e (by omega : n + 1 + (-1) = n)
  have hα : δ (-1) 0 α = Cochain.ofHom (𝟙 S ≫ u) := by
    rw [Category.id_comp, Cochain.δ_fromSingleMk e _ 0 (n + 1) (by omega)]
    apply (Cochain.fromSingleEquiv (show n + 1 + 0 = n + 1 by omega)).injective
    rw [Cochain.fromSingleEquiv_fromSingleMk, Cochain.fromSingleEquiv_apply, Cochain.ofHom_v, he₁]
  refine ⟨⟨⟨mappingCone.desc (𝟙 S) α u hα, mappingCone.inr_desc _ _ _ _, ?_⟩⟩⟩
  apply HomologicalComplex.hom_ext
  intro k
  refine mappingCone.ext_from _ (k + 1) k rfl ?_ ?_
  · by_cases hk : k = n
    · subst hk
      rw [HomologicalComplex.comp_f, mappingCone.inl_v_desc_f_assoc, Cochain.fromSingleMk_v,
        Category.assoc, he₂, Iso.hom_inv_id_assoc]
    · have h0 : IsZero (S.X (k + 1)) :=
        HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
      exact h0.eq_of_src _ _
  · rw [HomologicalComplex.comp_f, mappingCone.inr_f_desc_f_assoc]
    exact HomologicalComplex.congr_hom hw k

variable (hG : ∀ {M N : C} (q : M ⟶ N), (∀ i (x : G i ⟶ N), ∃ y, y ≫ q = x) → Epi q)

include hG in
/-- **Morphisms with the right lifting property.** Let `G i` be a family of objects of an abelian
category such that a morphism `M ⟶ N` is an epimorphism as soon as every morphism `G i ⟶ N` factors
through it. A morphism of cochain complexes is a quasi-isomorphism if it has the right lifting
property with respect to the inclusions of the complexes `G i`, placed in one degree, into the cones
of their identities. -/
theorem quasiIso_of_rlp {E B : CochainComplex C ℤ} {p : E ⟶ B} (hp : (gens G).rlp p) :
    QuasiIso p := by
  rw [RightDerivedKInjective.quasiIso_iff_acyclic_mappingCone]
  intro n
  let K := mappingCone p
  have hep : Epi (K.toCycles (n - 1) n) := by
    apply hG
    intro i x
    let z := x ≫ K.iCycles n
    have hz : z ≫ K.d n (n + 1) = 0 := by rw [Category.assoc, K.iCycles_d, comp_zero]
    let a := z ≫ (mappingCone.fst p).1.v n (n + 1) rfl
    let b := z ≫ (mappingCone.snd p).v n n (add_zero n)
    have ha : a ≫ E.d (n + 1) (n + 2) = 0 := by
      have h1 := mappingCone.d_fst_v p n (n + 1) (n + 2) rfl (by omega)
      have h2 : z ≫ K.d n (n + 1) ≫ (mappingCone.fst p).1.v (n + 1) (n + 2) (by omega) =
          z ≫ _ := congrArg (z ≫ ·) h1
      rw [reassoc_of% hz, zero_comp] at h2
      have h3 : z ≫ (-(mappingCone.fst p).1.v n (n + 1) rfl ≫ E.d (n + 1) (n + 2)) =
          -(a ≫ E.d (n + 1) (n + 2)) := by
        simp only [a, Category.assoc, Preadditive.comp_neg]
      exact neg_eq_zero.1 (h3.symm.trans h2.symm)
    have hab : a ≫ p.f (n + 1) = (-b) ≫ B.d n (n + 1) := by
      have h1 := mappingCone.d_snd_v p n (n + 1) rfl
      have h2 : z ≫ K.d n (n + 1) ≫ (mappingCone.snd p).v (n + 1) (n + 1) (add_zero _) =
          z ≫ _ := congrArg (z ≫ ·) h1
      rw [reassoc_of% hz, zero_comp, Preadditive.comp_add] at h2
      have h3 : a ≫ p.f (n + 1) + b ≫ B.d n (n + 1) = 0 := by
        simp only [a, b, Category.assoc]
        exact h2.symm
      rw [Preadditive.neg_comp]
      exact eq_neg_of_add_eq_zero_left h3
    obtain ⟨e, he₁, he₂⟩ := exists_lift_of_rlp G hp i n a (-b) ha hab
    refine ⟨-(e ≫ (mappingCone.inl p).v n (n - 1) (by omega)), ?_⟩
    rw [← cancel_mono (K.iCycles n), Category.assoc, K.toCycles_i]
    have h3 := mappingCone.inl_v_d p n (n - 1) (n + 1) (by omega) (by omega)
    have h4 := mappingCone.id_X p n (n + 1) rfl
    rw [Preadditive.neg_comp, Category.assoc, h3, Preadditive.comp_sub, reassoc_of% he₁,
      reassoc_of% he₂]
    have h5 : a ≫ (mappingCone.inl p).v (n + 1) n (by omega) + b ≫ (mappingCone.inr p).f n = z := by
      have h6 : z ≫ ((mappingCone.fst p).1.v n (n + 1) rfl ≫
          (mappingCone.inl p).v (n + 1) n (by omega) +
          (mappingCone.snd p).v n n (add_zero n) ≫ (mappingCone.inr p).f n) = z ≫ 𝟙 _ :=
        congrArg (z ≫ ·) h4
      rw [Category.comp_id, Preadditive.comp_add] at h6
      simp only [a, b, Category.assoc]
      exact h6
    refine Eq.trans ?_ h5
    simp only [Preadditive.neg_comp]
    abel
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine IsZero.of_epi_eq_zero (K.homologyπ n) ?_
  rw [← cancel_epi (K.toCycles (n - 1) n), K.toCycles_comp_homologyπ, comp_zero]

/-- **Cellular complexes.** Let `G i` be a family of objects of an abelian category. A cochain
complex `A` is cellular for this family if `0 ⟶ A` has the left lifting property with respect to
every morphism that has the right lifting property with respect to the inclusions of the complexes
`G i`, placed in one degree, into the cones of their identities. -/
def Cell : ObjectProperty (CochainComplex C ℤ) :=
  fun A => (gens G).rlp.llp (0 : (0 : CochainComplex C ℤ) ⟶ A)

variable [IsGrothendieckAbelian.{w} C]

instance instHasSmallObjectArgumentGens : HasSmallObjectArgument.{w} (gens G) :=
  CellularClass.hasSmallObjectArgument_ofHoms.{w} (cof G)

-- The chosen factorizations.
def fact : FunctorialFactorizationData (gens G).rlp.llp (gens G).rlp :=
  functorialFactorizationData _ _

-- The arrow from zero.
def zeroArrow : CochainComplex C ℤ ⥤ Arrow (CochainComplex C ℤ) where
  obj A := Arrow.mk (0 : (0 : CochainComplex C ℤ) ⟶ A)
  map f := Arrow.homMk (𝟙 _) f (by simp)

/-- **Functorial cellular resolution.** For a family `G` of objects of a Grothendieck abelian
category indexed by a small type, a functor from cochain complexes to cochain complexes with values
in the cellular complexes for `G` (`cell_res`). It is chosen by the small object argument together
with a natural map `ρ` to the identity functor. -/
def res : CochainComplex C ℤ ⥤ CochainComplex C ℤ := zeroArrow ⋙ (fact G).Z

-- The resolution map.
def ρ : res G ⟶ 𝟭 (CochainComplex C ℤ) := Functor.whiskerLeft zeroArrow (fact G).p

lemma cell_res (A : CochainComplex C ℤ) : Cell G ((res G).obj A) := by
  have h1 := (fact G).hi (zeroArrow.obj A)
  have h2 : (fact G).i.app (zeroArrow.obj A) = 0 := (isZero_zero _).eq_of_src _ _
  rw [h2] at h1
  exact h1

include hG in
/-- **Cellular resolutions are quasi-isomorphisms.** Let `G i` be a family of objects of a
Grothendieck abelian category indexed by a small type, such that a morphism `M ⟶ N` is an
epimorphism as soon as every morphism `G i ⟶ N` factors through it. The map `ρ` from the cellular
resolution `res G` of a cochain complex to the complex is a quasi-isomorphism. -/
lemma quasiIso_ρ (A : CochainComplex C ℤ) : QuasiIso ((ρ G).app A) :=
  quasiIso_of_rlp G hG ((fact G).hp (zeroArrow.obj A))

end

end MathlibExt.CellularResolution
