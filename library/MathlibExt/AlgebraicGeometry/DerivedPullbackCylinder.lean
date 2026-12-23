/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
public import Mathlib.Topology.Homotopy.Equiv
import MathlibExt.Topology.Homotopy.MappingPathFibration
import MathlibExt.Topology.Convenient.StdSimplexMinimalFace
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Realization of simplicial cylinder endpoints

The inclusion at zero of any simplicial set into its cylinder induces a homotopy equivalence
on geometric realizations. Realized horn inclusions lift against maps with the homotopy
lifting property. By singular adjunction the same holds for realized anodyne extensions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Convexity
open scoped Simplicial

universe v

namespace MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
namespace RealizedHorn

variable {n : ℕ} (k : Fin (n + 2))

private abbrev ΔT (d : ℕ) := StdSimplex ℝ (Fin (d + 1))
private abbrev other := {j : Fin (n + 2) // j ≠ k}

private lemma othersNonempty : (Finset.univ : Finset (other k)).Nonempty :=
  ⟨⟨k.succAbove 0, Fin.succAbove_ne _ _⟩, Finset.mem_univ _⟩

private def height (x : ΔT (n + 1)) : ℝ :=
  Finset.univ.inf' (othersNonempty k) fun j => x.weights j.val

private lemma attained (x : ΔT (n + 1)) : ∃ j : other k, height k x = x.weights j.val := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' (othersNonempty k) (fun j => x.weights j.val)
  exact ⟨j, hj⟩

private lemma height_le (x : ΔT (n + 1)) (j : other k) : height k x ≤ x.weights j.val :=
  Finset.inf'_le _ (Finset.mem_univ j)

private lemma height_mem (x : ΔT (n + 1)) : height k x ∈ unitInterval := by
  obtain ⟨j, hj⟩ := attained k x
  rw [hj]
  exact ⟨x.weights_nonneg _, x.weights_apply_le_one _⟩

private lemma height_continuous : Continuous (height k) := by
  exact Continuous.finset_inf'_apply _ fun j _ => StdSimplex.continuous_weights_apply (R := ℝ) j.val

-- At time zero all coordinates other than k lose their common minimum to k. At time
-- height x the entire mass is restored; this time is zero on the horn itself.
private def shift (z : ΔT (n + 1) × unitInterval) : ℝ := max (height k z.1 - z.2) 0

private def slide (z : ΔT (n + 1) × unitInterval) : ΔT (n + 1) where
  weights := Finsupp.equivFunOnFinite.symm fun j =>
    z.1.weights j - shift k z + if j = k then (n + 2 : ℝ) * shift k z else 0
  nonneg j := by
    change 0 ≤ z.1.weights j - shift k z + if j = k then (n + 2 : ℝ) * shift k z else 0
    have hs : 0 ≤ shift k z := le_max_right _ _
    split
    · nlinarith [z.1.weights_nonneg j, Nat.cast_nonneg (α := ℝ) n]
    · rename_i hj
      have h := height_le k z.1 ⟨j, hj⟩
      rw [add_zero, sub_nonneg]
      exact max_le (sub_le_self _ z.2.2.1 |>.trans h) (z.1.weights_nonneg _)
  total := by
    simp [Finsupp.sum_fintype, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      z.1.total_of_fintype, nsmul_eq_mul]
    ring

private lemma slide_weights (z : ΔT (n + 1) × unitInterval) (j : Fin (n + 2)) :
    (slide k z).weights j = z.1.weights j - shift k z +
      if j = k then (n + 2 : ℝ) * shift k z else 0 := by simp [slide]

private lemma slide_continuous : Continuous (slide k) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).continuous_iff]
  apply continuous_pi
  intro j
  change Continuous (fun z => (slide k z).weights j)
  have hc : Continuous (shift k) :=
    ((height_continuous k |>.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).max continuous_const
  simp only [slide_weights]
  split <;> fun_prop

private lemma slide_stop (x : ΔT (n + 1)) :
    slide k (x, ⟨height k x, height_mem k x⟩) = x := by
  apply StdSimplex.ext
  ext j
  simp [slide_weights, shift]

private lemma slide_face (x : ΔT (n + 1)) (j : other k) (hj : height k x = x.weights j.val) :
    (slide k (x, 0)).weights j.val = 0 := by
  rw [slide_weights, ite_eq_right j.property, shift]
  simp [max_eq_left (height_mem k x).1, hj.symm]

private lemma face_zero (j : Fin (n + 2)) (x : ΔT n) :
    (x.map (SimplexCategory.δ j)).weights j = 0 := by
  apply (StdSimplex.mem_range_map_iff _ _).mp ⟨x, rfl⟩
  rw [SimplexCategory.coe_δ, Fin.range_succAbove]
  simp

private lemma height_zero (j : other k) (x : ΔT n) :
    height k (x.map (SimplexCategory.δ j.val)) = 0 := by
  exact le_antisymm ((height_le k _ j).trans_eq (face_zero _ _)) (height_mem k _).1

private lemma splitFace (j : Fin (n + 2)) :
    ∃ σ : ⦋n + 1⦌ ⟶ ⦋n⦌, SimplexCategory.δ j ≫ σ = 𝟙 _ := by
  cases j using Fin.lastCases with
  | last => exact ⟨SimplexCategory.σ (Fin.last n), SimplexCategory.δ_comp_σ_succ⟩
  | cast i => exact ⟨SimplexCategory.σ i, SimplexCategory.δ_comp_σ_self⟩

private def dropFace (j : Fin (n + 2)) := (splitFace j).choose

private lemma drop_face (j : Fin (n + 2)) (x : ΔT n) :
    (x.map (SimplexCategory.δ j)).map (dropFace j) = x := by
  rw [StdSimplex.map_map]
  change x.map (SimplexCategory.δ j ≫ dropFace j) = _
  rw [show SimplexCategory.δ j ≫ dropFace j = 𝟙 _ from (splitFace j).choose_spec]
  exact x.map_id

private lemma factor {m : ℕ} (φ : ⦋m⦌ ⟶ ⦋n + 1⦌) (q : ΔT m)
    (hq : ∀ a, 0 < q.weights a) (j : Fin (n + 2)) (hj : (q.map φ).weights j = 0) :
    (φ ≫ dropFace j) ≫ SimplexCategory.δ j = φ := by
  ext a : 3
  have hm : φ a ∈ Set.range (SimplexCategory.δ j) := by
    rw [SimplexCategory.coe_δ, Fin.range_succAbove]
    change φ a ≠ j
    intro e
    have hmem : j ∈ Set.range φ := ⟨a, e⟩
    rw [StdSimplex.range_eq_support_of_map_strictly_positive hq] at hmem
    exact hmem hj
  obtain ⟨b, hb⟩ := hm
  change SimplexCategory.δ j (dropFace j (φ a)) = φ a
  rw [← hb]
  exact congrArg (fun f : ⦋n⦌ ⟶ ⦋n⦌ => SimplexCategory.δ j (f b)) (splitFace j).choose_spec

private abbrev HornT := SSet.toTop.{v}.obj (SSet.horn (n + 1) k : SSet)
private abbrev simplexT (m : ℕ) := SSet.toTop.{v}.obj (Δ[m] : SSet)

private def piece (j : other k) : C(ΔT (n + 1), HornT.{v} k) where
  toFun x := SSet.toTop.map (SSet.horn.ι k j.val j.property)
    (⦋n⦌.toTopHomeo.symm (x.map (dropFace j.val)))
  continuous_toFun := by fun_prop

-- The positive support face factors through either codimension-one face on the overlap.
private lemma agree (x : ΔT (n + 1)) (j l : other k) (hj : x.weights j.val = 0)
    (hl : x.weights l.val = 0) : piece.{v} k j x = piece k l x := by
  obtain ⟨m, φ, _, q, hq, h⟩ := StdSimplex.exists_support_face_mono x
  change q.map φ = x at h
  subst x
  have he : SSet.stdSimplex.{v}.map (φ ≫ dropFace j.val) ≫ SSet.horn.ι k j.val j.property =
      SSet.stdSimplex.map (φ ≫ dropFace l.val) ≫ SSet.horn.ι k l.val l.property := by
    apply (cancel_mono (SSet.horn (n + 1) k).ι).mp
    rw [Category.assoc, Category.assoc, SSet.horn.ι_ι, SSet.horn.ι_ι]
    change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map (SimplexCategory.δ j.val) =
      SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map (SimplexCategory.δ l.val)
    rw [← Functor.map_comp, ← Functor.map_comp, factor φ q hq _ hj, factor φ q hq _ hl]
  have ht := congrArg (fun f => SSet.toTop.map f (⦋m⦌.toTopHomeo.symm q)) he
  rw [SSet.toTop.map_comp, SSet.toTop.map_comp, TopCat.comp_app, TopCat.comp_app,
    ← SimplexCategory.toTopHomeo_symm_naturality_apply,
    ← SimplexCategory.toTopHomeo_symm_naturality_apply] at ht
  change SSet.toTop.map _ (⦋n⦌.toTopHomeo.symm ((q.map φ).map (dropFace j.val))) =
    SSet.toTop.map _ (⦋n⦌.toTopHomeo.symm ((q.map φ).map (dropFace l.val)))
  rw [StdSimplex.map_map, StdSimplex.map_map]
  exact ht

private def retract (x : ΔT (n + 1)) : HornT.{v} k :=
  piece k (attained k x).choose (slide k (x, 0))

private lemma retract_eq (x : ΔT (n + 1)) (j : other k) (h : height k x = x.weights j.val) :
    retract.{v} k x = piece k j (slide k (x, 0)) :=
  agree k _ _ _ (slide_face k _ _ (attained k x).choose_spec) (slide_face k _ _ h)

private lemma retract_continuous : Continuous (retract.{v} k) := by
  let F (j : other k) : Set (ΔT (n + 1)) := Set.ofPred fun x => height k x = x.weights j.val
  apply (locallyFinite_of_finite F).continuous
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (attained k x)
  · intro j
    exact isClosed_eq (height_continuous k) (StdSimplex.continuous_weights_apply (R := ℝ) j.val)
  · intro j
    exact ((piece k j).continuous.comp ((slide_continuous k).comp
      (continuous_id.prodMk continuous_const))).continuousOn.congr fun x hx => retract_eq k x j hx

private lemma retract_face (j : other k) (x : ΔT n) :
    retract.{v} k (x.map (SimplexCategory.δ j.val)) =
      SSet.toTop.map (SSet.horn.ι k j.val j.property) (⦋n⦌.toTopHomeo.symm x) := by
  rw [retract_eq k _ j ((height_zero k j x).trans (face_zero _ _).symm)]
  have hs := slide_stop k (x.map (SimplexCategory.δ j.val))
  rw [show (⟨height k _, height_mem k (x.map (SimplexCategory.δ j.val))⟩ : unitInterval) = 0
    from Subtype.ext (height_zero k j x)] at hs
  rw [hs]
  change SSet.toTop.map _ (⦋n⦌.toTopHomeo.symm
    ((x.map (SimplexCategory.δ j.val)).map (dropFace j.val))) = _
  rw [drop_face]

private lemma retract_inclusion (x : ΔT (n + 1)) :
    SSet.toTop.{v}.map (SSet.horn _ k).ι (retract k x) =
      ⦋n + 1⦌.toTopHomeo.symm (slide k (x, 0)) := by
  obtain ⟨j, hj⟩ := attained k x
  rw [retract_eq k x j hj]
  have hmem : slide k (x, 0) ∈ Set.range (StdSimplex.map (SimplexCategory.δ j.val)) := by
    rw [StdSimplex.mem_range_map_iff, SimplexCategory.coe_δ, Fin.range_succAbove]
    intro i hi
    have : i = j.val := by simpa using hi
    subst i
    exact slide_face k x j hj
  obtain ⟨q, hq⟩ := hmem
  rw [← hq]
  change SSet.toTop.map _ (SSet.toTop.map (SSet.horn.ι k j.val j.property)
    (⦋n⦌.toTopHomeo.symm ((q.map (SimplexCategory.δ j.val)).map (dropFace j.val)))) = _
  rw [drop_face, ← TopCat.comp_app, ← SSet.toTop.map_comp, SSet.horn.ι_ι]
  exact (SimplexCategory.toTopHomeo_symm_naturality_apply _ _).symm

private lemma horn_ext {Y : TopCat.{v}} {f g : HornT k ⟶ Y}
    (h : ∀ (j : other k) (x : ΔT n),
      f (SSet.toTop.map (SSet.horn.ι k j.val j.property) (⦋n⦌.toTopHomeo.symm x)) =
      g (SSet.toTop.map (SSet.horn.ι k j.val j.property) (⦋n⦌.toTopHomeo.symm x))) : f = g := by
  apply (sSetTopAdj.homEquiv _ _).injective
  apply SSet.horn.hom_ext'
  intro j hj
  rw [← sSetTopAdj.homEquiv_naturality_left, ← sSetTopAdj.homEquiv_naturality_left]
  congr 1
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨q, rfl⟩ := ⦋n⦌.toTopHomeo.symm.surjective x
  exact h ⟨j, hj⟩ q

private def retr : simplexT.{v} (n + 1) ⟶ HornT k :=
  TopCat.ofHom ⟨fun x => retract k (⦋n + 1⦌.toTopHomeo x),
    (retract_continuous k).comp (SimplexCategory.toTopHomeo _).continuous⟩

private def track : simplexT.{v} (n + 1) ⊗ TopCat.I ⟶ simplexT (n + 1) :=
  TopCat.ofHom ⟨fun z => ⦋n + 1⦌.toTopHomeo.symm
    (slide k (⦋n + 1⦌.toTopHomeo z.1, TopCat.I.homeomorph z.2)),
    (SimplexCategory.toTopHomeo _).symm.continuous.comp ((slide_continuous k).comp
      (((SimplexCategory.toTopHomeo _).continuous.comp continuous_fst).prodMk
        (TopCat.I.homeomorph.continuous.comp continuous_snd)))⟩

private def finish : simplexT.{v} (n + 1) ⟶ simplexT (n + 1) ⊗ TopCat.I :=
  TopCat.ofHom ⟨fun x => (x, TopCat.I.homeomorph.symm
    ⟨height k (⦋n + 1⦌.toTopHomeo x), height_mem k _⟩),
    continuous_id.prodMk (TopCat.I.homeomorph.symm.continuous.comp
      (((height_continuous k).comp (SimplexCategory.toTopHomeo _).continuous).subtype_mk _))⟩

private lemma track_start :
    TopCat.ι₀ ≫ track.{v} k = retr k ≫ SSet.toTop.map (SSet.horn _ k).ι := by
  apply ConcreteCategory.hom_ext
  intro x
  change ⦋n + 1⦌.toTopHomeo.symm (slide k (⦋n + 1⦌.toTopHomeo x, TopCat.I.homeomorph.{v} 0)) =
    SSet.toTop.map _ (retract k (⦋n + 1⦌.toTopHomeo x))
  rw [TopCat.I.homeomorph_zero, retract_inclusion]

private lemma track_finish : finish.{v} k ≫ track k = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro x
  change ⦋n + 1⦌.toTopHomeo.symm (slide k (⦋n + 1⦌.toTopHomeo x, TopCat.I.homeomorph.{v}
    (TopCat.I.homeomorph.symm ⟨height k (⦋n + 1⦌.toTopHomeo x), height_mem k _⟩))) = x
  rw [Homeomorph.apply_symm_apply, slide_stop, Homeomorph.symm_apply_apply]

private lemma face_point (j : other k) (x : ΔT n) :
    SSet.toTop.{v}.map (SSet.horn _ k).ι
      (SSet.toTop.map (SSet.horn.ι k j.val j.property) (⦋n⦌.toTopHomeo.symm x)) =
    ⦋n + 1⦌.toTopHomeo.symm (x.map (SimplexCategory.δ j.val)) := by
  rw [← TopCat.comp_app, ← SSet.toTop.map_comp, SSet.horn.ι_ι]
  exact (SimplexCategory.toTopHomeo_symm_naturality_apply _ _).symm

private lemma finish_face (j : other k) (x : ΔT n) :
    finish.{v} k (⦋n + 1⦌.toTopHomeo.symm (x.map (SimplexCategory.δ j.val))) =
      TopCat.ι₀ (X := simplexT (n + 1))
        (⦋n + 1⦌.toTopHomeo.symm (x.map (SimplexCategory.δ j.val))) := by
  refine Prod.ext rfl ?_
  apply TopCat.I.homeomorph.{v}.injective
  change TopCat.I.homeomorph.{v} (TopCat.I.homeomorph.symm
    ⟨height k (⦋n + 1⦌.toTopHomeo (⦋n + 1⦌.toTopHomeo.{v}.symm
      (x.map (SimplexCategory.δ j.val)))), height_mem k _⟩) = TopCat.I.homeomorph.{v} 0
  rw [Homeomorph.apply_symm_apply, TopCat.I.homeomorph_zero]
  apply Subtype.ext
  change height k (⦋n + 1⦌.toTopHomeo (⦋n + 1⦌.toTopHomeo.symm
    (x.map (SimplexCategory.δ j.val)))) = 0
  rw [Homeomorph.apply_symm_apply, height_zero]

private lemma lifts {E B : TopCat.{v}} (p : E ⟶ B)
    (hp : ∀ W : TopCat.{v}, HasLiftingProperty (TopCat.ι₀ (X := W)) p) :
    HasLiftingProperty (SSet.toTop.map (SSet.horn _ k).ι) p := by
  constructor
  intro a b sq
  have sq' : CommSq (retr k ≫ a) TopCat.ι₀ p (track k ≫ b) := by
    constructor
    rw [Category.assoc, sq.w, ← Category.assoc, ← track_start, Category.assoc]
  have := hp (simplexT (n + 1))
  refine CommSq.HasLift.mk' ⟨finish k ≫ sq'.lift, ?_, ?_⟩
  · apply horn_ext k
    intro j x
    rw [TopCat.comp_app, face_point, TopCat.comp_app, finish_face, ← TopCat.comp_app,
      sq'.fac_left, TopCat.comp_app]
    change a (retract k (⦋n + 1⦌.toTopHomeo (⦋n + 1⦌.toTopHomeo.symm
      (x.map (SimplexCategory.δ j.val))))) = _
    rw [Homeomorph.apply_symm_apply, retract_face]
  · rw [Category.assoc, sq'.fac_right, ← Category.assoc, track_finish, Category.id_comp]

end RealizedHorn

private theorem realizedLifts {X Y : SSet.{v}} {i : X ⟶ Y} (hi : SSet.anodyneExtensions i)
    {E B : TopCat.{v}} (p : E ⟶ B)
    (hp : ∀ W : TopCat.{v}, HasLiftingProperty (TopCat.ι₀ (X := W)) p) :
    HasLiftingProperty (SSet.toTop.map i) p := by
  rw [sSetTopAdj.hasLiftingProperty_iff]
  apply hi
  change SSet.modelCategoryQuillen.J.rlp (TopCat.toSSet.map p)
  intro A D j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  exact (sSetTopAdj.hasLiftingProperty_iff _ _).mp (RealizedHorn.lifts k p hp)

private theorem homotopic_of_lifts {X Y : TopCat.{v}} (i : X ⟶ Y) (r : Y ⟶ X)
    (h : i ≫ r = 𝟙 X) [HasLiftingProperty i (TopCat.pathEndpoints Y)] :
    (i.hom.comp r.hom).Homotopic (ContinuousMap.id Y) := by
  let a : X ⟶ TopCat.pathObject Y := i ≫ TopCat.ofHom ContinuousMap.const'
  have sq : CommSq a i (TopCat.pathEndpoints Y) (prod.lift (r ≫ i) (𝟙 Y)) := by
    constructor
    apply prod.hom_ext
    · simp only [Category.assoc, TopCat.pathEndpoints, prod.lift_fst]
      rw [← Category.assoc i r, h, Category.id_comp]
      rfl
    · simp only [Category.assoc, TopCat.pathEndpoints, prod.lift_snd, Category.comp_id]
      rfl
  have e₀ : sq.lift ≫ TopCat.pathEvalZero Y = r ≫ i := by
    simpa only [TopCat.pathEndpoints, Category.assoc, prod.lift_fst] using
      sq.fac_right_assoc (prod.fst : Y ⨯ Y ⟶ Y)
  have e₁ : sq.lift ≫ TopCat.pathEvalOne Y = 𝟙 Y := by
    simpa only [TopCat.pathEndpoints, Category.assoc, prod.lift_snd] using
      sq.fac_right_assoc (prod.snd : Y ⨯ Y ⟶ Y)
  refine ⟨{ toFun := fun z => sq.lift z.2 (TopCat.I.homeomorph.symm z.1)
            continuous_toFun := continuous_eval.comp ((sq.lift.hom.continuous.comp
              continuous_snd).prodMk (TopCat.I.homeomorph.symm.continuous.comp continuous_fst))
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro y
    rw [show TopCat.I.homeomorph.{v}.symm 0 = 0 from
      TopCat.I.homeomorph.injective (by simp)]
    exact ConcreteCategory.congr_hom e₀ y
  · intro y
    rw [show TopCat.I.homeomorph.{v}.symm 1 = 1 from
      TopCat.I.homeomorph.injective (by simp)]
    exact ConcreteCategory.congr_hom e₁ y

private theorem anodyneZero (D : SSet.{v}) : SSet.anodyneExtensions (SSet.ι₀ (X := D)) := by
  let a : 𝟙_ SSet.{v} ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have h : SSet.Subcomplex.range a = SSet.horn 1 0 := by
    ext m x
    rw [SSet.mem_horn_iff]
    constructor
    · rintro ⟨z, rfl⟩ H
      have hh := Set.eq_univ_iff_forall.mp H 1
      rcases hh with ⟨b, hb⟩ | hb
      · exact zero_ne_one (α := Fin 2) hb
      · exact one_ne_zero (α := Fin 2) hb
    · intro hx
      refine ⟨PUnit.unit, ?_⟩
      apply SSet.stdSimplex.objEquiv.injective
      ext t : 3
      change (0 : Fin 2) = SSet.stdSimplex.asOrderHom x t
      by_contra ht
      apply hx
      rw [Set.eq_univ_iff_forall]
      intro y
      by_cases hy : y = 0
      · exact Or.inr hy
      · have he : ∀ b c : Fin 2, 0 ≠ b → c ≠ 0 → b = c := by decide
        exact Or.inl ⟨t, he _ _ ht hy⟩
  have : Mono a := ⟨fun _ _ _ => CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩
  have ha : SSet.anodyneExtensions a := by
    rw [← SSet.Subcomplex.toRange_ι a, SSet.anodyneExtensions.cancel_left_of_respectsIso, h]
    exact SSet.anodyneExtensions.horn_ι _
  change SSet.anodyneExtensions ((ρ_ D).inv ≫ D ◁ a)
  rw [SSet.anodyneExtensions.cancel_left_of_respectsIso]
  exact ha.whiskerLeft _

public theorem cylinder_equiv (D : SSet.{v}) :
    ∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj D) (SSet.toTop.obj (D ⊗ Δ[1])),
      e.toFun = (SSet.toTop.map SSet.ι₀).hom := by
  let p := SSet.toTop.map (CartesianMonoidalCategory.fst D (Δ[1] : SSet.{v}))
  have h : SSet.toTop.map SSet.ι₀ ≫ p = 𝟙 _ := by
    unfold p
    rw [← SSet.toTop.map_comp, SSet.ι₀_fst, SSet.toTop.map_id]
  have := realizedLifts (anodyneZero D) (TopCat.pathEndpoints (SSet.toTop.obj (D ⊗ Δ[1])))
    (TopCat.pathEndpoints_hasLiftingProperty _)
  refine ⟨⟨_, p.hom, ?_, homotopic_of_lifts _ p h⟩, rfl⟩
  rw [show p.hom.comp (SSet.toTop.map SSet.ι₀).hom = ContinuousMap.id (SSet.toTop.obj D) from
    ContinuousMap.ext (fun x ↦ ConcreteCategory.congr_hom h x)]

end MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
