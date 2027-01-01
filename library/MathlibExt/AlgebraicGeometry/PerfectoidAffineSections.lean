/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidDiamondModels
import MathlibExt.AlgebraicGeometry.PerfectoidBoundedFamily
import MathlibExt.AlgebraicGeometry.PerfectoidGeometricPoints
import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact
import Mathlib.CategoryTheory.ConcreteCategory.ReflectsIso
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# Sections of v-sheaves on affine perfectoids

Maps from the sheaf of an affine perfectoid `P` to a v-sheaf are the sections of the v-sheaf over
`P`. Covering sieves of the v-topology contain finite families jointly surjective on points.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison

open CategoryTheory CategoryTheory.Limits Opposite
open AffinePerfectoidVSite PerfectoidLocalModels PerfectoidDiamondModels
open MathlibExt.RingTheory.CompleteHuberPairModels

variable (p : ℕ) [Fact p.Prime]

/-- Maps from the sheafified affine representable of `P` correspond to sections over `P`. -/
def affineSections {P : Affine p} {F : VSheaf p} :
    (affineSheaf p P ⟶ F) ≃ F.obj.obj (op P) :=
  ((sheafificationAdjunction (topology p) (Type 1)).homEquiv
    (uliftYoneda.{1}.obj P) F).trans uliftYonedaEquiv.{1}

/-- Composing with a map of v-sheaves applies that map to the corresponding section. -/
theorem affineSections_comp {P : Affine p} {F G : VSheaf p}
    (x : affineSheaf p P ⟶ F) (f : F ⟶ G) :
    affineSections p (x ≫ f) = f.hom.app (op P) (affineSections p x) := rfl

/-- Composing with a map of affine perfectoids restricts the corresponding section. -/
theorem affineSections_precomp {P Q : Affine p} {F : VSheaf p}
    (f : Q ⟶ P) (x : affineSheaf p P ⟶ F) :
    affineSections p (affineMap p f ≫ x) = F.obj.map f.op (affineSections p x) := by
  let adj := sheafificationAdjunction (topology p) (Type 1)
  exact (congrArg uliftYonedaEquiv.{1}
    (adj.homEquiv_naturality_left (uliftYoneda.{1}.map f) x)).trans
      (uliftYonedaEquiv_naturality _ f.op).symm

/-- Sections of the target of a jointly epimorphic family lift locally to members of the family. -/
theorem jointlyEpi_local {I : Type 1} {U : I → VSheaf p} {F : VSheaf p}
    {f : ∀ i, U i ⟶ F} (hf : JointlyEpi p U f) {P : Affine p} (b : affineSheaf p P ⟶ F) :
    ∃ S : Sieve P, S ∈ topology p P ∧ ∀ ⦃Q : Affine p⦄ (g : Q ⟶ P), S g →
      ∃ (i : I) (z : affineSheaf p Q ⟶ U i), z ≫ f i = affineMap p g ≫ b := by
  let D : Subfunctor F.obj := ⨆ i, Subfunctor.range (f i).hom
  let L := D.sheafify (topology p)
  let H : VSheaf p := ⟨L.toFunctor, (isSheaf_iff_isSheaf_of_type _ _).2
    (D.sheafify_isSheaf ((isSheaf_iff_isSheaf_of_type _ _).1 F.property))⟩
  let j : H ⟶ F := ⟨L.ι⟩
  have hj : Mono j := (sheafToPresheaf _ _).mono_of_mono_map (show Mono L.ι by infer_instance)
  have hj' : Epi j := by
    constructor
    intro Y a b h
    apply hf Y a b
    intro i
    have hi : Subfunctor.range (f i).hom ≤ L :=
      (le_iSup (fun k ↦ Subfunctor.range (f k).hom) i).trans (D.le_sheafify _)
    let l : U i ⟶ H := ⟨Subfunctor.lift (f i).hom hi⟩
    change (l ≫ j) ≫ a = (l ≫ j) ≫ b
    rw [Category.assoc, h, Category.assoc]
  have : IsIso j := isIso_of_mono_of_epi j
  have hL : L = ⊤ := (Subfunctor.eq_top_iff_isIso _).2
    (show IsIso ((sheafToPresheaf _ _).map j) by infer_instance)
  have hb : affineSections p b ∈ L.obj (op P) := by rw [hL]; trivial
  refine ⟨_, hb, ?_⟩
  intro Q g hg
  change F.obj.map g.op (affineSections p b) ∈ D.obj (op Q) at hg
  rw [show D = _ from rfl, Subfunctor.iSup_obj, Set.mem_iUnion] at hg
  obtain ⟨i, z, hz⟩ := hg
  refine ⟨i, (affineSections p).symm z, (affineSections p).injective ?_⟩
  rw [affineSections_comp, Equiv.apply_symm_apply, affineSections_precomp]
  exact hz

/-- The sieve contains a finite family of maps jointly surjective on points. -/
def FiniteOnPoints {P : Affine p} (S : Sieve P) : Prop :=
  ∃ (I : Type 1) (_ : Finite I) (U : I → Affine p) (f : ∀ i, U i ⟶ P),
    (∀ i, S (f i)) ∧ ∀ x : Space p P, ∃ (i : I) (y : Space p (U i)), spaceMap p (f i) y = x

/-- A sieve covers if every pullback contains a finite family jointly surjective on points. -/
private def finitePointTopology : GrothendieckTopology (Affine p) where
  sieves P := {S | ∀ (Q : Affine p) (g : Q ⟶ P), FiniteOnPoints p (S.pullback g)}
  top_mem' P Q g := ⟨PUnit, inferInstance, fun _ ↦ Q, fun _ ↦ 𝟙 Q,
    fun _ ↦ trivial, fun x ↦ ⟨PUnit.unit, x, rfl⟩⟩
  pullback_stable' _ _ _ g h Q f := by
    rw [← Sieve.pullback_comp]
    exact h Q (f ≫ g)
  transitive' P S hs R hr Q g := by
    obtain ⟨I, hI, U, f, hf, hc⟩ := hs Q g
    have hh (i : I) : FiniteOnPoints p (R.pullback (f i ≫ g)) := by
      simpa only [Sieve.pullback_id] using hr (hf i) (U i) (𝟙 _)
    unfold FiniteOnPoints at hh
    choose K hK V t ht using hh
    refine ⟨Σ i, K i, inferInstance, fun k ↦ V k.1 k.2, fun k ↦ t k.1 k.2 ≫ f k.1, ?_, ?_⟩
    · rintro ⟨i, j⟩
      change R ((t i j ≫ f i) ≫ g)
      rw [Category.assoc]
      exact (ht i).1 j
    · intro x
      obtain ⟨i, y, rfl⟩ := hc x
      obtain ⟨j, z, rfl⟩ := (ht i).2 y
      exact ⟨⟨i, j⟩, z, rfl⟩

private theorem common_affine {P A B : Affine p} (f : A ⟶ P) (g : B ⟶ P)
    (h : ∃ (x : Space p A) (y : Space p B), spaceMap p f x = spaceMap p g y) :
    ∃ (T : Affine p) (a : T ⟶ A) (b : T ⟶ B), a ≫ f = b ≫ g ∧
      ∀ (x : Space p A) (y : Space p B), spaceMap p f x = spaceMap p g y →
        ∃ z : Space p T, spaceMap p a z = x := by
  let I := {w : Space p A × Space p B // spaceMap p f w.1 = spaceMap p g w.2}
  have : Nonempty I := by obtain ⟨x, y, e⟩ := h; exact ⟨⟨(x, y), e⟩⟩
  choose T a b z hz using fun i : I ↦ amalgamate_point f g i.val.1 i.val.2 i.property
  obtain ⟨U, l, r, j, he, hl, _⟩ := affine_cone_of_family f g a b (fun i ↦ (hz i).1)
  refine ⟨U, l, r, he, fun x y e ↦ ?_⟩
  let i : I := ⟨(x, y), e⟩
  refine ⟨spaceMap p (j i) (z i), ?_⟩
  change spaceMap p (j i ≫ l) (z i) = x
  rw [hl i]
  exact (hz i).2.1

private theorem topology_le_finitePointTopology : topology p ≤ finitePointTopology p := by
  apply sInf_le
  intro I P U f hf Q g
  obtain ⟨J, V, _, e⟩ := hf ⊤ P.toHuberPair.isCompact_space
  let K := {i : J // ∃ (x : Space p Q) (y : Space p (U i)),
    spaceMap p g x = spaceMap p (f i) y}
  have hh := fun i : K ↦ common_affine p g (f i.val) i.property
  choose T a b h using hh
  refine ⟨K, inferInstance, T, a, ?_, ?_⟩
  · intro i
    change Sieve.ofArrows U f (a i ≫ g)
    rw [(h i).1]
    exact (Sieve.ofArrows U f).downward_closed (Sieve.ofArrows_mk U f i.val) _
  · intro x
    have hx : spaceMap p g x ∈ (↑(⊤ : TopologicalSpace.Opens (Space p P)) : Set _) := trivial
    rw [e] at hx
    obtain ⟨i, hi, y, _, hy⟩ := Set.mem_iUnion₂.mp hx
    let k : K := ⟨⟨i, hi⟩, x, y, hy.symm⟩
    exact ⟨k, (h k).2 x y hy.symm⟩

/-- A v-covering sieve contains a finite family that is jointly surjective on points. -/
theorem finiteOnPoints_of_mem {P : Affine p} {S : Sieve P} (hS : S ∈ topology p P) :
    FiniteOnPoints p S := by
  simpa only [Sieve.pullback_id] using topology_le_finitePointTopology p P hS P (𝟙 P)

end MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison
