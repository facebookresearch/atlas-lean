/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Circle characters of a projective limit

A character sees one stage of a directed system with dually embedded projection images.
Continuity of the factor on the image is essential: the projection from the limit to its
image need not be a quotient map. The small-arc test supplies this missing step.

Reference: H. Glöckner, R. Gramlich and T. Hartnick, *Final Group Topologies, Kac-Moody
Groups and Pontryagin Duality*, Lemma 8.1 (https://arxiv.org/pdf/math/0603537v3).
-/

public section
open Set Function Topology Filter Real CategoryTheory
noncomputable section
namespace PontryaginDual
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

private abbrev arc := Circle.centeredArc (π / 2)
private theorem arc_nhds : arc ∈ 𝓝 (1 : Circle) := by
  simpa using Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial

/-- **One arc tests continuity of a circle homomorphism.** An abstract homomorphism
from a topological group into the unit circle is continuous if and only if the preimage
of the open arc with arguments between $-\pi/2$ and $\pi/2$ is a neighborhood of the
identity. The homomorphism is not assumed continuous in this criterion.

Source: This open-arc version is derived here from the semicircle continuity criterion
used in H. Glöckner, R. Gramlich and T. Hartnick, [*Final Group Topologies, Kac-Moody
Groups and Pontryagin Duality*](https://arxiv.org/pdf/math/0603537v3), proof of
Lemma 8.1(a), p. 33; the authors cite their reference 53, Lemma 2.1. -/
theorem continuous_iff_arc [IsTopologicalGroup G] (f : G →* Circle) : Continuous f ↔
    f ⁻¹' Circle.centeredArc (π / 2) ∈ 𝓝 (1 : G) := by
  refine ⟨fun h ↦ h.continuousAt ((f.map_one.symm ▸ arc_nhds) : arc ∈ 𝓝 (f 1)), fun h ↦ ?_⟩
  apply continuous_of_continuousAt_one f
  rw [ContinuousAt, f.map_one]; apply Circle.hasBasis_centeredArc_div_two_pow.tendsto_right_iff.mpr
  intro n _; induction n with
  | zero => simpa only [Nat.zero_add, pow_one] using (show ∀ᶠ x in 𝓝 (1 : G), f x ∈ arc from h)
  | succ n ih =>
    have pow : Tendsto (fun g : G ↦ g ^ 2) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_pow 2).tendsto (1 : G)
    filter_upwards [h, pow ih] with g hg hgg
    have h2 : f g ^ (2 : ℕ) ∈ Circle.centeredArc (π / 2 ^ (n + 1)) := by
      rw [← _root_.map_pow]; exact hgg
    have hs : π / 2 ^ (n + 1) ≤ π := div_le_self pi_nonneg (one_le_pow₀ one_le_two)
    simpa only [div_div, ← pow_succ, Nat.cast_ofNat] using Circle.mem_centeredArc_div hs hg h2

/-- **Under a small-arc condition a circle character descends continuously to a projection image.**
Let $G$ be a group with a topology, $H$ a topological group, $q:G\to H$ a group homomorphism, and
$\chi$ a continuous circle character of $G$. If the preimage of some identity neighborhood of $H$ is
sent by $\chi$ into the open right semicircle, then $\chi$ factors through a unique continuous
character on the image of $q$ with its subspace topology. The map $q$ need not be continuous, open,
or onto.

Source: H. Glöckner, R. Gramlich and T. Hartnick, [*Final Group Topologies, Kac-Moody
Groups and Pontryagin Duality*](https://arxiv.org/pdf/math/0603537v3), proof of Lemma 8.1(a),
p. 33, for a projective system of abelian groups. This neighborhood formulation is derived here. -/
theorem descend_range [IsTopologicalGroup H] (q : G →* H) (χ : PontryaginDual G)
    {V : Set H} (hv : V ∈ 𝓝 1) (small : MapsTo χ (q ⁻¹' V) (Circle.centeredArc (π / 2))) :
    ∃! θ : PontryaginDual q.range, ∀ x, θ (q.rangeRestrict x) = χ x := by
  have ker : q.ker ≤ χ.toMonoidHom.ker := by
    intro x hx; apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
    intro n hn; rw [← _root_.map_pow]; apply small
    change q (x ^ n) ∈ V
    rw [_root_.map_pow, show q x = 1 from hx, one_pow]; exact mem_of_mem_nhds hv
  let sur := q.rangeRestrict_surjective
  have hker : q.rangeRestrict.ker ≤ χ.toMonoidHom.ker := by rwa [q.ker_rangeRestrict]
  let a := q.rangeRestrict.liftOfSurjective sur ⟨χ.toMonoidHom, hker⟩
  have fac (x : G) : a (q.rangeRestrict x) = χ x := q.rangeRestrict.liftOfRightInverse_comp_apply ..
  have ca : Continuous a := (continuous_iff_arc a).mpr (mem_of_superset
    (continuous_subtype_val.continuousAt (x := (1 : q.range)) hv) (by
      rintro ⟨_, x, rfl⟩ hx; change a (q.rangeRestrict x) ∈ arc; rw [fac]; exact small hx))
  let θ : PontryaginDual q.range := (⟨a, ca⟩ : ContinuousMonoidHom q.range Circle)
  refine ⟨θ, fac, fun ψ hψ ↦ PontryaginDual.ext ?_⟩
  intro y; obtain ⟨x, rfl⟩ := q.rangeRestrict_surjective y; exact (hψ x).trans (fac x).symm

/-- **Extension of characters from dense abelian subgroups.** Each continuous circle
character of a dense subgroup of a topological abelian group extends uniquely to a
continuous circle character of the full group.

Source: H. Glöckner, R. Gramlich and T. Hartnick, [*Final Group Topologies, Kac-Moody
Groups and Pontryagin Duality*](https://arxiv.org/pdf/math/0603537v3), dense-image case
of Lemma 8.1(a), p. 33. The uniqueness and the formulation for arbitrary dense subgroups
are derived here by uniform extension. -/
theorem extend_dense {B : Type*} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    (S : Subgroup B) (hs : Dense (S : Set B)) (χ : PontryaginDual S) :
    ∃! θ : PontryaginDual B, ∀ s : S, θ s.val = χ s := by
  let _ : UniformSpace B := IsTopologicalGroup.rightUniformSpace B
  have := isUniformGroup_of_commGroup (G := B)
  have uc := uniformContinuous_of_continuousAt_one χ χ.continuous.continuousAt
  let a := hs.extend χ
  have e (s : S) : a s = χ s := hs.extend_of_ind uc s
  have ca : Continuous a := (hs.uniformContinuous_extend uc).continuous
  have mul (x y : B) : a (x * y) = a x * a y := by
    refine hs.denseRange_val.induction_on₂ (p := fun x y ↦ a (x * y) = a x * a y)
      (isClosed_eq (ca.comp continuous_mul) ((ca.comp continuous_fst).mul (ca.comp continuous_snd)))
      ?_ x y
    intro s t; change a ((s * t : S).val) = _; rw [e, e, e, _root_.map_mul]
  let θ : PontryaginDual B := ({
    toFun := a
    map_one' := (e 1).trans (_root_.map_one χ)
    map_mul' := mul
    continuous_toFun := ca } : ContinuousMonoidHom B Circle)
  refine ⟨θ, e, fun ψ hψ ↦ PontryaginDual.ext ?_⟩
  intro b; exact congrFun (hs.denseRange_val.equalizer ψ.continuous ca
    (funext fun s ↦ (hψ s).trans (e s).symm)) b

section Sections
variable {J : Type*} [Category J] (F : J ⥤ CommGrpCat) [∀ j, TopologicalSpace (F.obj j)]

-- The subgroup of all compatible tuples, with the product subspace topology.
abbrev Threads : Subgroup (∀ i, F.obj i) := GrpCat.sectionsSubgroup (F ⋙ forget₂ CommGrpCat GrpCat)

-- The coordinate projection from the group of compatible tuples.
def project (j : J) : ContinuousMonoidHom (Threads F) (F.obj j) :=
  { GrpCat.sectionsπMonoidHom (F ⋙ forget₂ CommGrpCat GrpCat) j with
    continuous_toFun := (continuous_apply j).comp continuous_subtype_val }

@[simp] theorem project_apply (j : J) (x : Threads F) : project F j x = x.val j := by rfl

private lemma compatible {j k : J} (a : j ⟶ k) (x : Threads F) :
    F.map a (project F j x) = project F k x := x.property a

private def coordinate (j : J) : ContinuousMonoidHom (∀ j, F.obj j) (F.obj j) :=
  { Pi.evalMonoidHom _ j with continuous_toFun := continuous_apply j }

variable (hc : ∀ ⦃i j⦄ (a : i ⟶ j), Continuous (F.map a).hom)
private def bond {j k : J} (a : j ⟶ k) : ContinuousMonoidHom (F.obj j) (F.obj k) :=
  {(F.map a).hom with continuous_toFun := hc a}

-- Every neighborhood at the neutral thread contains an inverse image from a single
-- stage. The direction of refinement is the direction of the arrows of the diagram.
include hc in
private theorem single_stage [IsCofiltered J] {S : Set (Threads F)} (hs : S ∈ 𝓝 1) :
    ∃ (i : J) (V : Set (F.obj i)), V ∈ 𝓝 1 ∧ (project F i) ⁻¹' V ⊆ S := by
  let N (i : J) : Filter (Threads F) := comap (project F i) (𝓝 1)
  have refine' {j k : J} (a : j ⟶ k) : N j ≤ N k := by
    have t : Tendsto (bond F hc a) (𝓝 1) (𝓝 1) := by simpa using (bond F hc a).continuous.tendsto 1
    have le := comap_mono (m := (project F j : Threads F → F.obj j)) (tendsto_iff_comap.mp t)
    rw [comap_comap] at le; exact le.trans_eq (by congr 1; funext x; exact compatible F a x)
  have dir : Directed (· ≥ ·) N := fun i j ↦ by
    obtain ⟨k, a, b, _⟩ := IsCofilteredOrEmpty.cone_objs i j
    exact ⟨k, refine' a, refine' b⟩
  have eq : 𝓝 (1 : Threads F) = ⨅ i, N i := by
    rw [nhds_subtype, nhds_pi, Filter.pi, comap_iInf]
    apply iInf_congr; intro j; rw [comap_comap]; rfl
  have := IsCofiltered.nonempty (C := J)
  obtain ⟨j, hj⟩ := (mem_iInf_of_directed dir S).mp (eq ▸ hs)
  obtain ⟨V, hV, hVS⟩ := hj; exact ⟨j, V, hV, hVS⟩

include hc in
/-- **One stage carries each character of a projective limit whose projection images are dually
embedded.** Suppose that in a cofiltered diagram of topological abelian groups and continuous
homomorphisms every character on each projection image extends continuously to the corresponding
stage. Every character of the group of compatible tuples then factors through a single coordinate
projection. That projection need not be onto.

Source: H. Glöckner, R. Gramlich and T. Hartnick, [*Final Group Topologies, Kac-Moody
Groups and Pontryagin Duality*](https://arxiv.org/pdf/math/0603537v3), Lemma 8.1(a),
p. 33, for directed projective systems of Hausdorff abelian groups. The formulation
for general cofiltered diagrams without separation is derived here. -/
theorem factor [IsCofiltered J] [∀ j, IsTopologicalGroup (F.obj j)]
    (extn : ∀ i (ψ : PontryaginDual (project F i).toMonoidHom.range),
      ∃ θ : PontryaginDual (F.obj i), ∀ z : (project F i).toMonoidHom.range, θ z.val = ψ z)
    (χ : PontryaginDual (Threads F)) :
    ∃ (j : J) (θ : PontryaginDual (F.obj j)), map (project F j) θ = χ := by
  have cc : Continuous (χ : Threads F → Circle) := map_continuous χ
  have hn : χ ⁻¹' arc ∈ 𝓝 1 := cc.continuousAt
    (show arc ∈ 𝓝 (χ 1) from χ.toMonoidHom.map_one.symm ▸ arc_nhds)
  obtain ⟨j, V, hV, h⟩ := single_stage F hc hn
  obtain ⟨ψ, hψ, _⟩ := descend_range (project F j).toMonoidHom χ hV h
  obtain ⟨θ, hθ⟩ := extn j ψ; exact ⟨j, θ, ext fun x ↦ (hθ _).trans (hψ x)⟩

include hc in
/-- **Characters on compatible tuples extend to the product if the projection images are dually
embedded.** For a cofiltered diagram of topological abelian groups and continuous homomorphisms,
suppose every projection image is dually embedded in its stage: each continuous circle character on
the image extends to the stage. Then every continuous character of the compatible subgroup is the
restriction of a continuous character of the entire product.

Source: H. Glöckner, R. Gramlich and T. Hartnick, [*Final Group Topologies, Kac-Moody
Groups and Pontryagin Duality*](https://arxiv.org/pdf/math/0603537v3), Lemma 8.1(a),
p. 33, for directed systems of Hausdorff abelian groups. The cofiltered formulation
without a Hausdorff assumption is derived here. -/
theorem extend_product [IsCofiltered J] [∀ j, IsTopologicalGroup (F.obj j)]
    (extn : ∀ i (ψ : PontryaginDual (project F i).toMonoidHom.range),
      ∃ θ : PontryaginDual (F.obj i), ∀ z : (project F i).toMonoidHom.range, θ z.val = ψ z)
    (χ : PontryaginDual (Threads F)) : ∃ η : PontryaginDual (∀ j, F.obj j),
      ∀ x : Threads F, η x.val = χ x := by
  obtain ⟨j, θ, rfl⟩ := factor F hc extn χ
  exact ⟨map (coordinate F j) θ, fun _ ↦ rfl⟩

include hc in
theorem factor_dense [IsCofiltered J] [∀ j, IsTopologicalGroup (F.obj j)]
    (hd : ∀ i, DenseRange (project F i)) (χ : PontryaginDual (Threads F)) :
    ∃ (j : J) (θ : PontryaginDual (F.obj j)), map (project F j) θ = χ :=
  factor F hc (fun i ψ ↦ (extend_dense (project F i).toMonoidHom.range (hd i) ψ).exists) χ

include hc in
/-- **If characters separate points at every stage, one failed bonding equation separates a tuple
from the limit.** Consider a diagram of abelian groups with topologies and continuous bonding
homomorphisms. If continuous circle characters separate points at every stage, each incompatible
tuple is detected by a product character that is trivial on all compatible tuples but not on that
tuple. It is the ratio of two evaluations of one stage character across a failed arrow. It uses at
most two coordinates: the two ends may be the same index. Neither cofilteredness nor dense
projection images are required.

Source: H. Glöckner, R. Gramlich and T. Hartnick, [*Final Group Topologies, Kac-Moody
Groups and Pontryagin Duality*](https://arxiv.org/pdf/math/0603537v3), Lemma 8.1(b),
p. 33, for Hausdorff abelian projective systems with injective evaluation. The general
diagram formulation and the explicit detector are derived here. -/
theorem separate (sep : ∀ i (x y : F.obj i), x ≠ y → ∃ θ : PontryaginDual (F.obj i), θ x ≠ θ y)
    {z : ∀ i, F.obj i} (hz : z ∉ Threads F) :
    ∃ (i j : J) (a : i ⟶ j) (θ : PontryaginDual (F.obj j)),
      ∃ η : PontryaginDual (∀ j, F.obj j), (∀ w, η w = θ (F.map a (w i)) / θ (w j)) ∧
        (∀ x : Threads F, η x.val = 1) ∧ η z ≠ 1 := by
  have bad : ∃ (i j : J) (a : i ⟶ j), F.map a (z i) ≠ z j := by
    by_contra! h; exact hz (fun {_ _} a ↦ h _ _ a)
  obtain ⟨i, j, a, h⟩ := bad; obtain ⟨θ, hθ⟩ := sep j _ _ h
  let η := map ((bond F hc a).comp (coordinate F i)) θ / map (coordinate F j) θ
  refine ⟨i, j, a, θ, η, fun _ ↦ rfl, fun x ↦ ?_, ?_⟩
  · change θ (F.map a (x.val i)) / θ (x.val j) = 1
    exact div_eq_one.mpr (congrArg θ (compatible F a x))
  · exact fun e ↦ hθ (div_eq_one.mp e)
end Sections

section Colimit
open CategoryTheory.Limits Opposite
universe u
variable {J : Type u} [SmallCategory J] (F : J ⥤ CommGrpCat.{u}) [∀ i, TopologicalSpace (F.obj i)]
    (hc : ∀ ⦃i j⦄ (a : i ⟶ j), Continuous (F.map a).hom)

-- The diagram of stage characters, with pullback reversing the bonding arrows.
@[expose] def stageDual : Jᵒᵖ ⥤ CommGrpCat.{u} where
  obj j := CommGrpCat.of (PontryaginDual (F.obj j.unop))
  map a := CommGrpCat.ofHom (map ({ (F.map a.unop).hom with continuous_toFun := hc a.unop } :
    ContinuousMonoidHom _ _)).toMonoidHom
  map_id j := by
    apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro θ; apply PontryaginDual.ext; intro x
    change θ (F.map (𝟙 _) x) = θ x; rw [F.map_id]; rfl
  map_comp a b := by
    apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro θ; apply PontryaginDual.ext; intro x
    change θ (F.map (b.unop ≫ a.unop) x) = _; rw [F.map_comp]; rfl

-- The algebraic cocone formed by pullback along the projections from compatible tuples.
@[expose] def dualCocone : Cocone (stageDual F hc) where
  pt := CommGrpCat.of (PontryaginDual (Threads F))
  ι := {
    app := fun j ↦ CommGrpCat.ofHom (map (project F j.unop)).toMonoidHom
    naturality := by
      intro i j a; apply CommGrpCat.hom_ext; apply MonoidHom.ext; intro θ
      apply PontryaginDual.ext; intro x
      exact congrArg (fun g ↦ (show PontryaginDual (F.obj i.unop) from θ) g)
        (compatible F a.unop x) }

@[simp] theorem stageDual_map_apply {i j : Jᵒᵖ} (a : i ⟶ j)
    (χ : PontryaginDual (F.obj i.unop)) (x : F.obj j.unop) :
    (show PontryaginDual (F.obj j.unop) from (stageDual F hc).map a χ) x = χ (F.map a.unop x) :=
  by rfl

@[simp] theorem dualCocone_apply (i : Jᵒᵖ) (χ : PontryaginDual (F.obj i.unop)) (x : Threads F) :
    (show PontryaginDual (Threads F) from (dualCocone F hc).ι.app i χ) x = χ (x.val i.unop) :=
  by rfl

/-- **The abstract character group of a projective limit with dense projections.**
For a cofiltered diagram of topological abelian groups and continuous homomorphisms whose limit
projections have dense image, the pullbacks from the stages exhibit the character group of the limit
as their colimit in abelian groups. The indexing category and stage groups may be taken in one
universe here. This is an algebraic colimit, not a colimit topology.

Source: H. Glöckner, R. Gramlich and T. Hartnick, [*Final Group Topologies, Kac-Moody
Groups and Pontryagin Duality*](https://arxiv.org/pdf/math/0603537v3), Lemma 8.1(a),
p. 33, for a directed projective system of Hausdorff abelian groups. The cofiltered,
separation-free formulation is derived here. -/
def isColimit_dual [IsCofiltered J] [∀ i, IsTopologicalGroup (F.obj i)]
    (hd : ∀ i, DenseRange (project F i)) : IsColimit (dualCocone F hc) := by
  let D := stageDual F hc
  have : HasColimit D := ⟨_, CommGrpCat.FilteredColimits.colimitCoconeIsColimit.{u, u} D⟩
  have : ReflectsColimit D (forget CommGrpCat) := reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects (forget CommGrpCat)
  apply Types.FilteredColimit.isColimitOf' (D ⋙ forget CommGrpCat)
  · intro χ; obtain ⟨j, θ, hθ⟩ := factor_dense F hc hd χ; exact ⟨op j, θ, hθ.symm⟩
  · intro j η θ h
    refine ⟨j, 𝟙 j, ?_⟩
    have e : (η : PontryaginDual (F.obj j.unop)) = θ := by
      apply ext; intro a
      apply congrFun ((hd j.unop).equalizer η.continuous θ.continuous ?_) a
      exact funext fun x ↦ DFunLike.congr_fun
        (show map (project F j.unop) η = map (project F j.unop) θ from h) x
    rw [e]
end Colimit
end PontryaginDual
