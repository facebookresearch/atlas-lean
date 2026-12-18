/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Star
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.PairSequenceExact
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExcision
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExactness
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerHomotopy
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.LocallyConstant.Basic
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.HomotopyInvariance

/-!
# Restricting local homology from a compact convex set to a point

This is the convex-set step of the local homology argument for Poincaré duality.
The center of the radial motion can be *any* point of the convex support, including a
boundary point. No interior, smoothness or positive dimension is required.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  proof of Lemma 3.27, step (3), p. 237. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Set Topology Metric ContinuousMap

universe u v w

namespace AlgebraicTopology.ConvexSupport

section Radial

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V} {x : V}

variable {r : ℝ}

private def scale (x : V) (r : ℝ) (t : unitInterval) (y : V) : ℝ :=
  1 + (1 - (t : ℝ)) * r / ‖y - x‖

omit [NormedSpace ℝ V] in
private lemma one_le_scale (hr : 0 ≤ r) (t : unitInterval) (y : V) : 1 ≤ scale x r t y := by
  have := sub_nonneg.mpr t.2.2
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg this hr) (norm_nonneg _))

private def move (x : V) (r : ℝ) (t : unitInterval) (y : V) : V :=
  x + scale x r t y • (y - x)

private lemma continuous_move {Y : Type*} [TopologicalSpace Y] {y : Y → V} (hy : Continuous y)
    (hn : ∀ z, y z ≠ x) (r : ℝ) :
    Continuous (fun p : unitInterval × Y => move x r p.1 (y p.2)) := by
  unfold move scale
  fun_prop (disch := exact fun p => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hn p.2)))

private lemma move_outside (hs : StarConvex ℝ x K) (hr : 0 ≤ r) {y : V} (hy : y ∉ K)
    (t : unitInterval) : move x r t y ∉ K := by
  intro hin
  let c := scale x r t y
  have h₁ : 1 ≤ c := one_le_scale hr t y
  have hp : 0 < c := zero_lt_one.trans_le h₁
  have h := hs.add_smul_sub_mem hin (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ h₁)
  apply hy
  simpa [move, c, smul_smul, hp.ne', add_comm x] using h

private lemma initial_outside (hK : K ⊆ ball x r) (hr : 0 ≤ r) {y : V} (hy : y ≠ x) :
    move x r 0 y ∉ K := by
  intro hm
  have h := hK hm
  have hy' : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  rw [mem_ball, dist_eq_norm] at h
  change ‖x + scale x r 0 y • (y - x) - x‖ < r at h
  rw [add_sub_cancel_left, norm_smul_of_nonneg (zero_le_one.trans (one_le_scale hr 0 y))] at h
  simp [scale, add_mul, div_mul_cancel₀ _ hy'.ne'] at h
  linarith

private def radialInverse (hK : K ⊆ ball x r) (hr : 0 ≤ r) : C(↥({x}ᶜ : Set V), ↥(Kᶜ)) where
  toFun y := ⟨move x r 0 y, initial_outside hK hr y.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_move continuous_subtype_val (fun y : ({x}ᶜ : Set V) => y.property) r).comp
      (continuous_const.prodMk continuous_id)

private lemma move_one (r : ℝ) (y : V) : move x r 1 y = y := by simp [move, scale, add_comm x]

/-- **Complement of a bounded star-convex set.** Let $K$ be a bounded subset of a real normed
space, star-convex about $x\in K$. The inclusion from the complement of $K$ to the complement
of $\{x\}$ is a homotopy equivalence, even when $x$ is not an interior point of $K$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Lemma 3.27, step (3), p. 237, for compact convex sets in Euclidean
space. The bounded star-convex version in a real normed space is the extension used here. -/
def complementEquiv (hK : Bornology.IsBounded K) (hs : StarConvex ℝ x K) (hx : x ∈ K) :
    ContinuousMap.HomotopyEquiv ↥(Kᶜ) ↥({x}ᶜ : Set V) := by
  let inc := ContinuousMap.inclusion (compl_subset_compl.mpr (singleton_subset_iff.mpr hx))
  let r := (hK.subset_ball_lt 0 x).choose
  obtain ⟨hr, hball⟩ := (hK.subset_ball_lt 0 x).choose_spec
  exact {
    toFun := inc
    invFun := radialInverse hball hr.le
    left_inv := ⟨{
      toFun := fun (p : unitInterval × ↥(Kᶜ)) =>
        ⟨move x r p.1 p.2, move_outside hs hr.le p.2.property p.1⟩
      continuous_toFun := (continuous_move continuous_subtype_val (fun y : ↥(Kᶜ) =>
        fun he => y.property (he ▸ hx)) r).subtype_mk _
      map_zero_left _ := rfl
      map_one_left y := Subtype.ext (move_one r y.val) }⟩
    right_inv := ⟨{
      toFun := fun (p : unitInterval × ↥({x}ᶜ : Set V)) =>
        ⟨move x r p.1 p.2, move_outside (starConvex_singleton x) hr.le
          p.2.property p.1⟩
      continuous_toFun := (continuous_move continuous_subtype_val (fun y : ↥({x}ᶜ : Set V) =>
        y.property) r).subtype_mk _
      map_zero_left _ := rfl
      map_one_left y := Subtype.ext (move_one r y.val) }⟩ }

lemma complementEquiv_toFun (hK : Bornology.IsBounded K) (hs : StarConvex ℝ x K) (hx : x ∈ K) :
    (complementEquiv hK hs hx).toFun =
      ContinuousMap.inclusion (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) := by rfl

end Radial

variable {X : TopCat.{u}} {A : Set X} {p : X}

-- Identity on the ambient space, inclusion on the complements.
abbrev pointRestriction (hp : p ∈ A) :
    TopPair.ofSubset (X := X) Aᶜ ⟶ TopPair.ofSubset (X := X) {p}ᶜ :=
  TopPair.ofHom (𝟙 _) (TopCat.subspaceInclOfSubset (compl_subset_compl.mpr
    (singleton_subset_iff.mpr hp))) rfl

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V} {x : V}

private lemma model_iso {C : Type w} [Category.{v} C] [Abelian C]
    (H : TopPair.HomologyTheoryData.{u} C) [H.IsExact] [H.IsHomotopyInvariant] (i : ℤ)
    (hK : Bornology.IsBounded K) (hs : StarConvex ℝ x K) (hx : x ∈ K) :
    IsIso ((H.Hₚ i).map (pointRestriction (X := TopCat.of V) hx)) := by
  let f := pointRestriction (X := TopCat.of V) hx
  let (j : ℤ) : IsIso ((H.H j).map (TopPair.Hom.fst f)) := by
    change IsIso ((H.H j).map (𝟙 _)); infer_instance
  let (j : ℤ) : IsIso ((H.H j).map (TopPair.Hom.snd f)) :=
    (H.absoluteIsoOfHomotopyEquiv (X := TopCat.of ↥(Kᶜ)) (Y := TopCat.of ↥({x}ᶜ : Set V))
      (complementEquiv hK hs hx) j).isIso_hom
  exact TopPair.HomologyTheoryData.IsExact.isIso_relativeMap_of_isIso_absoluteMaps H i f

-- In the model space no excision or finite-dimensional hypothesis is necessary.
lemma isIso_model_restriction (hK : Bornology.IsBounded K) (hs : StarConvex ℝ x K) (hx : x ∈ K)
    (G : AddCommGrpCat.{u}) (i : ℕ) : IsIso ((relativeSingularHomologyFunctor _ G i).map
      (pointRestriction (X := TopCat.of V) hx)) :=
  (NatIso.isIso_map_iff (relativeSingularHomologyNatToIntIso _ G i) _).mp
    (model_iso (singularHomologyIntData _ G) i hK hs hx)

private abbrev chartMap {Y : TopCat.{u}} (e : X ⟶ Y) (he : Function.Injective e) (S : Set X) :
    TopPair.ofSubset (X := X) Sᶜ ⟶ TopPair.ofSubset (X := Y) (e '' S)ᶜ :=
  TopPair.ofHom e (TopCat.subspaceMap e fun _ hz hez => hz ((he.mem_set_image).mp hez)) rfl

private lemma chart_iso {C : Type w} [Category.{v} C] [Abelian C]
    (H : TopPair.HomologyTheoryData.{u} C) [H.IsExcisive] (i : ℤ) {Y : TopCat.{u}}
    (e : X ⟶ Y) (he : IsOpenEmbedding e) (S : Set X) (hc : IsClosed (e '' S)) :
    IsIso ((H.Hₚ i).map (chartMap e he.injective S)) := by
  let U := range e
  let B := (e '' S)ᶜ
  have hpre : Sᶜ = e ⁻¹' (B ∩ U) := by
    ext y; change y ∉ S ↔ e y ∉ e '' S ∧ e y ∈ range e
    simp [he.injective.mem_set_image]
  let eqv := (Homeomorph.setCongr hpre).trans
    (he.isEmbedding.homeomorphOfSubsetRange (inter_subset_right (s := B) (t := U)))
  let c : TopPair.ofSubset (X := X) Sᶜ ≅ TopPair.excisionSource Y B U :=
    MorphismProperty.Arrow.isoMk (TopCat.isoOfHomeo eqv)
      (TopCat.isoOfHomeo he.isEmbedding.toHomeomorph) (by ext; rfl)
  have cover : (univ : Set Y) ⊆ interior B ∪ interior U := by
    rw [hc.isOpen_compl.interior_eq, he.isOpen_range.interior_eq]
    intro y _
    by_cases hy : y ∈ e '' S
    · exact Or.inr (image_subset_range _ _ hy)
    · exact Or.inl hy
  have : IsIso ((H.Hₚ i).map (TopPair.excisionHom Y B U)) :=
    TopPair.HomologyTheoryData.IsExcisive.isIso_map_excision i Y B U cover
  have hfac : chartMap e he.injective S = c.hom ≫ TopPair.excisionHom Y B U := by ext <;> rfl
  rw [hfac]
  erw [(H.Hₚ i).map_comp]
  exact ((H.Hₚ i).mapIso c ≪≫ asIso ((H.Hₚ i).map (TopPair.excisionHom Y B U))).isIso_hom

/-- **Restriction from a compact convex support in a chart.** Let $e:V\to M$ be an open
embedding of a real normed space in a Hausdorff space and let $K\subset V$ be compact and
convex. For any $x\in K$, abelian coefficient group $G$ and $i\geq0$, restriction from
$H_i(M,M\setminus e(K);G)$ to $H_i(M,M\setminus\{e(x)\};G)$ is an isomorphism. In
particular this applies to Euclidean coordinate neighborhoods of manifolds, without requiring
$x$ to lie in the interior of $K$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Lemma 3.27, step (3), p. 237, for Euclidean charts and ring
coefficients. The statement for normed chart models and abelian coefficients is derived here. -/
theorem isIso_chart_restriction [T2Space X] (e : TopCat.of V ⟶ X) (he : IsOpenEmbedding e)
    (hK : IsCompact K) (hs : Convex ℝ K) (hx : x ∈ K) (G : AddCommGrpCat.{u}) (i : ℕ) :
    IsIso ((relativeSingularHomologyFunctor _ G i).map
      (pointRestriction (mem_image_of_mem e hx))) := by
  let H := singularHomologyIntData AddCommGrpCat.{u} G
  let F := H.Hₚ (i : ℤ)
  let a := chartMap e he.injective K
  let b := chartMap e he.injective {x}
  let t := pointRestriction (X := TopCat.of V) hx
  let bottom := pointRestriction (X := X) (mem_image_of_mem e hx)
  let c : TopPair.ofSubset (X := X) (e '' {x})ᶜ ≅ TopPair.ofSubset (X := X) {e x}ᶜ :=
    MorphismProperty.Arrow.isoMk
      (TopCat.isoOfHomeo (Homeomorph.setCongr (congrArg compl (image_singleton (f := e)))))
      (Iso.refl X) (by ext; rfl)
  have sq : a ≫ bottom = t ≫ b ≫ c.hom := by ext <;> rfl
  have : IsIso (F.map t) := model_iso H i hK.isBounded (hs.starConvex hx) hx
  have : IsIso (F.map b) :=
    chart_iso H i e he {x} (isCompact_singleton.image he.continuous).isClosed
  have : IsIso (F.map a) := chart_iso H i e he K (hK.image he.continuous).isClosed
  apply (NatIso.isIso_map_iff (relativeSingularHomologyNatToIntIso _ G i) bottom).mp
  change IsIso (F.map bottom)
  apply IsIso.of_isIso_fac_left (show F.map a ≫ F.map bottom = F.map t ≫ F.map b ≫ F.map c.hom by
    simpa only [Functor.map_comp] using congrArg F.map sq)

abbrev group (G : AddCommGrpCat.{u}) (i : ℕ) (S : Set X) :=
  (relativeSingularHomologyFunctor _ G i).obj (TopPair.ofSubset (X := X) Sᶜ)

abbrev evaluate (G : AddCommGrpCat.{u}) (i : ℕ) (hp : p ∈ A) :
    group G i A ⟶ group G i {p} := (relativeSingularHomologyFunctor _ G i).map (pointRestriction hp)

private def cut (G : AddCommGrpCat.{u}) (i : ℕ) {S T : Set X} (h : S ⊆ T) :
    group G i T ⟶ group G i S := (relativeSingularHomologyFunctor _ G i).map
      (TopPair.ofHom (𝟙 X) (TopCat.subspaceInclOfSubset (compl_subset_compl.mpr h)) rfl)

private lemma cut_evaluate (G : AddCommGrpCat.{u}) (i : ℕ) {S T : Set X} (h : S ⊆ T)
    (hp : p ∈ S) (c : group G i T) :
    evaluate G i hp (cut G i h c) = evaluate G i (h hp) c := by
  let f : TopPair.ofSubset (X := X) Tᶜ ⟶ TopPair.ofSubset (X := X) Sᶜ :=
    TopPair.ofHom (𝟙 X) (TopCat.subspaceInclOfSubset (compl_subset_compl.mpr h)) rfl
  have hcomp : f ≫ pointRestriction hp = pointRestriction (h hp) := rfl
  have eq := (relativeSingularHomologyFunctor _ G i).map_comp f (pointRestriction hp)
  rw [hcomp] at eq
  exact ConcreteCategory.congr_hom eq.symm c

/-- **Gluing local homology classes over a compact convex chart set.**
Let $e:V\to M$ be an open chart embedding into a Hausdorff space, $K$ a compact convex
subset of the real normed space $V$, and $G$ an abelian group. Prescribe a class in
$H_i(M,M\setminus\{e(y)\};G)$ at each $y\in K$. Suppose that near each such point the classes
come from a single class supported on that open neighborhood. Then exactly one class in
$H_i(M,M\setminus e(K);G)$ has all the prescribed restrictions.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Lemma 3.27, step (3), p. 237, the case of a compact convex set
in one chart, for sections in top degree. The local representative condition and the result
in every degree are used here. -/
theorem existsUnique_chart_class [T2Space X] (e : TopCat.of V ⟶ X) (he : IsOpenEmbedding e)
    (hK : IsCompact K) (hs : Convex ℝ K) (G : AddCommGrpCat.{u}) (i : ℕ)
    (a : (y : K) → group G i ({e y.val} : Set X))
    (ha : ∀ y : K, ∃ U : Set X, IsOpen U ∧ e y.val ∈ U ∧ ∃ b : group G i U,
      ∀ (z : K) (hz : e z.val ∈ U), evaluate G i hz b = a z) :
    ∃! c : group G i (e '' K), ∀ y : K, evaluate G i (mem_image_of_mem e y.property) c = a y := by
  classical
  rcases K.eq_empty_or_nonempty with h | hne
  · subst K
    let P := TopPair.ofSubset (X := X) (e '' (∅ : Set V))ᶜ
    have eq : (e '' (∅ : Set V))ᶜ = univ := by simp
    let c : P.snd ≅ P.fst := TopCat.isoOfHomeo
      ((Homeomorph.setCongr eq).trans (Homeomorph.Set.univ X))
    have : IsIso P.map := c.isIso_hom
    let H := singularHomologyIntData AddCommGrpCat.{u} G
    have hz := TopPair.HomologyTheoryData.IsExact.isZero_relative_of_isIso_map H (i : ℤ) P
    have := AddCommGrpCat.subsingleton_of_isZero
      (hz.of_iso ((relativeSingularHomologyNatToIntIso _ G i).app P).symm)
    exact ⟨0, fun y => y.property.elim, fun _ _ => Subsingleton.elim ..⟩
  have bij {L : Set V} (hL : IsCompact L) (hsL : Convex ℝ L) {y : V} (hy : y ∈ L) := by
    let f := evaluate G i (mem_image_of_mem e hy)
    have : IsIso f := isIso_chart_restriction e he hL hsL hy G i
    exact ConcreteCategory.bijective_of_isIso f
  choose lift hlift using fun y : K => (bij hK hs y.property).surjective (a y)
  have hl : IsLocallyConstant lift := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro y
    obtain ⟨U, hU, hy, b, hb⟩ := ha y
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp
      ((hU.preimage he.continuous).mem_nhds hy)
    let L := K ∩ closedBall y.val r
    have hL : IsCompact L := hK.inter_right isClosed_closedBall
    have hsL : Convex ℝ L := hs.inter (convex_closedBall _ _)
    have h₁ : e '' L ⊆ e '' K := image_mono inter_subset_left
    have h₂ : e '' L ⊆ U := image_subset_iff.mpr (inter_subset_right.trans hball)
    have hyL : y.val ∈ L := ⟨y.property, mem_closedBall_self hr.le⟩
    have hglue : cut G i h₁ (lift y) = cut G i h₂ b := by
      apply (bij hL hsL hyL).injective
      change evaluate G i (mem_image_of_mem e hyL) _ = evaluate G i (mem_image_of_mem e hyL) _
      rw [cut_evaluate, cut_evaluate, hlift y, hb y]
    refine ⟨Subtype.val ⁻¹' ball y.val r, isOpen_ball.preimage continuous_subtype_val,
      mem_ball_self hr, fun z hz => ?_⟩
    have hzL : z.val ∈ L := ⟨z.property, ball_subset_closedBall hz⟩
    have H := congrArg (fun c => evaluate G i (mem_image_of_mem e hzL) c) hglue
    change evaluate G i _ (cut G i h₁ (lift y)) = evaluate G i _ (cut G i h₂ b) at H
    rw [cut_evaluate, cut_evaluate, hb z] at H
    exact (bij hK hs z.property).injective ((hlift z).trans H.symm)
  obtain ⟨p, hp⟩ := hne
  let y : K := ⟨p, hp⟩
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hs.isPreconnected
  refine ⟨lift y, fun z => ?_, fun c hc => (bij hK hs hp).injective ((hc y).trans (hlift y).symm)⟩
  rw [hl.apply_eq_of_preconnectedSpace y z]
  exact hlift z

end AlgebraicTopology.ConvexSupport
